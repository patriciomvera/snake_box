import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s33385 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178801) (lf 57349) (lf 57349)) (node (lf 15637815461) (lf 11543085086) (lf 15637815461) (lf 15637815461)) (node (lf 1646725) (lf 85221547114508) (lf 1646725) (lf 1646725)) (node (lf 15638257831) (lf 9002677717688710758412) (lf 15638257831) (lf 15638257831))) (node (node (lf 1188989885655097348) (lf 3342697) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 8781505959783715618958) (lf 123158993305676) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027415695) (lf 936833944711200790) (lf 14027415695) (lf 14027415695)) (node (lf 16175194343) (lf 7674674279463350894614) (lf 16175194343) (lf 16175194343))) (node (node (lf 10268876933) (lf 17046683715) (lf 10268876933) (lf 10268876933)) (node (lf 93694038668630720082395158) (lf 9371846795140289593372) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568553951430) (lf 1130533260654116912) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8523800679) (lf 891809489148756016) (lf 8523800679) (lf 8523800679))) (node (node (lf 1286173) (lf 1144009973803499566) (lf 1286173) (lf 1286173)) (node (lf 9224227824150015983770) (lf 9298023804341949300790) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523603999) (lf 1062977065811017832) (lf 8523603999) (lf 8523603999)) (node (lf 9408965512754617893054) (lf 1108013059601662040) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1335435) (lf 3473723) (lf 1335435) (lf 1335435)) (node (lf 7181033515) (lf 109962706092076) (lf 7181033515) (lf 7181033515)) (node (lf 48933703852103) (lf 1130484879860072462) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175145189) (lf 9003074034455920082956) (lf 16175145189) (lf 16175145189))) (node (node (lf 42334217805837) (lf 3375481) (lf 42334217805837) (lf 42334217805837)) (node (lf 132504104607919) (lf 7379400274593406222360) (lf 132504104607919) (lf 132504104607919)) (node (lf 1071978771065127054) (lf 936838892849070116) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 62129856913457) (lf 7305703376888051138596) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 84023517546408279848181766) (lf 89620666892316) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076653869361651925142) (lf 1144014369366392862) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778333) (lf 1044936279022436408) (lf 778333) (lf 778333)) (node (lf 1112522164304265398) (lf 9076870037741356564528) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 6510092319) (lf 918839882200670272) (lf 6510092319) (lf 6510092319)) (node (lf 12685058221) (lf 9372081019704308629600) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564942032) (lf 1108015258960576620) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3187075) (lf 1153056760375722092) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1155205) (lf 3424585) (lf 1155205) (lf 1155205)) (node (lf 59926403915789) (lf 139649654702126) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147913) (lf 1071941932995690510) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129722466349) (lf 1044913185855569934) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 7379517368183718068248) (lf 1482805) (lf 1482805)) (node (lf 16175079633) (lf 792724804284579878) (lf 16175079633) (lf 16175079633)) (node (lf 132507192074417) (lf 8781587017975575740452) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 13745439023113) (lf 100066497314846) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639157) (lf 7379562415175108132908) (lf 12416639157) (lf 12416639157)) (node (lf 1827027) (lf 1130531063107223622) (lf 1827027) (lf 1827027)) (node (lf 1693418338057388088) (lf 9003056044246666379320) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 10773348927598900822020) (lf 1135030262339436640) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8523341855) (lf 891797947497889800) (lf 8523341855) (lf 8523341855)) (node (lf 1925283) (lf 6124994647185017716744) (lf 1925283) (lf 1925283)) (lf 3244301))) (node (node (node (lf 10134560903) (lf 3359067) (lf 10134560903) (lf 10134560903)) (node (lf 26941189316623) (lf 138550679928886) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249052440094493458444) (lf 85222083985428) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 9298240007368016167116) (lf 1044916484390453268) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1220629) (lf 12215148598) (lf 1220629) (lf 1220629)) (node (lf 134702591025301) (lf 7527046286976412385308) (lf 134702591025301) (lf 134702591025301)) (node (lf 2007189) (lf 1130537658029604902) (lf 2007189) (lf 2007189)) (node (lf 16443662547) (lf 891803991590617126) (lf 16443662547) (lf 16443662547))) (node (node (lf 48932092846089) (lf 900814494413422636) (lf 48932092846089) (lf 48932092846089)) (node (lf 94905178124558540946620442) (lf 9298059828740921819182) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369885) (lf 1071971070926241872) (lf 8389369885) (lf 8389369885)) (node (lf 141304224719037) (lf 8781695123058330501190) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15503515783) (lf 131951596797976) (lf 15503515783) (lf 15503515783)) (node (lf 141300197728441) (lf 140747891343368) (lf 141300197728441) (lf 141300197728441)) (node (lf 2007269) (lf 8560181037701221892104) (lf 2007269) (lf 2007269)) (lf 3260709)))) (node (node (node (node (lf 548869) (lf 3375413) (lf 548869) (lf 548869)) (node (lf 12416589961) (lf 12885426206) (lf 12416589961) (lf 12416589961)) (node (lf 125358017413252) (lf 1062934733606715404) (lf 125358017413252) (lf 125358017413252)) (node (lf 16577781959) (lf 738667310608580620) (lf 16577781959) (lf 16577781959))) (node (node (lf 13490135177) (lf 3162479) (lf 13490135177) (lf 13490135177)) (node (lf 62125695688749) (lf 123159664394326) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040730767) (lf 1062934734277804054) (lf 16040730767) (lf 16040730767)) (node (lf 17114718443) (lf 1153022669743390742) (lf 17114718443) (lf 17114718443))) (node (node (lf 12147990677) (lf 774708756306296856) (lf 12147990677) (lf 12147990677)) (node (lf 93696104730989123407757334) (lf 864785690750451742) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568553853078) (lf 1130537658700693552) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7986667575) (lf 936845485422542896) (lf 7986667575) (lf 7986667575))) (node (node (lf 846763051944411276) (lf 963869282075697204) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362575901) (lf 8855401025763917086774) (lf 4362575901) (lf 4362575901)) (node (lf 1827031) (lf 1099005862830047336) (lf 1827031) (lf 1827031)) (node (lf 141304358904001) (lf 140753326932056) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 872488965) (lf 3375425) (lf 872488965) (lf 872488965)) (node (lf 11745452171) (lf 131952938975276) (lf 11745452171) (lf 11745452171)) (node (lf 48933166964745) (lf 747682759824424974) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925227) (lf 6789077437138304417806) (lf 1925227) (lf 1925227))) (node (node (lf 112710479093899) (lf 3506553) (lf 112710479093899) (lf 112710479093899)) (node (lf 16174817457) (lf 1008889885857398808) (lf 16174817457) (lf 16174817457)) (node (lf 62127843418185) (lf 1044925283906158628) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129454063665) (lf 8781442902787499622436) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 118207768879239) (lf 819744752848519196) (lf 118207768879239) (lf 118207768879239)) (node (lf 1515577) (lf 1135012667535654942) (lf 1515577) (lf 1515577)) (node (lf 778323) (lf 1130534360702631992) (lf 778323) (lf 778323)) (node (lf 7986913369) (lf 891813887195267128) (lf 7986913369) (lf 7986913369))) (node (node (lf 6510092313) (lf 918844280247222339) (lf 6510092313) (lf 6510092313)) (node (lf 16980091053) (lf 1130480481410842632) (lf 16980091053) (lf 16980091053)) (node (lf 876645) (lf 1099009161364930670) (lf 876645) (lf 876645)) (lf 3449251))) (node (node (node (lf 1105927) (lf 3440973) (lf 1105927) (lf 1105927)) (node (lf 97318390243469) (lf 112162266251316) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107132035209) (lf 1107970730014720014) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507057873101) (lf 9076861011850404134926) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1215997190170861574) (lf 3506559) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 64324987412517) (lf 7896107267041817853976) (lf 64324987412517) (lf 64324987412517)) (node (lf 1080987069898653896) (lf 1130512369261789222) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507057856721) (lf 1062939679261392932) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5972893719) (lf 109955995164702) (lf 5972893719) (lf 5972893719)) (node (lf 12416639129) (lf 8855337969871575646252) (lf 12416639129) (lf 12416639129)) (node (lf 1728715) (lf 1130534361642156102) (lf 1728715) (lf 1728715)) (node (lf 1007723) (lf 1153051259327840312) (lf 1007723) (lf 1007723))) (node (node (lf 12148056197) (lf 1144046255204073539) (lf 12148056197) (lf 12148056197)) (node (lf 12819292335) (lf 85221278679048) (lf 12819292335) (lf 12819292335)) (node (lf 7315726437) (lf 1153003977105915912) (lf 7315726437) (lf 7315726437)) (lf 3195157))) (node (node (node (lf 11208351879) (lf 3490139) (lf 11208351879) (lf 11208351879)) (node (lf 34637770711055) (lf 117660629778496) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027432139) (lf 1062934734143586324) (lf 14027432139) (lf 14027432139)) (node (lf 9298226494919463764140) (lf 1153055654958497812) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 83417800140907063963435012) (lf 13422362691) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857885867424759972) (lf 7527055294175667142684) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106488855) (lf 828759098861748272) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 1071947978161979430) (lf 2007157) (lf 2007157))) (node (node (lf 101715094446217) (lf 1008900885470511148) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548443) (lf 7379562419573154644020) (lf 1548443) (lf 1548443)) (node (lf 15101304989) (lf 140751448268880) (lf 15101304989) (lf 15101304989)) (node (lf 2089087) (lf 1062963868517204048) (lf 2089087) (lf 2089087))) (node (node (lf 11879637157) (lf 94568469331996) (lf 11879637157) (lf 11879637157)) (node (lf 9445602264933595545776) (lf 1130484879725854732) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7449944167) (lf 8560226073697495678984) (lf 7449944167) (lf 7449944167)) (lf 3227943)))) (node (node (node (node (lf 1106053) (lf 3408183) (lf 1106053) (lf 1106053)) (node (lf 828759099600830600) (lf 15033171998) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 98531217821732469624815622) (lf 1130534357749841932) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 792710506137124876) (lf 1908841) (lf 1908841))) (node (node (lf 9597722763) (lf 3375473) (lf 9597722763) (lf 9597722763)) (node (lf 1369155862660497452) (lf 131956428636256) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 16040845511) (lf 747687708499165220) (lf 16040845511) (lf 16040845511)) (node (lf 140203773452463) (lf 140747555405846) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 47830836387863) (lf 900809545872900120) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802102669479) (lf 864786790262095902) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348761) (lf 140749300785200) (lf 53332287348761) (lf 53332287348761)) (node (lf 135805995245751) (lf 1071953475720118320) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8117414155484147122316) (lf 1144013272338382900) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8389107765) (lf 9298059838636526469184) (lf 8389107765) (lf 8389107765)) (node (lf 6510321745) (lf 140753058881640) (lf 6510321745) (lf 6510321745)) (node (lf 141304224555201) (lf 140753998102616) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 2483134469) (lf 3522881) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131685) (lf 100067235512366) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874249) (lf 891797947900542990) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726091) (lf 747675609374965774) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552835717) (lf 3375485) (lf 112711552835717) (lf 112711552835717)) (node (lf 7717969971) (lf 7527046284777389129752) (lf 7717969971) (lf 7717969971)) (node (lf 1513271052884082760) (lf 1071946881670430756) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 13577312605488242360368) (lf 7674674287159932289060) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 819738705199775878) (lf 963856087936163868) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 35737953558553) (lf 8855220876281263800364) (lf 35737953558553) (lf 35737953558553)) (node (lf 1007691) (lf 1130538758749208632) (lf 1007691) (lf 1007691)) (node (lf 7986683961) (lf 9002947957855609290808) (lf 7986683961) (lf 7986683961))) (node (node (lf 417827) (lf 1144024267454660680) (lf 417827) (lf 417827)) (node (lf 4362592303) (lf 738675560167014408) (lf 4362592303) (lf 4362592303)) (node (lf 1892581) (lf 140754334629998) (lf 1892581) (lf 1892581)) (lf 3178761))) (node (node (node (lf 4764803079) (lf 3244369) (lf 4764803079) (lf 4764803079)) (node (lf 6936768500368374268044) (lf 138550545711156) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1679563) (lf 738675560972320788) (lf 1679563) (lf 1679563)) (node (lf 132507057823949) (lf 6493992585651732906004) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1204243) (lf 10940022812) (lf 1204243) (lf 1204243)) (node (lf 64325524299813) (lf 783712100156686364) (lf 64325524299813) (lf 64325524299813)) (node (lf 14430134419) (lf 137999850078246) (lf 14430134419) (lf 14430134419)) (node (lf 141303419314385) (lf 9076861023945032040484) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1677893641) (lf 131948912074782) (lf 1677893641) (lf 1677893641)) (node (lf 12953526425) (lf 7084369475098456277038) (lf 12953526425) (lf 12953526425)) (node (lf 1663131) (lf 140750777180230) (lf 1663131) (lf 1663131)) (node (lf 2056427) (lf 1153056756886061112) (lf 2056427) (lf 2056427))) (node (node (lf 10846928735012479320070) (lf 95667712540696) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4362592313) (lf 1062934733338279944) (lf 4362592313) (lf 4362592313)) (node (lf 7852564517) (lf 7305658325498614562824) (lf 7852564517) (lf 7852564517)) (lf 3391773))) (node (node (node (lf 13356032135) (lf 3490145) (lf 13356032135) (lf 13356032135)) (node (lf 97318524477583) (lf 139650862661696) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906513101) (lf 1130538756333289492) (lf 15906513101) (lf 15906513101)) (node (lf 69826572574823) (lf 7305658333195195957270) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 99516071190675) (lf 14362001475) (lf 99516071190675) (lf 99516071190675)) (node (lf 1499191) (lf 7527136358968959959068) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 1130512369932877872) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443662517) (lf 1153052357631524902) (lf 16443662517) (lf 16443662517))) (node (node (lf 101165338640520) (lf 1144008874291871788) (lf 101165338640520) (lf 101165338640520)) (node (lf 1564827) (lf 9371810779537410097204) (lf 1564827) (lf 1564827)) (node (lf 16980353229) (lf 129752774836312) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544365527102) (lf 140751447720016) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12416589991) (lf 105563585773596) (lf 12416589991) (lf 12416589991)) (node (lf 1153027620096901296) (lf 747682759690207244) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7449927751) (lf 1107960283043397640) (lf 7449927751) (lf 7449927751)) (lf 3375405)))) (node (node (node (node (lf 1138823) (lf 3522871) (lf 1138823) (lf 1138823)) (node (lf 1044936280432230536) (lf 95669054717996) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 15503909063) (lf 1130538755796418572) (lf 15503909063) (lf 15503909063)) (node (lf 13282160193960349040712) (lf 936825694213242892) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7453250302387237781643) (lf 3482023) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 106114751783085) (lf 139654083887216) (lf 106114751783085) (lf 106114751783085)) (node (lf 1071978771065159878) (lf 828752501791981604) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1974385) (lf 1153056754604359702) (lf 1974385) (lf 1974385))) (node (node (lf 30238650327047) (lf 1080953530968047640) (lf 30238650327047) (lf 30238650327047)) (node (lf 135802505322663) (lf 864790088797028382) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288969) (lf 936849887965347896) (lf 6510288969) (lf 6510288969)) (node (lf 135805189939383) (lf 9076843016143592292400) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 4362330141) (lf 1008906383028650038) (lf 4362330141) (lf 4362330141)) (node (lf 12953559221) (lf 8855446071655795523656) (lf 12953559221) (lf 12953559221)) (node (lf 141302345474257) (lf 1099008061853302892) (lf 141302345474257) (lf 141302345474257)) (node (lf 1157564759124213952) (lf 9076897090125446414440) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 11074084997) (lf 3227975) (lf 11074084997) (lf 11074084997)) (node (lf 26941055082509) (lf 117659421818926) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012103) (lf 85221681332238) (lf 15638012103) (lf 15638012103)) (node (lf 62129722712141) (lf 9076590795872761413646) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 918828891447050372) (lf 3473789) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12282388627) (lf 6715425574329711493144) (lf 12282388627) (lf 12282388627)) (node (lf 15101206733) (lf 1107975678689460260) (lf 15101206733) (lf 15101206733)) (node (lf 132507192107217) (lf 8707755005684329529380) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 963870386017198214) (lf 94568939094046) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4362543157) (lf 9297969755648862617644) (lf 4362543157) (lf 4362543157)) (node (lf 1810643) (lf 1130517868967493702) (lf 1810643) (lf 1810643)) (node (lf 7047159865) (lf 1098979471933505592) (lf 7047159865) (lf 7047159865))) (node (node (lf 1466531) (lf 1135019267223158860) (lf 1466531) (lf 1466531)) (node (lf 4228309023) (lf 792718755695558664) (lf 4228309023) (lf 4228309023)) (node (lf 1925351) (lf 140754334695542) (lf 1925351) (lf 1925351)) (lf 3293449))) (node (node (node (lf 2617434119) (lf 3424599) (lf 2617434119) (lf 2617434119)) (node (lf 8707709974640019669132) (lf 112162400469046) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663115) (lf 1130504671472320532) (lf 1663115) (lf 1663115)) (node (lf 132507057627309) (lf 792714904183635988) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14161191059) (lf 11544059948) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740181) (lf 1134992876326076444) (lf 101716973740181) (lf 101716973740181)) (node (lf 16443400341) (lf 1130533259983028262) (lf 16443400341) (lf 16443400341)) (node (lf 9445818464106941382832) (lf 9002803832771928522790) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 48929945329673) (lf 783720904101576748) (lf 48929945329673) (lf 48929945329673)) (node (lf 1007677) (lf 9371765740242601426990) (lf 1007677) (lf 1007677)) (node (lf 8389402717) (lf 1044949473161969744) (lf 8389402717) (lf 8389402717)) (node (lf 14020088513050675216444) (lf 1044943972181147718) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12282355879) (lf 109961363914776) (lf 12282355879) (lf 12282355879)) (node (lf 106115691389105) (lf 1098963530357309448) (lf 106115691389105) (lf 106115691389105)) (node (lf 15638241445) (lf 828737104132898824) (lf 15638241445) (lf 15638241445)) (lf 3490079))) (node (node (node (lf 9740205143286557491204) (lf 3342691) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7010555477762724118670) (lf 131954818023496) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15906480269) (lf 792718756635082774) (lf 15906480269) (lf 15906480269)) (node (lf 13503521126143666995246) (lf 792716003695263766) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 86321931657349) (lf 16107044931) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424767508519) (lf 7527172387765978988572) (lf 65424767508519) (lf 65424767508519)) (node (lf 118211661586583) (lf 138000521166896) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135041812513980596) (lf 8707691961886615994416) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 253979) (lf 900815593925050414) (lf 253979) (lf 253979)) (node (lf 2056371) (lf 9298167918430513791028) (lf 2056371) (lf 2056371)) (node (lf 8523620447) (lf 138005084799064) (lf 8523620447) (lf 8523620447)) (node (lf 141304358887615) (lf 9076861048134287851600) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15637880999) (lf 123155772080156) (lf 15637880999) (lf 15637880999)) (node (lf 1679561) (lf 891797947766325260) (lf 1679561) (lf 1679561)) (node (lf 6912794663) (lf 9076842994153359736840) (lf 6912794663) (lf 6912794663)) (lf 3506477))))) (node (node (node (node (node (lf 90117) (lf 3211569) (lf 90117) (lf 90117)) (node (lf 12416491657) (lf 11677319198) (lf 12416491657) (lf 12416491657)) (node (lf 1876173) (lf 137998105247756) (lf 1876173) (lf 1876173)) (node (lf 16577847527) (lf 8707538819708075819020) (lf 16577847527) (lf 16577847527))) (node (node (lf 10268778631) (lf 3359083) (lf 10268778631) (lf 10268778631)) (node (lf 8781505959233624260750) (lf 131955086458956) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14966988999) (lf 85222218203158) (lf 14966988999) (lf 14966988999)) (node (lf 17114734831) (lf 828744800714293270) (lf 17114734831) (lf 17114734831))) (node (node (lf 12147957909) (lf 734172511369134104) (lf 12147957909) (lf 12147957909)) (node (lf 93696104730989123407855654) (lf 9298167905236374257692) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 999917328870719638) (lf 1071953478740197424) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8523800663) (lf 8560181059691454447664) (lf 8523800663) (lf 8523800663))) (node (node (lf 1946329101) (lf 819754099167117364) (lf 1946329101) (lf 1946329101)) (node (lf 1548349) (lf 7896107283534492270646) (lf 1548349) (lf 1548349)) (node (lf 15101321431) (lf 1130533264412213352) (lf 15101321431) (lf 15101321431)) (node (lf 141304359002337) (lf 140753058463832) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1335443) (lf 3506491) (lf 1335443) (lf 1335443)) (node (lf 11745468587) (lf 112161729380396) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874311) (lf 698140415144149006) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241481) (lf 9076861010750892507148) (lf 15638241481) (lf 15638241481))) (node (node (lf 9887652997285959254020) (lf 3408249) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12953460909) (lf 8264843990133075312664) (lf 12953460909) (lf 12953460909)) (node (lf 1071978770662473870) (lf 1130517866685792292) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129856716849) (lf 7674638258362913259556) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 100615582834835) (lf 85766403506204) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076626847213796245654) (lf 900825483422728222) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761939) (lf 1130531062167699512) (lf 761939) (lf 761939)) (node (lf 1144050110474928310) (lf 1153052358302613552) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 4362313753) (lf 963875879145463872) (lf 4362313753) (lf 4362313753)) (node (lf 12685058205) (lf 96767426125872) (lf 12685058205) (lf 12685058205)) (node (lf 140752589668560) (lf 1130538762238869612) (lf 140752589668560) (lf 140752589668560)) (node (lf 3195139) (lf 9076897093423981297774) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074183301) (lf 3490121) (lf 11074183301) (lf 11074183301)) (node (lf 90673421238059478307651620) (lf 100067638165556) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638077641) (lf 1130534357884059662) (lf 15638077641) (lf 15638077641)) (node (lf 68726792233005) (lf 1062927584633487374) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9961448981879698046982) (lf 3408255) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 31339638579237) (lf 7896026202248525037592) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085556937) (lf 1130500274633703462) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303419363537) (lf 9002947946860493013028) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 48929945346069) (lf 105564055535646) (lf 48929945346069) (lf 48929945346069)) (node (lf 101717107974297) (lf 8265006130714777223212) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827019) (lf 1062958374113345606) (lf 1827019) (lf 1827019)) (node (lf 1693417238545760312) (lf 9076843020541638803512) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 12148121765) (lf 1144037461594194016) (lf 12148121765) (lf 12148121765)) (node (lf 12953575607) (lf 1130512367248523272) (lf 12953575607) (lf 12953575607)) (node (lf 1990819) (lf 6789077433839769534472) (lf 1990819) (lf 1990819)) (lf 3162383))) (node (node (node (lf 11208302727) (lf 3391835) (lf 11208302727) (lf 11208302727)) (node (lf 61026184060967) (lf 139650191573046) (lf 61026184060967) (lf 61026184060967)) (node (lf 12249124497688531386380) (lf 137998642118676) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9298240007368016167084) (lf 1062930883168370708) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 15944596496403) (lf 12886237248) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702859460757) (lf 8264916049926136627228) (lf 134702859460757) (lf 134702859460757)) (node (lf 134155184259220) (lf 1130538757541249062) (lf 134155184259220) (lf 134155184259220)) (node (lf 16577880275) (lf 936839987864404006) (lf 16577880275) (lf 16577880275))) (node (node (lf 84122774184073) (lf 900814488306475052) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564861) (lf 9371846805035894243374) (lf 1564861) (lf 1564861)) (node (lf 1843421) (lf 1130534362313244752) (lf 1843421) (lf 1843421)) (node (lf 9445872513900345000124) (lf 9076843028238220197958) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 100617059360903) (lf 138548666662936) (lf 100617059360903) (lf 100617059360903)) (node (lf 141300197728433) (lf 140754333794312) (lf 141300197728433) (lf 141300197728433)) (node (lf 16443547813) (lf 8707754990291166740488) (lf 16443547813) (lf 16443547813)) (lf 3309861)))) (node (node (node (node (lf 90119) (lf 3391797) (lf 90119) (lf 90119)) (node (lf 15637881009) (lf 13422362654) (lf 15637881009) (lf 15637881009)) (node (lf 1630279) (lf 1062926486128656396) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 9002749775282748817420) (lf 16577781927) (lf 16577781927))) (node (node (lf 900803497552822404) (lf 3244399) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 62126769446959) (lf 131955757547606) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040681671) (lf 1130534358420930582) (lf 16040681671) (lf 16040681671)) (node (lf 140203773485231) (lf 8560181045397803286550) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 6641530511650192507012) (lf 783715955561054232) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107957927) (lf 1008900880973791262) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 1107982273275625499) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975031351) (lf 8707800048277673082928) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 990878240020267148) (lf 1008905283517022260) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8389140541) (lf 9371909859828724056118) (lf 8389140541) (lf 8389140541)) (node (lf 17114587351) (lf 1130537662458789992) (lf 17114587351) (lf 17114587351)) (node (lf 141304358772929) (lf 1108016358136594520) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1409359877) (lf 3408193) (lf 1409359877) (lf 1409359877)) (node (lf 15772016811) (lf 138550008840236) (lf 15772016811) (lf 15772016811)) (node (lf 57729259986953) (lf 1130494775464869902) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976939) (lf 6493992582353198022670) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552835723) (lf 3539321) (lf 112711552835723) (lf 112711552835723)) (node (lf 1080969475564880044) (lf 6420241640352802766872) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 62128917192781) (lf 1130531060825522212) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510992464) (lf 9002803831672416895012) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 118209782161559) (lf 864776894858919964) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953558581) (lf 1144037459110920222) (lf 35737953558581) (lf 35737953558581)) (node (lf 778315) (lf 1098979474550980664) (lf 778315) (lf 778315)) (node (lf 7986913337) (lf 9076689898154307928120) (lf 7986913337) (lf 7986913337))) (node (node (lf 303139) (lf 963880277192015939) (lf 303139) (lf 303139)) (node (lf 16980091037) (lf 698136016694919176) (lf 16980091037) (lf 16980091037)) (node (lf 876647) (lf 1130537662861443182) (lf 876647) (lf 876647)) (lf 3482023))) (node (node (node (lf 1006706695) (lf 3457357) (lf 1006706695) (lf 1006706695)) (node (lf 130304007577765) (lf 117659824472116) (lf 130304007577765) (lf 130304007577765)) (node (lf 1044949476249747592) (lf 1130538755930636302) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 132507057873069) (lf 1153052356020912142) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11745222795) (lf 3539327) (lf 11745222795) (lf 11745222795)) (node (lf 31339638464533) (lf 8855337958876459368472) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761491) (lf 936839992360697894) (lf 1761491) (lf 1761491)) (node (lf 141303419347153) (lf 140748494929956) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 31337759301641) (lf 112155286855710) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953526453) (lf 9371846803936382615596) (lf 12953526453) (lf 12953526453)) (node (lf 2056403) (lf 1130537660177088582) (lf 2056403) (lf 2056403)) (node (lf 2072827) (lf 1153052358839484472) (lf 2072827) (lf 2072827))) (node (node (lf 8412526040113556504708) (lf 85772107743256) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325175) (lf 137997836812296) (lf 17114325175) (lf 17114325175)) (node (lf 7852597349) (lf 6493992579054663139336) (lf 7852597349) (lf 7852597349)) (lf 3277077))) (node (node (node (lf 13355835527) (lf 3318163) (lf 13355835527) (lf 13355835527)) (node (lf 61026049777679) (lf 123158187999296) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724082829) (lf 1130533258775068692) (lf 114912724082829) (lf 114912724082829)) (node (lf 9298240007367613317292) (lf 6493992586751244533782) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10182728842672787832836) (lf 13691543628) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9002857885867424759956) (lf 7379508363183486566428) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426915254295) (lf 828759096714264624) (lf 65426915254295) (lf 65426915254295)) (node (lf 8389566517) (lf 1107976775717814310) (lf 8389566517) (lf 8389566517))) (node (node (lf 84122707067016) (lf 1080958479508570156) (lf 84122707067016) (lf 84122707067016)) (node (lf 2056381) (lf 7527136372163099492404) (lf 2056381) (lf 2056381)) (node (lf 1810637) (lf 140754334384208) (lf 1810637) (lf 1810637)) (node (lf 14093884496544902529118) (lf 1071971067906162768) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12416508069) (lf 95667980976156) (lf 12416508069) (lf 12416508069)) (node (lf 1153027620231151800) (lf 698140415009931276) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274567) (lf 8707800026287440527368) (lf 7047274567) (lf 7047274567)) (lf 3260711)))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 1138821) (lf 1138821)) (node (lf 1044936280432230564) (lf 16107044894) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 12027736550504384708614) (lf 1098963530625744908) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584161895) (lf 9002803818478277361676) (lf 7584161895) (lf 7584161895))) (node (node (lf 11476770955) (lf 3408241) (lf 11476770955) (lf 11476770955)) (node (lf 1369155863667154990) (lf 138553498501216) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 14966907023) (lf 1130494776941264932) (lf 14966907023) (lf 14966907023)) (node (lf 16040911023) (lf 8707908120375079010326) (lf 16040911023) (lf 16040911023))) (node (node (lf 47832447000599) (lf 918817891968114712) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669463) (lf 1008901980485435422) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973401673) (lf 140754334122032) (lf 5973401673) (lf 5973401673)) (node (lf 140204310323415) (lf 1098975073886994480) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 2080563215) (lf 900819991971561526) (lf 2080563215) (lf 2080563215)) (node (lf 4094009373) (lf 9371846814931498893376) (lf 4094009373) (lf 4094009373)) (node (lf 6510288977) (lf 140754334580840) (lf 6510288977) (lf 6510288977)) (node (lf 141303419248833) (lf 8781713156148537688168) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131661) (lf 105564793733166) (lf 26941055131661) (lf 26941055131661)) (node (lf 57730333745161) (lf 1130512367651176462) (lf 57730333745161) (lf 57730333745161)) (node (lf 15772246187) (lf 1153012773601722382) (lf 15772246187) (lf 15772246187))) (node (node (lf 112711552966797) (lf 3391869) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282405043) (lf 8264916047727113371672) (lf 12282405043) (lf 12282405043)) (node (lf 1513271053890756684) (lf 1130534359360454692) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 13577312604388730732592) (lf 8707691955289546227748) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 963853893275631750) (lf 1008895937198424092) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4362543159) (lf 7084360466799689891884) (lf 4362543159) (lf 4362543159)) (node (lf 614427) (lf 140749837656120) (lf 614427) (lf 614427)) (node (lf 7852597337) (lf 9076734934150581715000) (lf 7852597337) (lf 7852597337))) (node (node (lf 1351843) (lf 963882476215304259) (lf 1351843) (lf 1351843)) (node (lf 4362592287) (lf 1130493675550572552) (lf 4362592287) (lf 4362592287)) (node (lf 1925349) (lf 1130538762775740532) (lf 1925349) (lf 1925349)) (lf 3211529))) (node (node (node (lf 1543626759) (lf 3342673) (lf 1543626759) (lf 1543626759)) (node (lf 8707709976289488486564) (lf 139650057355316) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15772262603) (lf 1130494775867523092) (lf 15772262603) (lf 15772262603)) (node (lf 132507057823917) (lf 7674584206371291693076) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1543675923) (lf 10469531676) (lf 1543675923) (lf 1543675923)) (node (lf 64324987297813) (lf 900805692213149724) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309182611) (lf 1044926383417786406) (lf 16309182611) (lf 16309182611)) (node (lf 141303419314353) (lf 1153055656032239652) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3825410069) (lf 138549404860446) (lf 3825410069) (lf 3825410069)) (node (lf 864792845495992472) (lf 7379517380278345973806) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 9224371956932425629850) (lf 140754334302278) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2072701) (lf 936857580050448454) (lf 2072701) (lf 2072701))) (node (node (lf 10847144912193109418018) (lf 98966247473176) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 4362575921) (lf 1130533257969762312) (lf 4362575921) (lf 4362575921)) (node (lf 15906709733) (lf 7305703361494888349704) (lf 15906709733) (lf 15906709733)) (lf 3490077))) (node (node (node (lf 7305658333200028598407) (lf 3514795) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403519221903) (lf 112163608428616) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027432077) (lf 738675561106538518) (lf 14027432077) (lf 14027432077)) (node (lf 69826572574767) (lf 747680007421476886) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10268876947) (lf 15033720928) (lf 10268876947) (lf 10268876947)) (node (lf 31339772796967) (lf 8265006121918684200988) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511405016791359471638) (lf 936845489918836784) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16980549861) (lf 9076897053841562697766) (lf 16980549861) (lf 16980549861))) (node (node (lf 101165338624136) (lf 810743601377476654) (lf 101165338624136) (lf 101165338624136)) (node (lf 2056383) (lf 8265042163909842763828) (lf 2056383) (lf 2056383)) (node (lf 14832738461) (lf 138004547862616) (lf 14832738461) (lf 14832738461)) (node (lf 115457101795695841518534718) (lf 8707908152260916215888) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 11879637129) (lf 109961632350236) (lf 11879637129) (lf 11879637129)) (node (lf 581699) (lf 792718755963994124) (lf 581699) (lf 581699)) (node (lf 7449927719) (lf 140746615881736) (lf 7449927719) (lf 7449927719)) (lf 3391789)))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 1204359) (lf 1204359)) (node (lf 1044936280432214152) (lf 98967589650476) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 14430036103) (lf 140747891376140) (lf 14430036103) (lf 14430036103)) (node (lf 132506789404873) (lf 8707800028486463782924) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1155085) (lf 3178869) (lf 1155085) (lf 1155085)) (node (lf 132503030849709) (lf 139654889193596) (lf 132503030849709) (lf 132503030849709)) (node (lf 999913480043151502) (lf 1130504672546062372) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 62129856946281) (lf 6494001601647080685604) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 47832447049751) (lf 1134996726496591896) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968320663) (lf 918833285130780702) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288921) (lf 1130517868027969592) (lf 6510288921) (lf 6510288921)) (node (lf 1144050111280365782) (lf 9003074054247129382960) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 6509813789) (lf 1080963977066709046) (lf 6509813789) (lf 6509813789)) (node (lf 12953559213) (lf 9298167929425630068808) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214564942032) (lf 1130537662727225452) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 1157564758318907584) (lf 9076870070726705397868) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 1122437) (lf 3260743) (lf 1122437) (lf 1122437)) (node (lf 59926672416805) (lf 123156980039726) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490512009) (lf 1044920335231418382) (lf 13490512009) (lf 13490512009)) (node (lf 62129722662989) (lf 1153018271159943182) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 918828892453707914) (lf 3506557) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16308953267) (lf 7084360455804573614104) (lf 16308953267) (lf 16308953267)) (node (lf 16174948557) (lf 1130538757407031332) (lf 16174948557) (lf 16174948557)) (node (lf 132507192107185) (lf 936838888352776228) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 963870385950048390) (lf 95668450738206) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3825639449) (lf 9371756731943835041836) (lf 3825639449) (lf 3825639449)) (node (lf 1810635) (lf 108862053744710) (lf 1810635) (lf 1810635)) (node (lf 1693418338862825560) (lf 1107986671322464312) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1351717) (lf 1135019264605519939) (lf 1351717) (lf 1351717)) (node (lf 8523341879) (lf 1130500272620437512) (lf 8523341879) (lf 8523341879)) (node (lf 1990887) (lf 5534689829625983565832) (lf 1990887) (lf 1990887)) (lf 3326217))) (node (node (node (lf 4764917767) (lf 3490135) (lf 4764917767) (lf 4764917767)) (node (lf 8707709976289488437388) (lf 117659958689846) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679437) (lf 891797948303196180) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 9002803822876323872788) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12013723795) (lf 11543273516) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447573) (lf 6641602571436743295004) (lf 103916265447573) (lf 103916265447573)) (node (lf 2007261) (lf 1071947981182058534) (lf 2007261) (lf 2007261)) (node (lf 9445818463007429755056) (lf 9076590809066900946982) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 3825410057) (lf 810742501865848876) (lf 3825410057) (lf 3825410057)) (node (lf 516147) (lf 7379562416274619760686) (lf 516147) (lf 516147)) (node (lf 6510321693) (lf 1130531063778312272) (lf 6510321693) (lf 6510321693)) (node (lf 14020088513050138345532) (lf 1062958370959065158) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 11745419399) (lf 112160387203096) (lf 11745419399) (lf 11745419399)) (node (lf 141300197744825) (lf 1130537656016338952) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443613413) (lf 1153022668803866632) (lf 16443613413) (lf 16443613413)) (lf 3178789))) (node (node (node (lf 1188989884648439812) (lf 3178857) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8781505959783715651750) (lf 138551887888456) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898132620) (lf 1130500273559961622) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13503584177088541573166) (lf 9002803823975835500566) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 99516339658901) (lf 16912769148) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424767508503) (lf 8265042150715703230492) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804653068487) (lf 1044931880975925296) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023543) (lf 8781478938181588418608) (lf 2023543) (lf 2023543))) (node (node (lf 1286299) (lf 1008901984982138926) (lf 1286299) (lf 1286299)) (node (lf 1400987) (lf 9298239976024551850036) (lf 1400987) (lf 1400987)) (node (lf 6510338079) (lf 138005219033176) (lf 6510338079) (lf 6510338079)) (node (lf 9445881521099734106334) (lf 1062977062656868440) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 15637733513) (lf 131951865233436) (lf 15637733513) (lf 15637733513)) (node (lf 15369609417) (lf 1130512367516958732) (lf 15369609417) (lf 15369609417)) (node (lf 16040927463) (lf 9003074032256896827400) (lf 16040927463) (lf 16040927463)) (lf 3522861))))) (node (node (node (node (node (lf 155653) (lf 3244337) (lf 155653) (lf 155653)) (node (lf 15637880997) (lf 12080021534) (lf 15637880997) (lf 15637880997)) (node (lf 1679493) (lf 1044920335097200652) (lf 1679493) (lf 1679493)) (node (lf 16040911047) (lf 7305649320498383061004) (lf 16040911047) (lf 16040911047))) (node (node (lf 13490004103) (lf 3391851) (lf 13490004103) (lf 13490004103)) (node (lf 1450033) (lf 138552156323916) (lf 1450033) (lf 1450033)) (node (lf 16040730823) (lf 1044920335768289302) (lf 16040730823) (lf 16040730823)) (node (lf 140203907735727) (lf 8560117995003019984918) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 99516339626117) (lf 89620398456856) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407855638) (lf 783720896249823262) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951382) (lf 1130534360165761072) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8523800631) (lf 8707755012281399296048) (lf 8523800631) (lf 8523800631))) (node (node (lf 85837127663780156267462668) (lf 918833290969448500) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575925) (lf 8265042165009354391606) (lf 4362575925) (lf 4362575925)) (node (lf 1843423) (lf 1071984265065775208) (lf 1843423) (lf 1843423)) (node (lf 141304359002305) (lf 1071986461069115480) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 729663413244969092) (lf 3522875) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 11611234443) (lf 117659287601196) (lf 11611234443) (lf 11611234443)) (node (lf 44535120453641) (lf 738675560569667598) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175145161) (lf 1153051256375050252) (lf 16175145161) (lf 16175145161))) (node (node (lf 9887797121270128132100) (lf 3424633) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16174686381) (lf 774702701744472088) (lf 16174686381) (lf 16174686381)) (node (lf 1712209) (lf 90170356072484) (lf 1712209) (lf 1712209)) (node (lf 62129722695729) (lf 792723700276658212) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 118207768879251) (lf 774708756574732316) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651826838) (lf 918839882200645662) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761931) (lf 1062950677531951160) (lf 761931) (lf 761931)) (node (lf 9372058511608756486326) (lf 9076897059339120836656) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 6509797401) (lf 1008911880586788928) (lf 6509797401) (lf 6509797401)) (node (lf 16980091061) (lf 129752774959212) (lf 16980091061) (lf 16980091061)) (node (lf 140752589652176) (lf 140753327317100) (lf 140752589652176) (lf 140752589652176)) (node (lf 3219847) (lf 1153056760509939822) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1220741) (lf 3375437) (lf 1220741) (lf 1220741)) (node (lf 90673421238059478307651596) (lf 105565196386356) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027399305) (lf 1098963530759962638) (lf 14027399305) (lf 14027399305)) (node (lf 110016382146554406048989228) (lf 1071934784022446094) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1215988393071165446) (lf 3441023) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 64325255864371) (lf 7379562404179991855128) (lf 64325255864371) (lf 64325255864371)) (node (lf 132506252353741) (lf 1130504672680280102) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507191877809) (lf 9076734923155465437220) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1677910025) (lf 105557613084702) (lf 1677910025) (lf 1677910025)) (node (lf 12953526455) (lf 7527172396562072010796) (lf 12953526455) (lf 12953526455)) (node (lf 2056415) (lf 1130533262130511942) (lf 2056415) (lf 2056415)) (node (lf 1024123) (lf 9003074058645175894072) (lf 1024123) (lf 1024123))) (node (node (lf 11611185285) (lf 1135039058432458864) (lf 11611185285) (lf 11611185285)) (node (lf 12953575599) (lf 936833943771676680) (lf 12953575599) (lf 12953575599)) (node (lf 1089999768121016482) (lf 7305586267904576503816) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3244303))) (node (node (node (lf 13355786375) (lf 3440987) (lf 13355786375) (lf 13355786375)) (node (lf 61026184060943) (lf 109964048269376) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827939109294114947084) (lf 1044920335634071572) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8855504637150434525356) (lf 8707908119275567382548) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 29139004465171) (lf 12885450816) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702322458773) (lf 6641611578635998052380) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 140748629696550) (lf 1761367) (lf 1761367)) (node (lf 16577880243) (lf 1044926379995103270) (lf 16577880243) (lf 16577880243))) (node (node (lf 101715094462613) (lf 918828892922937388) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548467) (lf 7084369478396991160372) (lf 1548467) (lf 1548467)) (node (lf 15101305037) (lf 1130537660848177232) (lf 15101305037) (lf 15101305037)) (node (lf 9445872513899808129212) (lf 9076861042636729712710) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 127005875364007) (lf 139648178307096) (lf 127005875364007) (lf 127005875364007)) (node (lf 141300197695665) (lf 698136016963354636) (lf 141300197695665) (lf 141300197695665)) (node (lf 1876133) (lf 9076689871766028861448) (lf 1876133) (lf 1876133)) (lf 3162407)))) (node (node (node (node (lf 155655) (lf 3424565) (lf 155655) (lf 155655)) (node (lf 15637815433) (lf 13690830878) (lf 15637815433) (lf 15637815433)) (node (lf 12027664485213765386246) (lf 1130533258238197772) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15503777959) (lf 7305703363693911605260) (lf 15503777959) (lf 15503777959))) (node (node (lf 1138699) (lf 3285391) (lf 1138699) (lf 1138699)) (node (lf 62126769446957) (lf 138552827412566) (lf 62126769446957) (lf 62126769446957)) (node (lf 13624729743) (lf 1130538756467507222) (lf 13624729743) (lf 13624729743)) (node (lf 16040943791) (lf 1044917583902081046) (lf 16040943791) (lf 16040943791))) (node (node (lf 1237015) (lf 810737553325326360) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 810743593928343582) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348809) (lf 1107982275759226928) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204310421719) (lf 1044931877553242160) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 990895282651873428) (lf 1080962877555081268) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4094074925) (lf 9298167919530025418806) (lf 4094074925) (lf 4094074925)) (node (lf 2089183) (lf 1108013062084804712) (lf 2089183) (lf 2089183)) (node (lf 141304224686305) (lf 1108019656671527000) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 2483101701) (lf 3440961) (lf 2483101701) (lf 2483101701)) (node (lf 8633859947400709554314) (lf 139649520484396) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333810761) (lf 792718756098211854) (lf 57730333810761) (lf 57730333810761)) (node (lf 109412288176133265261412394) (lf 6789140487533087719438) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 95118293049477) (lf 3187075) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466419) (lf 6641602569237720039448) (lf 1466419) (lf 1466419)) (node (lf 62128917192777) (lf 1062939682415673380) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510992432) (lf 9076590807967389319204) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 118209782145171) (lf 900805692213452828) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339772813337) (lf 6641611587432091074604) (lf 31339772813337) (lf 31339772813337)) (node (lf 778267) (lf 1130537659237564472) (lf 778267) (lf 778267)) (node (lf 7986815065) (lf 936849883469054008) (lf 7986815065) (lf 7986815065))) (node (node (lf 319523) (lf 1008916278633300040) (lf 319523) (lf 319523)) (node (lf 1564735) (lf 698139315229851656) (lf 1564735) (lf 1564735)) (node (lf 843843) (lf 1108016360619688046) (lf 843843) (lf 843843)) (lf 3514795))) (node (node (node (lf 1543577607) (lf 3490125) (lf 1543577607) (lf 1543577607)) (node (lf 130304007577741) (lf 123157382692916) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663051) (lf 140754333843470) (lf 1663051) (lf 1663051)) (node (lf 130307900154029) (lf 675621313871790100) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11745222791) (lf 10939990040) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864357) (lf 9298077831044803428376) (lf 64325255864357) (lf 64325255864357)) (node (lf 1990867) (lf 1130517866820010022) (lf 1990867) (lf 1990867)) (node (lf 141303419347121) (lf 8707908128071660404772) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 48929945346057) (lf 117653516083230) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115288703129) (lf 8855355984270085161004) (lf 106115288703129) (lf 106115288703129)) (node (lf 1728667) (lf 1107994370387132486) (lf 1728667) (lf 1728667)) (node (lf 2089211) (lf 9076897063737167347768) (lf 2089211) (lf 2089211))) (node (node (lf 1368103) (lf 10200793112) (lf 1368103) (lf 1368103)) (node (lf 17114325167) (lf 1044920334828765192) (lf 17114325167) (lf 17114325167)) (node (lf 7047258149) (lf 7674584199774221926408) (lf 7047258149) (lf 7047258149)) (lf 3162391))) (node (node (node (lf 11208417415) (lf 3375457) (lf 11208417415) (lf 11208417415)) (node (lf 91277957943850287122169894) (lf 131954281152576) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15906480331) (lf 1071941933398343700) (lf 15906480331) (lf 15906480331)) (node (lf 1957999) (lf 7674584207470803320854) (lf 1957999) (lf 1957999))) (node (node (lf 10182836929063844724740) (lf 13690830915) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002839869819446395028) (lf 7379517370382741323804) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 1130504673351368752) (lf 65426780905495) (lf 65426780905495)) (node (lf 13724936101522781798452) (lf 8707908129171172032550) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 101165338640532) (lf 1135001675037114412) (lf 101165338640532) (lf 101165338640532)) (node (lf 1564851) (lf 8265006135112823734324) (lf 1564851) (lf 1564851)) (node (lf 2072797) (lf 127553751547992) (lf 2072797) (lf 2072797)) (node (lf 14093884496544902529086) (lf 1098992666073038928) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11208532105) (lf 98966515908636) (lf 11208532105) (lf 11208532105)) (node (lf 1153027620231151792) (lf 738675560435449868) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047274535) (lf 1044909887320686600) (lf 7047274535) (lf 7047274535)) (lf 3309863)))) (node (node (node (node (lf 1204357) (lf 3473719) (lf 1204357) (lf 1204357)) (node (lf 1044931881714614408) (lf 16912449566) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14430052551) (lf 1130537656284774412) (lf 14430052551) (lf 14430052551)) (node (lf 7584161893) (lf 8707691942095406694412) (lf 7584161893) (lf 7584161893))) (node (node (lf 13624254603) (lf 3441009) (lf 13624254603) (lf 13624254603)) (node (lf 1369155863667154988) (lf 139653010145376) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 16040648847) (lf 792723704772952100) (lf 16040648847) (lf 16040648847)) (node (lf 17114718383) (lf 9076843001849941131286) (lf 17114718383) (lf 17114718383))) (node (node (lf 30238650327059) (lf 963853888912908312) (lf 30238650327059) (lf 30238650327059)) (node (lf 135801968418983) (lf 1080959575597105182) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106505241) (lf 891813891691561016) (lf 48934106505241) (lf 48934106505241)) (node (lf 140204310323383) (lf 1107982273275953200) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 86441664369572064459407374) (lf 900819985864613942) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8389107757) (lf 9298239982621621616704) (lf 8389107757) (lf 8389107757)) (node (lf 12986944728738600517712) (lf 1071986464089030764) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1157564759124345056) (lf 9003074085033454960744) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 9463472261) (lf 3162439) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 109962840309806) (lf 24741897609229) (lf 24741897609229)) (node (lf 12101532535098593321030) (lf 936833944174329870) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 9224444023324234301610) (lf 7674638246268285353998) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 774704907278172292) (lf 3416479) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12148170899) (lf 9297933715856727310360) (lf 12148170899) (lf 12148170899)) (node (lf 1513271053890756680) (lf 1098968479434702884) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 132507192107241) (lf 9076626836764408348708) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 963870386017198226) (lf 1134996726765027356) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 3825655833) (lf 7527082324569524437036) (lf 3825655833) (lf 3825655833)) (node (lf 104576584825608356753915930) (lf 140754334187576) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 7852597305) (lf 1044936275599753272) (lf 7852597305) (lf 7852597305))) (node (node (lf 1368227) (lf 1080976071694614604) (lf 1368227) (lf 1368227)) (node (lf 8523358271) (lf 747682759421771784) (lf 8523358271) (lf 8523358271)) (node (lf 1990885) (lf 140754334679156) (lf 1990885) (lf 1990885)) (lf 3227913))) (node (node (node (lf 2617368583) (lf 3359063) (lf 2617368583) (lf 2617368583)) (node (lf 8707655931444491223180) (lf 105565330604086) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758980235) (lf 792718756500865044) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091597) (lf 9002749779680795328532) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10134659219) (lf 1335326) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337380) (lf 918820090991067164) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 2007251) (lf 1130531060959739942) (lf 2007251) (lf 2007251)) (node (lf 141303419117745) (lf 6789194543922755797030) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 5972893717) (lf 138546787147806) (lf 5972893717) (lf 5972893717)) (node (lf 499763) (lf 7896026214343152943150) (lf 499763) (lf 499763)) (node (lf 1810525) (lf 114359611883600) (lf 1810525) (lf 1810525)) (node (lf 14020088513050675347548) (lf 8560226107782356140102) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10847144907794593103878) (lf 100065759117336) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4362543153) (lf 1071941932593037320) (lf 4362543153) (lf 4362543153)) (node (lf 16443580645) (lf 8560081958509419560968) (lf 16443580645) (lf 16443580645)) (lf 3359007))) (node (node (node (lf 1122313) (lf 3162467) (lf 1122313) (lf 1122313)) (node (lf 105015105872015) (lf 117661166649416) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306155323533) (lf 747682760361295894) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826438291503) (lf 6789194535126662774806) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 99516339626131) (lf 15033172035) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772796951) (lf 8855301932278463594524) (lf 31339772796951) (lf 31339772796951)) (node (lf 103367511432038939215052822) (lf 1130517867491098672) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980549813) (lf 828759094365454384) (lf 16980549813) (lf 16980549813))) (node (node (lf 1269787) (lf 819750800632234030) (lf 1269787) (lf 1269787)) (node (lf 1466539) (lf 8855355988668131672116) (lf 1466539) (lf 1466539)) (node (lf 16980353181) (lf 130852286480472) (lf 16980353181) (lf 16980353181)) (node (lf 141304358953199) (lf 9003056057440805912656) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 15637815463) (lf 112160655638556) (lf 15637815463) (lf 15637815463)) (node (lf 614467) (lf 1130500272888872972) (lf 614467) (lf 614467)) (node (lf 7986798663) (lf 8707908112678497615880) (lf 7986798663) (lf 7986798663)) (lf 3440941)))) (node (node (node (node (lf 1335431) (lf 3391803) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 100067101294636) (lf 1400875) (lf 1400875)) (node (lf 1035945575462789254) (lf 140754333827084) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16175145191) (lf 1044912086343942156) (lf 16175145191) (lf 16175145191))) (node (node (lf 24740957888523) (lf 3277173) (lf 24740957888523) (lf 24740957888523)) (node (lf 12953460911) (lf 6346382606463792283672) (lf 12953460911) (lf 12953460911)) (node (lf 1071971074081079438) (lf 891802896575283236) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 62129856946225) (lf 7674593222366639472676) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 84023517438318590189256710) (lf 1134990677303123992) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7010591510958326464662) (lf 1135006070465789982) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973286937) (lf 101165472350264) (lf 5973286937) (lf 5973286937)) (node (lf 1144050111280365750) (lf 9076861030542101807152) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 4362330137) (lf 1144014371850010678) (lf 4362330137) (lf 4362330137)) (node (lf 12953559197) (lf 9371954905720602493000) (lf 12953559197) (lf 12953559197)) (node (lf 123709958095056) (lf 1108015258624950299) (lf 123709958095056) (lf 123709958095056)) (node (lf 1157563658807279808) (lf 9076897092324469669996) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 10000375941) (lf 3293511) (lf 10000375941) (lf 10000375941)) (node (lf 33538393350157) (lf 131953073193006) (lf 33538393350157) (lf 33538393350157)) (node (lf 128107132035271) (lf 1130531059349127182) (lf 128107132035271) (lf 128107132035271)) (node (lf 68727060930637) (lf 8560226076996030562318) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7527046286980775231620) (lf 3539325) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16308920467) (lf 7379508360984463310872) (lf 16308920467) (lf 16308920467)) (node (lf 15101206729) (lf 140748495478820) (lf 15101206729) (lf 15101206729)) (node (lf 141303419363561) (lf 8560226089090658467876) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1253401) (lf 98966985670686) (lf 1253401) (lf 1253401)) (node (lf 4362543129) (lf 7084369473998944649260) (lf 4362543129) (lf 4362543129)) (node (lf 2056413) (lf 138001997561926) (lf 2056413) (lf 2056413)) (node (lf 1693418338862825528) (lf 140749837107256) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 10773132750418740527108) (lf 1080981565829988419) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4228243487) (lf 828747552714588168) (lf 4228243487) (lf 4228243487)) (node (lf 1892515) (lf 6789068426640514777096) (lf 1892515) (lf 1892515)) (lf 3178765))) (node (node (node (lf 4765048839) (lf 3539287) (lf 4765048839) (lf 4765048839)) (node (lf 1433647) (lf 123157516910646) (lf 1433647) (lf 1433647)) (node (lf 59928820162573) (lf 936833944576983060) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307497500845) (lf 1153018271562596372) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14161207443) (lf 11678277678) (lf 14161207443) (lf 14161207443)) (node (lf 101716973625493) (lf 7084324429206577840156) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810581) (lf 1130534359494672422) (lf 1810581) (lf 1810581)) (node (lf 1990771) (lf 1153018272770555942) (lf 1990771) (lf 1990771))) (node (node (lf 5972893705) (lf 810742495423397932) (lf 5972893705) (lf 5972893705)) (node (lf 516139) (lf 7896071250339426730030) (lf 516139) (lf 516139)) (node (lf 8389369933) (lf 1062963871671484496) (lf 8389369933) (lf 8389369933)) (node (lf 114852565098911132447113276) (lf 1107994367903858758) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15503581351) (lf 117657945423896) (lf 15503581351) (lf 15503581351)) (node (lf 141300197744817) (lf 1107970729612066824) (lf 141300197744817) (lf 141300197744817)) (node (lf 1941733) (lf 7674737322161552801800) (lf 1941733) (lf 1941733)) (lf 3195173))) (node (node (node (lf 9740205143286557491204) (lf 3211625) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8781442908838841073806) (lf 139651399532616) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027415751) (lf 1130504671606538262) (lf 14027415751) (lf 14027415751)) (node (lf 13503584177088541540398) (lf 9076590800270807924758) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 10537345173) (lf 16912449603) (lf 10537345173) (lf 10537345173)) (node (lf 65424633258023) (lf 8855337961075482624028) (lf 65424633258023) (lf 65424633258023)) (node (lf 122609976533143) (lf 1130531061630828592) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800691) (lf 9002839867066505691184) (lf 8523800691) (lf 8523800691))) (node (node (lf 1269907) (lf 1080959579020197934) (lf 1269907) (lf 1269907)) (node (lf 2056363) (lf 7379562420672666271798) (lf 2056363) (lf 2056363)) (node (lf 8523604055) (lf 17180590107) (lf 8523604055) (lf 8523604055)) (node (lf 9445881521099733975230) (lf 1071984262045827160) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12416589989) (lf 138548935098396) (lf 12416589989) (lf 12416589989)) (node (lf 13758963845) (lf 936833944040112140) (lf 13758963845) (lf 13758963845)) (node (lf 16577798375) (lf 9076861008551869251592) (lf 16577798375) (lf 16577798375)) (lf 3359023))))) (node (node (node (node (node (lf 286725) (lf 3309873) (lf 286725) (lf 286725)) (node (lf 15637717129) (lf 12214255646) (lf 15637717129) (lf 15637717129)) (node (lf 1876101) (lf 1130531059214909452) (lf 1876101) (lf 1876101)) (node (lf 16040911015) (lf 7674584201973245181964) (lf 16040911015) (lf 16040911015))) (node (node (lf 10268778629) (lf 3195245) (lf 10268778629) (lf 10268778629)) (node (lf 35737416622125) (lf 139651667968076) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027382927) (lf 1130531059885998102) (lf 14027382927) (lf 14027382927)) (node (lf 16175194287) (lf 9076626829067826954262) (lf 16175194287) (lf 16175194287))) (node (node (lf 10537312389) (lf 83567380250648) (lf 10537312389) (lf 10537312389)) (node (lf 93696104703966975552176150) (lf 810742494416699422) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1108003719927611542) (lf 1098975076504469552) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7986798679) (lf 9076689893756261417008) (lf 7986798679) (lf 7986798679))) (node (node (lf 121506572181645) (lf 918833285130903604) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362575917) (lf 9371846809433940754486) (lf 4362575917) (lf 4362575917)) (node (lf 17114603743) (lf 1130534363923857512) (lf 17114603743) (lf 17114603743)) (node (lf 141304358904033) (lf 1108015258624950360) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (node (lf 15772000427) (lf 123156845821996) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745223) (lf 1130493675953225742) (lf 57730333745223) (lf 57730333745223)) (node (lf 1080992019110461640) (lf 1153056753933271052) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 95118293049483) (lf 3449251) (lf 95118293049483) (lf 95118293049483)) (node (lf 132504104607917) (lf 900803493189894168) (lf 132504104607917) (lf 132504104607917)) (node (lf 53331750395977) (lf 137999715860516) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722499121) (lf 8560081973902582349860) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 100615582834823) (lf 783715955829489692) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076653868811560468630) (lf 1008911876090232862) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761883) (lf 1130533261190987832) (lf 761883) (lf 761883)) (node (lf 7986913385) (lf 1153055656837546032) (lf 7986913385) (lf 7986913385))) (node (node (lf 6510092317) (lf 1080969471201927232) (lf 6510092317) (lf 6510092317)) (node (lf 12684992669) (lf 698134917183275016) (lf 12684992669) (lf 12684992669)) (node (lf 843877) (lf 140754334613612) (lf 843877) (lf 843877)) (node (lf 3227907) (lf 1153056760912593012) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1351813) (lf 3391821) (lf 1351813) (lf 1351813)) (node (lf 90673421238057828838834188) (lf 109963242962996) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638012041) (lf 1130537656418992142) (lf 15638012041) (lf 15638012041)) (node (lf 139104396091627) (lf 8707908115977032499214) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1215997189164187654) (lf 3473791) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 29140480991253) (lf 8265006119719660945432) (lf 29140480991253) (lf 29140480991253)) (node (lf 132506252353737) (lf 891803996086911014) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419347177) (lf 1153035864822644772) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3825410071) (lf 109962102112286) (lf 3825410071) (lf 3825410071)) (node (lf 106115288719513) (lf 8265042159511796252716) (lf 106115288719513) (lf 106115288719513)) (node (lf 1826971) (lf 1071965573368102982) (lf 1826971) (lf 1826971)) (node (lf 1040507) (lf 9076861034940148318264) (lf 1040507) (lf 1040507))) (node (node (lf 15369347237) (lf 1144046257687216240) (lf 15369347237) (lf 15369347237)) (node (lf 17114341567) (lf 1130517864806744072) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 675614716802023432) (lf 1876069) (lf 1876069)) (lf 3293455))) (node (node (node (lf 10134610055) (lf 3473755) (lf 10134610055) (lf 10134610055)) (node (lf 25841409253391) (lf 112163071557696) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249124504285802504204) (lf 1130531059751780372) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 9298240007368015970476) (lf 9076861015148939018260) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 29139004497941) (lf 13423108168) (lf 29139004497941) (lf 29139004497941)) (node (lf 6936804533563976614036) (lf 7084333436405832597532) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426915254343) (lf 140754334040102) (lf 65426915254343) (lf 65426915254343)) (node (lf 9224480056519836713138) (lf 1062940778773020710) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 101715094462601) (lf 963864884029186092) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548459) (lf 8264961099116549947444) (lf 1548459) (lf 1548459)) (node (lf 16980386013) (lf 1130538760359821392) (lf 16980386013) (lf 16980386013)) (node (lf 9335178535360133824700) (lf 1044949469739286608) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8486322024707295297670) (lf 10469228572) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 869299194305118384) (lf 698139315498287116) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892455) (lf 936823495189987336) (lf 1892455) (lf 1892455)) (lf 3211559)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637880969) (lf 14362001438) (lf 15637880969) (lf 15637880969)) (node (lf 12027736542807803314182) (lf 1071941932861472780) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9076870068535266164902) (lf 7674638245168773726220) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1006739467) (lf 3342703) (lf 1006739467) (lf 1006739467)) (node (lf 1369129474381430828) (lf 139652339056726) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16040681615) (lf 140754333909014) (lf 16040681615) (lf 16040681615)) (node (lf 17114718439) (lf 1107967979624792086) (lf 17114718439) (lf 17114718439))) (node (node (lf 30238650343447) (lf 819744752580083736) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107859607) (lf 819750793317302302) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288983) (lf 1130538758212337712) (lf 6510288983) (lf 6510288983)) (node (lf 140204310421687) (lf 1062946276331159600) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 990895282651873420) (lf 1135006070465912884) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4094074909) (lf 7527172407557188288576) (lf 4094074909) (lf 4094074909)) (node (lf 1843297) (lf 1130538761970434152) (lf 1843297) (lf 1843297)) (node (lf 141304224686273) (lf 140753863868504) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1409392645) (lf 3473729) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 98967723868206) (lf 1417261) (lf 1417261)) (node (lf 48933703852041) (lf 1130500273023090702) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040960235) (lf 7674584203072756809742) (lf 16040960235) (lf 16040960235))) (node (node (lf 112710479093893) (lf 3219847) (lf 112710479093893) (lf 112710479093893)) (node (lf 3691421747) (lf 7379472332187444281368) (lf 3691421747) (lf 3691421747)) (node (lf 12396716473473078755400) (lf 1130533259848810532) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 13577312605488510795824) (lf 1153018272636338212) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 118209782145159) (lf 918820090991370268) (lf 118209782145159) (lf 118209782145159)) (node (lf 3825655861) (lf 7084333445201925619756) (lf 3825655861) (lf 3825655861)) (node (lf 680011) (lf 1107986671322202139) (lf 680011) (lf 680011)) (node (lf 7986815033) (lf 8560226100085774745656) (lf 7986815033) (lf 7986815033))) (node (node (lf 352291) (lf 1135017065582231619) (lf 352291) (lf 352291)) (node (lf 4362592311) (lf 698140414741495816) (lf 4362592311) (lf 4362592311)) (node (lf 106994141370981130044981282) (lf 1130538762373087342) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3547567))) (node (node (node (lf 2617319431) (lf 3178833) (lf 2617319431) (lf 2617319431)) (node (lf 130303739076749) (lf 131953475846196) (lf 130303739076749) (lf 130303739076749)) (node (lf 7181279307) (lf 698140415546802196) (lf 7181279307) (lf 7181279307)) (node (lf 139104396091621) (lf 9076473705580984451092) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 95667109314694) (lf 10201096216) (lf 95667109314694) (lf 95667109314694)) (node (lf 64325255864341) (lf 774704900767727644) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728659) (lf 91269867700262) (lf 1728659) (lf 1728659)) (node (lf 132507057660081) (lf 9003074047650059616292) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 48932092846103) (lf 123156241842206) (lf 48932092846103) (lf 48932092846103)) (node (lf 12416622745) (lf 7084360467899201519662) (lf 12416622745) (lf 12416622745)) (node (lf 2056395) (lf 1130538759688732742) (lf 2056395) (lf 2056395)) (node (lf 2056435) (lf 1153055657374416952) (lf 2056435) (lf 2056435))) (node (node (lf 56628540203047) (lf 94568200896536) (lf 56628540203047) (lf 56628540203047)) (node (lf 1581121) (lf 1130531058946473992) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 1153011673687425032) (lf 7315693605) (lf 7315693605)) (lf 3277079))) (node (node (node (lf 13355901063) (lf 3408225) (lf 13355901063) (lf 13355901063)) (node (lf 91277957943850287122169870) (lf 138551351017536) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13758980237) (lf 1130534358286712852) (lf 13758980237) (lf 13758980237)) (node (lf 62129856929839) (lf 6494001593950499291158) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 86321931657363) (lf 14362632278) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857885867424645268) (lf 7379562406379015110684) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151174) (lf 891809493645049904) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980549875) (lf 9076861025044543668262) (lf 16980549875) (lf 16980549875))) (node (node (lf 828746454143238280) (lf 1135001672419401772) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564843) (lf 9298023803242437673012) (lf 1564843) (lf 1564843)) (node (lf 1810589) (lf 138004279394392) (lf 1810589) (lf 1810589)) (node (lf 14093884496544902398014) (lf 1107999865461997648) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 15637733541) (lf 100066027552796) (lf 15637733541) (lf 15637733541)) (node (lf 1153027620231119024) (lf 1130493675819008012) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7986864231) (lf 1062924286098604040) (lf 7986864231) (lf 7986864231)) (lf 3326247)))) (node (node (node (node (lf 1335429) (lf 3506487) (lf 1335429) (lf 1335429)) (node (lf 1044936279761125512) (lf 17046683678) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 13490512007) (lf 1107970729880502284) (lf 13490512007) (lf 13490512007)) (node (lf 7584161865) (lf 8707754992490189996044) (lf 7584161865) (lf 7584161865))) (node (node (lf 13624500363) (lf 3457393) (lf 13624500363) (lf 13624500363)) (node (lf 11879702701) (lf 138554572243056) (lf 11879702701) (lf 11879702701)) (node (lf 16040845455) (lf 1130500274499485732) (lf 16040845455) (lf 16040845455)) (node (lf 9372026984762366017710) (lf 9076861016248450646038) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 47830836371475) (lf 1008895936929988632) (lf 47830836371475) (lf 47830836371475)) (node (lf 135801968418967) (lf 1144009971319816222) (lf 135801968418967) (lf 135801968418967)) (node (lf 5973401625) (lf 1130512370469748792) (lf 5973401625) (lf 5973401625)) (node (lf 140204310192311) (lf 140749300236336) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 2080612377) (lf 963870381587324982) (lf 2080612377) (lf 2080612377)) (node (lf 8389107741) (lf 8265105225299742343240) (lf 8389107741) (lf 8389107741)) (node (lf 141302345490641) (lf 1130534364192292972) (lf 141302345490641) (lf 141302345490641)) (node (lf 1157564759124345024) (lf 9076861061328427384936) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 10000343173) (lf 3211591) (lf 10000343173) (lf 10000343173)) (node (lf 59926403964965) (lf 112161863598126) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027399367) (lf 1130517865209397262) (lf 14027399367) (lf 14027399367)) (node (lf 1941613) (lf 792711605648752654) (lf 1941613) (lf 1941613))) (node (node (lf 918820095354028164) (lf 3441021) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 16308936883) (lf 7379481339386699038744) (lf 16308936883) (lf 16308936883)) (node (lf 14027432137) (lf 1130537657895387172) (lf 14027432137) (lf 14027432137)) (node (lf 141303419363565) (lf 7674737337554715590692) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7896026202252887867526) (lf 1134992876326379548) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953542169) (lf 8855247897879028072492) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827037) (lf 936857584546742342) (lf 1827037) (lf 1827037)) (node (lf 7852466233) (lf 1062950674377670712) (lf 7852466233) (lf 7852466233))) (node (node (lf 1400995) (lf 1080976068271767619) (lf 1400995) (lf 1400995)) (node (lf 4228309039) (lf 1130494775062216712) (lf 4228309039) (lf 4228309039)) (node (lf 1876131) (lf 140753998405750) (lf 1876131) (lf 1876131)) (lf 3260681))) (node (node (node (lf 4764852231) (lf 3408215) (lf 4764852231) (lf 4764852231)) (node (lf 8707709976289488486540) (lf 109963377180726) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1925323) (lf 1130500273425743892) (lf 1925323) (lf 1925323)) (node (lf 139104396091565) (lf 1153011674492731412) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12013707411) (lf 548894) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 1008892084880654364) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728661) (lf 1062940781927301158) (lf 1728661) (lf 1728661)) (node (lf 8892402629997261095088) (lf 792724799788285990) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 31337759285257) (lf 139648916504606) (lf 31337759285257) (lf 31337759285257)) (node (lf 499739) (lf 8855256906177794457646) (lf 499739) (lf 499739)) (node (lf 6510321741) (lf 138002668650576) (lf 6510321741) (lf 6510321741)) (node (lf 14020088513050675347516) (lf 8707800060372300988486) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10847144912192639614982) (lf 105563317338136) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 11806208975238779568176) (lf 1130534357481406472) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1908965) (lf 1153018270757289992) (lf 1908965) (lf 1908965)) (lf 3440927))) (node (node (node (lf 1188963496369373188) (lf 3195235) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 131403384938639) (lf 123158724870216) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832738445) (lf 1130494776001740822) (lf 14832738445) (lf 14832738445)) (node (lf 110621361578709332567834670) (lf 7305703369191469744150) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10537312403) (lf 16107462768) (lf 10537312403) (lf 10537312403)) (node (lf 31339772698647) (lf 9298023790048298139676) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164807) (lf 96767425839152) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443547829) (lf 8560118009296671146032) (lf 16443547829) (lf 16443547829))) (node (node (lf 237595) (lf 864786796906020910) (lf 237595) (lf 237595)) (node (lf 1466523) (lf 9298077846437966217268) (lf 1466523) (lf 1466523)) (node (lf 6510338135) (lf 138004682096728) (lf 6510338135) (lf 6510338135)) (node (lf 141304358953183) (lf 9076843033735778336848) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 12416508041) (lf 117658213859356) (lf 12416508041) (lf 12416508041)) (node (lf 680003) (lf 828747552983023628) (lf 680003) (lf 680003)) (node (lf 7986798631) (lf 8781695088973470040072) (lf 7986798631) (lf 7986798631)) (lf 3457325)))) (node (node (node (node (lf 1204363) (lf 3440955) (lf 1204363) (lf 1204363)) (node (lf 3154485291) (lf 105564659515436) (lf 3154485291) (lf 3154485291)) (node (lf 1646665) (lf 698139315632504846) (lf 1646665) (lf 1646665)) (node (lf 15638257865) (lf 1062926485121859596) (lf 15638257865) (lf 15638257865))) (node (node (lf 42333143932939) (lf 3252619) (lf 42333143932939) (lf 42333143932939)) (node (lf 16174686383) (lf 7084252369413516525592) (lf 16174686383) (lf 16174686383)) (node (lf 1071978771065159822) (lf 1130512369127571492) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 62129856913489) (lf 6789194542823244169252) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 84023517546404981246148614) (lf 1144003925751349272) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925158) (lf 1144013269854748702) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691792317210438467608) (lf 138001058037816) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1144050111280234678) (lf 1153051258790969392) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 6509813785) (lf 900825483422752832) (lf 6509813785) (lf 6509813785)) (node (lf 16980123837) (lf 9372081006510169096264) (lf 16980123837) (lf 16980123837)) (node (lf 140752589668572) (lf 1108015261108060268) (lf 140752589668572) (lf 140752589668572)) (node (lf 3162371) (lf 1153055660864077932) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074117765) (lf 3342663) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416781) (lf 138550143057966) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912455614601) (lf 1062934733740933134) (lf 114912455614601) (lf 114912455614601)) (node (lf 68727060930605) (lf 8707800029585975410702) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 918828892453707908) (lf 3359103) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8929043885775664726162) (lf 7084369463003828371480) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16174948553) (lf 140754334023716) (lf 16174948553) (lf 16174948553)) (node (lf 132507192074449) (lf 8707800041680603316260) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1677910037) (lf 98960543219742) (lf 1677910037) (lf 1677910037)) (node (lf 106115288719541) (lf 9371765739143089799212) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810587) (lf 1044943975603830854) (lf 1810587) (lf 1810587)) (node (lf 1693418338862694456) (lf 8781695115361749106744) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 10773348923200854310916) (lf 1135024762163740739) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8523341871) (lf 1130504670667014152) (lf 8523341871) (lf 8523341871)) (node (lf 1990891) (lf 666607517547266056) (lf 1990891) (lf 1990891)) (lf 3195149))) (node (node (node (lf 9597689991) (lf 3277145) (lf 9597689991) (lf 9597689991)) (node (lf 26941189349415) (lf 131953610063926) (lf 26941189349415) (lf 26941189349415)) (node (lf 12249124504285802504266) (lf 1130517865612050452) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 139104127393965) (lf 828743701202665492) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7748434236364146507923) (lf 12080930868) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025317) (lf 7379472334386467536924) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443482261) (lf 1098969578946330662) (lf 16443482261) (lf 16443482261)) (node (lf 16577896691) (lf 828753596807315494) (lf 16577896691) (lf 16577896691))) (node (node (lf 5973155865) (lf 819749701120606252) (lf 5973155865) (lf 5973155865)) (node (lf 417835) (lf 8265042160611307880494) (lf 417835) (lf 417835)) (node (lf 6241755165) (lf 1130533262801600592) (lf 6241755165) (lf 6241755165)) (node (lf 141304224719085) (lf 8707908146763358076998) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12282290311) (lf 123155503644696) (lf 12282290311) (lf 12282290311)) (node (lf 106115557171377) (lf 1130538755527983112) (lf 106115557171377) (lf 106115557171377)) (node (lf 15906676901) (lf 891787498916200456) (lf 15906676901) (lf 15906676901)) (lf 3227941))) (node (node (node (lf 1188989885655097350) (lf 3309929) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 8781505959783715651726) (lf 117661435084876) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040730827) (lf 891797948437413910) (lf 16040730827) (lf 16040730827)) (node (lf 16175194347) (lf 7305739397988488773654) (lf 16175194347) (lf 16175194347))) (node (node (lf 99516071190661) (lf 17046986878) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424633159703) (lf 9298059818845317169180) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 1062946279485440048) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986896983) (lf 9076626843361478115376) (lf 7986896983) (lf 7986896983))) (node (node (lf 1269899) (lf 1135002774548742190) (lf 1269899) (lf 1269899)) (node (lf 2056347) (lf 8265006136212335362102) (lf 2056347) (lf 2056347)) (node (lf 6376054815) (lf 17181925464) (lf 6376054815) (lf 6376054815)) (node (lf 9445881521099197104318) (lf 1099005860212703320) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 11879620745) (lf 139648446742556) (lf 11879620745) (lf 11879620745)) (node (lf 1876169) (lf 1130517865075179532) (lf 1876169) (lf 1876169)) (node (lf 15638257863) (lf 8707502790911056789516) (lf 15638257863) (lf 15638257863)) (lf 3457327))))))
set_option maxRecDepth 524288 in
private def p33385 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x540088130a2430044099511f835a0754853807ca23b17b402c81d6a237047c88cc7eb05df22343e742ed85de0d9417651178b12105428051158ac6444e2c1859ca22303f42b784e2a21f13042c285a08987130c87d510d8b1a1a0c3bd501f879a407a885c4430cd7175c313413987160e141c38b38826b04e400d81348ccf114424d45b38cd616cc333510991721fde44c87f68ff722f47ef88330ff5441e2f281caa20b15bc0c5510389ae154a880c091016943fe36f86f8a1fb1b7c2f086f8a1d3024487480b8a1f7158c2ce50f98cda126287bc5e50212072a87ac3c906393dd62e18024831f05ec0c74f31904e2202797c7a110f538fe71f8f751ece1cdc79741bf835600c412081be9c7f38fc7b687351e5938fe39c87331e61063e2b7818e9c7b1b7c86d4e359c6a38fc3528e3ca1e7024406750f18b12154a877c09101711c8e3a6874b0f311c7e38f85bb0e4543b607b90d6a1d706d40f3c60b03cd43a62b2906a88cf0f1423350e78a6e14ec24c50e58ac641aa2d2c2a307d9168e2d285370b45438e2b4906aa1c3232c412c3611066209286fc30521bb2314409c8a71025436e30187750e3943662b784e11f59435e2b78faca1ab1c7438d831b0a05434e1898502a1a305ec0c747798ef2433e1e286969e33024405b4ef59dea3c62112c1b7044a0092866c9cd1396066c4ef50cb82f605fc05b50c9a16e425403f50c780a24262836cfb920d9431617c81d6a1870f141f350c180a200b484c50bf8f621e863d08835216d42f626686e6a17700742e250b98bf242de1f9840ea16b01142714f8d9f1a1cd43998f3a9f1b3d3439c8f8ca167151c24d50b187e60174208489d911a2272857c2b307011cae39587291e6942b61b4837b04a142ae0da86070b8942a60eb90a79f921ec2852c4470c4d428e2678552a14301ec3eec7dd115e1eca402c89f1009427e30c81d51f9221ea84ec8ad1001426e841884ea1330fcc207909780f6425641a88ad0f61424e3938d66a12310c42118bc2a11f088c13c508d94da27ec0cc8a12a11717143a786e30aa542264fd819b1425421e1d883d6a10b22dc452c73f0f531ea44525083915a20d2569c1ab037d2a865778ad3033a2a823abc7450ead4206030808aa0ff27340cc89d6a0fb017c032849a8eab1d143aa507b93ba275408d89cca0f301a48375077a0ee2ebc09f8baca0ef05440a28c4ea0eb1d141c88756a0e717ec3135071833a284a837c071093541b61a8810aa0d716142ce50698596173401981c0817f1bd43b140bb8176004c05f50678e9a162c38b877ca0cb1bcc37785c4a0c71d1c381876aa0c30e54321875a8ecb1d341e385870f161df4301839f0ace1d9482fc62f07e114962c3905e88cf088c14c827e88c7118c2928466a0bf1d343c5905d878e1dfa82dc5710ec90fc63a587630eca1b7c2ed85c487df0fc41b183ee8f4b003c3d287a288d7025423580b8a0b33ef44364ffd85323ff2826c4ff20993c667868ef70e623c6277ad0591dea1cbc78a50598e721cb477f5057879a1e0282ac5cd037d414e2658504a0a31354827c4db0aa5413618d9036a0971824824c6df06261c82823c2bb07013dde159831e9e673ddc7968f2f0e5a3cca7bbd0471ece1cc47bb50478e721cbc7b7413781aa04da3c0c74d0f0141160d980470049410e2658552a08315ac2a9503f915e1f22444c8ad111140f623e848309f2154a620cc431882154a81dc5e5008e102281cc8af0fb940de36f8720a06b035c1c0409982fe026242fc88d10bd40ce243848504fd40c60da81e6a05f036c098502d81aa04c23e9c5690fa540ae1d3818ca053041c07b8024820303cc0808024a04f16fc37c5025844609fa0c6c56f0319408e1a8902187360a8c1f3501582f6405280fc74d0b1a1a543bf501d836a18340f347c1913e1f0280dc39f07d9404e0bd90128f9722343e550198e961d9242ac8c110a91fce45a87f290b721cc42d50178f522162808c17b202140562b99013873a063a7d8c5731f6140462ba83ab031d403e37583910eb1403631786629ff70a747fd46af917e1aba805c22304f540262fe86268cbb088c32e81c704a5401e2ea86f90b76189a802c5b10e39400e301871c917f22fc4608890912f3f7431f88b90d5e1eae3d588969fbb0e4c7ee50019f7a22c27ffc8c311663fba7fec39b07cd3fbe1c78fee9ff70d441f34fb7869a3eda7fcc37505053fde0db81b907013fd611182569fe704ac0b54fdb9fb629e27f8c74b0752197c3b34fcf8e8a3f3a7f7c7450ac21bac3ac4fed875e3f4a3e8c8b50fa13fae7eb83d69fd3070c1d082509fcf20ac405c8b510153f9647380249fc70abc16b4fe1880a00927efc63f04893f762b0863f0eb53f6e1468a209fb31d1419c86eb07ae1d5c7ebc8b310553f561d180fb1f593f4e15783049fa30d240b84fcf8ac21d627e6c10302e53f2e3ed8fc9915a1f92418c8cb07ae1ebe3d7883090eb1e8443a85ae9f8f0d247e2c083024e05c23ffc8990ffd1ff646087fc9f8703540124fc18996138a7dfc893116722d445947d591821f523ecc8730fb13ef646088be9f770d9418f4fb986963ede1cc83e69f6b0e841294fb3917e23044144fb182f602cc3e9c3a7031d1eb63d687d29f5f0eac2ba818d82f603f40c64fad82f606327d5c08902e53ea631a837b0aa5) (ReplayFast.packedGroup 6 0x1ee443587ed22a617cc760915f15812ade037806500e23734024806b1c5e3a747588e6d02960bdc55b8ea3215217cc76086c18d822b062ff914e956f06b4130807f214e0742003c2e31d7a2adc1078006906b0f1c3c483ec800f3af41718ab71b9a2b0474e8eb70bf220d48a8876100ce38bc02491530fca22b43d8807b000e3aea8aecec10c563afa8a9c1ad22b945466e68e6d028a2b047368eb71d3a17e46e680491d7613a41f991710821432636f871a906b04f475b8dcd156e012441a8129024e059475d8e53005601e43dd8827107e17d48b98ec51d82458438f48359d6e2b0474e85f91b9a0fcc0248e6d1d7613a42088835115a1ec409e807e958307e455bd0c90106018c75880611cda017c75d814f010a3a747588e6d05ee38bc560820d1d4609848cc8ab6a1933ac475b80491d76454474e91531cda432475d515389d2454a8a8ceb71b9a3aec0368e6d09d201a47178eb102c24544002811d0f9e22343db807ea2a3373475d806d1cda3ac40b0804900f21eec413883f22a146562e9918f8c5e1ad4332440d87e610328a9c3f30bf24684473c2f722c51c4601b808a8c5301748a9916285c70b8c6e68ebd232a18a41078eb08c5317fc220841d0c5213fc8c78ec48c53083c7588e6d0bfe110420e81fb1d3a0bdc02c820d1d46239c52b83230e223aec39b8ec31d8e175431385c509b21a6435e862922831fbc76088270be6098c8a0518980ba46228a9d1530fdd46961cd8250a32b0b8c6e68ebd041e46528d1c5fd206d46868a48410a33f031c8928838a33b15242a18500a33717f48b45199a1ea0f241ba8278824322340c987cf0241465675b81fb2329465e0ea8293213b42743f251959d3a17e402e81ad1d6208347518ebb0e621cdc7628ec71d861b7c8ca916303aa0bc413190db1d8146562fc805d2275464e1b38278a3230f0c18e836507cd463e3988ebaa31b457c76047cd915a1f328c5c2f703ad45e62a4850085b701048bc42d985b60b641c051898bea4524862518780a245568aa807ca30b114424f50c5835a43128c0d181226518ce17c82f70c663b128c1c4e50e3d46062ff8ca31942009c0158e530bae10e4204847708de107426b90f0a147175c0208439081211dc8518024a2ff16f4012517d87e60bfc89891632293452441e517b8ba6010421c917988f210228a7c5d7229d45de27b8552a2eb17e41f982f10626458c73687ef09d2209c41f8410a2e717c485b5171a12a01fa18cc0510be90c5618a8319070145be2d390c6a09f06d489c8457209d45ae0ae807e90ef22bc43b85aea2b7000c06344df8da63b1a171cebd05c6456c26f50c58bee43128b4c7311d894596317866480ff01fc0008080a2b717fc2e98ec70d8e453e21c8626a27f059409b44df9d7a0b8c75b805109be3ac40fc8e9d035a17e48a7916303aa0bc489f85fd1d8e1b1c8ad916aa2af17e4863514f80a20fcc3f787e5104e22b441f87b1082201fc28b8eba89bf453c75d42e39d7a455c75d82e31d3a013c26f8eb122d245928b6c77704c63b028b4c7b910d61fb421c85ff22d145ae760820b04c63a8a8b4c04f035a175c313820b1d463b1c35e8ec10be644f28b2c5ff1946328403f807b029a056401391331cda394c21c85d70812107426584dd08de13f42a94777892a38bc130876184163a8a26fcebb009e058403f87b910d61fb402787310e6e3b1c7628ec30dbe175426c82f709be18ce27f8e6c89b306b42ff81d70be63b0435e87750c4e105438d42e3a2ca06d417184d92039137e2ff916889b33aec2ff8ca30e621cdc7638ec51d86175436f90db0b8a08ac22b863485c70bc475d8161036a17fc39887371d8e3b14761831b062a0c642ea86df1cda1714026807f0f6222b43e682e322d6047a171c6df194632840698e5309be136427b84fb0aa618cc1c082e30ec21be226cc6df0e361ddc22b84d90aa545ae2ff84e522d310e420e5167835a17dc17f81d6a2cb07e47585157a2ae3af28b1c1ad0bf2075a8b0c7751d8d42a60d6814b05ee42a403f51579d6e3aec8a78eb122ae07e474e51579d76455c75b515f8d7a3b1a8aec26103a9453e02883f302c21cc439b807f1d8e3b1476187bb0f7217f436f882710d620fc3f6915d1d3a457c18d914f1cd9457e1f9872121b6139476085f1082145761f981ad0bf2075c20882f109ca1c828abc05102ba455a89fceb71d76014476285f5106a22b43d8913ea2b71dd42fc81ad07e6436c38f85bf09ca1a5c208825d22b320f48a481d4a2af01fc8aac7bb22a7209c41f90b8a2a33adc75d83f3229f13a420645f587e617d42738410a27744ec3f7514d81a6394a8a5c71f0e42180c292514990d61fb28a3c6030eea451686d91438b7e1a5a864c06d1d3a01bc75b85f900c23734214804902ba43228a0c88f0cf10026841887a800f01b474e806f1d6e17e40338e2f0002001c004826103aa1fbc413883f08221394273813506263b1289fc15d00fd44f613181d4a277209c41f90b68a131cdc76145078a0e150428451398dbe17842e25137809a047c002807ca26b0bfc8945133805a00a47034ac9829a13a456451318bea13b4208512f90d61ee2192c60900ca1072191c32306da0c92896c03521dd04760298193023944ae029808f001d41a60d59068a25306b488e51278fd2449644f87c4a247)) (q (ReplayFast.packedGroup 6 0x32600280590bda06b413080c903a91f3e02c86771d76436c0408065000a44a43f5888d0f9e001c3888e52a27f082404050db8102139427583251d893b1e04780c69d8318bc330488f8a76126a16dc5dd05b519de75b8081000a3aec21387390e5a1ccc7588ec51d863b1c0fb86df1d3a45d433b47ef904e1fba185c30b070119de040800521b63b048a681ad0bd60fcc35082631e5e07542d487ef104e20fc4478411227e19da8a6c2091d4544fe272914ca277017c045509f8c0645a2797c1ad04c61a8484f4ebf8bd644ea6e6d04f03ee0202440c5eb1e5d1f26301862f0b890026004861888db0c3c09a440f88a21262040cdcd000a02042198eba810337340408e9d009e11b42078ebb1b9a1394002872d0e663b147618ec709fe39b43e4918a8103413c04081f11d451f260a686df000a00ac8ae82e301a61ecc3dd82f1115e209c86d87c911023b042f487b91d7e172434d86188f731d7c87e82c101d911b620784e51d763734002846d1d6d103e8278ebb1b9a001439687331d8a3b0c76386df23023a742f6804f0f7239b4189903721b618247608eb722b20fcc7178067227e103a3dcc0050e5a3b143998ec323023a7402787b922ba462e2708e528f7300148c08e9d0bda1eec3dc882710d620fc3f6912905e240dc3048eb722570fcc89551818c160c4481b510389ba440a8bbc1ad04d607520ebc1ad03ad45c60d685ed231545660d6917304d645628b6c5eb217d45a63ba871aa29b1da438f4ac98bd642da0f3c00300f502068278dcd1d7602042728ac91d6e00141428611042a079c73684ff2299456e0228024a29b453400241e7800a10cc0a6807f000a45342728ac91d6e01c400284330f76209c0f3901d04ba223c440860d000a1ccc7618ec70dbe436c38e8ec10ed217a435086770b5218620f3c1e700093cc6798800485c701348ae82e3000d2b26002843308db0fcc2f580510822057423641e786224532040d04f159200146e68ebb08660a14308821500e2456c736830f03ce209c3dd913f1ca600ac0ac8080a2bb00ac0ac807c83cf079c002515b80e20014219814d00fe1eec41381e783ce45363968ec483cf223c0f3513381960092564c0051b9a3aec14286111d6e112c827821500a200142f583f308662b24207ce5302b2103a564c005086644cc5648e6d227b01b41878136a267014400285eb07e610cc09e816508da39b4895c4e90821413e0028ebb1e631ce47584865835a44f242cc4ef0a6a216445388649d7b17b48a947e58c62154a3d1c02b02a201f2207c46d081d1d862ed862f0ebe19820f3c1b5000a0c440f3871f04ba1a543b48ec10bd21a8433e46338f763cc430c45099e621eea26cc69520ad11b6002842b22e1001e0698143023d001675e84d92342142402781ad09b23af43b085ff000e107c6518ca1000a39b40379141083a4604762858909f23aec2fb85d72352082c7298ea302b218cc8b081d4800b00141788509009e136475e87610bfe001c20f8ca319420bfc7628ebb029a175c560820b0d323a8c3d1801100d61024717856b04c211b43f28e0789f645da3f2c721206e1c7c37184e30b1a46a2236c46f08da381c8998ebf00ee08fc3dc829110d6201a3d1c4d91d7a1d8400380050a120bfc7628ebb04163a8c56085d7029a0bc402781ad0bfe107c6518ca1083a46042c484f72352394c069863300ee1ecc3dc88af10d61e8c3f681d50b5a17cc0078ec1011a1254341848b1c5e1c7489585c3234d18ce28484d90ec245b475e400589b23af41058ea30bae142402781ad1d7a1d842ff8007083e328c65086331d8a17dc0eb87e5115a1ec475d80051cda01bc20e91810b1213e48d48e5302b201da002c509035a013c2fb81d70fd622343e787e5115a1ec4275814d023e001403b47c589ba135c3bbc4930aa518ce003841f1d7a1d842ff8509009e06b48a08e6d1d760534319806b1c5e09840e887e50fd21fac456889f111a1ec43e287cf209d18ce003841f0ec23af42ff91411cda14240d684d90c661f3c44687eb03ae07442f987771d81450603784ff0839413e284804f0ec20534319806b1c5e09848ad80768c673af43b085ff000e107c6518ca1083a13942c484f7023e46a48a645099d7a3a740fc84d889bf15ac27144d99d763ac42848ebb1d6245a475e85d50dbe3b1c8278e9d0ec23af42ff8007083e137c032841d09fe39b402c820d1d46189c34c8eb10c66136435e915d228146a6022840909ba128226fd04f1d7a1d8456084df0421469e8518e06a09f3ac475d91691d761d8475e8007083e328465185ff00e210742c484f7209e1422064c7e9113e1f14064515d8d7a1b1c8ae4887915e221a250c4510aa5127624e854309411d8675b80071d7a1d8475d84292343083c6e6519b818e1f0e45687c29117227c445518da13a0a4288dc2ff09da446c8b147619d6e001c75e8ebb085237341068eb11d763af48cd8007083e3af42eb86270ec23a742fc805d1d623a8c1ea8699232e098c8c65197835a465a8ccc6790fde209c44751618fca22b43d88076a2bf1e1c8a8c5870b41453e01d808a8193064c0644ab787aa0a4a3b0cebb000e3af421487609037230440d83608ec307ec6e642e38f9e22343db40079d7a0b8c0038ab700d638bc0328dcd00de39b40388e9d00921d8475d814d00fe) (ReplayFast.packedGroup 6 0x3aa17ac13d05ea138439b8f9c85eb3b4473380d3059606f43f087cb01d908f67c38089083e3a5c8ef8f1d047a3bbc17a8f470406083c7688f97006208e42e685ed10e61f6c81c91ad10fa3d9430c843f0d523de217ac329029e0bdc19189d4847b026c8ef8f1d03ee07b47a38ed104aa053c11c89ce801f003c044800f1d2e3e1c21d8f650a0e46d2007d1df1e3a026c74b8f87001e08f42838065011600e401b8ed104aa399c11c8143139d08f674b918b0a3a144c4ee402f93a2275c14389ce801f477c78e809b1d2e003c733803702d23d1c1ea8193141200bc119c39b07ce0dbc12b402fa3be3c7474b819307aa28240178ed11b3a3684500823d04660bd47db8ec485eb0eb41e283c3078e280c5038a1704ca0bd4040d0e10ed900be04d81bb04720954500400fa3be3c740478e9700a6026c069802f0102060c1018ed104aa06ac11c88db01461f0400751f587ca3e828f9c4851f3547c60fa8f9695870434205850709d23bbc7a38323029e0bdc56151efa3ba3e5a8ddc593094a064c20591baa3bf08348ef8f96a3db1ce47cb51eb82ce47728f4c7391f0d479e13880cea3cb03ec1d185731f59477e8ef8f86a3c31aa478e805f23c1478e24a8f9aa3c31a7c7cd827321e5477e10491dd8e723d1a8edc7331f3947663d987b120723f240e08ad303aa075c1c682c7043e0edc3d391d790220c12064c6111ef237340f8825d09b23c7406486a9052612d41e7858f0f354756027915ca3a717e402e826320c1458e2f58423216e20e4841885110f6458a8e8c2770c0e40c2895c05b2255473e1a383e6a39b116c330519f80ae3fc4132919ea36f13a48db51cb8d521a7c75451c989c20ba2115c22b0b89471e2a38551093519e61328678a38b0a3c063822f011a02e28e1c5b90cc1470639c8e9ea173164c85c51bf8b2612d28dec7331d550476069811ca377223c50851b989d2283a8dbc14f13b946d60a484e913b945c602c9170a3671b8c84f51b18a36143c4ee4117822e1e92004d0b70d3e00228d7c87b235b420c75b51ab8c5e44e28d3c1d7229210428d0cfc903ad458e258861908b6458a8c5c9d914ea0444505517d807645d62eb8408a2e709848075169873a3eb28b1c5c70811456652b811b14e9453635e8626a28317f4864513f94be046c54551318ae6062a88fc7c3018944762a1859ca23710242f084e2a233066c4f9510d80ca3f7222ac4550131441e64e8c9f0aa544160308132a1ef116424f50b9a1723ada75ec0551d79436e2f681d4a1ab181420e50bd8bd61aa485b90b9a13612d2833d1491e61418e02b8feca0c32aa475b505d8bba102282dc6a90d4e3b3282ac3c9063d413e3c983eea09715a40c5501d811e09ac807c0c7224e07527f6ceb70bf22b1e1308aa9907e1fbc0ea47cfa0d616143e746678b0a199a551cac7155206645514fdf8c1a10727eec5ff0839223e8358585111d3ea630590d489f710ec27d4f2f809e447a473c1b321ed225e3a28896918317b479748b58be24562457c05d223522b63a88fa8914f0e547ef489f80963af244cc04f22a5221602e917c91070fcc898487980ba239a395c7270e5521ce0d5905490e31d1483040bf8e9602fa3b2c7650a4921ae2be90628ebb1d143ae41bd835606f20e0c1ab038106160bb818490d30cac7f6419582f206520e8c1ad03a110461f9841083ab06b40ea41d3835a074a3b6c7470ed91dce3a387728edf1d1c3b7476b8e8e1daa32ec2970cb9219e3a28fdc90671d1480747598e8a1d62209c3f308251d6e3a2875a8ee31d1c3b8481990662062411c873104521364398870908721cc426482790e6210a3ddc8270f7520f6435883c8f8f21ac3e3484b9132212a420c8a710812036453880c90c722d44314821916a20823d3c8b50f4d211e45a88468c5b2304316486191822182407c8c1101d214644f88508f7f22bc3df479f915a1e7a316c8830c59218e442862c8b5f21e42d7453590ce14d2430c8610a69208e43485349043218c29a436190460d8240fc81f06c1207641083608f4f20741b0400f8f4e003a3cfc79f001d3ff60bd91049fe3015c8b94f3180ba458a18cc42906313b160d991069d871d3c85e41bf8b9e06fa75dc74d22193ade02e90b89d631d2c82d4ea3878a3ff274ec74d20b91f4e0bd87d281bf05f406f46e78e9e1b9a116c1b704591dee3a6877a8efb1d343be477f8e9a1dfa0c4c17b0311062e0bd818a832305ec0c841cb8366072a31ac7510c691d8e3a58762857f06e415f47678e961d9a736c3971f9d13662c684d89ca718248a04e2f8796419a6e6c071203915c62b88ff0994711cc2044ca186ea0dbc18f467793fe1c144f74005800a3adc33b805d1b9a3a72446c4cb0a01001e2d48678800b3aec00380050e721cb43998eb11d8a3b0c27f904a84b711642a9425584aa0d9c12d47cf8a76127a003cebb000e3cc227dc03b0bc2102426d84d50941032634386d6810303840b64007810207dc7368ebb029239b474e904f00b219dc040843b1d76020402c8677000a17b46508ca321b603240b48e5301a644fc75187cf1c5e001c17f8ec5064a13ec27b888c800f01640d68007223244723e7c059035a098408e911903a9032675d808100b219dc0028ca119461f3c17f8ec5064a13ec27b913f1d460324717888d891a154c39984db1d85))) (q (q (ReplayFast.packedGroup 6 0x11410284091da2116c11c80a48cf7107c0068dfd23e6399c01e8f87085e47822d5c00d1bfa00b41028ed0890700346fe84fd1e3a3e6c80e8e230906009c001802d1da217647c381610b561ec403f841f085e328c7bc45ab801a37f4132804b2335120e80e8e23001a37f427e8f1d1f3609940258f2f0f661ec481c8fc92106222455b8eef0c02428c7b2867b090616ac34c81ef1da219c433e8f9ca14747747f84ab78be6226233ec2cd241519c62ea8626890713f478e8f9b04ca00346fe901d00963cbc3d887b5100a1f0c0638ab70d463de40468fc91c46368c6cf867122a63bbc0da8071090611f4851467b801a37f402584fd1e3a3cbc7cd87b510a2107c21e8f791f0e1a8c8df45ab8cf616ac33e501d801a37f427e8f1d1f3609940258029011e47b4797c00d1bfa478c03b44fd9f3648047978e2303ea3bbc2f984fd241240747245209801a37f49048f65090e47fc7bc5209801a37f48d4c4291f0d426600690991bf913f67cd81f51dde17cc1058f4704023b440068dfd1e5e388c01492011b46367c90491fb240a01ec8548e491eca1ecc74b806b20723f7427e84f9091a154c2eb91a91cce0b2c0e085d109b63e72905c5d10381482620f800d1bfa3cbc7118f9b08723d94903c5f1240b00a4863445388a618d2901c2b3064148060068dfd009e07d477751fd82ba3e1a797c20b1e8e47f47cd81f51dde17cc0068dfd009e0804768802d1e5e48040ea826b1c92121c7b291dd22a948060068dfd005a45828eec04123b93cbe0068dfd1ef23cbc8ffc42f1f0d3cbe7cd81f51dde17cc0068dfd009e0804768802d04163d1c8fd8e4901223cbc8fe807d0f623f243f08e9700ce033a8fec00d02b637f2797c00d1bfa09740ad8f2ea3f717cc027826b23f301ec8fbd0a703a947ce0068dfd23df05647c351eda3361ec28f5c00d1bfa07e47a391e382c23e1a8efc439081147162f880510052471485b51dd801a37f420f842523c1471684a8078a3771aa42118618a36b0f0c7dc45c780aa171a874c3d505292b1e018823915a52b0e17a8fa09117139420947e180b20bdc0eb45c7811e45ca29bc5370a0913ee0818fc08527476c7c34121a07221f430c40ed899643c2007c5410b39003601d8f87001e00347b280ed02423e5c768806123be3c74149841f0842022c7bc81630bae399c6518e2304aa3ff411c82ef830627a2149cf87001e00347b280ed02423e5c76891df1e3a0bbc2e385d11f3a111c14984e103f6399c77780330fc213ec0de47e19f0e08bc11c8e2319463de483185931c9243a453b42ef82423e5c76882ef02423e5c76891df1e3a0b043f0816302ce399c17680330baa07043ed8fc91f42111c0fd82f51dde3e6c02e85f910c91f860308447011513ee8d687da85df111c523829380c2111c045820f02c63d1c1658e6682433b4401d91dd02ce173421385eb00c2477c78e808b03ee3bbc2228f79023b1aa48d7861881db1f847c3400d8076003c7c3811d1c9210ec0908eef00c2477c78e808b027a058c0b38e671e8e0f541778f97040e121c7688f79092a0b2c0198f9b04c617cc3518293232e200c006903f01d90bbe03091eb011504868ef8f1d0242121c0fd8f791f2e1254354842d0dae29e2090c1f71e8e11048f6411d801e3e1c21d80610116059c7a3811d23d9047e35486a123e63de208ed1df1e3a018404581671e8e0f540b18e671b46367c0fd85ff1fba081c77784f909fa3b4402a8261059600cc08e91530b4e17cc0e08f9b0fb61f7c24587c3100a154c063811f011e388a08fc28f045e031c04691c50ae602d208ec7e70fd240e440281c10526171c029c6990c4d003e8ef8f1d1d2e003c7118035023e392402984fb1eca019408e8f97088207ec7ee808b1dde139409e820f04c23d1c17b81d102421faa08ecf87023a17b48da8eee823b13ec7b28e97023e3924029811d05de2b0c77742ef89ca01947248f8723be3c74130843b03aa43543f48f9b11161a8433c85a90a26230208ec4fb1eca019474b811f1c92014c0078e23006a477c78e8ac31dde09840ea87eb05de10ec045813d023a05a42708f8c958746d47c344fb9d2e047c724800f1c463e1c56184fb09d2014c01a91df1e3a09842fc91bb1f2e2b1c8f1411d823a399a8f1d14d23c33de42eb8ca2a37717e42138aa908212b0e74b84e91c92014c8ef8f1d083e2b0c7cb85eb082220fc3f791bb22a63bba8ddcac31f2e46d60fb91dc95873a5c724844923763de211ec4cf01bd047e0078e231d2e3e1c08f823d09f73bbc0fb81fb23dd08f6044841f047a10ec7b2423d80b207343f08ed123be3c742fc8ac3235a083c43d8f970b9a230430c8f9b23c212247bc411f9f0e3a5c0078e230fc23b448ef8f1d023e3d1c0fb820f1dde3e5c02c85cd047a3d942838427092713a453a423d847a23048f1423d885a121c7bc411f80be00d4045813d01223a5c8ef8f1d1b46367c39c87371f2e3e747d081fb0baa3bbc02c82f7047a1fac3f682ef107a0bd47cd85f3023e189c3688f79229a3d9424984faa29b13a42108410823f16f42ff80251eca0344274811e85eb17ec8a6423d83a23cc413191e31ec9003e74b8f87001e392411e82f50fc3080c10391ee85eb017c8ef8f1d1da200c411c803b011604f417a8f47041e05a47cb8e6710e6060c06987e10f96) (ReplayFast.packedGroup 6 0x47e0468eef001a37f40158e4900963af43f6912f23de01da068d1f301a103ae35f910a81a300346fe802b1c92012c03b808d1dde00346fe82051da200ac724804b0f623f241058f1d22a603442fc8f9d1eca17540018439158503263f6841f225e01ea046c08d1f2e03243bb40d18ba20b4c03b87dd038103260068dfd02b602347cb800d1bfa0344768802d1c92012c79787b3207219f47ce80eb0006181c06480e985962192068c08d03de3e5a064c00d1bfa00b402580770f6640e433e8f9d0baa1ec484181c10b4e189c0068dfd009610e420f8ab6811b0fec7b2800d1bfa39240688f1d00963e1c074800d1bfa11dc03d912f10fe047c3da8851100a1ecc81c87390e663d1c7ce8fa103d6178476881ab0b9a21cc8f48619045e388c2d6804121823de42708e6702b20324370808c819303a406446e188b612c223bc00d1bfa00b48f543fb9f0e00346fe842b0bd6392402590bf109d03ae0068dfd1c920344025869923c203ac7b2901d23d503ae7c383fb23da388c020800301d21a640068dfd109e1ecc3da912f20722014428887f0e721ccc7d08f471f3a1b0c0f58ed1035600b42e6887309c218641178e670b5a056404680c981a63a5c18780c8811b40fc3d280eb011a060405e43fba3da388c074845b08e611bc23b8f790f9a0fec3708f86909f00346fe807b00fe00b40b091bf1da11b860018da31b3e124433f855321561b848ed47cd80e21a64001800d1bfa368c6cf8fdf09221a1c27284b10aa637347c3884f10a613e417887cd0f763a5c0a69136a3db03a48f68f1c81d3000c00680e91bf947b60068dfd005201ec3d9903923d247ae76881eb224d47a62e68ac6a3c3000c7cb86bd1f4140762f5842b005a3e6e2e6818681a303448f845a9890a3d92241c02d00f503a621884851ef103460f8912680073e6c2418f970006388c068901d1da2048478e85a901d23bbc8f481f11e8d16a6068800d1bfa21fc89791e0824317342f486a102422b1a074c00d1bfa3e6c02780d10006388c2418f97203a3b442e680290bd2186434c8fa101d21ecc3d890391f9221cc0e0822f0b5147a624191e7a3d23e5a8f1c029009601ea80ecf8723c61ec47e48f9b09063e5c0068dfd23ce3bbc02785ab2039479e2418f970e7246fa8f1c0d1001a37f48f0d1fd00fd03a606880e8a3bb00a403d5127a3d23d1a80ecf1d0e7207f47a34ab7a16e3d9233cc0290bd21a7c0c3c63300f503460068dfd090603447cb400389063e5c0068dfd000603462198f8680073e6c2418f970bd200346fe80d11da217340c38003009e3bbc33c81f11e3a1a8430c887f0f9744bc03f4679801a120c068821b001a37f4001804b1c9202440278eef0092479a001c18709063e5c0688ed10b9a000c7cd85e9001a37f403e87b30f6244bc81c8fc910fe21cc0e08619045e1a643508f1d1f4216a477781f11e8e0b2c33e8ab68b533e6c2418f970bd2436c0eb825d065e0aac1f28f46830f00348fe8dfc81d3000c006807b1bf90346001800d1bfa0344724804b00f603447248f9b09063e5c2f487b1225e449c444887f1e3a1a8430c85a90cf1034601f901d1eca06cc0358091004a03440c38e67000600346fe8da31b3e477478e824921de44040c085730cf63b1406e82c11d2e01340a0807d01d21f2c3db51dd9f36120c7cb84871ef21a7c0068dfd050a1b5c53c841515163e1c34f815900fe1ed4428850f096946fe0f58f46a35313847ce4187801a37f401f901d1eca06cc8d48e4900d6024401280d51d2e0134001807b0f6a214406c901d1eca120c7cb8f9b1b46367c243867b1ef2061c34f84b108b63c628d4c03f000646fc8d48f1ca37f00346fe804b1f36120c7cb85e90d42099403d87b5225e201443f82910c3208bc2e58ec505ca3e728d4c00d1bfa012c001807b224f00346fe804b09063e5c7cd87b11f9207a477787c584d6436a001d01d1eca120c7cb8f9b001a37f46d18d9f0002000c016802b1da2399c3e28e49235207a4777826b018e449c86d51a99f36120c7cb85e9001a37f478e826522e6031c777912503d63e1c3da8f472337058403f47c5891a1f12860c43709b5428e0a0807ca03b3e6c0068dfd00a2120c7cb85e9216e00346fe8051107e1eec03d84831f2e00346fe802b1cce0a4e2708292956f3e74432c4e11ccd00262f4800889fb175c22184da890700346fe84831eca46a427e477783f23d1a27ecf9b09063d9427e8f1d0eee474c77747779f36120c7b285f1001a37f40f790c11da1136e0208ca28907120c27e8f1d1f3600346fe84871ef21a8c3bb804f1dde47ac7c3842f09b601fa3bbc483090e3de40068dfd23fe3e6c27e8f1d001a37f43bb8e67005647cc03b8483090e3de435184db8f6a21443d99039090e3de40358da31b3e175c21c8fdd091a12c422d903b23be03b4768804109b6388c7ce85d1158d1dde24184871ef201ac0068dfd1b46367c3de8777005a00a47688e23087240ec7ee84dd08de03b23dec00d23fe37f23bbc4fd1e3a3e6c24184871ef21a8c0068dfd00f61ed442880450962116c2eb91de8cf712343bb45ab8be62192241c4fd1e3a3e6c0068dfd1c92120c7a385ab1f922adc0fc8eee8b57120c7a385ab001a37f427e8f1d00961ec43de807b00ee19ec711808f203a47cc733501d8cf6388c20f85ab0bae)) (q (ReplayFast.packedGroup 6 0x388c22f52238ad2488a912c5870f06167a911c7d31f5a00f405380ef0049488615791eaa43f073418151eb872247aa3ebc3b90afe046c3848195060a204c3eb521d8b0647f290dc5e1081148662b48faca42b1c143b78f970e790b46168921514c9485e2c284c10b3948560cc8aa7205627ca909c38b0c7a3f62908c68704f547b6381876ea28b06349064aa182f21d142ac8391103622c441942d1954245141cd82d10546404a168c2d114f947ae16b880d116e1d628a2c39b031a446271ac3c707361e1471a83eca233446453b4e35a02215d4126901885a30e6c90891ed23d63a8c15183e707860dbc1b686990ed20fbc3ca858107822a8452b87050ede23144098f3f148e0cbc15782d1060a0c0c3088193039a084c10c808314ee066c4f98fb1202229cc264824f21e612ac71a4f3f838638b477bc75f04a50b461cd91eb24223a8c15183ef0d321da41f3836f0786295c51a86730b020f04382876f118e1eac77b88c50f52204c461836d0e8e2a8439e86e91c5a291c1688f431e7e180c8a24e2d83860ba2168c179055e0c14181810d0326097c0b887a7040e020c168825121e638b277bc6ad0c6e094c0e181c7148e0cbc77d82f51ded48461a88aa0a3ff0e6c14c8f78a3fb132c28151eb954247ac8fe91eea3d747fc8f68aa1073647ac1a3834d031a48349078b9b03362bfa8ffc78f14f147ae3b4839b0f2a47ac5cd819b031a2bfa8f5c2a723fe0e6c1f383c323d64834907c5811dde230c459920f15f63fbc5b9520f833615644198aeaa41b2e140cd8aeca41710642e251ff87360f9c1b691fea41339b4900c1030dd20baa8ffc10303860b9a8fec2a714f147b655091ed23eb0d4415183eea3df0d441f751eda3da2a841a8879314f23a8c2c083c123de1dc43398a34a3e7040c1b682eaa3df1e4453d88c3116647bc4f983970ac21d6c31b863d14e6158c25c911da23a11ea8f7c2a30136230c45987d107360f9c1b691f313e639b47f78561030a1ba48f78a46a3e70e5c4f951f182060baa8f7c0e105d547b655091eb873606328f3c0690049478633986aea3b716142cf51bf84be0c0a550caa113b146a62b48ac4a34f22ec426859496471c141824aa1833a29941518aa08d5f1abc3b84aa1832e27cc0cf8a770fa6029c09e8aa10ad23eb401e819d14ca16148098a7d158a29e4591866d0ce628d423380cd21da3f92591d01314fa16041e085691f6229cc591859ea26f1c1474c4b238ad21e443b88a7b1186157445988331f86291a562c793221d2a9e505819d13b12a861cd83a715422b140d18199154d2b1656281971645449e8848242a21b1ffc1365099918622cc4195013878e1e2c1f64fc382123eb27d2c7051f493e8680087589f3b1cfc7cbc7a911893e1e8008eee9ef30f141f64f6581c23d1e2b491689e5f1c2c3b74f1d82260c12777c3bb1da31c143b74e97855e206a738c5830b3d399e3d488b69c93216c4644e23908622ea6fec8b70f521d0a6e8c8b9109611926e2c251044e19826e0c4e31b47011482e4da18bb61be42df86609b3b0f040ca876f021a2bf637d83209587076413c4ab78c863892432c5692025214e0cb8afc909f0f0c1a383ea892f125c427805d00b63702427c4971ba201646e24497809a013c0288e708923013c21485f900fa4254208429388824432074c04b00ed02363ee807e801b019c7e14003811a000c0068dfd1b46367c24b848f01d200ac8818e6681d303a4001808d092a3d940068dfd09123de4212849100f503a6001808d092a3d940068dfd09123de4212849105261ecc3d8903921063adc85b8eef0b4e07bc0fc8ed11e8e00b433e81c101d23e7240ec06701aa41123e6c5f903a91ef68508ac68923000c046800d092237f2149c08d000600346fe8293092301442484293811a000c14984908eef035c15f4293801a37f43bb802b0526399a3bbc00d1bfa3e5c21585eb21311b162e6802d0f661ec481c8fc910e6070486d838d043e1b12370c02d214247a2362c5ed009e436c0eb82af076e16a613787ff103913762f685cd0d521862248c4951ec911be27282f1234d09a640482d6811b02347c3411f8b9a00b42f6804b0f661ec481c8fc910e6070444f90db03ae0abc1c6826704d2034640d87f10489023608f8e2309ba3e5c27e8f790f7a0234006916b1bf9023604684dd1f2d02363d89083023e388c0688045011a3bbc0018da31b3e175c27e8f790f7a3adc7b291df08de124488144dd81a21ccc8d4411f81a2047c149c2931f2d047e0068dfd005202347778f87023e3d942fc83fb8852431a08fc5d701a201148ef845101a2175c02284dd23be000c04d848508f503460068dfd023e3de47c3842f07f63e5c0068dfd1cce00ac0468eef01a23d1c724804b02ae01dc3d890831d6e3d9421c817313b10fee0689126823f0fec78e8e67023e00346fe80d11e8e055c0158e49009601dc2d48ed10402479a2d4c7b32072000c8348f970bf6442a23bc2cb03790fee733800d1bfa03447a38157011a3bbc0158e490096000c03b87b11f92454c2fc85a8823f000c36286bf1e3a047c7cb40d1801a37f4733802b01a23e5c08f8f1d011a3bbc7c3843323aa1ecc81c8e4900961ec47e485ed03ae0bc41948d9d1b420fec0fe8ed10b9a07048ec82c1021a05ac1a943fb81a23e5c08f91f51e39) (q (ReplayFast.packedGroup 6 0x20d4505813914ca068453b4b978aea49225b1c57516c529f61c3828714f92e3e2f181ca96c315d45b042818692077c108427d85020dbc13e4b7d81362da607e8ffc96830e8c94348718aae469c4384a7d843e091209cc8350272299253dc4c10f2d214e3c387f58d0a2e3a168c6fb063d04e61688a0b106a214c5c28569076604e43fa8a47144229f41c28b7d22be29ec7ed8b4114f1208e411875a95f31c5c94c4a578df61df23fac13914160ecc5c2856905a2291c5108a7d06720e1425c84c11fb62da47ec8a7b075640445b187830ec6026c07086e90fe908de0ec8ca104f504e61688a0b02f220d409c83b30b022e5c1c283390ed22e142b48a21031a03f41b18367075605cc0b6818b14f600d403082371fca02a40488a7315f2190c7ec8285050e2b0c51a423794421da4092812314ea1c7c52b82db1d8a1c0c75a9289046e000a5cbcb85148d2e461e58720971f0f343bf4139869e04e25c2c5691fa92d8607d8b62827320d45058b6102712df62b385870f0616825b4ca790c8229ca5b1c3ab1f592d867d788528f1b159c3c64139869204e2580c3d71f661dba09cc83514160b445808a65076604e45b08fdb148e28845a08a7a96c30b445058835160229e25a0c63f1fb12c064298569160213148354b018652214c2b48af90f0e443a57cc17924e22be41d98139148e288452b8a7b14e60abc57fc6eb0c86492c7ec88b1116e206c406924695f32d045b48b9116fa2e4c5c783950dd6160477790012495214e4f9819914c920d61688a0b10a62be441a4afb878e1e2c9504aed8f2648ea575c80f10112b2e2b3928c95431564419483586a220d45a4926f254a2c0241ac351106a2a8453c82a924b20fbc3c48acb073a0e645754acb86a2473c1f3836d075a2bec0c68aed159648340cd85810e0a2e6c3b788c31166482257dc18d15d52bb60c68afb25222bfc5658aed0af615647778b5f918622cc9008758906b20d4550caa10f2629e2550c35107de0aa453c483596be2e141a88b6114f20aa441a83ad07cd20d67fd83510552496441a91cf173e2d8c5508b8696c32d7c5c28a791ff60d441549259239e2d82550c21f055e2a825b0c3c10af60e340bc91451da24a2446188c5043e202c40987a924c22d8206fc4d101bd2e161ce911896bf0b041a8817917320aa492c83ef17361e245ce83c10b022d7c1b28363073a2bec9078fef241a22c47de876f0df61c0c190812b172d2d7e1c68ffb239e2d7c5c2821f25112be64298a0b15f245427fdc3c51ff54546952911895f3214c1688a2115f21e2c29292a30cda489453d92910c7e27cc43388b90fee0d441f78285053a225c51a84a5249e4544050856514e548962b3922495f329f442992a510a60b445108af924e60d1c5058581078227cc43388b11f7a4a5c3b786730df61c0c51a8a7502564aae0ec8322a4e729ec7c3c39f0f22213a57cca57141616041688a2124e62be47c3886695f30b445058a210c7e4aac1ca8a0b0b02214c77788c311661d6c2ae92a5251e2be2956c4b90b394aae1ca85810aaa3e1c3ad5273a4e6159c53d52a9873e4062953c8c3252d4a961ce818ca54715a494252a187320d341f5529f8512087c32080a104894a76375873e9d273a4c0c98e46a53719cc94b529982560c8294bc3c10b021dc294ac3c70f0a0faa575caeb03362dca949c45901314a461ca839315fd4a1e07d8188a4eb18f45a3c4ab0d5d2c065a3819b15bd2b2e580819b1739214e50582d110a62b2c4ec819f14ee49d4943528d8f22406293ac569073a288431f92750f2229ea943cacb05a2282c42989d9033e29dc432839d0ad23eb4943928d251f12e4835528d944200f404d8a7321de02e4049928d24e749cc53d528d8b020f041ca855d0eb622c445c8fbd0fee1dc4777924f0cda295c51a83c3053a09fa8a1c5bb22854a2e2ae875a81a3087c06852898e8e1c1415790e10edd4a1e53b856914fa4a163c5927d8b0e167a93dc6eb23d5478614491e0a4e71e448ed47778dca1dda565d27314152b161cc83ea90a7282c93e8ac510a62b2a562ca0b24f6158c5058ac524f54a0e3819281a10a39b293fc73f1f2e1dba93eca0b24f615a45628a78a2a31e2c8a8527b94ee067c4ec5279878648da93bc81b0fe2090a93ac6370c7e406453d527393b2065c4f952718e8e1d145cf526f8552413a163c2c7030949b62b4910ea4d713142b2915ea4d31e4c738c5631ce1435e1ce90d6a4cf11942958594a4cb19cc3b6526383b209ea930c2af07761bac197870505aa1cf418181bb0c220734109525f86ce0d8c1b281d904f61dd418f525d855e0cbc16a525b873a0faa92cc78f24af0aa41f752558bc6177c3b35253878a0a741f65251878a0a841f64ed18af23b42927c21f05120912926c56d0ec5492e321855d0eb949261d59018a483157443847f5870e490441583d706ba0d6c12282d7101a1fd2920c7f310164902923c35f04620b52922c387051a229c1ae8fd8a4870d6c16b5241848a0d7c16b478d8f1a443a329c1e321e9192e329864b0b8948fe1da91ed8afa47b291ec3b50edd48ee26085a2a39f0f0c8e752398dd64882168c2d1141548de1a283e6a46b15e47775233854e20d2918c6730ee148be2d1859d0b0e1e5a411c823117548b67f58758a457160477752298c7a0f5c7eb875aa44f) (ReplayFast.packedGroup 6 0x32540138cf702b2028c214842f19de33cc2438c2d009606fc052c7dd00ed028e01d8bb9008a315467b8159008e325404681be8017002c1b4837b04ae1e840138047007601146e88cad17a231a420080a31ae2056403f80e9085210bc61f8d43090e3572051cc090f661ec481c8fc921062b4c8f484770b4e17446c08d251b3235c40518d4303f2335c02791530b5630fc24a8d94814701442148159063210445578d9f069213948d1400b86d20dec12b87a1001600ec443823f02f601141778bac801717bc00580a517f205f40bf8485208a002c5fe86a7014a2fe42f787a1004e0da41bd825702f637445f685cf01461f7c3f18805225e0a5424a8be501d2068c4f440a5801617bc3d080a517ca05042148c008283009c0718c0500a201ec3d987b120723f240a081ef17e217e48a9414197da173c05140a5804e038c602848917fa1094028807b218e1ecc2d385f920722fc40f780a39ba22b4c5f6400b8bde1e84013800b014a050405180e3091230ea071c0510d4a172421585eb030d028e02883f3047e009c0478633008e01146548c65035606fc3ed87df0fc61e7c3e0912f0146038c03b46338d4a172421585eb0c66478a0a0c027090a08fc69f86a50cea1ecc3f38803052209740228c5b091230c475e80e9198e05040ab8607206231fc1878d148ceb15440be85470a7e15340bf9039037e411488340a5801608fc2f787a1004e0da41bd82570aa214fc23d8675115a11746ac8d37008e00140d591e90fb61f8c8978495186a012c05280e88d7f10c424a8d3e8ceb154429f847b001608fc3d0836906f6095c511805108ba356402386a5203a0012052c02702f6288c4f488db08ba027c022879f01c63172005c6750bde1e84005853f0a9a42d2005c5cf158e1f7c3e085fb047e009c2ea87bf014a002c3de841f115a1afc31348ad847e0da41bd82570aa214fc23d8a228f7f009c022845d0b9e2b1c3f1912f0f7e31746aa815900fe03a42148c35092a34da33ac5ef02fa05fc822823f0cea1efe2fd80ea8ceb0da41bd82570aa214fc23d80050c8b117451145ef8bde09743d086450cea1efc443c03b174d201e81c88028f7f1a7411f8291100640e40df86dd808e00ec5d8467580762f52322c37b06e217bc13d827f04ba1e84013920d1ba219142e78ad30fbe2014148869d0d4e303c6b084871a8e01443de84291ae9191601385510a8e14fc2a68dd117da32c434e82911006201c3df912f008a3144322807700160144052910708ba121c002464582fa04f40ab8141193231cc18781308bdf1e841b4837b04ae48346e88ae10d3a457c33a8bb10bde3f6c64845efa41a457c33a85ef17620da41bd82570f422b8434e8dd1004e1b74818864503f2326444387b5100a43a2443c88700fe058465248879ba2009c2a885470a7e153420f888701d201dc6128051009a441c63984871fbe04ac23d800508ba2ac2443c157110d19160138bb1043632a41878c73009a191403b8141110f011462846458bd2172434e862b0aa2151c29f854d0f661ed48978887100a21fc322909d0c321174612842b000a121c88346dd8bce18343008c9d195201442e4842b030d1426284807a8ceb17bc1b4837b04ae1e849068ae11ba21a740df87df100a42746e887a1008a05fc067836906f6095c0bd82ef183d17be8af836906f6095c3d0920d15c2374429f85470aa21534456802717da2e9c2e78ad30fb63f242f78bf1009e16aa2f7c62b0d3a2fb42e7802715a640e443e87db2332301430081f920622fdc5f681ab002e0da41bb80450bae2f9c17385c505961b744ae8b2d10ea17bc33a8c170e1e2cea8ccc5e90c3210cc600515f80761e8284ec26505212b866e88cb1181e009c2a8853f037e1f8c897803b008a2f546368c4108f6358422e8ae0988315442a3853f0a9a05440748077188201442438d4695c305ec0c18ae09fb7098c2f9804f052242740ea4ed1a33207523d0c17d02fe41143d0836906f6095c0be837102fe457c7688fdb04f53b466e88ed1241205f40bf8fdb247537469248dd11811492611c823f195948ee91d826504c2336a91dc5510a8e14fc2a68c29241f098c620520982fe033a8afc7a106d20dec12b817d06e205fc67f8bf31a0632541208025036a09ec6608ed104d6033c61647a186d20dec12b817d02fe1e8467f8bf3241a3254120910f91b200923d0c17d02fe41141b8836906f6095c88787a104f2457c0be817f241e4824012520f97e22f945f6826104763b42904c36906f6095c8af823f11b11e868af836906f6095c88785510a7e122423d8495091205f40bf9209047e459422e9045199634dc01280050bf201742db81bf08121f6c20f87a0a41312240be817f17fa1a9c9068bed04760094904896aa41b05f40bf9044a4131a1c0675185a14e01ea8b2c17d02fe2594012515f86d20dec12b817d02fe009460481b3195a454611c88d8a28b10ec21c8214a2330974067510f82fa05fc7edc1b500493ece2f590c69da305f40bf89590049374611d8bec817f15b41d280be8ca307641a482188c93192432885c49943204c4164b9fa02200f45b14b8f834e06a44e542e585ca2e3a553c4bb230929964f8819b141120d635c9164827320d409c8aa690471d144114835906a29925ced0a703ad2e6e1d58762973315746e8924a8273))))) (q (q (q (ReplayFast.packedGroup 6 0xb2c50d405388723f7c0bf817d036a0094022904506d20ddc21780531b9a07e41738ca518c2347411c815705962ab4095816e80a710e40bf817d036a009402290450ba618343dc8cb10472014c36e47b9887205fc0be81b5004a011482285d30c1a1a8c36e8239197a1b1c31346dd94521b1c1b4837106ee07e40ec82e707d2287450d8a1f065634ca364c17f02fa06d40128045208a2e9c5e28bd50dba1a8c11c8bad06d20ddc0fc8bbd05ce0b2c59b809f8d8e2f82003c121014605f40bf809f174e2f145da86c917aa098c2f986a3208a2ec401882390522200c40090391112001c569409f8f72027c5f8804f014605f40bf90450d922abc607896380f6429c2d547b9813e04840decbfd085e300204fc121013e1b240de8d61085e35d2364c7b907f6002a0dec37b02fe04842a8854706e219b413d80cf093d039602791610b55027e05181210f7217fc005837b02fa0da40bf9045087209441fd809f009e039204fc17f02fa41142e9809f01cb332c66d8c910d4608e45a486c719c9027e014807b0f6a21443d88fc90f6640e40bf817d208a05ec0d685ab196208e40de896312c22b7c012804518da189c07286990f4a027c2588d6087f71ad4560412187f6023436480a3180a04846c2837b02fa0da41b8817f090e09fc61d8265208a09446548c41847228621fdc08d0d9234fc04686c9179a04846c285f1180a00a41fd8d6c8f7305f40bf904504291b261bd83690f721b2261ccbf119b6331c41a8c2896872d0c56e819b1611307e1b4837107cd2e8e5d18c1f143e0a245364c1f850e0a2c5144ba394322e8c51e4c1ba04e198a5d1c28d14651b26364800a967717c486346c98d92174c23886650b72442a596c05522e52abe016802917d904860058aaf02410b9602182e495c3014484b8318955f0da41bd87b9a41a0942046c00b06f605f41b4817f0f7202348228251024102360468aaf178a10b45e44aaf900e02323dcc17d02fe41143dc808d014605fc4038ba717aa2ec4350823923d21f7c402909d052244645d54807886610c46aa47b9811a107c051800b241a1ee4219842b180200a469d8807196247a42388da30fc631b48978c40900f121c3508ca5187208e48f4880721391ee6906808d01462e9c5ea8bb10d4208e48f487df100a42745d584871782109c5e445e981422862090c5dd0bd102360468c0102fa05fc82280a30f720234557812115c2023465241218c2215442a3853f0a9a441c3708121009e012c0268d47198e30c463f91d1061e086a570c6e10242012c6ba849518712ac62df8668955f00a47d9495d80a2407246dc5510a8e1262460c05d118120d6047919e8f732e9c051800b06f605f41b4817f208a09445d8823902422f5431787b90d6e2f823dcc5dd02fa05fc3328471178a1aa45a4896b07fa0092046c0a300160dec0be836902fe02345d385dd208a09445d8812117aa18bc3998bd917c21d7c35b86628bd311c441a408d8146002c1bd817d06d205fc39c87330e5a411412885e9011a304c6958cb50dc20484027804b1b52337c622831123a117a660b8cb90dc20484028804b1b5a353424a8c48811b05fc0be904509c217a46998c1b197a1ee404691e88bd3138436f817f02fa41142ee836906ee1d7c37c82e711b61a6435b895d0bd201fc3dcc17d027a05340ac8c4f062604c22f4c5e90aa2151c29f854d0f6644bc81f887f0c3217345f68c510052481c0ac87b9220e034c3048c7309fe41224aecc0f196231b48f481590119236e2ee817d02fe198c2d985c11fc11f76027807a8f7f014420847a18c5e42aa051c0a319f633dc3d0873919d11e8667b80a319f6002c3df87a111b604e404480a30f4205f40bf8025036606d410a47c1882a04e23d0c7bf19ee028c67d800b0f4233040fb8bb90866100409c47a18f42009c09e8329174605d42f687dd18f2059c0b28bb918aa10cc027807f008e1cb48ec8c948f7f33dc0518cfb02fa1efc09883130f811efe63c80a319f633dc3df817d02fe0094466814318aa13843998d0691b7107c21688ad99e6221e2ee81408f7f31e467b80a319f6002c3df8cc10fbb1f74219803b17711f762f687a106f60da43968d0d0fba186434c87331a0e34442ed86df0ebe1be416f8251080a16ca3eec87f225e00ec5dc814d00fd1efe0fb87be8f831cb468647bf8f7e33bc3068cfb18f22ee40a6804d08661e8401380170a8e0dc40238045192a3154069915d0f6640fc81c81c105a6341c3968d0d0dbe0c443dc91390e3a18bc3bf47bf804e31e467d85eb084e44ac02d883f0f7600ec5dc814d00f11e862e68047192918ce0be817f1ee905062388408814705f40bf8141014600922f7c05102c201f2051ccf717e606cc64a8031036a05042f7800b0146107c8a2844719de2ee402886330f6201ea33ac6c90c4d028e2e980a28c6706d4660805d0bf205f47e490832256104463c84e502760bc479845ef82fa05fc8bf41ab8aa2151c2fd85ff0931061e2dc86688283002c5f9837b06d2011c12881408147028c3134141808a315401d8bb9004e33dc0ac8187028218042ff85fd198233bc68684e70921061e01d8bb90ba6107c1fe843919de47148c78d02828300ec5dc81410d92442a0a0ccf719e603a6217813881471b1c688400b8f42002c67f8bf3008a315401d8bb9008e) (ReplayFast.packedGroup 6 0x15841cb875a8a2b14540888c828faf108c85e47c78f8e279c0d089f88f8f069c0cc8a108f731094903411d99ae32246a18d251aba17e421290a8813f001c5dc87c7175601a408e836906f6027c12b804917a22e9c11f87b90fae12245d38bd1047e154429f8bc508f61a9c22e8b4c8faf1af45f047b9976a2ee45ea84dd8d3a0a3a04fc11d000e1f1c5d5806b178201a45da85f900ce2ebc5dc804906f60dc42e9809f0d321ee45ea827b04c613742fe8627083e2f242d5914922551ee6317811d0bf6027c34c85d3000e1f1c5d58067175e01a45da806b178200741bd83690a7e1ee410282510cc6189c20f888517ba1f5c1f847b980ce2ebc0348bb500d62f045de82f70f7218a23ebc775019a1a5a04fc11d000e1f1c5d5806b178201a45da8067175e2e9c5dc854706e20ddc2a687d704722ec41028bbd063a0bdc04f86b51792140c2748b88813f2ed45dc837b06e22f5413d8263013e2d5a3ebc11d000e1f1c5d58067175e01a45da806b17822ee402485470a9a0a3c5ea86b51792140c2748a8a851f098c8c685aa823b001c3e38bab00d62f040348bb50bf2019c5d78ba7177200745e6828f04c62f543eb8bc5084622145ee8603168a18bc89c8bd90b9604725a2c7d7178a2ee45d3855106f60da429f825717a211ec11f86448faf001c3e38bab00d22ed45dc8ba7051e098c2448bd4851f2eac0348bb9179a0a3c10c44dd975e2ed45e0854706e20ddc2a68bdd064e142c27682ff16a90a3e5d58069176a01240358bc10bf207543f48805168a2f443f3903923d22ec42ef8067175e00440bd828f045e072c1a782dd175a060c09f89ca851f2eac0348bb5009201ac5e085f903aa1fa44028067175e05ec14783cf09ba070c3eb89e7034e284490e8a0f09d22f223ebc329033206740d089cb13f20d244f6921d13de0abc3eb89f68f8f001c3e38bc100de2ebc5dc8071176a09841b880c106f609e456f4b45847e1a9414847c78f8e2f2256fc19314051f1e0038adf00da1f1c5da4adf8816151c2a68baf155b140c0c991b88f8f001c5dc85f9174e023c02491728d930534274849089bb05ec50f8a01033227a20d5ca6514d500be0178141940202760cb89e8800f002c00380a3013904862db80248147177401d844502810276003809d036a023204ec37b06e205fc04e80a304f6033a051c09d0016028c00381210d920da41bd825109ba06ac3e348038aa2151c29f854d17f208e488347c78aa2151c29f854d092a2fe48838d3f04721aa46a8808d0d6e25aa04ec36906f61b2412880070146200c04e87c7047223640464a739876098466947c799220984612409d8146200c1b8837b04f213741b486c904a2002c2a8817b0a8e29cc4ac89270472027464e8c91184a015424f80c70f8e1fb41fd8c911d7a32a2539c007011b05f40bf808c9007001c0be817f011a0dc41bd827901462fc45f2826111b913762a885470816126c205836906f61b241288121000e028c00584dd11b606ac401488994e627cc0508a20900705f40bf803b004a45440bf8ca90d52033c34388f68357002c00385d303561ad485244dd881615442a38bf117da1374602844707fa126226ec423235e1372400c551081642ca364c00702fa05fc0d9803900490b8e1bd837102fe033c24a827a837b05ec49c8925032e2422090c17d02fe41145fe800701460dec0be836902fe0944002823911b2023601d802480a7102c46d400782420b8c5e280071a6e014436480a317fa02340de85510a8e12644009157199607bc02980049003048400380a3011a06f400587b9883e0ff2364c17d02fe411455742e385c6116c051808d0242001c0de800b0aa20dec0be83690a8e05fc82282510d910b8e0be817f05c61ee48228bb08f73001c09085510a8e12641b4837b03760944051800b011a048400381bd0ba61ad42fd91950dbb0fe431343fd8ba61b72171c00b014602340908007037a174c171841f084a0ff46a386dd8d6a41ca1fec5510a8e43e2171c0a30242023400381bd05c62fe40be817f07fa41145f643fd80a2002c2e980a306f60da40dd802d04a201ec3d887b52106214423b8c0f0d6a46541fe8eb717e10b8e17186dd06d20dec0dd82510f7245942008b448f730da41bd81bb04a205f40bf8405221d1b760518121011a001c0de800b0aa20dec1b485470a7e15349068251220e014401485d3240e01ec65887b10d6a465484186dc88ef1a8c25842e385c61ec484180a3047208bc090800b011a001c0de85d308ee481c9068cb10d6a465436ec3fd1d6e32421fec5fb02fa05fc0da802507fa189a364d195093111de11c817d02fe411464e42e3814608e4090808d000e06f48ee8051009e331c0f78c9c837b30145e68d591a7e0144212802902fa05fc8228ca900a745bc3de400782420234051817d02fe001c0da8025004e014c6028bcd1ab206f46c286a3208a01146548c65047219946b6815900fe1ecc3da9039100a11dc1488d2104ba3734178830f062232146c684eb05c519962178d6c837b002c317808d00a605fc0be8007036a00941bd83690bba411412884050cca1adc6c8405380160fec21c8053027105be0ab82cb1579014e05181210016001c1b4837b02fe05f482282510d9206f40bf817d036a0094022904506d20ddc029800518ba08e40fc82e71a32)) (q (ReplayFast.packedGroup 6 0x2e9603f91e30d812d5e1b8800700d60dec038827900de00740058cc1185a33ec5f98c7919e617b4014843123f6478c68187b1225e18bc3028fc910fe44d468691391a0e172c30c86990d2e1dd46884b4d88e240ea554cccb04c230d2444c4b709351f0661c8cc08f7f0f943cb47a580de1402360c14517d509ce095816c82eb11d48654159a0fe272a090c17b219904760be817f024100c620f807a801704746ae800b0b5a3022005c11d1aba002c2228bd11ae205d46348159006232b40bf817d208a00a421b8d4300a2110c6c085eb083e01f43d88fc921061efc89584e51912019c0368c3f19ae3af47988cff05e207f40b9813482eb04746ae800b1ae2110c6c0873309c23662018c11d1aba002c2228bd10052110c6c08d7100621ccc6cc403196ae04746ae800b088a2f442218d810b9a10dc6a180510bd635c420f8ba502ea45743d887330e721cb48418d991a4a367c3df912b09ca47648c08cd68017002c09c8031187e01ac02f8272806304e400580311912018403782728063002c008811d1aba1b040188bd1005a00a46568c090bca328a018c00b00ca350c360810d023a35742a3854d0b5a30240418031195a080c6928d710a0646da360c00b009204746ae85ad1812023c0c987a501062f44360911f0f611e964e681491ae11b06005804900ee05346b8427384e6350a138c02923c6023c061c0c30f61045685381d0801704546c0811d1aba05f40bf87a5004a002c6b88271090a350c2138fe484e330fc0da8cd706f60dc43e0400b8d82002c3d281151b0205fc0be8025036a335c2f6811d1aba121c6a1805d04e2109c6b847c19b2a0a0c13588dc8f4b10143d2427182fe033c12e8271216e2aa466b47a580762f441bd86c106d205fc0be904504b2302408a8d8102f622242198d708dc3286c0508a488d8304746ae85ad808211cc865411f86f60da40bd817f016e02ec01f8252822b04746ae84fd023a3574604800b0b5a350c2438485187e3654047811f17a2012c0fa811519ad16b609c811f04e72f442148d70823f0dec1b4817b02fe081c106800704a600d405a411d8aa2151c25282730936047460485ad06f60da437086c1023e08346c0842d1ae11b0608f843b0271047e08e8c09008209cc61f85ad195a2e940ba8bd1005a012c5a687a5113e335c3e0807b23f6047c6ca86c11b011e9613987a4969b16b408e8c0906f60da4370489f82fa05fc0da807100491e962a38551094a126a3cfd0a115a509ce3d2879f19fe1294139806919ae350c252879f19fe09cc02f8bd1084a16b4656802d22ad09ce2a8854702fe033c13984988f4b0474604879f19fe19e40bf806b052e033a3cfc5ad023a30241bd8369050a1b86129867982f605fc02080b48b5b05f40bf90450cf216b466b86e11a861e9464480610f3e2f4467f8eb7107e1eec0fe807f02b634923d2c6e1094a15442a3849b023a302401f817b02fe1e9467f824901691e9602f8bd10b5a335c3708d430cf222146cf889f0f4a04e244fc14500fd1e962d68cd70dc2350c33c91d31b2a180c2fc80490f6244bc7e4908310fe075c20887a505e213946c090370d5218642e58d988f3f1b846a186790b5a335c0339063187d1b86037806b00ca2f440248c3f191219e42d68cd7023a302401f86e11b0217b48548d2503fa33fc130889f0d521fa43f68805225e0a4403d822f00563b1416e8c688dc3322461f8cd706f60dc41bb84390402081467f82791a4a0c7413082f716a519e63e0920d00ca350c21182071b0116b625285510a8e41e4906411d813616b461f8679023a335c03481e900151b1620f903a823b19e43cf8bd10b5a30fc252809b0d8a360408e82010015047602781cd00d6019c102811c8d8b1e7c33c85ad187e12942a8853f013611ec0be817f0c22411481d806b089519e63cf8bd1005216b45d28175195a2d346c084310b9a2eb466b804f0cf201ec37086c4975b32b43cf8bd1169a360421885ad187e026c0be817f036a01a400581f11a4a056c03f87b3207241a48ad8c68969b16b461f809b169a335c0fa8069000d2d365a6879f0f831f045e84b4d8f3e2f44027802900f61ec484181390f4b10e475b8d428f3f16b461f84a50aa214fc04d847b0a8e017c5a6800b04e61e7c24c45ad8b5a2f4406084a50aa214fc04d847b0a8e126c3cfc0650076023421d85b7081116b606084a50aa2026c2a385ad0f3e41bc003479f818212942a88547093e1e9469285ad0052026c3cf81e903ea478c6568d810f6640e433e90691b322d5e2708c688f4b07c42d6ccd70096023c04d81151b2a1e7c8f190a70b591e7e25285510a7e11ec21284311a8636042eb91df00221b0400545ad811e012c66b81151b2a1e7c64481ad0052478c3d987b12106030c75b82611a8633fc5ab81d7225216b46c087a501a631a425285510a7e026c23d85d7008a477a5abc25d00520bc417b82ff1a4a000c1058d8103fa32b45ab8699228e36923cfccd700961f048f187b121063adc6a18bad1f92075c178879e975b17b42fb8d811b3e2e9e21c8e528f8310bc6b8479f8f62420c0be8eb71a8601bc3e0813a822b09ac2f9900e818706b43e18fc903aa074406185ad022a1e7a5abc4310bda3e6a5a6c17f00be033a35fc4250d7d2c960cd8b248f8f172430c41ab82f61f1c0bd81aa968b) (ReplayFast.packedGroup 6 0x198431985c51a6e01d40bd854721f634ec0ae8593122e24cc4a7821103320d444d24117906a030a062c5ff0ba61ad420b862681870fec3e1808f00a6001c06180c50092007400580730ba62fe4014807b0f623f248e38069198e16ac6a3862f0d6a17ec33085c50d82045a1fdc7c3011e014c00380c3018a002c03985d323bd030e0248d37113e01bc03580c2818b116c003808f0f86002c039837b06e211dc062889f00d609e451a83fb24750316003804900a6023c039800b17f20ff4014807b0f6a2144062447788b6001c0248053011e01cc005843917f200a403d87b10f6a3f2442880c50bf617c40348067198e31fc6a8889922ce3532062c4771a8d014e03980c500a600a40158be718022abc1028bf709c21cdc60940c5801601cc3e180530cca00ac016840b0aa2151c062800518a232942708cb5093601440be815d0b2601fc3d887b72106217c2fa851f19721cdc27284e9193231cc03383130275031600587c302f605fc06240538f86002c2d3817500a6169c00580730ba618bc35a86e708f219823dec17f04ee01a406746e78f86169c005817b02fe02dc32f80b48c6717ec35a862f0b8618cc3608175022d1b0631783690a7e1b9c3ba83f08b4f001c0058073081604e42d385f100ce01a4028807b0f62420c0289157081a31d42748cce8be3001c00e85d30bf618bc2e286b50aa20dec2a383710be209e434b849b096e220c33045f18aa2151c0f790ad111246522d3c05100f61ec48418fc9011e01cc36087c1218e169c2f88c0f0f7a07bc40346c1800e01a436047c188161f0491d87cc8d83455c36041178aa2151c4438696811f200c00587c3011e33bc08b807319ee20e40038bf30052481c5708d031a1a17ec68888998aa2151c5d88887819a126a41cc00b0f8612c2401c00b0f8601cc332c443110d045e20f84251159023e047841f100601ac61687c3113e3304027807300160ff4681866504d61fa4892917b1d8e2fca047ccf7100601ac61687c3113e01bc63c8cc1009e06b40a6883517e601fc014808f0f66106c20b8a75141623a408b483580e645ec005480380e6002c8bd80068f87004402080068d832cec66d46bf8bf2418233ac5ff0ba619d2258c4792195077e020889e80e7077c03941e18d5225720efc00b02f605fc0208479016d06ae2a8817b0a8e14fc2a6817f220e03161278479017901ce00381ab00e601a40628bad03be2fc4663920719b5077e003807300d203140d58bad03be0784014802b17e62fe46078be71182172c2708c1283c317b4003804900f61ec47e490db03c2098c8638cee83c317b48638d4683bf001c0248cfb180a334c6c2802912c503160398489000e01cc03481ab03c2031469f8c0519a600a48ab40c5835601cc0f0800700ce012406287ed225e20f403d802917f22fac2f5912b180103160d58073018a078435f800b0c5e001c0338069009200741b4853f0d8217ac86390b7005220e42ee8bf317fa077c42886a90c062ec41f891cd09611b060d58073018a078435f800b000e019c0348cc718fe44d46a686031762354235fc00700ce01a4024825d0d7e34fc66386c121b51afe00380490d7e301466980290bf247e235fc007009201d435f86c121b63304354844b14f11b0600380490fda44bc03d807f00521b0235fcbfd199600a48c290da83c31afc6ac842b1a6d077e6028beb17e2305c2158884818b002c35b86b9035601d46a880c50052301421580c7889604e2062c007035601cc034800b0d6e35444018b5722ae334a039c1ab000e012400585510a8e07842ef80731a7e33bc6188bf9011e20d48f187b11f921f0c75e8cc700da31fc06280c704ba09946a3862f0c0e42ac0ef8bd10c5e01242a885470a9a450c24d8883177a198428584b722b1220e317801d06d214fc3738bb107e11b9e2a3837106ee1534373875f0ef920d62188d37083e2d32039c007009201cc21585eb106a01b490285eb08562f9485f8ba4906b10ac0038049100600a45f98be51fda2fc2401c5eb0856431a039c007009233ec6028c3b00522d5c03d87b11f9201cc642806d19a617e444c4073801633ec61d8c05000e2d5c41a8d850c5e0124014807b0f621f0c841808f03c2177c0d5801d00ea15441b485470a7e043444180731b1a181c855880304ba2ec41f88bbd17a31ae424d4bbd8c5e15442a386970cc2126c25b870f0e1a45640624bb18c5e1dd435b869690072d5c024802900f61ec43e18ec683c306ac0038049155e2eb403d87b32072078469f8cef100621cc64e41e1955e06ac5d68fb3000e01d410a81e100da0124557800b03562eb403d87b12106007467d8ca9180a30ec64287bd106a220c2e88d851b1a46ac6c44bad96ae34fc2198d3a96af10ac2148d6c900f30947f88cb08357001c03a807103560852332c5f30b5607541358c2c8357002c0d58271886e2d320d5c075000e01c410c8b570356201c3328d58835701ac0378071009206ac6028c851876334c539827083570124038806f00d6030c2a885470356127a061cc3519022ff46658ba50052023c13080c283570074005862f0bbe18142e2806b00de01c402486a9035630a46118be50bda00a403d87b1225e3f2443f91350c3231242e586df188906ae03780710a8e14fc5d287b11f923af463a8193028a27342ce83510355))) (q (q (ReplayFast.packedGroup 6 0x1a4265ac7051f3918c631884a29793006400880b8839307245e44cb188c6388c9204cada05a3eb2654c52309e11c8623a85b28b7f16fc2dc8720915720644554ca58c161c82651c229252532760ec8212993306dc0da827a9923115c0764c89a2121d5a642c58b0f01320e88482469903177c3314c7f8d1a1a4c2e24c798ad6410a63ac45915950b8617086e698e71c2478e4c6d9c9213ba634c6731b2d319624f849d08ae482a630d001182531762c6868308a212ec1494c5b8df6142a62ac395048a1d76884875c85fb0efc3fe82fc987f0f1c61f4c51878e1e249504c4f8f1e0faa137c67304dd312630b86b2988b182438e4c3f8f122eba170c2e116c530ee111829704a5194e093865297bb0edc5ee4c398f1e02fa61ac2130d8e0fba31ac64b0c6a1712618c8b11f7a1452616c061026102061798080985310542c48498984b00d40454c238bfa1c7260bc6170d61304e1df91ec84cf11342324081876e0be41338080981f3cf4748814b1be530267a88f4b180b180c8a1871c98030f0c1f54bfd878e0faa5fcc2a31f712fde7888f0d0d363c3a5f9c21b0426018c8754bf1815a09425f6c10f06091db6382876c97d70e2c3ac4be78e2e1e025f2c6fb0be12f862b6876697bb1c149324bd98c2e1d0a5eac6e90e792f062b683a517812f4637d84d8979b0ab42d64baf8d062eba553c58d154d2f2607f82e6978b19547584bc18dea1d9a5dec58d0d060a4a5dcc05f00ce05aa5dac415093913de34284bb09ed2ec62c48aa685fb0bf413646e38c7e087c12140b381661b8a5d7c58d0efd2eb62659110975703348994ba584f6203c90f4b9b83760b9a5abc10305cd041608482e681eb03d4082802489ef05ec2c684510ae613dc24c49638c4a0a7c4b14b1387620ecc5894b4d82060bb2115c37506ce0dec1154af983b60a0a570c7ab105d18d622b8634934b0ad401246e38ae6064233cc71513491546304872089ef1d3482b85530c121b8c27b87208a7f14fc2a8867908f52b2e7d68acb21a108ae7fb822b07012b2e01e80b8958743447d6803d21dd2abe0e1821495530f348124a798b6a16c43904a758dc61712539c58d0ef51a4634885c4934b1c3c2e245f58ade17d24b1c1d901120862229c22708a524ce1d380b304ad245e3fb8a7c8f930e8c3e446818c7a4a2a33fc67f0d021712473c589093d236e1df91e0916b0eec90a48ad8c7e4912061c5f90185002621180088f8f17b43e345ef885217ba44cc42915c122261c69246910f17ac8dd4883808a239a2e8c3bf246102162e8808490c70f2c57c428181060a0241cc3a11c5920d621991d4900f016c8a647c5809e1f123a4c05522a518b63a4862c90071d244314665852e19922f8c5810be114561dd85148963161425843fb8b0a0fea400c60317611f3602e87cc8fc30e7c94a47c98ade3f0a3e1c38b1fb11f067f590748f7b3e34393872f0e5a3ce2148c5df05211ed61cf8aca8dcf15d45cd46c1888e45f2038c0711fbd1afe0238ec48ceb0f1c74e87c90ef919961e6869103ba402a319d0d1173e02e22facfad21a202448144107820e06422f8c3c10edd16b61d281030dea0baa2d3c1d921e914562be8f2e8963114425c849e8927182427b841c88ef0e9c91144178f3a407a1fecc031802154a1fdc5650972166a17ecfbd0ee21db429682fd10350d661d1818c86af0a2c84343098f1e406a183c3c915850b8e13d827f0122479a149c293093d0b4e32f8eb0852743cc0358498852300fc12781ca83bf0c241ad830683830d641ab853482eb0a4c2c4844122fa15ac26584a0818b15ac22880ec818744ac8a487e0813f065c0cf89f8810b0b4c0e0400980ba0022034c4710cc1014e033813a8093002c0298085013e01a4024917b178101260628049100101a60428053018a027c005806908960b6a034c053010a03145e28bcd17721aa40248bab013e002c0bd817f00d2227c5da82611d7a1fa423c8805017a08bc14840698082027a024c053010a027c00580c3002205d40298085018601ac5e08bc900ce2ebc0348bb50bf201245dc800b178a10848e9914d110a2f5441f8bdd0fde180c3e6825d17622f82061c053010a2f2404f90f304ba03145e280c3176a0b8c5e084210355030e06287bd0185031602980850b5a027a061c08500a6027c2a8854703be1262047c351042102161fd800b010a12c40034085810a002c1bd854706e21534061800700ca018c02f806104f2140c04783fd082e33ec6778c7919ee031424944178186001c1b8806306f6017c13c83fd011e01942a3854d00c2140c0058a73018a105c041918a882f31d41308c22818b028c0628423085a34ea1fec0650a8e15340308503146a28e450180830a2a2742047c0c3000e002c1fe8065011d0fee0088035000d06ae02e86be822f017445a40c5955233ca047c5510a8e017c25140738cb202da029c00b00e6014c20f83fd011e200c46d408f80e6002c2a88547022e001c03580c5011d045e029841f01870b6c005408f893e014c20f800b0cea01ca029c00b00e61f0c33285510a8e045c24c8117001601cc06180530c0206d43e185d30c5e1ad423c85c50c661982029c053022e030c3e1800b011e06ec0d5408f822e014c663804f011e030c3e1800b00e6174c64e802d00f61ec47e485ab1a8e18bc35a85fb08f2) (ReplayFast.packedGroup 6 0x1e143c780c513e627fc4fd89f70a321c0c30b8f6f22823d9a839c32b07ad41be30e86d6a0d30ce4418465b8cb61bcc3b34f3f878247b2722c747043e43842e84d0787820652651c70309e9258e1a489628faf015c3eb45ef805a17ba575c3b915d502161a48d06806700cc04240cb8196328a6cec37b009218dc1b4825695ff0e5457f4c998b023672171cc9905c5208e1c588229c630eec9444dd187423cfa15ec17d057919260da86489aeb0dc46e84d159a2a38c472282631c6d34566ba8d151dad41861ca8758a0874724173503f8af215ec50b50318a8a153c24f50278b12140a812c06f0839407630685c4a037010420448e788b2239a31ac7c9013d089e2e282270c690e961d28766a01f15e491e44a3a2f2128a00fc01f002a02e27efc1b31fbd40362ba87669fe315142a784989fdb0e648614feb8ab2156c4fe409f8b1e027a4ecc51913b13f96267813a93b3146c4ec4fe18ab6155c4fa46f1856e1bc207ac0f51f593f5e1318fd69fbf06dc1294fdb8c6e0122324c60d0c91386e11d82391c35315662a8a009fb315e44384fd78be6465a7e1ce831e760bfc76f4fb38e123a3a04fc09f139a3e6e0d289e6813f027c0cd89ca9f1b1ea43a04f4f942e067c4f24ab18b6a2ac237bc4e30dee10227a4c34f02063eaa592c1b316493c463e48a649d87102400b85c49bcf16dc2e08668830f16c40c34d718f921e2453246f18de23b0a592c1b504212bc67a98f670856379a56acad5164a2bc256ac1a1034e2b52387c3cb0e1e35c2774ca0d0142279a5c7cb8f13e206944eb4a6594ca3b760d381a113cd384626580ed08fa140a4d2c3a302f63fdc4d283809aeb09941308ee89a2b09ac7884d0d94020a1c5014cef9c2209047524c55a48228525f8cbf1033e06a45044bf1939a06844eb4b998a361d02595c643072a2e62575c57f02360652559c4a9189120c61da883123d916a62d4924e903f0ed41d98b2a8d1f2bac16b4689995220ca33ccb0b032e2aca2d4cd0d0fe1169650889f9032e277a293cbed055e36a440843f18a4e163474e868f0d12407c5268a91147619e452e832f142205e433c8a5d076e293415788f3078e1df437d8e9d0cda1d342d2817b073a0fc4549874507221bac2d4835113be2fb440888b31b521e9c83a8a27043a18dc1518d748b532a4c52686eb07d23d3c15190ff19de289a2d2ca1111e61bec4fc85a5144e2fc4144821f071e05e41db82af0e8a207c2d4881303260c125f8ca93073e345233cc8f3149a0f1c3be83450cf22fc44fc8edd0b4a28441c78a27077a087c14487e115261d14375856110ce18fc67788b918aa1fdc11a86e299df1bac31f8f4f0bb63d22293c527068a0d446774f758ba23d46800868099df2a545268a5d13be0eec3828a110be243745f645278a4e0fba600d0010eb5149e151829d152a29345138a3b071a0efc10f8a1102f21604293834525122972293ca95142205e41518a27053a28ec10f83bf152229341c687470a4e2974157882511962f72293c28505460a745268a110a4e0e7c6004527952a28ec1df8a910ce6289c549863f19de149c9534f39855e36a21f8c57507e13cbe1e38ac497fb185c09c45e38bc61be25f8c39d17f90c5e6c485c480a73cbc0294189838a2fc207cc0ad01f2062206dc31701b53cbe00f801b019d29d653a8552857f084c10880890c4d036e06d86e5057d3c76066827c9dbb05dc0bc8ad696ff2dfc920418b8ae603e40c54d078246341a763c8310a29367e7eb90869b333e5c3a04cfb823633ea562c34b158933be6778d991e9102ce1d380b299ef0e9c6cf41078ade0e9c0568106846b0e3411a82cd058633da3abc63f0ead3b161358edc9d6f0e1416b4e97821a21a2724c63f0f85062e057818a9c5b15bc0764e23979230926f9c609211537461b980c49b5b0d4492c4da9843e0e343d34da58aba20ca3abc6eb0ead2fb6157832d17d9367e07e80b29b2b0f0c1a283ea85931fcc3d382c90485149e31f839511663654293875a9b3340343178d369b2b087c1ca87450fe61e9c16186e285a70ea416940b1838a02c26c8c3a907013636128862f0bbe19826c4c021003a033a2d2c39b0b49361619683049b030edc74b4d759fee0e0412986e5038e1712688c58d0b8a19e43478780816302c41284b7fa00248aa5b6cb7f1a222db25bfc339065e2dfa6b8c2bb063d0b5615782d49ac30a5c0ec8d5d8792402a6acc43f01150af63a782bd0701354600f8015016d35362b690189a8f1e548ff4d43882a112a33dc74b0ada132c33d85029a7f0e443404d3b836606d41094cff86be0ab467f4d378b621a5a699c11319f534ae2f681d69a4b185c39e4d21853a0f1491b4be787962f9a68ec3c3068a0fa268cc5ff0b8934562b683f099d31ba46744d1186662d9a686cfbd0ba1169e13d834906ea169a683c2b90b4d340e26784cd057d306e77e8c1b1df1229645b833b114933fe18f81cd04d933ee1dd870b21be145267bc825117a1d5a60dc5db183533ce2c6812b0e2e414a677c6731e9533a60dd82d499cb40048f64cdf8bb2095266dc12b19af16248294cd389961bec2824143855e230c462880b10261ea416b830502861cfa667c5b10df1332e2b08cc7a13248aa660c5d50df132f60108017016d32e63c2901e86130f1415083088d2304ec0b5468b8d16)) (q (ReplayFast.packedGroup 6 0x17246628c7d226a3f2443d86fb0bda1b0c30c84970d3634a20ffc05b03fe2d441008b538e6235ba5a8c72f03fd10463a8874b08211f2e69e8d77092f18148544411849632020ffc05b04020de41b9831d00721d3c3a681ff082231145ef4411882242fc6714411a15218246c78c8d22e2052c3f6912f00fe10cc6bd41ffa15200e424b805b04020de41b9831d0e9a179c0ff8cd5176e31dc6648ce308561f2c3d89083230610423e5c14b085601fa0ffc03900b608040ff86031b1e2f7c6468d4f085645c40a587cb0fd907fe02d820106f20dcc18e81ff0c1d2c9e2a2854b0a0522166b7842b1795016e1bc8373063a00e42a2854b043207b485485e70c3a17ec2ff850b00b61c646dc405b892e0dcc1bc831d110a016c579c37d06e609ec3a68cf11992352417c82631139016e1be837304f61d3402d8c7719ba0bec276889d171619cc5c4405b8e9a431417c87ed107a016c645889d04c631ea44ecb550e062d62442c37d06e609ec1bc831d19da331463e8d171a520bfc2768b268e330dac1b9874b0e9a0f9c3cb46c3998a31f468b88851a6107b63a7874d184500e63a783730e9a0de40f682030e320c7401c8c4506f20dcc18e81ff8a8a1d342a585030e3d00e63618b53040600e40ff47eb913a1faa0ffcb5d214234f201cc1ed04061c643618b53083e07fc01c85450a96019428290d5083a16c41b9841f06d60f9c579848706d614f420484db0962434456b4b2784c62d52579c36b06e60f9c1be837304f60de418e8af3085a334467c8d1f1af635dc1ea82f904c62d42579cd670e5e346a56bca65142229ac0cc89f895472e3c5518ad7033a065c5794ad7964e068c56b4b3d9a6a1cbc6dc471984062d4c20f87191ca61b0c84e871916a6107c1018e5321421b0a38cc6c316a6080c0ff81ed0e320de41b9831f083e0df41b585e516ba345c6788cc91a9e34f417c842d1a72028c26d83e71a8a095c5fd83d5047e2cf25aec42721391c66854871919e2109c67c47198b62180c845837d06e609ec20f836b084e108c6688d1f1aae35dc13180a309b641fc1f3825718060f5411f8b2e8d872d4c10181ff03da081c3a68d2319aa33f48538d4100ba17e436182f105f2363c85486031b0e16ac3f6883d11161c7a361c36b0a8a0dcc29e874b0e9a1c641f38d930f2e1e645ae86c30b392d7667e8cd506fa0dcc13d8d8704c6431a38cccd506fa0dcc1bc831f21521c64301827b1b0e33f41318d2306d60dcc1f383d516ba144c6b750a783fe081c67e81ed19aa080c86190a719aa348c64382f706f20dcc18e837d2196125413d90c6a19733546918c8705ee0de41b9831d06fa4332861c20703da33541018d2316a6107c0ff837d06e60de47298d8f063e0be486190cb219b09e4863ccfd1a460dac1b990c6a197430c10381ed19aa080c6918b53083e394c6c782f906f20dcc18f81ff19fa0df41b5849504f6431e1f383d516a1430e0ff820719fa07b466a90a784c6429c6c350bf8c1242a285ec089027142ce3978d4ea1631ba431b8754a15b167439150799a621cbc3968d1e96a7080c0ff820716a633f4676873919f11a7e34f8cf10c0a34125a9c20303da081c83c8d2319aa2d4c6a090ad231235ba856c20703da080c83c8b531a8242b40d58cd4a15b081c6c78b531a8207b466a874f0e9a098c6c3862905e2400a854c7510e9e06cc2f285c496a7081c0f6820303fe2d4a853c261092a30f25a9ccd51a461d441be854f0e9e0dfc2a283730a7a0de40d985e5087637cc2e28d8f063e181417c827b1b0e098c5a950798ea2153c1bf85450a7a06cc83c85e51be6429a83cd0790ea21d3c0d985e50b8a180c853d09d21431ce43968d30a13b347c84bc72f1af541e683c908b9a2e1ce469e5079a0f234a439c8d76a0f3474c83c507f9ae6028c6ab5079998a410639c8cd09aab0e7c6aa4e09847638227f5c5e11a65104e2098a970c862a0a209c6410c7e2a1202dc05b09da104a7f0c45120813b762fc90b09b8737640a48dc29d63230c4598b449ad30e740c747c1870a0a3431f87c09aab1e443b14d338ac63f023f2c5dd0cc21d443f24beb855e34ca33ac39f0f220fb232dc4bd20d50d0e159834323e119568428bea8b230a8c1cd91ce8a7f0a341eb44b794ca156c4688feb1fc215541cf865b096e27fc3c292a90ec61bbc2c68674896f156c25b870513de1bec2c88cdb013d12de2ad86550ab63fac7f086dd13f60e7c29f8555118a1ea425b89f30a32185c39d86e908e21d9a36ec39f0f1e2f122c8c55b13ee1c0c32a855b1fd61b744f48fe10a7e12ec4fd84b713e6185c381850f073e16442908555118a231c3d487ab0e761d0437483290ece18dc46d86b313d60a1486146dd8ab63f8429f84bb13f612dc4f986170e06143c7f585710dd21cec4508fbd0cab17c44f3453f8b22156c7f5874b1fc23b744f8853f13d20b4c2b887850f1e27fc4fd83f913e6146430b8d551ece03148a089f70e063dba29fc55b1fc23fac76e89f10b221d2c290822f0a7e18dc32a89fb1ad2031436e89f70a1e19544fd83f913e6185c7b34d699ad201243c289ff053a236c4f546dd8ab63f847f5822f0a7e3b744f885910e96155406289f70a1e19541cf865b1ee21e144ff87031ede17f436e453f9fd6156c76e89f1073e16443a58fe10aaa3ac43b3853f07f2) (q (ReplayFast.packedGroup 6 0x2f2a072cbc7085a2f2a033c05b00ce0394215804f1d7d03960338fc910f6016c2f6800903fa1d3c3a580e501ea42a42f287510a9e0dfc2a2853d0366045c2e58d4b1af237cc3968db281cb1d3c3a580f503fe03940f3843719e107fe1388d4b0e6634f20f3c0e5083e10dc0f38d4481cb17941be836b0a7a152c26d84e304ae039208bc11708621864354869e822f1d442a7837f0a8a14f469c8d651be6424a033c04f00b600240fe8067086610ac08b413799ea3af42d58d631a72125461b411799f216ac3e540698e9e1d2c07a406780b600240fe87510a9e1d3c1bf85450a7a1d2c0d985e500ce01a46f98d0f0e4e03d46844069809e33c408b8d0922da01a208bc73319f101a62708c57106a33e2033c04f00b617b400485ab00d204dc6b186a900ce0b7c16e8dab18de172c01581ff0c31019e02785ab1d7a310c2f285ed03ae0bc43a8854f06fe151429e874d0366045c6d78df31a920a3c8ee807f18220a446cb87c710f6420c76e81131916019c124428f8f62420c8c18edc822f013c2d5874f0e961c9c08b4249809e0a440488d97208a1f1c06a887f18de44bc3d1413780d2016c75e90a90bda013c0eb80090e9e1d2c301824922da477409b828f03ce1c9c17284910522178c60a44918e9e1d2c2f18d9a85cb17943a8874b05be070c6cd8c1508f219a2147c05b0012013c4408248826f013c8ee82f11896359c60c86a900f601fc015813d18e20b7414880030f8e21ec8418edd09ca044c6468067026d092685486030c0a1d3c3a58d4f0e4e03d46a54069809e16ac02d8ebd215201a443d887f225e47741248605051e1224619428f80b6013c44080688493179460890c1235a3522034c04f0b5642a42f2805b001208140fe80390ea21d3c3a581e700d2180c6cb84711aee19a43998aaf022f178c6d5406983ce013c2d58ebd215217943a8874b0492181408b80030d7201a2124d0a90c1e09c46cb41e78d4a1f1a08bc72721521d3c3a5860f0912311c07ac2df0bc5039616e86be80b70394004820500722f3c66a804f03fa33f43a7874d00b6356c07a81171b0e12546a0862922ae0bc4014802b2006301c6338d8f01220bfc40e8c86822f1d2c3a685f304c616ac35191970fd20f3c42884b50b1e1e646c940f5801208140fe8cfd00722f3c66a80e500b6153c2a29031092e126a02dc04f00b6350424284871b0e30f42f985ab0fda2cb489781e680b7474c831805b1b0d0396004820500722f3c07281171a8103968548009040a335401c8bcf03fa33f407a86050d7e361c16e8c67005605440724201822e2f3a07ac22f2152013c67e86051b0e03d4603824f09ba360a07ad0a90c0a361c117804f19fa0df41b5809b04ae0a3c13886a31ab5016e2448c3c801342a4284800904023354027803904320b9402d874d0bce16c430e86090c0635046c384910e3e0bc40eb87ed225e03d460380291a8201ec08bc4291add03d66c38d41007e09240e580f5187a045c20f842509b6356a07ac249007e0dac29e81b300ce024407a9100892313946b781610852124408b8027005200ac61e8c0718ce092444191008c3b002410082e50bb32d4c6c742018a120b942a2837306f2152c0d982010bb21044854861d0bfa187c2fd831f0d8614041b583730e9a1c641f486cd170e2e0c397c7031b711b363a6833317261c146dc46c386f20dcc18f81b30bb210442a2854b0d86353c2808af28d8710a438c8d7e8b93419c76e450980120b9401c81b3179e08042ec8411178642a45db85f900ba2eec1be83730e9a0de42fe85fb063e2f7c13d8bd7218a0be413187ed113a20f4445446f8bf201743a7874d0e3611bc38e44118ea21d3c68c40098072184410c82e50822142400481578e721cd46bc400989c241040ab842b00a2102c854861100721b342259155085600ac3618c6318be0b6c8c48c6b18e21724301800918dd1b360ab842b2152011c366802b0d86318c1248473231243bc6388c210c06045c637415782c2055c63146cd8856461a361c02900562fa2284c2e500721ce45e544118bca00e417287510a9e0dfc2a2853d036610445e18df30e5e2f7a208c0390c22086428486c31a8a10443668d528d87142417280390c2208642f287510a9e0dfc2a2853d036637cc36184110d9a2cf2361c72f0005142617285090a8a17940d9853d0ea2153c1bf8df30e5e42846bd450985ca00e430882190a123324361887f225e34f4219919a8d871f1c2198d3c8a1342a434c84110a12351434d8d490c0642ca284d0a90bca1d442a7837f0a8a14f40d98df30c0a1cbc6d7869b00050b9601c8bbf198a42a42848d170bfe181410c8d231a520b9485485ff1a461b0c43f912f1a3e10cc8b546c3a15217fc6918b510d85142685485091a46080430e87191a6914268548039177e331402786110856086428488810d871f1c69384110d9a34d2284c6990822349c34d8d290c0641e2172c6990d36104469341ff809e142202dc05b03fe331463e86c31a6200e45df82011a461d3c3a586c91a5a0b940e185e28d931ccc68f42e58a8a06cc29e87510a9e0dfc2f28df31a2e0b9462c802b0d92347a361c03903fe2efc662804f18fa016c1008d23226a1fb489786c316a21c9c69682e518b200ac85146c380b608040ff8d2300722efc1258d270d862d462198d1e8d87) (ReplayFast.packedGroup 6 0x1d2c1a08cc104ad0bd60048c97005a013c67c85450a96141463d81ed029a0bc45ce807c85cb188420842498476092216fc5d705e9074e02c875106fa15141b9853d0e961d3410581d30d7a17ec3ca869704f212242ce41d380b21d343a585450a9e1d3c24c86d10f2a1e5c34f834b198214f42a585d7216a10220dfc009196608ec6cb40c38ba61b1c3ca86630cc2094423a859c80b3074c0df8d9300b2354c061820f17c610a46bf41d3837e364c06182df037e364c0e987510e9e1d341728db10bf6175c2e289b109ca1d3c3a686cc85cb06fc6c980591aa6030c10591d31a250b7e0fc8ce683a706fc6c980591aa6030c0048cbf03f2083c6738be31dba00b441f87bb0fb906fe6bf81d300b2354c6bf842701861d341388ce708de16c40df871f05e20c4c17285c8837f01646a982df1b6235fc2138009197e17344608d130bd6030c2728edd041206fc0168be285bf01646a98d7f0e9e15143a6854b05be339c7d481d31afd0b7e0e98427168506fe0048cbf0ea21d2c41b883d207221fc4398509045e1a6434d86631b4d03ae215813880b335fc02c80eb0bfe06fa0e9c72d1b7106fe0df8db881d701646dc80eb037f1cb46c940eb80b236e406187510e9e15142a585d721761714761841d07f614140758ac10976083c6b5842f17c503ae3a689b1135a1c1428d89930256244202cc13900b2364c6bf86090ea21d3c0758be3085e35ac2eb910b09763b0a075c0c30d9201667298c8f018635fc0758be303ee339c2f68059027210b46b584850146121c6d88da7189a18ac34d826b1da103ae7298c8f018635fc0048cbf005a01340a6843300fa1ec47e48271022e339c1788d2a8187030c69a80eb03da36e43988d7e818703ac06181b5037e354c2eb8046837f030c0da87510e9e06fc6c986010bae17120dfc40b01861d3c2a283730e9a0de42a581bf1f520c820dfc0c306362cf2061c2f11a6a002465f80c317c60dcc1bc8ce7063e0c747298d531e621fb489785ef1afd030e69a837d0a8a0dcc1bc854b186e344c061805f00c601940308c4d04f2339c6a98c8f063a098417b87491b72142c2768b548187030c67381fb01d70b7c6bf40c39afe34d461b80eb191e074c6a9887901861f9c81c81be83a70dcc1bc81cd063a045c0e680090a8a152c2828fdd042503ae6bf8d3501d6394c2d540eb9a6a30dc6898d7f03a61f9c81c81cd06d60dcc1f4837d1aa617dc0758db104f6098c0df83d516b506fe0048cbf0842109c6b58d9309fa028c60e81bf1b4d1d26004874f0e9a308c5f945f79afe34d42d5c7311b7103ae301846f0c0610842138d6b01d6364a0e9c7510e9a074c6a985f900ba1f343a485ab218a09746268db11b72180c34b8699091235ac21090b883a7394c6dc85f703a61d246d88495189930de69a820d186e364a621c03700c2058c045471b8b621c6a61bc7391afd2d0e301846e96170f1c6424b0986ea0d9c1734a9d953a2d0c571819916152b7600a9120954b1c3c3454a9d953a066c0d08adc953b2b3c0d38b08834b2a7456781a515492a760cd819f153930ce25686c30ba12e2e1e18b8a98430cfc7bb4c198af21742608ce3b1d8a3c8a601c3c50532402a600cbdf1c712fa67d18ef304c63c925efcedb04d63c825e2c39b1ff52e5e361923497270aa468e4b8f8f0a3a725c5c33f24052e261df8e44970720cc28791a696bb090411c8f0a96b3190446d4b538012001411d8cf4913b0df444e4b51a0024902596c3471d452bce6009296955f0e6c809489d8012094a445c00906fa0dac14c8252910f0a643054883873a0f9a440c38b0d0120d66b88bae903b20cc28d91a68fd30cfc1f547cb8f921be23e3c39d246d1efe38280028c6715d41d58b97178a195c31947a38f1e195c95447a1847206123cfc0e122d106461d581908dab0e6436a47358d0218f445c884b08c51cbe3818fff0be11c661c5922c8dab0acc19f82ea8d9b1c6c39746c9841e364a361d0590b291ae634b8c688d3f1594947461d897a4392186c30d1e0118667828ea104823832307c34d1fd9182e1e2908e8c0b0e6c91945e58472387a2f1c58b0aa5177e65a8eee835f06bc0d887a68b9715849138b44861b3c542768e7886170c3418541d385f2098c0e945a580a200b43cf45098b9a186226ec39d24a112d61ca863f0ab21d6a24dc4a715a9125e1f783e7073e1e52248c5cd110d11c63178d370cc10c462b38d5485cb13a464742df9a6a1ce46c942dd8a8a14f485642918e961d34147c6d50f7d09c63a7874d0c160c4438e42578e523422124c04f09b907fe7d881e683df1d2c3a6879483cf027c2d2418797e2277c535819d1421055e8488bc7085634e2034c42d08423502033c5df0f41016e0ab86c91a59011e3a8874f2039002600481ef008e07ac69190a90c161762023c0092152182c0238739212d011e00490a90c1607ac83c40398e9e1d34305871a8013019c004805b007233242a281b30bca14f43a8854f06fe37cc67180690e4e338201cc0470072019c5db800903fa330c02d8205081601440c3844b199a1aa48b1418780ce016c01c8bb719a2061c0158c5309c21ccc670418780ce002402d81fd198600e45db8cd1215208143a7874b01c633642388733030e338455785e2822f1d3c3a68c4480cf00e4004806700b601a407acbdb0e66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbe16682cb1b161384633402786d614f401781631f5a009a017cd2306e60de464381f3063a335417b8a42804f319c0048cab06fa0dac01d80a300f6360c2398c0704b2060c1208ada800301643a5874d018600040178027051e35040728bcf0a8a1d342a580f5022e04f40b38169190e140c63380d303ee33541a488af0e3e363a08bc05f229d03d661e8d4101ca2f3c2a2854b01ea059c6438aad1add03d667e8c3d01ca2f3c0048cab06fa0dac1b981f719aa09e413080f500c230946038251188103d661e8adf190d009e00080590e961d34147802f0186000402c80e5179e121c61e84851b0e0df41b9874d19fa095c13d802719aa03d414a8a411462045c3828d8e81eb33f42f985c7180d03963a5874d01ca0a3c67e40e5850a03941388d8f04ae35046b78009195600b444c40e580ea074a017c0c30012039414281e1005e01d410a402f826e030c07281e103a60164000848503c203943a785450e96152c03282dd052200bc0b38505083a03d42d881a5069a1be20d2c059000203940f081a4805f0a141be8373090a09ec01742dd80b2000408b834501e90696142837d06e6121413d853d0a960a44017816909c500be032828500120df41b5853d0e961d34612825121a2069416e87970d9606fc01742dd8f26284c4fd819713c106961be828506d60024128874b0e9a1e540d286cb037d06960d2867915c50a56032834918490a4635086a50146365a09bc0590002039414281390492078409b82dd084e35ec02c8001026e04e407281e1050a092416e842701861d34148871f164e22140308167229d0a4602c8001026e04e407281e1050a092416e842705ca1294061828506fa0dcc13d8427110a334414a8d7704c60a42172c74f0a8a1d342a582e51af50b763a785450e9a152c5e18d4f05ba0b9680190d3213d0b7616e8cc9050a0df42a283730e9a152c13d8d4904c60a4438f82e51556059c28142e58a3a34f2148c34506922cbc555819d160904de09c813705221cb469e42dd8012327c3a5823b047235145fd86cb0e410a460728001094a109c14882958012329c11d907e852303941428249084e0004393854f06d6151429e854b1af2178427084db1f5a318c17783fc83c30394142800103ee095c0f08139026f04dc5e141e18002039414281e104af09c41be854506e6152c03890331b9a0c3c28241e1827210cc2158d3c826f109c5e540e580020164072813682af10cc09c4137827203d467c874b084e1cb43998cf11a1e342408b833f21f903d63a5874d14f61c8a072c0590522000609c80c30002039467e8d5b1ade10bc1048bce81cb000402c80e519ea10b467c40e587ca0b72071c0e5086210cc6ab402784ca009c61540018002153c2a2907d00b2000401d808b0a8a14f41a890ac80f714f42a5911a804f153c2a2853d0a9609849074001850a09240618059001201ec07a81370002001482d8cab195e2ecc64f805101c6009c8b14001850a00243a681e102ae2d2c10a825710fa21ec81c908310e600040168ac91785095e12b8d5f1a721a942f5850884af1aa424885090e0209c46a741e19ab6360c5e78d410b9e10942d24137850a09243a8874b0bba198c35b8ff081eb0a1412480090ea21d2c07a85dd05b6198c34c86b7026e00145d98c9f17de1ee465941378472301c5d4895d17f503d6142800901ea0a5409b8caf1b0607846a24137852a06fc020800904761a9c6558c9f00a2458a03dc0c300b2002412b807b052a04dc655823b1b050a560048bb304762f4a09bc28500b2030c12b807b03ae03d65a98d5e80f7102c142800900f603d40028bc7005a04dc43940f580f60a1412482570d5203d424a86d7145103d603d828504920bd407a81d3850a002410a40f5a0621d443a790ab0bc203d203dc1d304ae00246558d5b1b062f3c35385cf005a2b4c3ef87e3100a21448978295079e01ec22d84b30b1e1c8a03dc041050a09241b584090b6e01ec61e806b012217d405e407b801232ac016804b00f610bc6b741d384ae0a14124854f0a7a11ec0df81d31ab6360c3228c0683a7095c0df853d0a9e11ec14282490012074c17a8bd31752117417289650bc2011c10a42f588622882172c1bf144210c407a41bf80120b940df8cae85cb08ec11c8c0c83a7102c1428009000a2f1c5ff91e9026f1f6c7e48137199a06d402385e103a504de027813684af0a1412480090ea21d3c3a585dd0cc619a43248214849300241be836b04a20b6c44e41d39aca1c9c0e941d7886204e20e9cd6704e23332061c1f9018506fe11f8bee818701643a8837d06e61d2c3a681d30bfe06fc06186d1221506fe2ff84950d7a1a5c3cb829d04f1030e004875106fa0dac2a283730a7a1d2c3a6820f0416030c13d825303ae09245eb8d771ac6365c0df842f0d4e25841728b488493002417a8257194e33445e582491ae50bd60048005199a357c11d82630d3a0bd212bc0090d46095c5db8bb317a6098c11d82f5966225641724257801210bc12b8cd9195e098c2f9804f23ee120a12bc2570bae104212bc00912c225e411d82631925075e105820f00121d3467c8cc319ea325c6828bbb1a0217cc027842f005a18ac2e791fb185e01ac7ee82f51ca6343c12b81d70e521c1468489b10baa10420ebc1ad03ae26545c387e70dfa21da12bc20b0e9e) (ReplayFast.packedGroup 6 0x379a14ac6eb072a000414a864307f2261214ac6eb0eb622c47de8eef068a260a148c74b036632dc6848239047630546cd84791bcd0a3e2db85c30e961be43a685bd08de270c1a2871d13321c146d941bd800e0dac1f680b51f7216dc003874b0b821e4c0008663037a0fe414741bd8b6e170c3a586f908ba366a05acfb90b6e170c003874b0df217044b682bb1a1236d405a87930cc625ac6cd863d0d4e259425c8d64816b3ee42db85c3000e1d2c37c82bb12da1d344b88db50002256c4b487950ab215e431288331a7622c41a28fbd1dde257a047c34b1a7500be147896d12d618f44b24007800e06dc0dc839f0595001e2db85c3005e023c0de88d9000e0e641ce83e105221be400b81b3004202d431b8017003a0a54168863f08ea083c36d844501150b4649a819712a50a461a881bc800f06f404785b7002e06dc00e85c3037200841c0854d02f6001c05e834b05221be426f42cb89060e02148c017004605a408541bd811e16f42db83e7037a34ec852839912b625b41ce89251a7606d40db81b907de413c3c486bd12d23fbc4b8827b116215e44ac8fbd077e48d43b782d112bd06f60de83e6851f0a3c4e2864113710a3e321863f136906f60178399073a170c69d8cc1051d02d605a81bc851f005c0d98021016a11740dec1bd048208fc75541bd9c1608ec709408f805e06f414883ef073a0e642db80170046170c0d9808f20da1be414782bb052a0b2c72b823b1cb90b2e165823b02a2373a165c1511bad0a3e0d98f271da60a3c7344291837a0fb2147c23b052106f601781b703720b2c1c082cb07ce05ec00b801d00463ee4047834520da06f409890771206246c147890f121a24143c48ccb123d0b2e1f08b24805f01247fb8399073a0e0c01785b7002e008c2e181b3004202d446888df11b20d4483688cd0df211740738e011caa08e472d402f802e00841f780b511a223ec5a288bb0f5a158446c88df0b8216dc2e181b31a7600bc660849108ba0b2a248ceb31df208e470a42cb9e363b3c16587a0811f06d40d9808e8907005c00e802102f602d4003447b836e06e41cd8fdf1fb60e0223ac98d0dd62712237c98b0dd6270222ec8fb0dd6237a0afc45d02aa05740af8dbc88bb11746ec81531b7d11760ad81511cbd05260a4845d028a0544726445d829236fc09f8dc6829305540ae81491b7510ae0ad81451d050ff62b4865a87d3159488e43738b8216dc7d883a70cc23f7a1a0d03d09450c860da81b920a90bee00b8021016a0b4c65e42f591c60bbe0cc88d085cb161425e859a85c7098c3b942dd82f61d2c1d58ff6859b16dc2e182cd0e961f2a166c17b0b6e005c0db801d037200844d28381075643fa15dc95b0dd625b214ac90d0dd6246a148c95b1212039c492427182f609c2147c9190c7e246a138c3c3073a3fda12cc2af1b09019e1e4822304fe05ec1d3838105720aec03380a7015a0092108c087038a084212bc6850f01092637a84fa842f2a543828a5c8403104c5118a290c7a28aa0fac00906fa227412886b705c507b608d832f0e120ee47e941e1820634ca0e9c65f126506fe1c29068834b1a542334183878a0a747dc405b80b61df20b7c7130e1a17120a5c415204d019e11182791fea019c12841378b0e1e2c1e3877c81eb1a5455440e58996445a069c5870ace1df402d877e81871bac19c8654814b15a493e407b85f60bdc76d40779cfa0be47374069884612bc84d8ac880b7180c82f901880b3012c0148076804f160c4464001800201ec000805b004e01a4106805880fb01f40528b350c7a2cda052c6430c7e2dd203ecb77167219045bd4059804e000402c80090e9e0dac3a5837900fa02945ed407d97961cdc5df4059804e01a400081f50012016465381390012324c64d837d06e60de42178429000a327c24384850bae01f42088c27050632cc18f8cbb04d60be44ba405980b204e203ec37306f2394c18e81ec80b3009c034800103ea00243a7836b0e960de402c807d014b13841738cc080fb00b403e8d1f1af234f433e805102b6029203ec02d0852352c68b8cc90cfa058402780a480b3009c03480590da62b02034c02700b200041b9836b07ce151429e874b0e9a1e5c39186d10b39011e00481bf192e2fd41208d00805f1b1c33140278002009c0048cab1a4633f41b5837307ce0f54017804704760b6c6c1404799fa0f541248a1e805f33f40048cab06fa0dac60382510472287a013c0090002009c10b8139179e00bc03481b5008e348c643814b009a0024655802d0bc2362c052867c805f348c0178e530bb100be0048cab179e00b46918d4100a201a4017813d00fa1ecc81c867d1b1601ee004874f06d61d2c1bc84e10bc20b9c37c402f80d200bc5e7406984023502017c0091956348c1b58379005e13841748d8b059a2af40b08d6e805f00246558d2306d60de4173816f18cd009e013802f00764202017c00900020dac1bc9043001232ac0008d23005e009c00081f3190e348c1b98379063a335417b81471571009e00080271ab600246558d2306d615141b9853d06f201ec0b182e718ce35bc2ce82cb0b262dcc0348e531b1e07cc66a831f05f22d9a03dc5450002009c6ad80091956348c1b5853d06f235bc2ce816d0b2613841748d8b059a2932013c00906d60de403d9043004d01ee0048cab1a46)) (q (ReplayFast.packedGroup 6 0x3192113c67f044d0aee1c6875685230a34724426187963442115c33518e507d61ca86e283930ee45f64191869e0722098c37d0455034e2c5805b873e0f1c3c2805b171d02de3c180d280e70a1446c8073011f02dc1384073811e23640da81b7050a0644039836307360e9c908813080e7005c011828500e623740fa91fe80e701cc128c8e3119a067446a4073850a40ac0db81b304a2005c01080731fbd07d61e281f50575064604788d9050a0dcc05a88dd06e60bfa098c19112ed023e04788d8816f0ea4164408f811e238c0478261016e0a4409888f3034e40ac4684291a4da0642130c3ed11c502de0478285016e09c41b980b4816f023c14781b503660a1405a83a70ad23f7c7d686c711c623540ce8d3b042a05a446640b585ea06444a1408f836e06cc142839b1fbe094414886570cb20a1431b8049089209740da8017004202dc23788fb11fe23ac470855d08ea362446a8261016a1ad494b88c31166023c22e875488eb1e4c4799235118622cc3e4883311bd11be142927885230e6c1428fdf0c6e0124224827106e623ec4688b4511623ef493c88f7052223fa130c285016a392c1308ef0889306dc0dc874d078e0e021f6c28b11ed0d863a58d9085ff06d400b81b703660aec1cd860b1116094423c8f1885f70f341c041bd869e06f2177c5c10b7a0f1c86742e3855e33ea148cbdd11c109c614888e304e20642148c27111a22354148819b11e50a46138879105f60a443da863711aa0e7c468874b0b7a06dc2e181b9244a23fc17788cd1f0e238438e87051b6e0e041e282e311b90bbe0cb88d485c70ef447b85810ce61abc16ec4a50b4509c647b874b0b8216f42e182dd05c609c41e383c511c223fc46e86970ce60bbc47987910e3a3e92177c8d51f5e067c46642e391c623541d5819d031a2332168cfb111d50b2e19582af1d6d0b2632b8fde81cf06d40db80e685770f1414c847a852b15242458500852306dc0d982850522011c1d48250852306dc0d9839f04a2001a147c8d511e6068447140e7879a039a137c3ad1fed09a6260911484cb028455b4263895204e2118c5bd0b863aec5c88bae837b06e40d98b56832306440cc88d4832b161c429419185de2482098c8cd035223ca08cc5170e121cfa073c68504f502f62ba8190808f238c46c828d11ed001e00383c7008e23fa03dc34d16ad011e023834b017901de073807b00ee39d203dc2ff00f63b52073ceff00f639f205ec1b3000e0d8c02381b905ce0ba437480bd075a023c30881190212040c07386250262254c4828921128e1c1419a851d250104c62c087050ede230c46288b30f521cf419a891b1212240c1ca8fce81cf001c02385b7164a023c1e283c70b8216f400e802101cd04665928047011e001c1e283c70b8216f42db801d00424964073c6970c4e110422480cf093902f6023800707860d8c0dc81b312820d2c1738109020624a40cb890e808f001c1e188e1017a1d4c0238007078a0f0c1e385bd0b6e170c38e86f90232039c4b9832f0e0a3d341ed8fa681cf04642db85c3017a1d4c07386f9008e001c2e183c7078616f438e81b50e0a3e9c5f483db0d7a34ea073c0e7017a1d4c0238007078a0f0c1e385c10b7a16dc2e186970e3a1be4098897113020a244e341318b8216dc3a98663026225644be863f0f7d04c60da870517d1039e05e8753008e001c1e183c70b7a16dc2e1871d0df23c940da8ed9003a008c17f82f91cf63bf41a88130817b011c00383c507860f1c1d6801d004602f449c8953127a255c4a0893b043e0abc1c681950262241419681bd0e0a08c440482d701c2039c5b1892084631d1c7de880f10360c0c29682e2837b0f0c4a0832d078e255c3a382af075a16f42e1871d0e0a342c73e881b027e09a205ec0bd0233001c1e388fe817b011c00383c5023206f44ac80bd12fd06f608c800707860eb4470874702f2237c46c88cd0e0a149a08cc007078623842e18007078e0f0c2de871d02f216040de83c5003a00840678747075a0f3c0da88df11b21c1419782af1b52230c4088bdd0ee60c14181866d02323f5c60041bd800e0f144bf81958b7a16dc0da81b306a2496415f40bd87860f144ba8973055e0eb4485810f065a02f44088b22817b0f0c1e28975065a0abc1c6880b05ae03840738b63124d02d63368c1104ca098c71940478dd2001c1e183c7075a0d8c2de85b7036a06cc22e8311008e25c44ad893912be25a43829235118a15b4409876317da1e3c1ed82bf1211011e374845d000e0d8c5f0845d0b86001c1e383c30b7a1c7431b86e906c649341e383c3078a1ba41888047075a17042de81b50f1e0f6c3bc80b5132226744e3895713020e34157832f051205e42bd821f1dfe3b5477d8ceb06c209ac17f87d9032902d63a38579016a266c4c1894112ea0a242e8838d02f2087c16488c2816b15e40d98705246a231c3ff80bd065e34bc05a40bd836a25cc4c6821f05122f7c13740b58e0a0e341978e311dfe08c475a40479386253c4cc897b13160e340bc8581043e38c2003c0170042001c3a5836b1f7202d40de83e700020a3c1488295008e0fe405e92a51236067c4a94295800e1d2c15d80008523001c7dc85b70b861d2c37c80b50e9a0a443758991000e3ee42db85c30e961be405a836b037a0a441f3828f0ab215e414a42bb87f2) (ReplayFast.packedGroup 6 0x267c4d18513080d10d62898138880f1d1c1fb83f307ea15f4381885887bb070447842698836022a0e0c5830c3a0fcc34f82690ad2167c2ce84a5080e14d43c98139038226ec4db86170f924a944c3891306761bac28e8743086a209c45441c190ca026c3c58793073a12941fb83f511fa1d142ae8461108a070422f847b12a107061fa855d08c2212c42488410c3a04e41fb83f30e6a070430b84350a7e160448042698d3e09a42de840f0c3a23b446984770a820f7447e45bd880e117c2d184c111f1117e3c9878b1391101e20788e484d3101c1348aed11f109a62078269134d101e2c1869f080e103c2de845f11c914d62b387910b3d117e46b87470d3e18741fb83f50b0214d442588ed0a82117c31b863d0f6a23f22dec17702f2248a203c5550b3e103c20387911256157c4d04407880e24dc2af89ba881f1a7c20788ec8b6f159495645ab8b06414a2d2c45101da05fc0be85a50252106c8fe45a5880a00822a3c0010aa5103e20788f90982439224dc51309351516289851d1229150e2b492168a5b1e1c936447b82f21604430440f91ae05e423d8581081e23f40ce852d1f5e233a207c3f707ea103a23dc54508f6169446b8543033a24722a1c5470b4a151423d88d70a86185c1d98b85131e0ce4815896f0c820a3418b8ae10d6516969128900892318dc37484908a8f187409c447b87ea11ea2a2c61d04c5150e29688d68a8312a4474453f8a3a063448343dd87ea0f72296c19911a502de1e680b68a47444c2d184c78ace1e5a23dc38b0aba11ea24dc3f707e61c0c8f6857d18d911ee31e92270d0111de47280251201117620a919d185111260848d32882302a405780650041103e2ae863d1045101e2b0855d125d0f7e31e8b4487bb18f42e543d187a2405c4628f3e87b70e6485743d98972199a11bc3c9046d0f4629185210e0613ba1d1c6b1117e4a5a1b9c333066a0cbc55d406b80d63f721b8c5670ecd0d2e70d847a8643126c09c4307852e0c1a18bc3870a7d0bbe2ac90992469063e27584e71cfd042e010810b014e063a164c3a721a10a3e1b68ff884e3161425c840e84df39fc74384e71d05016e3178630800f001c02d40d3800e034a0b7c00702dd02de00380b680cf001c0334261800e2a92006c007001909460038410844f001c1134231800e29d20dec00704c106de0038c7e836b001c34541b3800e0b22080c0070cfd039e0038baa816b001c325408d800e0232047c00702010206003902880e7001c23b4047800e44e2017c00720c9009600387648047001c2e24021800e009200eca6713ea06645064017898e168a003c0b5008e00bc05a801d000e2da4815808101ce005c0108d89037202e2003c007010216f42db81b50b8606cc13882bf0f3a06f41a48022803b3ebc2db85c3037a1be45d682310b6e170c0de86f9000e02042de81b503660afc1a4801d051d00be05a8007005e01cc936828e80e700bc05a800700e6094404081b50366084c36880071f5e438c3cc4073816a001c2db85c3008e3ebc1a783490f32008e37c801d8ad216dc00e802316d203f45d684e3027615040b5859d0112136a023c00704a100be05a800704e21e5c2db85c1010202d41b982710cc6001c0238f1f005e0fec1474047810202d41b98047000f16dc0408007011e170c1b981b706961be4117807304de1174793426f8b6e170c37c8081000e0f6c137845d1a1106de040800707363f7c0da81b3186902d604081b7036602d400382ef0736094c23c8cbc85df02040db81b3234a001a168c3710a8e1dfa166c3952482190c893426f82f60e9c7fb41b98d062a9a082cfa11e7d02061d18081020a238c1ec83df05dd04161d18407050a04141d988d4820b23dc1e780b50f920b42040c3a311ee101c1428081059a06e40d980b5020a02d40bd88e30b6e170c46f86f908ba0b4419c8d2d04dd0b4646f88fb0a5a0a442ae82d111b10b361d188f7080e23ec04088e3050a17042db8017036e0074010836306d60c5c33188d9055618fc05a89a511be0b3447083af0f850b3646f88e311f60c843e183d1059a11747a2431781020e9c05a4081874602041f183dd05df23dc20388fb0b8216f42db829d0546237433188d90c7e002c2248ff70d7223fa040c3a311ee101c47d87450b8216f42db81b50b86150c1cc83eb05de0f0c1e383c511c223fc46a831711ba19cc0bc8ef11c963d2c0408395054623622a1c3a311ee101c47d85c10b6e0a8c33188d90c7e16dc2e186f908ba3e7a1d1c2a907460a7c46e43a3880e02d447183b111f60e2c14285b70b862354147819d0ad223347ea88df0df214b419c855d210e23ac4148bad24d63ef44778f3f11fd06f61d181bc8a5b23ec46f845d0a4f0ce438c440784e21e3413882a9051d071e0e38c3a823b440c203811c8a17076c78e45098e0647b428b8d9889f7116488144df8b0a3f82259c4cd1fc112be3218cb08947156437590851065125619d86eb1bfa0aea248c3ab2019120e070818488f72d7470744758afa328a14ac54305290dce047837288df0cb45f541f5851207d2172c56305c9095e1e6825688a70f0c61043ed8b02341a098c36f02610df61b5889c8483193422940098012325a11ac2410469050e1978142810309ac040435b8e8a2bfa17fc35b19fd0bf63a382fc85eb162433d42c98b12))) (q (q (ReplayFast.packedGroup 6 0x17c233dca15103a273233cc9db033e2832334c9d30ccf067c5024663824a03bc0b6465fa54a19361d3818d17e1192e1c88f511831192638290df246919165848ef705d918c60568020862b0c543728ca48c4f1a1c313462b80c204ea17ec673043e0bf4458462780e60a5c285462186660d5a307c621053e170432840f9874e03e2305d109114d180e05790148bef1e243fa45f58532183a2efc3cd106916be3a790468383070443b4527838216ba292c1c110e90fa628e82dd8c2e1d02149c4510cda0a4a140c2a30bdd02e602080b921de43da13fc33b094509963758526821f283c08782650bbe09fc1518265021e0b7454492251f0e1e445478a5b0e3e0a0438283fb13ee289453f80bb0142389a16ec265021e283c0cd85f48503043c7d78265821e283c13f8285151a0a04547826505ba29a40d0819907662a244fb8b850a5a3ec45258a8b242629fa16ec265054609fa132ca8d05022a3c0878a0f144a099453481a103320ecc54489f7170a14b42fb8a4a84cb2a3408792a5144a0a045478a0f04fe27dc0cd8a890a4a1e2c33682dd151649ac35d826485bb09fc14282dd112d0a06087828120560fa451245f785222a2a1f4c10f0502283c2fb8a6903422a245c28a4b078209fc14283e88bef0a04952810e8bab19cc93a4281941e09fc4fb819914d20a0454585d514b648ac46188b310ce180a2eac2811516043c50789f7033229a413f83470baa0f8c2fb8a251d4628e494d88c311663fbc73683f7149517de50789f7033229a413f85d507c6043c1408a8b10ce22c47de929b1ff628e22eaca0f13ee066453483c305022a2c087827f2542292c7f788b11f7a0a7494d8a388503283c4fb819914d2066c544827f0f260a9c2d18a2513ee09fc36784c504cb29fc05d8264821f283c4ee819d032e067c53489f715124a8c5478281151a1e442ea810f14b517563c885ce8503283c4ee8281151616040cf8a89033a29a40cb89f710ca026c13f85d5149617dc301c2a3144917de1c8827f0c7e16a414e8a388bab283c4ee81970ba9173e1ce8d948503067c544819713ee06748d48a6884ff283c14085cf04fe177e53481990be917563e489f68503173c2fb902b0baa2a342e785f705022a3c13f8a690a5a2a2c50783b3170a292c1488a248b87157432a4281941e2a342e785d50bee2e1452586eb04fe29a419c83b50b86289414085de8b87173c81585f6850316040bc8a8d0b9e17542fb8b8514961bac13f8a6906720ed41c58a250502296c9158e311186232c40587af11120f5a140ca25151a173c2ea85f7170a292c13f8a69076a0a041f4c7c30c86170a140ca2502f209fc5348a8d0b9e17542fb8b8514960ce41da828714720d241e4808503b20a0453f835b24820ab4458831f1f7a2f92140c349170a13142d186bf04260a0436380af07d117de13f8a6913ee066450745cf84fe29a44ee819d141d09fe2ea827f0f160fbc1a885d504fe173c2fb427f84fe4a942ea8603151a1e4433a83c314b62a3c50789dd021f04d4087871f226d180e13f92a5151e09fc5078581078227743018a4b07221bac2f78a5b1dde1c140a146038f9209fe2ea89f704fe1e441f78a0f032e0d444ee427f93ee2a3c5468561072e17dc13f8a4b073246d47db834d14b60db45078b5f245509fe50785d51fde22c47de87d519964a5c52d866d0786473c1a3836506ce413c64c8a8b01824a6c13f8a388bef27dc4ee8197141d175654485d50bed177e3e08a8a8bab2a242ea92a50bbd17562ea89f68bef29a40d08a0e8beb3ebc4fb45ef87861f1a2f6c5750f45177e4ee819f141d176680092348bab066c50745cf873a404a2e5c4ad182d172645982ba8b8f1e2c80f45c584460a5c0e944dd8f261372084c1091e8d170e34f8a7e852b0a5407643f78dd20d0a0e0c3f70382066c46b45a58ad616922e0c087010a020c01042cb9fce0b2a057c0a9015e00822dec41b204d151604d845d8ade0b2201ac09102d62ee401a8020880f1dbc3b886fb0cda11721fbc8d303820fdc20388ce8a7f15bc7e044ef813635a224dc70508bf0724409845e892b03141fc800088f715d40034477867648e2207d241050e367a003c58d000d101e95288d7034223921fbc19f11ad0fce381847a87bb15b400341c191ea103c47281c11202158c94241c18382187423b840707ba0e741f989ab254a1f2448a854513120cec1fb89bf0dd6177c4cb83c31b2a0d143c98883137a0a8c30b849512cd0fde2de886487e711dc1ee84070c3a4a943e4853f0272144c1fb83f30e06126c27783c110aa241c49f88a106764a7229fc8650c3a14fc2dec2db0f6914fe4d7853f12a90f761ee81c10c3a24b449889230a7f0f0424d4477881e11dc4a2447b86761cfa23bc1c1081e268c2be83f707e618744cf85130e0613bc80b845f918a17c2203c1c10afa16044a643f58b0a14d21eec177081e11ec1ee845f128a0fcc207861d133e144c1e843dd88f60f740bb83f308ee144c20383f507a2252a1fac61d08f60fd42de853e88ef187423d83f507ba26a42de89ae87eb15f40bb874707ee0fd42b084768b7b1e441fd45418c2e1cea29fc47b02ee18741f989af12aa144c1e8840688f707041ee869f13650f760bb855f07ba1d1c30e83f707ea15f423bc4071042144c4618f3f1291117e0e0840f0c3a) (ReplayFast.packedGroup 6 0xb2237ec6fd1e9d1de62ab884d1086499a3b8c8b90fee13bc45346fd8af2067c280807705922804319c4ab16b1140633e8bf10a021e3c2c78771013e048431986fd20211dc65f885010f1e067c04f8f4f0a8a1b9c3748749140e0cd465a92348e931e3c1cf8b928a031dc404f807713c63d3c1df89cd0af22fc41ce89cf248222c47de92970be219b437d858902f6132c2b787490a0a14045618acb000240f44734771833e01dc7a78545207e28545008c55077e1dc22ecc9d50bb2273a3b8c8711162129c7de87708ed715e4361876a8ee31d2409c46bd877e1d1c79c40978ada1af434d80968c37040430d40d38aea034a3b2c2a90bdd1d5e54d924114591b6631e86411569186e30d86d88e9312fc20347018aea1c022f4c5e913d51cd64ff80a114591abe25589e0844b01143574099844a0262324c3bb0c911ad61d386b487b70f0c1ed44b38e9e12ca183c223060d1ca614c8fec868316241a047238b12384211ac74504690d6e19c835a82330cd408c4721884a2cea38ec3a90cae1d9a116c3b1076a0ecc58b4097812e08b2389c077144517662ec92408e1b15d41d58701a0222b2c37ec0950d79103e0508a1e83970e2c20740bd8af22e5a021c9e313ca273c7ec89da807f072c021803f01791b960bd8e2c823f012408f8d9c8dc71c1451846db940a2a8450a46d78bfe1402367c7bd1efd1b361e187e88d371d44648465d85460e6c93c42bd824a052a10cc3c30b5d06d61a882188163088c32e80b103ba1a6c07340ab844602c4111865d03b606d415e80aa80cf0a6444381e300cd047e31b811e8d93023c0b946bd8e9615b407645e38e9a178a35dc5d319bd1ae62c58be68d6f16d480246b5a1da0d82322c03b0c8a022a357d05d09c21d9a322c06100ca47f22d2c5890b49070e0e186448d370af401146978b62470a345c17d206919fe6e282548cf715642ab8acc8a9f153c6148000813300841b0809884d3052c1349026849315b4124465f81ca2762225c6090bfa112a326c4cb0a0201bc829464b838630ea302c58b04ad126622884bb093115c601d905c88370e2c1c489fc8157106c055802085f71d3411182fa86e712ac533412f8ae20dcc302412d825e04b4010463183860a947da4605867a0ce455c457186e62afc19d8b648a8b146c4e645378a7214da29fd0fd0a7d127690d8bac8837106c0104455820212720a6cf3d1d1205346ed441b844a11520c4c223052e0e9c0c44125825204921b0c0a70c610b663438d6084bf0ae41b040b580ca356203bc58f016a079c56b807704230f1c81140778b1e02d456b839b03ce3fec05a80770336163c0f38ad705b227f410889ed069a097a108c077033602d416c89fd13fe0f042bd858f15ae0e6c0f3859105460d4492c89ef13f648d438282af065e23143248813021a0c0c0e68211083622d43088617043202244f9441b8dd215c42b681710ece1774044840885b301dc0cd80b513fe163c56b82d913da0a8c2c78ad703ce0d3425b839b239e3edc4f7836d06de48d446188b3038620e48588fb485b301dc0cd80b513d627fc25b858f03ce2b5c16c89fb21324a6a16cc39b054e473c133c2ef13dd01de2c780b515ae079c1a8858f016a2b5c03b83c7204101de2c780b515ae079c1cd8ffb0b1e02d40f38ad706a2163c05a8ad703ce279c1338a1500ee281412fc2a31f7247d41b6836f1ba101de50b82d91426280c60c88c5102619cc1df903f02ee0e3c2c882a3140e1c1471882af065e0c14181810d039a097c03b830b980a3bea133ca170b1e2b5c0f389e707360a8c13342d9873618141538a1704ce033450a4267a39e281c91a88c31166192c0f2ce6d069a3edc37491f281af19b437d8b0a819b1e3c8fa40b582f60e9c7d88267044640ac5f883c523fe3a8c194867901ae067c05a81e5019a278a0f2c55717e205ec2c787530f2a1d342b787c9070245a433482ad0c9902d606b819f20563ec433c855704ce2fc475183c504460e9c0bd841b0bda1f247a789e30cd20bbc41989d5116216bc7de92970cda300c18581e5016a222a06bd02b1f6219e41338bf11d460f1411183a702f6035c16484ab019a15143e48a0481af40ac7d886790aae099c5f88ea304460e9c0bd841b0bda1f2481f8f4f142a19a433d864b094a129c09c84150d0e3fc41858c02819b1d2c5b18b9f06c2035c16c810b03b60334443464d81c249ea325ca0505de281a20dc58b04ae1c3438980b5038e089a092c1250041099e3e4865f0cfa3ec433c864d0cd2106c13384ab0593284c0cf89e084cf3ec433c855704ce2d8c8088e35014e40fc7a783bf0592067c4f08c190b122324426859513b2105404091fd021a04bc4ea82af065e1922164ca13139a306428d86c284cf3ec433c855702f6192c7a7874d0b1615140cf89e313c220cc31e88b91096132c2b782c90aa6026c13345458aae2854509867b106618f429588b910961514232464b8cfe067c4f1864b13c119fe50a864b142519f6501819f13a1106e32f864d0c0a3d3c81f85ed0cd23ec433c8557074e19f425284a702720efc33f819f13c6132c2b790ed020e106c08591688cff28544199001080d19f63268605207e17b432f86691f6219e42ab83a70cf6067c4f184cb0ade43b408391690216279420dc557106622c47de82ef0b122754097841b18b6)) (q (ReplayFast.packedGroup 6 0x2d3c9528ae486b319f41d083588e93129c05e47298ab212d425691a687434a9438e43598cfa0e840d081a706b22b421d0cb1103360e8238eca03033627aa361c6c31e7d149e0bd849487bb0e6c1ee43a18f922b9a125c5bb199d070e3f78526817f02fc08183a1069e092c0e144f182261c2427844038512100a377c70914c5092e37a8bc104962d322a7c7c9153d128e4fd89fd13d2128c60c410193f627f425a89e8818b12ec06281010a9d1bb628787030ed5100e2bc86730c822d1a080c4b308060402163c2d701c205ca121c5610e8a0e340508243248222c445d881b0f5a0b1a1dbc2af076e36a48eb46898dd61cfc45088a310aa22cc34442438c8602846419240846b1d7412140d1843e18fc3a286ed058608d406846ed8e8a49dc1628c890485005600a80110275195e6f48af1084e3772292c0450811089e32b856d0a4a1c7437982268a4b15b4377871c844f089c080906e826715b4099423d8a4a226c37640f3857203cc11e47018fd61bb2185c30b1dfd1b960bc85811c611b661c9929e81a30a240684575a21a231a16ec51305b901e620f8078807f0eac2ba9255007d04ce40587a7043a04ca337c7031f3a304a316c6fb19b5186e1da8ec686570abc1958cfa8bc70bfc40d42d586560b52288c09b168104ce1d4813286af0ce418b40ff86720d5a078c0f101fe0082110c44f0cde18e4110862c82b3277c2888158882b12f420a45118a2249a44ed85110bc6278430d85631ce2445432d8791027200044f1863d0ac627344e583df116222e47de87ab0be22acc37d82850b56009c024903c8bc7276c28891151ce21e447a38865007a4a8c2b4865b00021b94240846b08fe119c4f085e313c9144657689db13c20fd430d86d913c6043c4e689cb0a223cfa36cc3f50c36278c08787c90aba27344e986798dd60e44082461b8ac64a144f245e3939a178c4f145a18ace1e442d04415882a439c88945f7878212a65a891ec82b312a44ef854302b117663219241122e22e22a0c3b104c912a64ef85d913ae276c30d89e302b216142b484a90f2e167a254c9e10c7a05643e9838b0d0222e43d583a7015a187409c84a9156619b414285f721da039c55444619e7e1c0c28988c50f521502226c44d08c1186e0ac8569074e3eb438084bd044912a625486170d55176633c89e113b6275c4e6861b0ea61b640ac83b30f86176236dc67315e519e64ed89df0cf2278c4f089d70db6186c1da8159202215a41d58acb012a1d2c4e786410e0212f409c8ab311223ef48f6870d8dca043a380d0e302b11b6e0ac83ab13a202dc4f2467993b605644f190110cf2026c4e689d70b0227844e78641070e16a233cd22513c918c65fc836f0c61191e382832f0c8e0abc8df449f80d6127a334c34524dd197e2b184e28c9f0d9c1148aca8c8f0e3c718461b851a273a12fc2230792097a2fbc9d10516275a2f1c58113a23dd41c885d98f92274a14ac74d0d721c5c14a4545860e06240734407897a101a288d00107bd13be650886880cf019c33c44a3a00212d213fc51104fd0f761518d1c866318a413642a182261c2412c4253873e15b495487630c9e191c377861b005d077e19881de848b0a2c54b413384a633a43b3406797e20a84033824508f6034c033810f0aee14440cf8c3f02650f6e0898111140d0d762c683dc85431f24122c19f1f3504ce2ab82c90cd2285425591a71a7d024e19d8a4480cf06a4033819f1411019e7a7809f0542034c087819f0a22019c069810f033e04cc8088575073a2b2c049809b0e9614440bd8a13140212ac3208779119222a43fc8515140e0f6c12286688267404400f8bc901a6043c3c7851102661d247488113140d019e3a580d3021e17b45cf8b63073a15e42ab8a13095616544368fbd0a2a30645038a030786088c033868b01cd0a86069810f033e14442bc8a1506ba315450088b110e23ef425585151426281c2518669236a0a84609867c89470aa4251435d8aae067c50a85110af20d742ca84ab14260a9c25187c90cd1128e288846f140e0f0c44183290e06128a1aec86d1f7a1454503886f116621b47de86db18261ca45014245871a1c0c8f6886b06762e641ae86a1048909fe381827e824314546098b0e81a719e4021c0430a8a2732021c58f008604845f880d303cd048627780430bb2163c20b80430a8a163c03b8121013e0e74265856f1ad22b2c04a85e280872fc402185450b1e0e7c03b81210e02027a021c5d90a8a01dc4e786af13c23d3c4f18043096a22c47de85f10df6197a2ecc54509de01dc5f8809f05420c243c389e31e9e17bc2ec454580ee13bc386858b033e2fc404f8a010bee034c20985451426315425587708e1b1e74164819f00ee2804255809f02f640fc2a288710e1a28523cec09f00ee13bc0cf8bf1061240fc2a28a01142a0e7443884a5094e282c3438bb5082a439c56141e393ce0284500410b8d16042a040c1e301011e1e2c585f68e530cfc394477d895621c2277c4ef0cf114066fe883289df2fc4280809f01a601dc33e877d139e278c10f83950c8630fc1648289096a22e43fb84ef04891df60cf8a010a8a28541ca8643187e1df4164477f956604e23bec4ef09561de43fc924e8ee322ec27787788a0319e433e85011e9d1bf610f82890ee212d2280c5790dfa140403b89cf0c66) (q (ReplayFast.packedGroup 6 0x16541688a17018a0bbc0878a07182621ac1e191cf140619b41b3926281af02e46d680c381724a94190838d2112120c06b835101121f8408284b5116e20340618a0309320fe477440c386a21f8408286eb1ff60a741f7925f0186281a06bc0b9254a422409c83510fc2041431f84b50dd6101445b88b9021e1ea43d580d6890702e495283210b1e0d4450b848314060f1414e84968907422410f8c190ce60efc46288c7202e1ffc3d5828904da172c09c808902e204341ac8a070256043c287862908e910162bb848286b70d7405c40d78a32035a190c0b9254a010c07742d5833627a2163c57b0a1e1b0a12bc351203e3fec14e925f018627ba0e5c9e713f627f42bd8728820b28540cd89fc81f703ec677823f1c1103ee76485e51e1d03be502819b13d9035e30b84ad0e76035c35540c3865e0abc16340b98186287c06180ef14ca299c2a78a6f0172164c07e8ffd013612ba05cc0ef0186299c2a78a6f248222ec3218a650086163c07e8ffd01361de425284ab148a29b437580b90f323e247c78ab10bb61be205cc58d0d0602e2061c0fb034210140828043140a0ce42a78a1518aa072c45888b7117a280c7de880f101a1ebc2a080c3140e0c8437d8717201e285a061c3390396280c3758557070e0ebc15782ef03720b54148835b142e08e450985330b16095c59586fb0b26030a2a0c10d0256281c1d782ef10d20a4450b86fb0c0a284a27bc12b1fa10b2e16581b8820b043c0d0854f080a155c53280fd020a010c7fe809b142a28142ec86eb0a1e0ce45018bd10ca9101607781a1141906e61d79072820b043c53280ef0342285c7d78a0d076a12a450a40ef81de287c07dc1a1140103be532804301f603bc22884bb09ee29141c68faf14de15640628b69021e1bac0828a71177a10140dc44f7941203be07d8a65008606845028faf142a15640778d0d0a82280a077c1a10d0e0a7c28580ef015e021427b8a0705de285a077c18b2262032c077802081f729942a88a6d0a9e29bc07d8555146503ee2a885df14da153c53784b511623ef431f8559008629141c68a65031615cc0bd860b0b4a063424a836306ce043c2b580fb010a29c428a8a548ad715ac057460b8cda1a545798a708bbf154450445a5831615cc89890d1019603bc1b18367004215ae0738af88aab2df424c45518342284c0218a0514ca153c50a84b511721fdc5b4809b1159153e7d78a64880b15ac07d840501cd048e01080f3824603ca293c1290b79128e0f688ab094514467c688948a1b27fc4fd89e913ea18cc4f544b38e6a2a1a251c32f0e120b72241c50d0e510dfe6308aa08487087c0bb824286b30cbc157864886430d24955426784ce27f2021c635008615547ea84b685a3129c50640438f92010c53241a793fe069c53840438c6a1f241688a0106420b041ac8c511426060c02185770b490d66168832106b240fc1a68399055249e47db836d140e285c77788c3020622cc25182ea86b30b4416083210306010c287903f1426154450043218f920c841688a1518720b44509834d0fc240fc2d682ad13ce285c0c1817707262e241ac432194020b460cd819f0342177c2a787c90bbe149c259858f153a0dfc0cd81a115ee15ec1608483008613942878f4905a22b54190887086ff06840cd8af715ea12d445d884d0af614442ca8f4906fd177e31a852709661f24628819b13f627f44f481830af60b0402185a58a1e15467a487290271149e3e48a650f9218d41cc84b303360b041a6818306b2010c1de817913fe27f44f4874723da0e5410f88c30f4e0414156920089671f24259852714c903ee0be84cf01f5149e3f0834d0c6912ce3e48a650c6a12cc5b0819b0af627fc2878f3f119221342ca8c3913f614462568f49027112ce124810e89471ba47369061159d1286020921a8907163c2ef8416880710947ac43eb8c3e188c01143cb8d5e276a1d0cbf707421a743508f7a87433e143528f7c859b1bec940427382363eca123c5b50b621c92080c3990d9903ee3a6858d0941010e0878f1107420f2c08082470732116c021834d18a2066c03b82cd01f64a94081827313fa27a45bf89ee81f70ef40bc89ff145a03ec5a0821f0136128a166c45b00860d3492c424788b6010c628834d0aae0e641d0807718720fac50a8a170e8a0efc4f38177072e280462a821f0142091c45d41018966066c1de845b008601dc08092a513f627a420189fe820301dc1de817908b6010c1a68399078e1f847db828507d604044f489fd1162087c3a2839510360b3415681bb16ad091e3d68483048d12ce22d8043069a01dc1f58a1309661f8450a89e707be22e450087f70db112ce50984ab207e28045ac8a16848f091c92044a395361d5c3a28247872a190c12343eb88b64a9402143cb9e220e841e5863503360fac06292a513e90fae0cd84b307d627d45b084a287d747940cd807704920faa259c19b069a1f8433e84a395062a144fa87130a2212621f5c4a313fd0f2e78883cb141a03141a683990b1e19f412487951aea0faa1e5c3cb013d126610f82890c1612d21e5c52701a5091e45888b910361fdc1568b9b048d0dfe28c8aee85a31a0c41a8d710b1a0b4424c877b079612cc2a840c58b1203141bf85a48ebb15642ad8ad88db718fc1ca86da8cfb1d342d243a18cfa0d6458681a10336) (ReplayFast.packedGroup 6 0x4a94021839114da40ac5b48ba3143e026c10f87fb057502c601c92a514d5010e05c80bf017a02c4021852d153606fc143902b145502fe05e878d016102f601c8faf152502c605880b99f5e28fa058c0431f5e027c5b48a97070a03fc41587f3013640ac515924f0d3e104a04fc0391525010e952804280ef00e41f84067807229aa021cfaf14dd00e60218039035206844e64043807202e41e7858f20562b5a01cc039013e010a01cc0b9017a02c405c839b017e0a9c8e7804300ee043c033819b030200e450b871d02420dfc46180ef1166079205fc0b900ce1d4c02181810072163c56b80bf1a8e1c7205fc0430302422402180670072066c50b80b900ee043c2bb83971eea28342ad850f1866095a033c04300ce027e0c0809e80cf02e403380bd978a02c6021818114c9019e021806701720604082871d019a00e40cd8a170302422433980b900ee043c2bb855b0a1e1bb461984ab02720fe4506406794de02e40218a3300ce060401c81a700ee043c2bb855b1826143c464884d0b2a129406140678072010c0c081a714da19cc0218a6d007206040d380b900ee043c2ad858f0f361bb41698372808702f404f8043017a02c4033863502f60a3c0cf8039142e09fc50240b1842202c4062817b017e0a3a108c0391e9d02c605880c58c6a274a058c2110162043c05fc5590cf2273205ec043017e031405c8753017a17d459680ef0072099c4ff40bd8e3a02f405c8077021e156401c89f513fe279c10d825313f6196433c863101dd094e25683f913e5086e4f3803913fe02e403b810f0ab20b1a05ec0b9073601dc0878559007227fc4f38253239e27bc28a811b1186231446488b3202e1f6457580c10e3e086c28782c7017a11d437884a5095627cc20589fb07fe1152129c3bf00ee043c2bb8285054e175484440bf818a2992021c315017e010c4fe8315017e010c12986dd0f1e019c4e591f50171094e18a80bf13e2010e021827714de010e3a383210bda1b74184878f008602e401f806701621b9c4e889d3139e043c37491b1077e0e3410f866f1d9635f460982c321c106961f988a111463ef440592430edd02fe18a81a513fa0c540d28253013e0a944f780b900ee043c4f3811b06b202fc07742a58b2202e2129c31513e206960d2825304ef4a9416a89e284a729bc0d2c321034a043c0bd8276834b4a9427282531f62010c0d282a5033e274c4ea907b06b10a9650289cd08de281a0d2c3ab1a42139495291b105e2094c7d882c9034a12b412bc3f9027106960218579034a281450189cd14020a9424888da834b067c1e082c707a23cfc0d289d1118e087c14486730ffe1eac2e5833084a7019c12989db04ae2732190c0c517e10c5601c89ff14e24a947a742ef88a243c2168c34519390a3e24a810e84ef1254058421180ce00e44f241cb87523532069c0e709b21a5414740c5a05602e2058c0d300ee02e201cc03917e202c4815803914c902c605c8bf100730314108807705320e6c26c86950162300c08f803905f5031606281cb0086199a0e5c0b90086274a062c21119720844062813d00ce067c04f8573142a0e747d6855901c20a742f78477140d069605c89ce818b084461f81a504ee034c4f180c504a6072c08741a5842230fc05880b90592027c4f1839d0ae63eb407083910172273c25a86eb116e0a742f7880d13aa06947f14241853a0d1492f9278834b0cbc4ea40b187360f1c0d2869518060904058421186ba0b44108813d0c6a199a168c21105de30fc16880670a360cec55086eb116e1ea43a1819f0c2e0fe450542ef84220b560cf8a1485a304f4164421185a20b5403b810f042218d461f89e31f62094c2ac85771706274a16ac09f04230844168c0b9187e0b444e880b913c6273c37e82c885a302e404f428f80720a3a15ec74b0ada1c8a152c33b0cdd09de5e280b8844b15b411284e2817b129c2ab85190179097e1c5922884af155c16342278a2e13c2061c2a5044d025e1bd8096807300e406141b9870a06e2129c3cb02b103fe1c280fe82fb05f412f40c58cf60562033c13d00cd023601d843b09aa019404685e11fc21022058c297016102ae13b80aa81870dd418a40b9818602e495280c4839715dc5c140c585aa2802061c0c30336031406180b90086072c1298c3f0ab21d4c95280ef13fe099c33c8347021e04ac044817084a702e49528105018a072c05c878f097e0aa412941cb81724a9484481cb057a0b441ca8559018a030c2bd817901724a9402184b5116e27b44fa880d0dd61df428783510112095c7d5810f13d6038467983bd0512034491089ee85a302e495282bd06b6041215ec0b9254a422405c92a5018603140e589ff017615ec25b89f50a1a12ac06582c7021e132c20082bc83970fe4062c0c30336072c06280c30172010c1a882a90ab21d4c95280ef07de086c3c488b113fe3ef433c82670be218b4087421b906627b20e5c0b9254a27cc06280b9254a041425b839f0f1e1b7461f884f13ea27fc28c874913dd031609c80c50ea602e495285190395035e1a58004818b04e405c80c306a215ec9529089020a12dc1cf87e11ff627fc28c8c3313d5030e06280c30172010c1a882a90c4a022435f821a818b030c05c8c3f1416010c05c92a5140a030c28c82a901ae1d7450a8833116222ec7de884d207e))))) (q (q (q (ReplayFast.packedGroup 6 0x219c92082dd075a0fec194925b15d1094e2b1927c818b091414e82850f1618fc5208253018a280a12bc51707e5094e43382bb13d61f2451740c5916222e47de87ab252e3cfc336810f082a44540628a34848b0aa414e8a3c846f08043da81c5033e19040f241ab8c2e06aa0ffc3691ff5019e033819d03290296052809f0162069c1ce82370422086c7fd9253032a1e140ff4237814a027c0588237033e087c1c681a704361b9423d818a846f029404f80b10436069c8158e35032a07fe0ff818a83930abc458881b043e3fec10840a5814a4a940ca40a58162086c0d3856f039208dc1e38789014908de0c580b10436069c0ffc21708bd07260f2821b01620cb409e8391055e1bac86b80e105ae4884406855d116e071415d81ff033d02963cf86eb065a0e4415782d7014a2024087880f0b16295c0e4422d9bfa1d520acc7c90151024623e855280bf017c048808f184900e601c815880d300e403442178072085a114c0390fad086e01c8a5c842300e451d41e580722a420e3c0391605071601c8a80836f00e428f41a980722e320d3c0391421068601c8b78833f00e4513419b807227e20cac03913bd063601c8ba0831700e454a4125807229da091d03d004d03e66b08489060d037e0918254810b04946b0829705b204841d3839b04463fa4183818b0d7603e412a81c5040a07641b290f504c212240c680e7010a037a0c6c52302562a8a0c5cd61060e12240928d61052e0b6409083a70736088c7f4818b031a2a8c88a80df821e1a5406f418da17a19420c5c6c5024a358414b82d902420e9c1cd81d904260d2434a8aa30f2e168a092c3c9024a0e9c111817b0b5e35840db85dd038d037e01c815901be2914098c19d1409037e06f819d066e285c5068a150a2e1bac38185c281bf28245388a6f01be299a092c30700823c62091cec10ba60852090c2231b1a3fd208ec5691faa02a200cc01908b2047207cc5d31d81008e3a787510045037e2ae867881a705dc32340c3815e1b3c3de8f410e623e62057c6e90e561ef47c087371e8502a600d810f1f5e02bc06180a902ce05a45d6818d16d200ec1b285e121fa102406f84110a0d02a6061801b021e03f45d68b690942062c0b5913101520492061cfaf0036043c07e80bd899614fc88b40af8036043c05e80c301fa2da401d849d0cc605b409480ae8187022405ec0fd02e501f61228a3e80870e14165401b8f924a9405e869f003602f4021807d032a030c0698faf01f22c7c1da8b1d160e12a458d40f9876629445298a490952286a069c0c3008602f403e819500362dac5998b7101a62dbc25483c11631034e05e878d00f9030e02180bd0c4e01f205fc29b0d0e142a03ec01b017e40ac7d78a4500fa29445248a4f1436291c440828d1f7e2aca05fc3fd0179006e952801a814b0abc197868f03d9007e19782e2803702f42a180c3017e029400d801f0e061c245908a5f07660a448158b3e803f02f4272801b01861c7c05f87530f2e15a407e902b16d248bc7c88513027211cc222801f17921a42061c01b017a3ebc2c3902b017e02940618a071402284c1d7829081871bac1d980c303da204445985b7040241d2061c6eb0672297c3e08a1c814b02fc00d902b141229545368a1f014a07b205fcfaf003602fc8158a150766298454b8a2b03da32841ab40bf817a3ebc00d8b81172a2ca425180c2814b1724408401b817a006c2b48faf017d006e05e801b00860f24272808503b20d24387818d06ca0d9c18f865301fa2da40b980af225a029484f8282803702f402184e502f60e9c03980f905f6006c06940bd81624a9405e411b8e060f0493f40bd807202f40918b6d024200e452e8a1107f21c242bf811b14ee144c3444121807202f4033813102462db401c839100862a0452e86eb0aba15bc15783af0e1204843ac8719152a22c4142902b0c9e0f343428ba4824702f4375813100ce00e40218a11067215fc1d98963024629dc54a85130e0649fa098c067017a04c401c8a9114220ecc1488fb1144d04c601c8a91150222044588fbd00721d4c0218417103e47b454a41238d0a0f3414f81d9069208dc387827b0e2a08a4307813081df07642d340cd89de06e2021c04301de2e1451792a5019a066c0d08123071603bc5c2804314a6290c815833314360a1c30d41238342066c07780430245033606681a082472e1458c8b71077a40ac59984a9033d03363a980ef170a010c5228123149203345b441a181de2e140218faf14a1067e34f8b6a833703bc2c38b851f5e010c5288a452056286c0918a4924d6130c5278a470c7e185c5b48287013629f43f988930d661ab42528292824703bc5c2804314a240ac50d8b7d0bb10486618875881df010c3e480b180722932021c1210ad2010c05880ef045a40ac90b83cf174606fc3e18a990c7e28b2090c0ef016200e451d8a95037e0a1c8158a26820b144c5ec40ef81de041429680b114060ec40218a13052240ac500410581de14b405883b301de0f3c021875320561a7c5d182010f8503be01c804301622c4c0778039008602c451d902b16d2289c04d8c5d0bb22a02077c03914762a44145829104ca289c2ae8cf7150102e638186ee816302c42b49217017103360c580a906923f1409140c5894a3122061c3fd027102fe3cb91da817302e49528a328173) (ReplayFast.packedGroup 6 0x10242f084e30ade019a082c2ef0ae6019a071c0e31ab635bc2178bce81df07dc0fc813903ca034427c830f00da448c816889f058e034e7f58408818f079406340d188da0d44872810f00362b5a052c3c901dd01ee0528067834e066c56b81e701a2086c1dc807b013e019c1cf81050f0a062c10b85f1118a204c0698211018a0f147db83e701620ca41c782af0dca0b8c1818305043a043c0e6810d04f207fc17a40d3834e2b5c03d809f0336079c0688067020a1e140c582170be2231440985810d320e7c10d83b904ba19cc1a8812507ce0db41b781a1033e3744058832f01a60c2a0d0c67304ba1a640bb8393043e0a245c481a105e60c2a092c1e715ae034403d80670436027c0cd81050f0a062c1a881a7042e17c4461858102ee0a8c0cf83930d7a06a45c441058d320e7c10d81a702ee041412e835123ea0fbc3f0819f050a062c10b8393043e16043398b8903420bcc6044105842203147bc407b81a2086c0f38ad7033601ec1cb85610e8a05dc1a891f507de067c14280c50552087c04a8867051e22c40c58d811e5e02c203dc19b072e1584068821b03ce2b5c0d3807b0f12062c663922b0162230c1cc834d11661d64374810305d60db41548fb680f7079c56b835115ae1d4c3ca83c7012a066c1cb8745034e034410d83b903ce05dc08283e7018a04940588bf9033e219c10f88b11172206c3fb82ad00f607d2092c3c7072e1d1410d83b902ee3fbc0e49023033d041604a87530e8a0e6c1cc83e3033e02c4129863f055e0cbc37588b7117a20944068889183503460f38ad7034e066c1a383c301a2097406291b507de0f9c0588365073e027c0e28241092d034656b83c303ce0d1c0d3819b0506034404a8105013e04941b283990162495c0e2c3c3068e1e247f7818b11621cbc7de810f0be204ac57e412595ae079c0cd81a70506034404a82a9239d04161cf8c4e81a308440cf821f07260ef41e1834702ee0a2411a80b101a2027c3f0818b0b022e242e88673055a230c46288c70fe61ea43ff86d904da0bfc0e281cd0df60c74095810f07f2049423082c505b90346144821f07260ef40bb87450ac21b6c433824301a21bac0c588b1116e071440d87a9055a218c087810507f2049211ac3990592027c1fb823485930acc1a385ac846b0acc1cc8289043e0e4c2b0863f046a01ee0dd807a85072b5c2c881e6838f0314108861105a106a65e680b083430efc2ba8772831b196c00040178f26005a033c09f00ce02540c68dad0329063603381951f5e2b5a033c1a7027a025403381a1013e079c05282e124b1019e09e818d00cd068609e8066831b02543c4878f031a06a4382819708be071c3e481a084cf157491c41e9843e178a0f2c1e504ce07a41418dde858f000426f42c38b6a1c6a125c24b219100be017829e854f0a7c20442a58be645da14fc0451a650a6e25e80008527158c076428f8c7e0bf43ad4287a0762d32141c267084637b2133c1e503d210b42108de083d310c4217840283cb195c578843308523d52007c539001d07867708eeb09da39ca0c7c18f1e5504b627384e91d2904062f08370815f14dc8354095942602544f08101025a07940578a970ac6099a057c1e903c2043c04a89e103ca04047c3839f227e0a0c51480af24a628f2057c10103ca009454c8747012a27847c38a5f0e1602bc0bc832f076d0a0e080809513c207a48fa42678ac207a40f0810f03ca02bc33c927d153107a60f0810f020202bc0f2878b0f222a643978a9683c302544f081e5020202bc2c18245152e07842cf878b1532332c7f78a5f116204ac7de8cd30be107862b181e4825b4a944fd4101812a278405782c10152423204ac1e103ca02541478a98812b02540878111015e040454b80f78676099a04ac0af03ca0674536809514be065c4fd92a309362a6204ac1e5033a29b40f48a990b06040409e819713f605ec2b48f4710ca00f4265859d01ee0a0c37d85ab004e193409680b50d6a180c04a82010b66154c6b9815d17a50a0e0578101152e07942f888c30b6e22cc6d28a8283d31e2c7174101820207860ce8a6c82030404087851703ca009409e81e114be1c7c09a827283c30e7c0f287911b29040612281e4815f293c0f280af079e067414140af949e0a4c057810103ca293c0cb81e113c102be14d8a6d020207a446188b3050e07941888a97149e1c7c3e489fb032e39b44f0834d02062d34057820702e50a6e5368101149e0e641a1829e83d30a1c54c8a4f073248ac2f88a5f0df60acc19f91b508a607a4174410194da0a1c54c8a4f02020a6c2f886fb0e0a297c5c5812b053f27840cb8292853707940808e71118622cc3748a4f03ca1e4414d8a9682031ba41438a99149e079408781010f223cfc54b88c311660a6e73682938f9227ea080c6e9149e040414982870e3e44fc52f8a99021e1c0c52781e52456230c74c88b3026a39b45c289fa85271bd454b4287949e0a1c53681e515f62784147d2a3032e27ea143c1e5149e0f3c8388283a11a2e144f0427f9ce2043a13bc5a3098e1672133c57d0e06145c34442618ac6167a129c09f10ce4a940cd40c5853a0844062829d07ea28fa122c7911ce1031614e82a314320314122829d050a094c1728a35148239c4087863f04c22acc1fd8a3684c31c0c4488893112a3ef445987a923da)) (q (ReplayFast.packedGroup 6 0x1e65fe84350e8101de21a8bfd1e1901d60cf800680db11a4881406981f608c403b405186c6464a026c03d0d3e3c62025c6b70185011e6998fe50cbd00ae00d810e801312c416f83fa800b3a940048dcb0056055c07482311d4e001475085ff04fe442a015c0470012372c752815d0055011e0048dcb0096013402780511c5639ac74d8ea1008e3a7c243806c808f00246e5804f1d360144750860d009a39ac75287370e623aac8268eac805700246e5802b1d42011c03a402b805610e4753402b9d4a1ccc75580470012372c2708e51005601e415287b6801301a4752813d0012111c7538ea50e66138475540698012111c7538ea523820594735800908763a842238ea7011a0014752808900da00e474d845b00ba01a43998eaf1d561cb475683131c790596004843b1d42111c75385eb008e02340028ea50576201a09ec1551ca1023622280099d4a002475082291d4e1b0410d800509763a940048ea104523a9c046820f1d3d023675280091d4208a475385d720121cc4756407f8b0631e2004c07f000a32540468009097200ec09e408d80fe001424280651d4a059420e8487011a3a9c0ba8bb10ce2083c75587371d3d05d60468ea700fe001413f84c8811b01940b2841d0b123a94004808d2379059675285ff0c123a9c3968eac827b10242d880a880ff3a940048c95034e05d47534047808e001c7528435036e01fc0b28e6b09d23a84220813d1b9505960b284471b9501fe75284351d5a139c03f41b79d4a145c0cf40479d4a145c21a8ea70e5a3ab402383f90071011e75280471cd613a475086091d4e139439987391d563a7c1a49036808f3a9c11a81b70c123a8402380891b9508d67528e5304523a820dbc4e51d4e3a9439987391d56412474f4165808e2e9c75040479d4a011c118413d808e01fe21c8ea0808f04f475280471cd613a403ac051046a425403f4047808e110c11b4047827a3a9403a81651d3e01fc02387371d5501d600282c500a204f47528e51005601e43d887b71f92217c03a828f036e139438f8eaf0eea1c84754407580a204f4728802b00f21ec48418ea51cd613a411a4047858a01d422580470f62420c7e48051051e16fc2728234851f0bc418d828e846f014475385eb046e3a9416384e91cd6014409e883f0f760b2474f81651ca200ac03c42c99d4e1ce475242c780a204f475282bb04690b1609e8ea51d5a139c18c82bb90760a9642f81b6851f3cc474d4069a39601a2141c4c1000d09fe3688eae84f327d408e8039033a2832137c6130e0e1d020c7c26f031e3ca42768f3a831f13a40c7426d9eca27a212fc6410efd07de0ce803883e73d9c063825f1dc6181c0f98f090d4a3da4317826d03ee011c71f426d83ee3cca12fcf531ece17ac02e82831ea601747b380c70d3209fc00285cd04be1f6c7b882791e121a945638f691c32177440084791d823dbc3af826c84ff3dc47a98f67018e09e478486a51ed220041018f6f00ba3d9c2f58f2d04fe431213cc699051e01747b385eb04f2451c1789067046d0a3e02e8f670bd60a0e12e81d583aa09fe3f6883d046d09e61048f3284db1c9c7b6425fa10617e411b42538b0a001a092c791073e159c09285a284872ff404a42418076034a11fc55d04bd08ee01d82398ac6446a0dbc41f036d01fe20f807e846f107c85b4235883e103209cc51d027108c621481388453109c09c421d884a04e210dc4210271069e216813881570a5c055412d825a069a10bc637046d015602a82a4842302c41d241ff808a102426b80011fc102ae1e680aa8047008c11841f98bae14920fac6c102e507be7d8803883d329540cc89ee83cf27fc0cc8a7083cb28243a9869915ae285c1da879707f6007444088b11f7a47b413f41e39a4a04e20e4c30d09d2139c73e412d825a3a342768f80838f39dc18684eb1e0d0716111839b078a0e020d3ce8b1eb213ac7b1419f8d3e00e20cac6e113d9024e19e8092831705ec071c0e3030f28240cb89f0824b028c80c411b82e6057c01c40d981b20374080c16b0249034682e8101081102c62b380068153019423e82930839027e05c810e80ef186403b8e050476385a03bc239047e3ae2033c3b500ed001e00387c900cd025e27a852909e501ee37480778afa1c0c28b927e800f001c03380a9030d001e033807b000e1d9404a403f8afe046a003c067034e05e403d83c301624a942b78195007e001c2c6809f0e8a0e4403b819f057622c41a287fd012e043c06886fb09b21e04108866d077a0a240f4409780ce15bc0bd8294807f01ec01f80778502019a01fc067034e062c1e085810d3201dc3ca81ef01624a940ca833b02f201ec1e182f1073a05ec0cf803f071a0714108867325360a2410f8b89118a231c15690170f521ffc1c0826d012e043c08885170e0611d41f48628838b019c0d383c10d3201dc0f780b1254a065419d856f00f60e740bd825d038e1424087870d092a31d20d2c33b0a2e1c0c2be81a483530aec37588a48343132c3f2419b87f600e20a4c1e3141904960a48038820b38a473f8e8504523a02068c57f0222145c19d868880db034488a8125020a01b2092c06d069e02a2082c35115ad03be0cc89fc80db07dc06881f91a8601b2071c19d0346279a036c30f00da07dc06881f90272079427c80ef224640b444f80e3020a) (q (ReplayFast.packedGroup 6 0x1c0c4902b0ad2001405a906a800b0274815800d06a6001c0c4902b013a028414b800507fa44ea002c007021e40ac09a818f0b0a0e9c2b4817b01ea09f41ec82470d1a1a4c3438039000a3b040118c3b08fe081c1ed8104815b001c1d392188143001c1fe80a0814f02e41ed8e868143171400383a7020e034204ec0a102fa151203dc07b0039020604e8dc2801b001c1d3822302f63d1c4328299078a47fc05380ad018208640408d5d110e003424780c5213e0c9c15c80e68103001c0608865014e02047a340c5800e15a40bd8583099606342a940c1800e3a8c19483c5053219d47a380e11f6240ac0cf92a3003a03040628a9b14c2126c52840c5800e3d1c07083c5053219d475183291f62007406084dd012a40ac0cf92a3018a290c0e48a52818b001c7d8801d0aba3d1c0708ea3065215a40bd86eb23d60ab432d80010389030650a8a0704ce2812057c3c31f76473a054c6eb1bfa41d2052cfdd002245d2051c1571e0502867d88084813b0574215407b84c60252028c007025603cc2658cdb243a44542b185bd08fa0004703817f0042023c01d8ff28097175c8044017807a0254003801700961e4c3b48047021e027c38f84351f21012e01e80950cd2001a01ec397003a157c31e868111623ef401e8af3009601ec04e8a03000e0a740ec8d2100a2445204ec01d072e00f4340807b11721fdc36c865d007d01ee00e855f072e18f4579868111623ef450383bb0ed9012e435810e807b00741cb868111623ef401e804b00f6043c28a8a0680f7012c01e86730cda00741cb8681116e1ea4003841500f6060c501407b940e28145fe87050dd60cbc39e404b807a19cc336801d072e1a0445c87ab116e1ea431e855f0302001c0258a03056610545028bfd0efe0a1403d80390256029203dc33b051d012e08782b3009600e450286eb04ad012e159810f003a18f434c8769068e280c5028ea30e061bac05d85b30292051c1258e20807b19cc336801d072e1a044588fbd0faa18f434c85f1007a1c0c087403d832e00e42f886fb078216040038585030200742038001007a1b8c025810d07da03043e78467007e02ec2d980a1001638942cc83408097001c0c0801d0a0e02bc2438467007e02ec2d980a11c06064c6ff403d8256414a00ec03d14920074533810913ea28340cb8039069a012a00ec3cf007a29245068007003a06745c28038807b2834003803d14ce066413c403d941a001c04e8039032e27d49518a87007a126c52c403d941a027401c819713ea0e7493c8007141a027401c819713ea05ec2b488651e8e00f403d858309960f0c05182810552025400392a3150e2a141c88a0d0b02219404d8a23042e16a406240a38e961ed42d086750aa60934235407b941a001c04e8039032e27d49518a8707820cec087811101ee2a1403d8310813b28340038563254a4a144fa8a87013a043c39783f5150902760038563250a2a1c95289f5141a09145428ccb01522962039c2bf0bae084a01fc01f007e287a00fc007003e043c0398245145501ce00f810f1402001c2b18073250a28b2039c0071ce2001c2b18793012a028c50e80a9139e196c039817b013901ce04a8001000e44541e085810996158c2c182a501c601cc37d812280e7001c88a876f118622cc03984691445038e00385630e4502a688a858302560d1c90e905302da05c40328609011e10fc0bf80a88147160477788c31166001c039869f144501ce69f83df00e6286a023ce71000d007e01f8a1f000e007c50d804715f6273c9518140808f00fc50f801f143628b45008f3f118622cc02389cf032e01ce3e489e8808f001c00d834d020605b44f48173024a01845158e6d0dd21b54023403f800e28040cc89e9023a06744e74025875e0a8200fc007007e273c00d89e9003e28ac2b19285145a1cbc500401f807e273c0038f87004a2874516801f140100fe19d851700e6001c0518a2b004a28b401f8a0081470cec28b8073000e028c51692a3026e0b344f440a387220cec28b81a5250609b2039c0070dd21bac1888a2a80c72a144fe80a11455015e0718038800b15a432d86c1023a00e409c85690b0a045c2ce800500ca054c0398c250fa5001678684c11c6e161467c817b1e02028c2f58057000a310c88180fd1cf2487423f80390e22043c28583a100c6044468a8b14800b00ec20485e11e2640ec0028e5904760904267810f005600e4045910500c600cc73c8ed70fb6044c8d041538ad2161467c817b08fa01942a9849302a61c440b48ef482a70474711904a828f085c2d980028097001c1598563250a051c27082cb0a4a07e40254147800e158c94282d105660e6417382ed02360adc15a84d5047610ec163810f2296027c315816d031e00e40a981471c9d0b46165903a85670acc19f8399059640ec82142cb8c3a001a164c65b000d07262c08569066a1c14777865b118a04e45fe8f8c8213042400341c78392071a163c583088a43ea15dc095003a18f44fe82bb142901461b3836304f6122402840a9800202a2162c48b0aa50aee0cc8a6e854b16642a3428f82721bac280427f8782142211bcbc10dea370211acdef043a3d6a0dbc70323da3e5c39d41758ebe37020b2c16502ea08a40758dee82eb378c0ab8f5a82cb37d47bd82311ebd04f61998705160102361c4838713d1) (ReplayFast.packedGroup 6 0xbe0408061005e008c03482a3001a01aa029c04100a501ae02080b3016e014e095866a805f01a401191ef06a205c4040802f001a2f1405b805280d3072402080b700950186030843d039101862ff80410cd50166265818c807702dc07b402380320d440b881290046037406d84cb02fe1b22011c53d004603ca007c0db059202041a78fcd010e040c06d810b001e0284000817b0a9a15248288286801f010406d810b00262f040818105001e0d3437b803b1f99003606080c502460032029c05300de04ec06a843b02e5014e02980fc80ab103c4f8404185060722018c255006100ce38f80b9019e03aa018c0fb007d005e26686df02c100464ff8197142d002608a8030800f00240038011043a08c47b44009802200240038f5701d208d2008c009000e378c6f5821b0469001e004800702c9002e50b8a15002e279a003c5d7000e00cc0058253016a07fc01c806102ba398a003c253001200cc27e8007207607e40698040800f002401984fd0016026405e84690cd6001c095854b002205cc102804180d2095401f4033801205946f78de3006617f40a540338006009c273810e805f07e408d401180da07e2004c00b00b2002401980110132094c05a8451022e00bc07682df093d004602c80110067360c2eb825080230164005801108fa054c00581552076121c2428071014a0244019401180120164005801102a60102008c00900b20044020c0a5005d00ce7668e471f263bb47ca8e6500aa3f2c019401188ae122c246853b0012016420c8011005f022c7b9401184a6029c81d85d722ea06cc020802f02be1b7c37890070da6095401f80fb01d2035a004c059001637d45e985d70012102406d80111fba03b423e80f280132f4c005845100fe01ac0044059801601645e98def034e37ac0808dfb02ab094c23e905082031ccc6f7409184a611f4881405980b2075c0ab8f691ae6002c129847d22060184731405983ae055c7b4809100e23b9c24380b5090a390c01c903b1f0a00ac76487c50fce1fb481c802d225e21cc02c822f0176387a048c15703ae3da46b9800b01ba036c2658090819f033c6f282291bf1033e11881571ec5016e0c0805b0741028e2fd866a80b7016c11880a280b7374c1148dd4800f001c05640159d6217c2009d03b0bba0b6c0f78207002603041f283e10cfe16ca009c571040e368c08085dd20ba05d405081550b661a5c3cb86611d82064482e8011002615c46d18101204a016c0678101010a00520aac57120ba00446d1810103de17743af815515ba0d2400a40eb9be23e040758f5c82eb081c06d8105001e05d2103c6cb039106460c481550d720ddc1b48da10322448a0f7cda30ae2046a0f3c4351f01077650189eb033228ca0edc0c52011074e06e86448393036c07941c58e06060a0d2c15905750686129814c825708342fd812b03f2034e105811a81130a2c50140198112021c04080d309c2058c00c419f83ca28520bfc17f04b5066e7728f7d04d639020a5c2830cd504767e182f705f23a3a047c6a90d4e3dea00cc11d09960374293814b011e000400c815483270064047418981ba06220c6c0dd0cd6012c36b418981b606820c1c1e7142d03be3638697011219aa06cc0ef1429005600a813b01b205ea0c0c16507421a9434e8f61046237da003c2a5000d05f6120800680130024003404d809a001a0bdc239000d01fe03f800682d34a1400341618cbe001a017c02f000d057e14f800681a7034c0034155854e001a0a9c293000d053e2248006801f003c003414d84c2001a0a4c277000d05069518006826f171c003412f8a6a001a095c271000d04961728006824704dc0034027804e001a090caaf000d04766998006822f0fec00341119f0e001a085d1db000d041e9128006820b48bc00340fd911e001a07bd115000d03ce835800681cf43ec00340dd8b06001a06dc563000d03463c18006818b1e4c00340c18f22001a05fc78b000d02f62628006816f12f400340b58972001a059c5a3000d02b62cf80068157167400340a78b36001a050c597000d02762b4800681331594003408b81d23dea040c69f000d01860aa81511bdd008e14d8006801b027c0a34005800e150c00281dd03b60a5c0ec8189001a40ac1d3822302f604bc1a98061013a008c04085490a960e0413a809909a20374269872501150206003800504460e9c03081d9001a0a5c0ed802301421c7c2c1902b0ad2020465685028103001c030800503b21c7c2c18223001a0a5c011902b06a604bc0c484ff04ee40ac05a80808143001c8158353025e0e9c2b48cad000e022c2c18504804740ac01c81d300450276815800503b606241d3822306da0de408580ac8117029c0874061800e0e9c2b48fad000e01840bd83a705f60f342c380b70e9a00140ed829703b2088c345877706c2048482b4061800e05ec1d382fb0b0e00140ec80ab01661ddc82b4005a05600140f74023800e1e5c0cd4005800e40ac04e800d06a6001403080231ce204d2030d02b013a00341a9812f000a0184040815f013a40ac05f902c80c3001c815809d001a0d4c097800501420e9c0bd87970b0e0bec0408d03026a036c3d2902e8047303c0a68161029e3722002c09d001a40ac09780a1013a40ac0c48005004630b403080d5017a022a011c005031240ac2658268800b)))) (q (q (ReplayFast.packedGroup 6 0x8ac08c874104de0ac430a81af0479005e02080950102003c01c819d00d60a3401f81130e12145c19e801d002e1a8435187411142228c0d18855108e0132035c041012a0204007803902261c2428b83af067a007431d86390d4a1d04450880f10aa08ac0ef809703620ac42fc81c30f99005e02080950102003c01c819d051a00fc08987090a2e0cf400e801703be068c4088817101e211c42d88a10e821aa4026c04b08ca1484654404b813611744f3401780820254040800f0072044c3848517075e0cf400b822b102e203c42d88a1012e012c03c4017808206b4040800f0072044c3848517067a025400e835f05620abc00b809710ae215445988031142220408c874104de00d630a823c802f0104040800f00721c2428b833d012a005c0d585110d55005e0208081003a02540258262801f01040418035001e056404a8085002e00fc065808d13ce1604146807513de0d242e08fc709ee05cc08780f1037e27b200bc25300820f3c0418017029203e40208253079e005c0a48159001e279c042808300d20254040801d03d219dc19985f1118622cc44089fd016202b40268041012a020400e89e70be2230c459888113fa05e43a38385055e0a5c0358132801f094c020800f0332020c1e7801700d200d40ac8149011600fc04382850082020404a819f016e02c41d4810b00263fd2043c041079e005c03480850332003c045803f07120254040801d07ae20c4415882f105a043c45987ab0f52220450a80b707522ff40288087140e2f843828bd48117010404a8081003a0a3418b882f0f5602dc12f400f8332003c0454085879e005c0ac8182810701040428083002e0f3c0ac809501b206640f240858082094c0588083079e005c0ac8095030606640558a030112129405b8041012a19cc5fe86b111223ef491f8bdd021e014450340838082094c00b8159012a020400e89e713fe27ac14586732536230c459888113fa02c405582c9094a2ff41d14071810202145034017802e0664048406b816e004a00bc041012a020400e83cf02b2041c06c8881117a1ebc45b880d1162203c2ae841b006a279c1d9800f13da0a4419c86eb04ca03fc01f828503ba0f34332808503d20abc0f6922124ba043c07081bb002e043443483010df60734642806b0056037a01ac1590132066401a804d801e27b201ac041012a020400e83cf02b20264038810701b2220445e87af1162203c2ae83b31aa202ec13280ff050a077426c80f5010a1bec02680351d2e07a2038c253008202640cc83cf02b202540c18149016e003c4f6833900e201440878f3f038a020a038c25300820f3c0ac80990332003c4f68339070a02540a480b717fa060c2c08747076605e404080bb03d219dc19582af116a01d42f8810f0dd21bac14288c301b204cc26580708133094c02083cf012205240ac8081017602540cf80b701620ea4085801317c21bcc80d40918082003c502815901160254040801d020e036444086eb116e22f43d487af01fe280c06d84d905921bec0f1408b86722812043c041012a18dc07b84a50d65020e7cb807880ff01045fe8139031a3cd2022c09f008901d61dd813c80b7016c66b405980820162039c0db046d01c606d8dc080df036c14a406d8bae076a00bc01702d501ae020807280d301a41e083b314e101a650483b5142d01960ce8a1680ab015400e4061816e039a02ec2c90025011602e804507b6043a02ec1c9001604d438f80b7008a04e4747405b81b640f4013405387fe036c072869b02dd012e2fc805d03a901160058074806f18dc0638ded09020254100801d00b618f414b815b147e3cd40f8819a80671bac4198e6704ad00be15181208057059c00b402382c6005a010c0b10591005e1658016802b002c0c18041012a0aec0cf89f1002a29ba00bc01700320c9404081a100ca3f74015810f0026002c0208095048610d40198f7b038a03440d240178082005c0258017041e07ec0058507021e063c191820d086a071c0f083d5023a295200bc0170a0e043c010812c802f094c00b91fd021d005e04084e5002e05b41a4808714f2102200bc081000200dc041801680430104121401784a6064c204400d8096028c539400b80d6094c09780810016008c020800d0e3e027c15181468017008c0878041001a00ac088806b0102002c02282a3003a007c2d980bb042e387c03185f709650036011802b06a201041f780c1021e005c00691cf0736007c04a8081003a16cc05d8217008a00bc78782890bd1003600b804100420254011835107de043c05f80c100561c7c04f8081003a003400580451e2a014c7c584710466000c6a8863d0c5609cc53040538d421a747c080ef000501161658434802f0d44751802307de011400b80810019005e1e2802106a20f9c1b3827b00460fbc8c880af02c6005c84f404586a23a8c01183ef01020764006c0bf0e3e0032019cbfd03cd00be1008e1e8043014c129802f068e473c0b98171183e0dac02280d5024e13ec010402f805e01b40918069006602dc063835100c100ce017802300e200cc087406d80461c7c035c0db02d101a6017805303690186011817302e20354037813a80a70b2c06d8081005e094c0118169015a0f940b9852509c20b0c061402f808201a4017834700a602bc30082cb0cd5014e03082cb00a5) (ReplayFast.packedGroup 6 0x389415981948043010404080bb0b6608040318e2480330104006814106ba0f1c05f8081003a025400c801f040216cc05d8137004227f451f8a6100c605dc1c986d9043e302c3f88d81158a2942010c041010202ec00e80952482389445c85e90f560a24092825e803300bc006401793fa065c50a400d800a29c40838041000a020400e809514de005c4f883df11721eac00682cb0082020400e8095000a29bc31e81390efe10d44eb8285021e012400c8189000d0036020800514de0254040801d0c7a00844eb82cb17fa003400980071ef600ac01181f4801b01040068f82804300140c380178082001404e808102b200e4004801d012a29bc31e87c9148a024c054800f85922ff2004c2c90271001612980db015a02040078039067a005c0878009033a009c28b8005079e008406880250082020410082ab04ba16cc02080951e6e3dec0f8820903fa2ff47738def1d92013c0e8802d019100961428005142a00941d88071140500860208009050a005c0878081001e00e41e78797005200fc01d83a917c21ba4010833d00cd00a6040800f00720cf41c3819d1062285a004c0410102003c01c8017021e145c19e8095003a0024117828d070e19040ce8f1710623c3c2d980d1142d00260208095004e005c0878009059601da004c041007e009c040800f0072005c0878517012a007400480291f063dec31e803501a2068c02189fc805301040138081001e00e400b810f0a2e02540478bfd0d4a02dc7b4400980820254040803f023e009c0078039002e043c28b800917fa1a843548029024a00c405b8f6a8063010412980db012a02dc8d98d57058a07ca014c125008202dc7b58f6f0e4e1d847b64009808202040078039002e043c28b8095004e3e0c009833d1e6a0a2c01f80050062093c0f582031c3a3b946f68029009e0022018c2530102004c01c80e7088a37b410a814502a23a3489e8e60804f094c0738041221602040078039002e043c28b85e70b7616c42dc80270bfa17fc30081c9009601341f5820b040a136c018404d8082020400780390a2e001419e8095003a3ca479d8edf1e6e1bfc0d6863b0c7207043f38f308097094c06d80ad0077020406d805c804f094c0738041004e16e42d885bb0102003c01c8017021e145c0028095003a02dc5fe8f831ef618f401a80d1037a298201ac0410102007404a800f0072005c08785171ef6190401f8f83067a0f3c3cb83a917c21ba43a188a11f7a48fc0104027808202040078039002e043c28b8095039202dc5fe80131f050086040800f00ca00e200bc081001e00e41e7818b0082008426580050102003c01c8095079e00740138a610c7a005c09280530f2d009e1e78021001e00d40208027024900d602084cb010200e404a8bfd027206347c1802780de1e5a010c041099602040078039067a0f3c04a874b059601ec5fe813900fe06340398f671ada0d4c15e831300b5005e020809517fa04e40c680351f050016040800f0072005c0878027099600140238021006b0104040809517fa04e4009818d1ef500161e78081001e00d401f800500ad00d602083af0102003c01c8095051a009401a4005808202041d7800f0072025401d80250516067450187c9000900ee040803a808701041d3807d0c960012013c0410102003c01c801d012a18f401a8041010200740138521012a190401f86370752072c5f080d10dd22f040218081001e07da021c3af0102003c01c8a17140a1c1491e83850285009e31b804b004e2f0402082530ed20f3c3cb814c804f0104040800f0072067400e80950c7a28540208081004e012c00e80950c8200fc31b83a917c21ba400783cf0102010c0028056808701043828081001e00e40ce83af012a28140448259027e010a025c0410102007404a8641007e18dc00780390096072c068806480970104040801d012a18f401dc00f007200d60ce8a14804f02040078039034600d437d8027033a04c43e489e6804f02040078039079e005c08782f1067a0b041a9804104a6025426580e7004e10dc03f40358082203c4508813105a02040078039067a025401d873f0e821ba435281b9006900ee040800f007204e400b803b021d00d602082530102003c01c8095102620b40d18811108e0074320803f0c7a18dc1e78017021e0ebc19e803507ae0a14353819d03160df402580db099611342a9403587062f8420d814f14a1005e02083af0102003c01c833d012a1c2408980170516033401280351026203c41688a107ae04641c186e9009a01aa01ac041075e025400b828b004a1c24040800f0072044c0668517067a007411581df06aa06c415881cf0c4220a441682210f52046401a874080d7010404a80170516020400e88150f560b2c3bf4025808202040078039067a025411f801c802f0104040800f0072044c38483af067a025400e8017019a08fc02080170102003c01c81130e12145c1d7833d012a00941eb8829105a203c42a87a90456077c04b81190e820ac43e686150e0100961298081001e00e41d7835507060e1c1c4822b007e204440788471142067408c804b0dd2039c2528025009b18dc5f0841b0f922942012c08108c6007200bc3d300821c24040800f0072145c1d7833d012a007400b852b0a5e14c4299844f044e215c42e8855116620644508881004a)) (q (ReplayFast.packedGroup 4 0x2040058039012a000405681390a7206345fe8f8280030014040800b002600040e98006800301040008081000a002c01c809502722ff406d80f700b2074c6b6815301c640f423f8036800b094c020800f021e02040068005003a025406d804709960b240098645000e18f43208a6f143e0ea411290d900ad003e0408005002227c4006800f0071004602082530102003401c80090ed202543e4809300d214240308bfc801f065c504400d808200240028081003a0254007801b13e200440068a6f19ca0f7a006c04104a60044040801d000a003c00d89f10abe00340048095016202b438180b7002610d45fe91ed036e230c46286e90fa21ea45f0821100f20e0c1d48a45059e01540c2401180121da4034400f821e094c02080051412002400780b1001a02dc0288a55012a2ff404080ad0026160400e80110c82287c1d48be10dd222d419782491489004605b8013000e008c0be400f801200140408159001a02dc0288a550ed21c1400a400d8082094c0048769029100260208081003a006400681a101822a6c2ae80950c7a002c01c80db0022294c375833b0012003c11640118032003404081090016004401c4019801a006405f83dd00820204006800b0072048c00c8717021e145c37d814106ba02fc04a801f040216cc05d80210352) (q (ReplayFast.packedGroup 2 0x1c01e855d006627b2003c0050102002c00b80388007010404a8bfd0002043c00480050102002c01c81090006294450a833b04fd000e0208081000a00243b48001008a173c009839d21da04246b490d7012a2ff40878703001600e400e863d0aba00cc0038003140a441402f806d1d2500061298041000a) (ReplayFast.packedGroup 1 0x1658253000a04bc000810f000a00243b480810006001c1598044800f01040408005001600e4004801d012a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33385 : (runProg 6 (evenMask 217) (s33385,get4 s33385 0) p33385).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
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
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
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
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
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
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 53] [60] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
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
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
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
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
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
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h64 h72 h79 h80 h84 h98 h103 h106 h108 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s33385 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3545,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1028 84),(R (R (R Z4769 u8 8) u72 72) u79 79),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u106 (R u98 Z1753 98) 106),(R Z6074 u108 108),(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨(R u113 Z2605 113),Z6914,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3800,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1199,(R (R Z4871 u8 8) u72 72),Z1199,Z1199⟩,⟨(R u103 Z2007 103),Z6262,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u103 Z2819 103),Z7345,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4047 u8 8) u72 72),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1381,Z5156,Z1381,Z1381⟩,⟨(R Z2236 u108 108),Z6476,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u60 Z3004 60),(R Z7653 u108 108),(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨Z671,Z4418,Z671,Z671⟩,⟨(R u93 Z1499 93),Z5661,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2398 45),Z6654,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3263,(R Z7821 u108 108),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3594,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u29 Z1057 29),(R (R Z4803 u8 8) u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1823,Z6104,Z1823,Z1823⟩,⟨(R u84 Z2667 84),Z7028,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z267,Z3858,Z267,Z267⟩,⟨Z1236,Z4911,Z1236,Z1236⟩,⟨(R u103 Z2028 103),Z6370,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2847,Z7503,Z2847,Z2847⟩⟩,⟨⟨Z537,(R Z4122 u79 79),Z537,Z537⟩,⟨Z1409,(R Z5257 u79 79),Z1409,Z1409⟩,⟨(R u45 Z2297 45),Z6510,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3049 u124 124),Z7683,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u16 Z787 16),Z4519,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1531 93),Z5868,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2485 u80 80),Z6683,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3318,(R Z7848 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3654,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1114,(R (R Z4825 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1854,Z6154,Z1854,Z1854⟩,⟨Z2750,(R Z7152 u108 108),Z2750,Z2750⟩⟩,⟨⟨Z300,Z3881,Z300,Z300⟩,⟨Z1307,Z4992,Z1307,Z1307⟩,⟨(R u103 Z2064 103),Z6402,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2873,Z7542,Z2873,Z2873⟩⟩,⟨⟨Z567,(R Z4206 u79 79),Z567,Z567⟩,⟨(R u84 Z1441 84),Z5454,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2318 109),Z6580,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7720,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z907 u20 20),Z4702,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1569 29),Z5994,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2517 113),Z6766,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3733,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1154,(R (R Z4847 u8 8) u72 72),Z1154,Z1154⟩,⟨(R Z1946 u34 34),(R Z6206 u108 108),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2781,(R Z7272 u108 108),Z2781,Z2781⟩⟩,⟨⟨Z459,(R (R Z4002 u8 8) u72 72),Z459,Z459⟩,⟨Z1349,Z5093,Z1349,Z1349⟩,⟨(R u106 (R u98 Z2182 98) 106),Z6440,(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨(R u113 Z2927 113),(R Z7598 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z585,Z4330,Z585,Z585⟩,⟨(R u29 Z1483 29),Z5549,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2339 45),Z6614,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3197,Z7783,Z3197,Z3197⟩⟩,⟨⟨(R u84 Z972 84),(R (R Z4747 u8 8) u72 72),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1645,(R Z6026 u64 64),Z1645,Z1645⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6850,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3563,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1032 84),(R (R (R Z4773 u8 8) u72 72) u79 79),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6082,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u113 Z2615 113),(R Z6952 u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3818,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1205,(R (R Z4889 u8 8) u72 72),Z1205,Z1205⟩,⟨(R u103 Z2013 103),Z6274,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u103 Z2827 103),(R Z7352 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u106 Z504 106),Z4062,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1385,(R Z5211 u79 79),Z1385,Z1385⟩,⟨(R Z2240 u108 108),Z6484,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u60 Z3009 60),(R Z7660 u108 108),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z718 u80 80),Z4447,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1503 29),Z5694,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6662,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3299,(R (R Z7826 u64 64) u108 108),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1082 93),(R (R Z4809 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1827,Z6118,Z1827,Z1827⟩,⟨Z2681,Z7057,Z2681,Z2681⟩⟩,⟨⟨Z282,Z3863,Z282,Z282⟩,⟨(R u84 Z1245 84),(R Z4932 u79 79),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2042,Z6378,Z2042,Z2042⟩,⟨Z2859,Z7508,Z2859,Z2859⟩⟩,⟨⟨Z547,Z4142,Z547,Z547⟩,⟨Z1413,(R Z5266 u79 79),Z1413,Z1413⟩,⟨(R u45 Z2302 45),Z6520,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u60 Z3055 60),(R Z7698 u108 108),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u16 Z796 16),Z4555,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1535 93),Z5956,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2491 49),Z6690,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3333⟩⟩,⟨⟨⟨Z88,Z3674,Z88,Z88⟩,⟨Z1133,(R (R Z4829 u8 8) u72 72),Z1133,Z1133⟩,⟨Z1863,Z6162,Z1863,Z1863⟩,⟨Z2763,Z7165,Z2763,Z2763⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3885,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1316,Z5015,Z1316,Z1316⟩,⟨(R Z2082 u72 72),Z6416,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2878,(R Z7547 u108 108),Z2878,Z2878⟩⟩,⟨⟨(R u16 Z572 16),(R Z4215 u79 79),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u84 Z1447 84),Z5469,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2322 109),Z6588,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7726 u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u84 Z923 84),Z4719,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1590 93),(R Z6002 u108 108),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2523 49),(R Z6778 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3739,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1165,(R (R Z4853 u8 8) u72 72),Z1165,Z1165⟩,⟨(R u98 Z1951 98),Z6214,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2785,(R Z7291 u64 64),Z2785,Z2785⟩⟩,⟨⟨Z480,(R (R Z4011 u8 8) u72 72),Z480,Z480⟩,⟨Z1355,Z5106,Z1355,Z1355⟩,⟨Z2198,Z6450,Z2198,Z2198⟩,⟨Z2946,(R Z7614 u108 108),Z2946,Z2946⟩⟩,⟨⟨Z605,Z4350,Z605,Z605⟩,⟨(R u93 Z1487 93),Z5598,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2359 109),(R Z6626 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3211,(R Z7798 u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u84 Z1016 84),(R (R Z4753 u8 8) u72 72),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1654,Z6036,Z1654,Z1654⟩,⟨(R u49 Z2576 49),Z6857,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3574,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1036 84),(R (R (R Z4779 u8 8) u72 72) u79 79),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1789,Z6088,Z1789,Z1789⟩,⟨Z2628,(R Z6975 u108 108),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z221 65),Z3826,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z4894 u8 8) u72 72),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u103 Z2020 103),Z6350,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2831,(R (R Z7382 u64 64) u108 108),Z2831,Z2831⟩⟩,⟨⟨Z519,Z4082,Z519,Z519⟩,⟨Z1395,(R Z5224 u79 79),Z1395,Z1395⟩,⟨Z2249,(R Z6490 u64 64),Z2249,Z2249⟩,⟨Z3041,(R Z7669 u108 108),Z3041,Z3041⟩⟩,⟨⟨Z722,Z4466,Z722,Z722⟩,⟨(R u29 Z1507 29),Z5715,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u16 Z2450 16),(R Z6670 u64 64),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3306,(R (R Z7832 u64 64) u108 108),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3619,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1096,(R (R Z4814 u8 8) u72 72),Z1096,Z1096⟩,⟨Z1837,Z6134,Z1837,Z1837⟩,⟨(R u113 Z2713 113),(R Z7100 u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z292,Z3873,Z292,Z292⟩,⟨(R u29 Z1267 29),Z4957,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R Z2053 u8 8) u39 39),Z6386,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R Z2865 u64 64),Z7514,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z559 u79 79),Z4167,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1419,Z5427,Z1419,Z1419⟩,⟨(R u45 Z2309 45),Z6528,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u60 Z3062 60),Z7709,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4586,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1555 29),Z5974,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2506 113),(R Z6700 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3691,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1142,(R (R Z4836 u8 8) u72 72),Z1142,Z1142⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6178,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2772,Z7203,Z2772,Z2772⟩⟩,⟨⟨Z406,(R (R Z3978 u8 8) u72 72),Z406,Z406⟩,⟨Z1325,(R Z5059 u79 79),Z1325,Z1325⟩,⟨(R u109 Z2122 109),(R Z6424 u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2883,Z7559,Z2883,Z2883⟩⟩,⟨⟨(R u16 Z576 16),(R Z4239 u79 79),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u84 Z1456 84),Z5521,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2326 109),(R Z6598 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7732 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z4737 u8 8) u72 72),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u16 Z1612 16),Z6010,(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u49 Z2531 49),Z6809,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3762,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1180,(R (R Z4858 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u98 Z1962 98),Z6228,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2792,Z7323,Z2792,Z2792⟩⟩,⟨⟨Z488,(R (R Z4027 u8 8) u72 72),Z488,Z488⟩,⟨Z1360,Z5139,Z1360,Z1360⟩,⟨Z2212,Z6460,Z2212,Z2212⟩,⟨(R u106 Z2982 106),(R Z7629 u64 64),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4366,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1491 93),Z5607,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2363 109),(R Z6634 u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3235 u64 64),(R (R Z7802 u64 64) u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u84 Z1020 84),(R (R Z4757 u8 8) u72 72),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1658 u80 80),Z6050,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2587 49),(R Z6867 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3579,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1040 84),(R (R Z4799 u8 8) u72 72),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u103 Z1808 103),Z6096,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2651 u20 20),(R Z7009 u108 108),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z244,Z3830,Z244,Z244⟩,⟨Z1229,(R (R Z4900 u8 8) u72 72),Z1229,Z1229⟩,⟨(R u103 Z2024 103),Z6358,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2840,(R Z7397 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z529,Z4106,Z529,Z529⟩,⟨Z1404,(R Z5236 u79 79),Z1404,Z1404⟩,⟨(R u60 Z2259 60),Z6502,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3045,Z7676,Z3045,Z3045⟩⟩,⟨⟨(R u16 Z780 16),Z4494,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1527 93),Z5779,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2475,Z6678,Z2475,Z2475⟩,⟨(R Z3313 u124 124),Z7840,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3645,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1107,(R (R Z4820 u8 8) u72 72),Z1107,Z1107⟩,⟨(R u98 Z1847 98),(R Z6142 u108 108),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2737,Z7116,Z2737,Z2737⟩⟩,⟨⟨(R Z296 u72 72),Z3877,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1292 93),Z4979,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2058 103),Z6394,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2869,Z7534,Z2869,Z2869⟩⟩,⟨⟨(R Z563 u79 79),(R Z4194 u79 79),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u60 Z1426 60),Z5441,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2314 109),Z6572,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u60 Z3072 60),(R Z7715 u108 108),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4614,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1565 29),Z5982,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2511 113),(R Z6712 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3719,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1146,(R (R Z4840 u8 8) u72 72),Z1146,Z1146⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6192,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2776,(R Z7231 u108 108),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z3990 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1336,(R Z5071 u79 79),Z1336,Z1336⟩,⟨(R u106 Z2172 106),Z6432,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2891,Z7575,Z2891,Z2891⟩⟩,⟨⟨Z580,Z4314,Z580,Z580⟩,⟨(R u29 Z1472 29),Z5531,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2332 45),Z6606,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3181 u64 64),(R Z7776 u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u84 Z967 84),(R (R Z4741 u8 8) u72 72),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1637,Z6018,Z1637,Z1637⟩,⟨(R u113 Z2552 113),(R Z6832 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3465⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3774,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1195,(R (R Z4864 u8 8) u72 72),Z1195,Z1195⟩,⟨(R u98 Z1969 98),Z6246,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R Z2810 u39 39),(R Z7336 u108 108),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z496,(R (R Z4035 u8 8) u72 72),Z496,Z496⟩,⟨Z1369,Z5148,Z1369,Z1369⟩,⟨Z2230,(R Z6468 u108 108),Z2230,Z2230⟩,⟨(R Z2994 u124 124),Z7638,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4382,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1495 93),Z5645,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2385 45),(R Z6644 u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3246,Z7810,Z3246,Z3246⟩⟩,⟨⟨(R u84 Z1024 84),(R (R Z4763 u8 8) u72 72),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u106 (R u98 Z1749 98) 106),Z6066,(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨(R u49 Z2591 49),Z6872,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3546,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1029 84),(R (R (R Z4770 u8 8) u72 72) u79 79),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u106 (R u98 Z1755 98) 106),(R Z6076 u108 108),(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨(R u113 Z2612 113),Z6927,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3801,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1200,(R (R Z4872 u8 8) u72 72),Z1200,Z1200⟩,⟨(R u103 Z2008 103),(R Z6266 u108 108),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u103 Z2821 103),(R Z7346 u108 108),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u106 Z501 106),Z4050,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1382,Z5185,Z1382,Z1382⟩,⟨(R Z2237 u108 108),Z6478,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u60 Z3005 60),Z7654,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u16 Z682 16),Z4422,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1500,Z5666,Z1500,Z1500⟩,⟨(R u109 Z2409 109),Z6656,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3293,(R (R Z7822 u64 64) u108 108),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3595,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1070 93),(R (R Z4804 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1824,Z6106,Z1824,Z1824⟩,⟨(R u84 Z2670 84),Z7029,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R Z268 u8 8),Z3859,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u84 Z1238 84),Z4916,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u103 Z2029 103),Z6372,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2850,Z7504,Z2850,Z2850⟩⟩,⟨⟨Z541,(R Z4123 u79 79),Z541,Z541⟩,⟨Z1410,(R Z5258 u79 79),Z1410,Z1410⟩,⟨(R u45 Z2298 45),Z6512,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3050 u124 124),(R Z7684 u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u16 Z789 16),Z4531,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1532 93),Z5907,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6684,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3319,Z7849,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3658,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1117,(R (R Z4826 u8 8) u72 72),Z1117,Z1117⟩,⟨(R u98 Z1856 98),Z6156,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2754,(R Z7153 u108 108),Z2754,Z2754⟩⟩,⟨⟨(R Z321 u8 8),Z3882,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1309,Z4996,Z1309,Z1309⟩,⟨Z2067,Z6404,Z2067,Z2067⟩,⟨Z2874,Z7543,Z2874,Z2874⟩⟩,⟨⟨Z569,(R Z4210 u79 79),Z569,Z569⟩,⟨Z1442,Z5459,Z1442,Z1442⟩,⟨(R u109 Z2319 109),Z6582,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7721,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u84 Z920 84),Z4706,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1580 93),Z5996,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2519 113),Z6768,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1155,(R (R Z4848 u8 8) u72 72),Z1155,Z1155⟩,⟨(R Z1947 u34 34),(R Z6208 u108 108),(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨Z2782,(R Z7273 u108 108),Z2782,Z2782⟩⟩,⟨⟨Z460,(R (R Z4006 u8 8) u72 72),Z460,Z460⟩,⟨Z1352,Z5097,Z1352,Z1352⟩,⟨(R (R u106 Z2185 106) u108 108),Z6444,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u113 Z2933 113),(R Z7605 u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z593,Z4331,Z593,Z593⟩,⟨(R u93 Z1484 93),Z5550,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6616,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3207,Z7785,Z3207,Z3207⟩⟩,⟨⟨Z979,(R (R Z4749 u8 8) u72 72),Z979,Z979⟩,⟨Z1647,(R Z6028 u64 64),Z1647,Z1647⟩,⟨(R u113 Z2557 113),Z6851,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3564,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1033 84),(R (R (R Z4774 u8 8) u72 72) u79 79),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1765,Z6083,Z1765,Z1765⟩,⟨(R u113 Z2616 113),Z6956,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3821,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1210,(R (R Z4890 u8 8) u72 72),Z1210,Z1210⟩,⟨(R u103 Z2015 103),Z6280,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2828,Z7364,Z2828,Z2828⟩⟩,⟨⟨Z506,Z4066,Z506,Z506⟩,⟨Z1388,(R Z5217 u79 79),Z1388,Z1388⟩,⟨Z2241,Z6485,Z2241,Z2241⟩,⟨Z3018,Z7662,Z3018,Z3018⟩⟩,⟨⟨(R Z719 u80 80),Z4450,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1504 29),Z5697,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2420 109),Z6664,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3300,(R Z7828 u108 108),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1083 93),(R (R Z4811 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1828,Z6120,Z1828,Z1828⟩,⟨(R u49 Z2682 49),Z7083,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z283,Z3864,Z283,Z283⟩,⟨(R Z1251 u72 72),Z4952,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2044,Z6380,Z2044,Z2044⟩,⟨(R Z2861 u64 64),Z7509,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z548,Z4147,Z548,Z548⟩,⟨Z1414,(R Z5306 u79 79),Z1414,Z1414⟩,⟨(R u45 Z2303 45),Z6522,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u60 Z3056 60),Z7703,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4567,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1536 93),Z5958,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2495 49),Z6692,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3675,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1134,(R (R Z4832 u8 8) u72 72),Z1134,Z1134⟩,⟨(R Z1869 u108 108),Z6164,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2764,(R Z7169 u64 64),Z2764,Z2764⟩⟩,⟨⟨(R u103 Z342 103),Z3886,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1321,Z5017,Z1321,Z1321⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6418,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2880,(R (R Z7551 u64 64) u108 108),Z2880,Z2880⟩⟩,⟨⟨Z573,(R Z4219 u79 79),Z573,Z573⟩,⟨(R u84 Z1450 84),Z5472,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2323 109),Z6592,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7729 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z934,(R (R Z4733 u8 8) u72 72),Z934,Z934⟩,⟨(R u93 Z1592 93),(R Z6004 u108 108),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2524 49),Z6794,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1167,(R (R Z4854 u8 8) u72 72),Z1167,Z1167⟩,⟨Z1954,Z6216,Z1954,Z1954⟩,⟨Z2786,Z7308,Z2786,Z2786⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4014 u8 8) u72 72),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1356,Z5117,Z1356,Z1356⟩,⟨Z2199,Z6451,Z2199,Z2199⟩,⟨(R u60 Z2959 60),(R Z7616 u108 108),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4354,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1488 93),Z5599,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6628 u64 64),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R Z3232 u64 64),(R Z7799 u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u84 Z1017 84),(R (R Z4754 u8 8) u72 72),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1655 u80 80),Z6038,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2578 49),Z6858,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1037 84),(R (R (R Z4780 u8 8) u72 72) u79 79),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1791 u39 39),Z6090,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u60 Z2633 60),Z6979,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u65 Z226 65),Z3827,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R Z4896 u8 8) u72 72),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u103 Z2021 103),Z6352,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2832 103),Z7383,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z522,Z4087,Z522,Z522⟩,⟨Z1396,(R Z5230 u79 79),Z1396,Z1396⟩,⟨(R u60 Z2250 60),(R Z6492 u64 64),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3042,(R Z7670 u108 108),Z3042,Z3042⟩⟩,⟨⟨(R u16 Z729 16),Z4474,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1508 29),Z5716,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u16 Z2453 16),(R Z6672 u64 64),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3310,Z7833,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1098,(R (R Z4815 u8 8) u72 72),Z1098,Z1098⟩,⟨Z1838,Z6136,Z1838,Z1838⟩,⟨(R u113 Z2726 113),(R Z7106 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z293,Z3874,Z293,Z293⟩,⟨(R u93 Z1281 93),Z4961,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2054 u8 8) u39 39),Z6388,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R Z2866 u64 64),Z7517,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z560 u79 79),Z4170,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u60 Z1420 60),Z5432,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2310 45),(R Z6530 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u60 Z3066 60),Z7710,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4599,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1556 29),Z5976,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2507 113),Z6704,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3696,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1143,(R (R Z4837 u8 8) u72 72),Z1143,Z1143⟩,⟨(R u109 Z1905 109),Z6184,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2773,Z7207,Z2773,Z2773⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z3979 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1327,(R Z5063 u79 79),Z1327,Z1327⟩,⟨(R u109 Z2128 109),Z6426,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2884,(R Z7565 u64 64),Z2884,Z2884⟩⟩,⟨⟨(R u16 Z577 16),(R Z4246 u79 79),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R Z1462 u124 124),Z5522,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2328 109),(R Z6600 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3158,(R Z7769 u108 108),Z3158,Z3158⟩⟩,⟨⟨(R Z958 u20 20),(R (R Z4738 u8 8) u72 72),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u16 Z1620 16),Z6012,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u113 Z2549 113),Z6820,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3456⟩⟩,⟨⟨⟨Z139,Z3763,Z139,Z139⟩,⟨Z1184,(R (R Z4859 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u98 Z1963 98),Z6238,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2796,(R Z7325 u108 108),Z2796,Z2796⟩⟩,⟨⟨(R u106 Z489 106),(R (R Z4030 u8 8) u72 72),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1362,Z5143,Z1362,Z1362⟩,⟨Z2213,Z6462,Z2213,Z2213⟩,⟨(R u106 Z2989 106),Z7630,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4370,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1492 93),Z5612,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2364 109),(R Z6636 u108 108),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3237,Z7803,Z3237,Z3237⟩⟩,⟨⟨(R u84 Z1021 84),(R (R Z4758 u8 8) u72 72),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6054,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2588 49),(R (R Z6868 u64 64) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1041 84),(R (R Z4800 u8 8) u72 72),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u103 Z1809 103),(R Z6098 u64 64),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2660,Z7011,Z2660,Z2660⟩⟩,⟨⟨Z247,Z3842,Z247,Z247⟩,⟨Z1231,(R (R Z4903 u8 8) u72 72),Z1231,Z1231⟩,⟨(R u103 Z2025 103),Z6360,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2841,Z7489,Z2841,Z2841⟩⟩,⟨⟨Z531,Z4114,Z531,Z531⟩,⟨Z1406,(R Z5238 u79 79),Z1406,Z1406⟩,⟨(R u60 Z2261 60),Z6504,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R Z3046 u124 124),Z7679,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u16 Z781 16),Z4498,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1528 93),Z5781,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2482 u108 108),Z6680,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨(R Z3315 u124 124),Z7844,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3647,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1108,(R (R Z4821 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u98 Z1848 98),Z6146,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2746,(R Z7117 u64 64),Z2746,Z2746⟩⟩,⟨⟨(R Z297 u72 72),Z3878,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1293 93),Z4980,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2059 103),Z6396,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2870,(R Z7539 u108 108),Z2870,Z2870⟩⟩,⟨⟨(R Z564 u79 79),(R Z4198 u79 79),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u60 Z1429 60),Z5442,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2315 109),(R Z6574 u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7716 u108 108),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z883,Z4615,Z883,Z883⟩,⟨(R u29 Z1566 29),Z5984,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2512 113),Z6748,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3722,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1147,(R (R Z4843 u8 8) u72 72),Z1147,Z1147⟩,⟨Z1924,Z6198,Z1924,Z1924⟩,⟨Z2777,Z7235,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z3991 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1345,Z5089,Z1345,Z1345⟩,⟨(R u106 (R u98 Z2179 98) 106),Z6434,(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,⟨Z2892,Z7576,Z2892,Z2892⟩⟩,⟨⟨(R u16 Z582 16),Z4318,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1473 29),Z5532,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2333 45),Z6608,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3182 u64 64),(R Z7777 u108 108),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u84 Z968 84),(R (R Z4742 u8 8) u72 72),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1639,Z6020,Z1639,Z1639⟩,⟨(R u113 Z2553 113),(R Z6838 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3488⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3793,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1196,(R (R Z4866 u8 8) u72 72),Z1196,Z1196⟩,⟨Z1974,Z6248,Z1974,Z1974⟩,⟨(R Z2811 u39 39),Z7340,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z497,(R (R Z4042 u8 8) u72 72),Z497,Z497⟩,⟨Z1370,Z5152,Z1370,Z1370⟩,⟨Z2232,Z6470,Z2232,Z2232⟩,⟨Z2999,Z7639,Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4402,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1496 93),Z5648,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2386 45),(R Z6648 u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3258,(R Z7818 u108 108),Z3258,Z3258⟩⟩,⟨⟨(R u84 Z1025 84),(R (R Z4764 u8 8) u72 72),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u98 Z1750 98),Z6068,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u113 Z2602 113),Z6875,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3547,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1030 84),(R (R (R Z4771 u8 8) u72 72) u79 79),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u106 (R u98 Z1756 98) 106),Z6078,(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨(R u113 Z2613 113),Z6950,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3803,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1201,(R (R Z4874 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u103 Z2009 103),Z6270,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2822,Z7347,Z2822,Z2822⟩⟩,⟨⟨Z502,(R Z4054 u79 79),Z502,Z502⟩,⟨Z1383,(R Z5208 u79 79),Z1383,Z1383⟩,⟨(R Z2238 u108 108),Z6480,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u60 Z3006 60),Z7655,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z696,Z4434,Z696,Z696⟩,⟨(R u29 Z1501 29),Z5667,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6658,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3294,(R Z7823 u108 108),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3596,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u93 Z1076 93),(R (R Z4807 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1825,Z6114,Z1825,Z1825⟩,⟨(R u84 Z2673 84),(R Z7030 u64 64),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R Z270 u8 8),Z3860,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u84 Z1240 84),(R Z4922 u79 79),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2030,(R Z6374 u108 108),Z2030,Z2030⟩,⟨Z2853,(R Z7505 u108 108),Z2853,Z2853⟩⟩,⟨⟨Z542,Z4130,Z542,Z542⟩,⟨Z1411,(R Z5259 u79 79),Z1411,Z1411⟩,⟨(R u45 Z2299 45),Z6514,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3051,Z7685,Z3051,Z3051⟩⟩,⟨⟨(R u16 Z790 16),Z4534,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1533 93),Z5935,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6686 u64 64),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3320,(R Z7851 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3671,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1119,(R (R Z4827 u8 8) u72 72),Z1119,Z1119⟩,⟨(R u98 Z1857 98),Z6158,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2757,(R Z7154 u108 108),Z2757,Z2757⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3883,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1311,Z5002,Z1311,Z1311⟩,⟨Z2070,Z6408,Z2070,Z2070⟩,⟨Z2876,Z7544,Z2876,Z2876⟩⟩,⟨⟨(R u16 Z570 16),(R Z4211 u79 79),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u84 Z1444 84),Z5464,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2320 109),Z6584,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7724,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u84 Z921 84),Z4714,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1581 93),Z5998,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6770,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3737,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1158,(R (R Z4849 u8 8) u72 72),Z1158,Z1158⟩,⟨Z1948,Z6210,Z1948,Z1948⟩,⟨Z2783,Z7278,Z2783,Z2783⟩⟩,⟨⟨Z465,(R (R Z4007 u8 8) u72 72),Z465,Z465⟩,⟨Z1353,Z5102,Z1353,Z1353⟩,⟨Z2189,(R Z6446 u64 64),Z2189,Z2189⟩,⟨(R u113 Z2934 113),(R Z7612 u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z594,Z4334,Z594,Z594⟩,⟨(R u93 Z1485 93),Z5587,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2357 109),Z6620,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3208,Z7789,Z3208,Z3208⟩⟩,⟨⟨Z980,(R (R Z4750 u8 8) u72 72),Z980,Z980⟩,⟨Z1650,Z6030,Z1650,Z1650⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6854,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3566,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z1034 84),(R (R (R Z4775 u8 8) u72 72) u79 79),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1787 u39 39),Z6084,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2617 113),Z6973,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z194,Z3823,Z194,Z194⟩,⟨Z1216,(R (R Z4892 u8 8) u72 72),Z1216,Z1216⟩,⟨(R u103 Z2016 103),Z6288,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2829 103),(R Z7377 u108 108),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z512,Z4070,Z512,Z512⟩,⟨Z1391,(R Z5222 u79 79),Z1391,Z1391⟩,⟨Z2247,Z6486,Z2247,Z2247⟩,⟨Z3037,(R Z7667 u108 108),Z3037,Z3037⟩⟩,⟨⟨(R Z720 u80 80),Z4454,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1505 29),Z5700,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6666,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3304,(R Z7830 u108 108),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1091,(R (R Z4812 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1835,Z6122,Z1835,Z1835⟩,⟨Z2705,Z7084,Z2705,Z2705⟩⟩,⟨⟨Z290,Z3866,Z290,Z290⟩,⟨Z1254,Z4953,Z1254,Z1254⟩,⟨Z2047,Z6382,Z2047,Z2047⟩,⟨(R Z2862 u64 64),Z7510,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z554,Z4151,Z554,Z554⟩,⟨Z1416,Z5418,Z1416,Z1416⟩,⟨(R u45 Z2305 45),Z6524,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u60 Z3060 60),(R Z7705 u108 108),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4570,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1553,Z5962,Z1553,Z1553⟩,⟨(R u49 Z2497 49),Z6694,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3677,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1137,(R (R Z4833 u8 8) u72 72),Z1137,Z1137⟩,⟨Z1871,(R Z6168 u64 64),Z1871,Z1871⟩,⟨Z2770,(R Z7181 u108 108),Z2770,Z2770⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z3974 u8 8) u72 72),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1322,Z5027,Z1322,Z1322⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6420,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2881,Z7552,Z2881,Z2881⟩⟩,⟨⟨Z574,(R Z4231 u79 79),Z574,Z574⟩,⟨Z1451,Z5477,Z1451,Z1451⟩,⟨(R u109 Z2324 109),Z6594,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7730,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z936,(R (R (R Z4734 u8 8) u72 72) u79 79),Z936,Z936⟩,⟨(R u93 Z1594 93),Z6006,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2526 49),Z6798,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1170,(R (R Z4855 u8 8) u72 72),Z1170,Z1170⟩,⟨(R u98 Z1956 98),Z6218,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2787,Z7312,Z2787,Z2787⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4015 u8 8) u72 72),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1357,Z5128,Z1357,Z1357⟩,⟨Z2209,Z6452,Z2209,Z2209⟩,⟨(R Z2971 u42 42),Z7618,(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4362,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1489 93),Z5603,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z6630 u108 108),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R Z3233 u64 64),(R Z7800 u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u84 Z1018 84),(R (R Z4755 u8 8) u72 72),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1656 u80 80),Z6046,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2579 49),(R Z6863 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3577,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1038 84),(R (R (R Z4782 u8 8) u72 72) u79 79),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u103 Z1796 103),Z6092,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u60 Z2639 60),Z6987,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u65 Z227 65),Z3828,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R Z4897 u8 8) u72 72),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u103 Z2022 103),Z6354,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2833 103),Z7386,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z524,Z4099,Z524,Z524⟩,⟨Z1401,(R Z5231 u79 79),Z1401,Z1401⟩,⟨Z2251,Z6498,Z2251,Z2251⟩,⟨Z3043,(R Z7671 u108 108),Z3043,Z3043⟩⟩,⟨⟨Z750,Z4475,Z750,Z750⟩,⟨(R u29 Z1509 29),Z5748,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2456 u64 64),Z6674,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3311 u124 124),Z7834,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3642,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1101,(R (R Z4816 u8 8) u72 72),Z1101,Z1101⟩,⟨(R Z1839 u34 34),Z6138,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2731,Z7110,Z2731,Z2731⟩⟩,⟨⟨(R Z294 u72 72),Z3875,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1286 93),Z4964,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2055 u8 8) u39 39),Z6390,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2867,Z7520,Z2867,Z2867⟩⟩,⟨⟨(R Z561 u79 79),Z4182,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u60 Z1423 60),Z5434,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2312 45),(R Z6532 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u60 Z3067 60),(R Z7712 u108 108),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4606,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1557 29),Z5978,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2508 113),(R Z6708 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3716,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1144,(R (R Z4838 u8 8) u72 72),Z1144,Z1144⟩,⟨(R u109 Z1906 109),Z6186,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2774,Z7212,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z3982 u8 8) u72 72) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1329,(R Z5064 u79 79),Z1329,Z1329⟩,⟨(R u106 (R u98 Z2170 98) 106),Z6428,(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨Z2886,Z7567,Z2886,Z2886⟩⟩,⟨⟨(R u16 Z578 16),(R Z4247 u79 79),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u29 Z1469 29),Z5526,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2329,(R Z6602 u108 108),Z2329,Z2329⟩,⟨(R Z3179 u64 64),Z7770,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4739 u8 8) u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u16 Z1623 16),Z6014,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2550 113),Z6823,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3460⟩⟩,⟨⟨⟨Z141,Z3765,Z141,Z141⟩,⟨Z1191,(R (R Z4862 u8 8) u72 72),Z1191,Z1191⟩,⟨Z1966,Z6242,Z1966,Z1966⟩,⟨Z2805,Z7332,Z2805,Z2805⟩⟩,⟨⟨Z491,(R (R Z4031 u8 8) u72 72),Z491,Z491⟩,⟨Z1363,Z5144,Z1363,Z1363⟩,⟨Z2214,Z6464,Z2214,Z2214⟩,⟨(R u106 Z2991 106),(R Z7636 u108 108),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z618,Z4374,Z618,Z618⟩,⟨(R u93 Z1493 93),Z5621,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2365 109),(R Z6638 u108 108),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3242,Z7805,Z3242,Z3242⟩⟩,⟨⟨(R u84 Z1022 84),(R (R Z4759 u8 8) u72 72),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6056,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2589 49),Z6869,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3591,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1042,(R (R Z4801 u8 8) u72 72),Z1042,Z1042⟩,⟨(R Z1815 u97 97),(R Z6100 u64 64),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u84 Z2661 84),(R Z7016 u108 108),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z255,Z3847,Z255,Z255⟩,⟨(R u84 Z1232 84),Z4906,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u103 Z2026 103),Z6366,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2844,Z7493,Z2844,Z2844⟩⟩,⟨⟨Z534,Z4115,Z534,Z534⟩,⟨Z1407,(R Z5245 u79 79),Z1407,Z1407⟩,⟨(R u60 Z2262 60),(R Z6506 u108 108),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R Z3047 u124 124),Z7680,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u16 Z783 16),Z4510,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1529 93),Z5782,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6681,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨(R Z3316 u124 124),Z7846,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1109,(R (R Z4822 u8 8) u72 72),Z1109,Z1109⟩,⟨Z1850,Z6148,Z1850,Z1850⟩,⟨Z2748,Z7146,Z2748,Z2748⟩⟩,⟨⟨Z298,Z3879,Z298,Z298⟩,⟨(R u93 Z1299 93),Z4981,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2061 103),(R Z6398 u64 64),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2871,Z7540,Z2871,Z2871⟩⟩,⟨⟨Z565,(R Z4202 u79 79),Z565,Z565⟩,⟨(R u60 Z1432 60),Z5443,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2316 109),(R Z6576 u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7717 u64 64) u108 108),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z904 u20 20),Z4679,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1567 29),Z5986,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2514 113),Z6753,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3724,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1148,(R (R Z4844 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1940,Z6202,Z1940,Z1940⟩,⟨Z2779,(R Z7237 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z3994 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1347,Z5091,Z1347,Z1347⟩,⟨(R u106 (R u98 Z2180 98) 106),Z6436,(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,⟨Z2893,(R Z7577 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u16 Z583 16),Z4319,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u29 Z1474 29),Z5536,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2337 45),Z6610,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3183,(R Z7780 u108 108),Z3183,Z3183⟩⟩,⟨⟨(R u84 Z969 84),(R (R Z4745 u8 8) u72 72),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1641,Z6022,Z1641,Z1641⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6848,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,Z3489⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3794,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1197,(R (R Z4867 u8 8) u72 72),Z1197,Z1197⟩,⟨(R u103 Z2004 103),Z6252,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z2812 u39 39),Z7341,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z4043 u8 8) u72 72),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1375,Z5153,Z1375,Z1375⟩,⟨Z2233,Z6472,Z2233,Z2233⟩,⟨(R u60 Z3000 60),Z7640,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4406,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1497 93),Z5653,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2394 45),(R (R Z6649 u64 64) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3260,(R Z7819 u108 108),Z3260,Z3260⟩⟩,⟨⟨(R u84 Z1026 84),(R (R Z4766 u8 8) u72 72),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u98 Z1751 98),Z6070,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u113 Z2603 113),Z6876,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3550,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1031 84),(R (R (R Z4772 u8 8) u72 72) u79 79),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u106 (R u98 Z1758 98) 106),Z6080,(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩,⟨(R u113 Z2614 113),Z6951,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3811,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1203,(R (R Z4875 u8 8) u72 72),Z1203,Z1203⟩,⟨(R u103 Z2010 103),Z6272,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u103 Z2823 103),Z7351,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4055 u79 79),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1384,(R Z5209 u79 79),Z1384,Z1384⟩,⟨(R Z2239 u108 108),Z6482,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u60 Z3007 60),Z7658,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z715,Z4435,Z715,Z715⟩,⟨(R u29 Z1502 29),Z5671,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2411 109),Z6660,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3298,(R Z7825 u108 108),Z3298,Z3298⟩⟩⟩,⟨⟨⟨Z35,Z3613,Z35,Z35⟩,⟨(R u93 Z1077 93),(R (R Z4808 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1826,Z6116,Z1826,Z1826⟩,⟨(R Z2675 u124 124),(R Z7036 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z281,Z3861,Z281,Z281⟩,⟨Z1242,(R Z4927 u79 79),Z1242,Z1242⟩,⟨Z2041,(R Z6376 u108 108),Z2041,Z2041⟩,⟨Z2856,Z7506,Z2856,Z2856⟩⟩,⟨⟨Z546,Z4134,Z546,Z546⟩,⟨Z1412,(R Z5263 u79 79),Z1412,Z1412⟩,⟨(R u45 Z2301 45),Z6516,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u60 Z3054 60),(R Z7686 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u16 Z793 16),Z4539,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1534 93),Z5954,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2490 49),(R Z6688 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3321,(R Z7852 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3672,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1120,(R (R Z4828 u8 8) u72 72),Z1120,Z1120⟩,⟨(R u98 Z1860 98),Z6160,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2762,Z7158,Z2762,Z2762⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3884,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1315,Z5007,Z1315,Z1315⟩,⟨Z2073,Z6414,Z2073,Z2073⟩,⟨Z2877,(R Z7545 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u16 Z571 16),(R Z4214 u79 79),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1445,Z5468,Z1445,Z1445⟩,⟨(R u109 Z2321 109),Z6586,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7725,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u84 Z922 84),Z4718,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1583 93),Z6000,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2522,(R Z6772 u108 108),Z2522,Z2522⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3738,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1160,(R (R Z4850 u8 8) u72 72),Z1160,Z1160⟩,⟨(R Z1950 u34 34),Z6212,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2784,Z7285,Z2784,Z2784⟩⟩,⟨⟨Z471,(R (R Z4010 u8 8) u72 72),Z471,Z471⟩,⟨Z1354,Z5104,Z1354,Z1354⟩,⟨Z2197,(R Z6448 u64 64),Z2197,Z2197⟩,⟨Z2942,(R Z7613 u108 108),Z2942,Z2942⟩⟩,⟨⟨Z599,Z4347,Z599,Z599⟩,⟨(R u93 Z1486 93),Z5593,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2358 109),Z6624,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3209,(R Z7797 u108 108),Z3209,Z3209⟩⟩,⟨⟨Z988,(R (R (R Z4751 u8 8) u72 72) u79 79),Z988,Z988⟩,⟨(R Z1653 u80 80),Z6034,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2575,(R Z6856 u108 108),Z2575,Z2575⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3572,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1035 84),(R (R (R Z4778 u8 8) u72 72) u79 79),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1788 u39 39),Z6086,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2626,Z6974,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z195 1),Z3825,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z4893 u8 8) u72 72),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u103 Z2019 103),(R Z6292 u64 64),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2830 103),(R Z7381 u108 108),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z518,Z4074,Z518,Z518⟩,⟨Z1394,(R Z5223 u79 79),Z1394,Z1394⟩,⟨(R u60 Z2248 60),Z6488,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3038,(R Z7668 u108 108),Z3038,Z3038⟩⟩,⟨⟨(R Z721 u80 80),Z4463,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1506 29),Z5708,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2435,Z6668,Z2435,Z2435⟩,⟨Z3305,(R (R Z7831 u64 64) u108 108),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3617,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1095,(R (R Z4813 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1836,Z6124,Z1836,Z1836⟩,⟨(R u113 Z2708 113),Z7087,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z291,Z3868,Z291,Z291⟩,⟨(R u29 Z1255 29),Z4956,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2051 u39 39),Z6384,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R Z2864 u64 64),(R Z7511 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z558,Z4155,Z558,Z558⟩,⟨(R u60 Z1417 60),Z5420,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2306 45),Z6525,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z3061 60),Z7706,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4583,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1554 29),Z5966,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2505 49),Z6696,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3689,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1140,(R (R Z4834 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u45 Z1879 45),Z6170,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2771,Z7186,Z2771,Z2771⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z3975 u8 8) u72 72),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1323,(R Z5058 u79 79),Z1323,Z1323⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z6422 u108 108),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2882,Z7558,Z2882,Z2882⟩⟩,⟨⟨Z575,(R Z4234 u79 79),Z575,Z575⟩,⟨(R u84 Z1453 84),Z5510,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2325 109),Z6596,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7731 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z954,(R (R Z4736 u8 8) u72 72),Z954,Z954⟩,⟨Z1606,Z6008,Z1606,Z1606⟩,⟨(R u49 Z2529 49),(R Z6805 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3759,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1172,(R (R Z4857 u8 8) u72 72),Z1172,Z1172⟩,⟨(R u98 Z1957 98),Z6220,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2791,Z7320,Z2791,Z2791⟩⟩,⟨⟨Z486,(R (R Z4026 u8 8) u72 72),Z486,Z486⟩,⟨Z1359,Z5138,Z1359,Z1359⟩,⟨Z2210,Z6458,Z2210,Z2210⟩,⟨(R u106 Z2978 106),Z7625,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R Z615 u108 108),Z4363,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1490 93),Z5606,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z6632 u108 108),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨(R Z3234 u64 64),(R Z7801 u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u84 Z1019 84),(R (R Z4756 u8 8) u72 72),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1657 u80 80),Z6048,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2586 49),(R Z6864 u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3578,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1039 84),(R (R (R Z4783 u8 8) u72 72) u79 79),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u103 Z1798 103),Z6094,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u60 Z2645 60),Z7004,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u65 Z239 65),Z3829,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u84 Z1228 84),(R (R Z4899 u8 8) u72 72),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u103 Z2023 103),Z6356,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2835,Z7390,Z2835,Z2835⟩⟩,⟨⟨Z525,Z4102,Z525,Z525⟩,⟨Z1402,(R Z5234 u79 79),Z1402,Z1402⟩,⟨(R u60 Z2252 60),Z6500,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3044,(R (R Z7672 u64 64) u108 108),Z3044,Z3044⟩⟩,⟨⟨(R u16 Z778 16),Z4491,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u29 Z1510 29),Z5774,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2469,Z6676,Z2469,Z2469⟩,⟨(R Z3312 u124 124),Z7835,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3644,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1102,(R (R Z4817 u8 8) u72 72),Z1102,Z1102⟩,⟨(R u98 Z1845 98),Z6140,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2734,(R Z7111 u108 108),Z2734,Z2734⟩⟩,⟨⟨(R Z295 u72 72),Z3876,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1287 93),Z4969,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2057 103),Z6392,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2868,Z7531,Z2868,Z2868⟩⟩,⟨⟨Z562,Z4183,Z562,Z562⟩,⟨Z1425,Z5439,Z1425,Z1425⟩,⟨(R u109 Z2313 109),Z6570,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u60 Z3068 60),(R Z7713 u108 108),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4607,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1564 29),Z5980,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2510 113),(R Z6710 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3718,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1145,(R (R Z4839 u8 8) u72 72),Z1145,Z1145⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6188,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2775,(R Z7214 u64 64),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z3983 u8 8) u72 72) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1330,(R Z5068 u79 79),Z1330,Z1330⟩,⟨(R u106 (R u98 Z2171 98) 106),Z6430,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨Z2889,(R Z7571 u108 108),Z2889,Z2889⟩⟩,⟨⟨Z579,(R Z4250 u79 79),Z579,Z579⟩,⟨(R u29 Z1471 29),Z5528,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2331 45),(R Z6604 u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3180 u64 64),Z7771,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4740 u8 8) u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1628 u64 64),Z6016,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R Z6828 u64 64),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3463⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3767,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1193,(R (R Z4863 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u98 Z1968 98),Z6244,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2809,Z7334,Z2809,Z2809⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4034 u8 8) u72 72),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1368,Z5146,Z1368,Z1368⟩,⟨Z2229,(R Z6466 u108 108),Z2229,Z2229⟩,⟨(R u106 Z2992 106),Z7637,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4378,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1494 93),Z5623,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2383 45),(R Z6640 u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3243,Z7806,Z3243,Z3243⟩⟩,⟨⟨(R u84 Z1023 84),(R (R Z4762 u8 8) u72 72),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6058,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2590 49),Z6870,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3593,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1044 29),(R (R Z4802 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1818,Z6102,Z1818,Z1818⟩,⟨(R u84 Z2664 84),(R Z7017 u108 108),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z256,Z3854,Z256,Z256⟩,⟨(R u84 Z1234 84),Z4910,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u103 Z2027 103),Z6368,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2846,Z7501,Z2846,Z2846⟩⟩,⟨⟨Z536,Z4118,Z536,Z536⟩,⟨Z1408,(R Z5246 u79 79),Z1408,Z1408⟩,⟨(R Z2264 u42 42),(R Z6508 u108 108),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3048 u124 124),(R Z7681 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u16 Z784 16),Z4515,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1530 93),Z5788,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6682,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3317,(R Z7847 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1111,(R (R Z4824 u8 8) u72 72),Z1111,Z1111⟩,⟨Z1851,Z6150,Z1851,Z1851⟩,⟨Z2749,Z7147,Z2749,Z2749⟩⟩,⟨⟨(R Z299 u72 72),Z3880,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1304,Z4991,Z1304,Z1304⟩,⟨(R u103 Z2062 103),(R Z6400 u64 64),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2872,Z7541,Z2872,Z2872⟩⟩,⟨⟨(R u16 Z566 16),(R Z4203 u79 79),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1440,Z5453,Z1440,Z1440⟩,⟨(R u109 Z2317 109),Z6578,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7719,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z906 u20 20),Z4687,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1568 29),Z5988,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2515 113),(R Z6757 u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3729,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1149,(R (R Z4845 u8 8) u72 72),Z1149,Z1149⟩,⟨(R Z1945 u34 34),Z6204,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2780,(R Z7241 u108 108),Z2780,Z2780⟩⟩,⟨⟨Z455,(R (R Z3998 u8 8) u72 72),Z455,Z455⟩,⟨Z1348,Z5092,Z1348,Z1348⟩,⟨(R u106 Z2181 106),Z6438,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u113 Z2921 113),(R Z7581 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z584 16),Z4322,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1477 29),Z5546,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2338 45),Z6612,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3195,Z7782,Z3195,Z3195⟩⟩,⟨⟨(R u84 Z970 84),(R (R Z4746 u8 8) u72 72),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1643,Z6024,Z1643,Z1643⟩,⟨(R u113 Z2555 113),(R Z6849 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3491⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3799,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1198,(R (R Z4870 u8 8) u72 72),Z1198,Z1198⟩,⟨(R u103 Z2006 103),Z6258,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u103 Z2816 103),Z7344,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z499,(R (R Z4046 u8 8) u72 72),Z499,Z499⟩,⟨Z1380,Z5155,Z1380,Z1380⟩,⟨Z2235,Z6474,Z2235,Z2235⟩,⟨(R u60 Z3002 60),Z7641,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4414,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1498 93),Z5658,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2395 45),(R (R Z6652 u64 64) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3261,(R Z7820 u108 108),Z3261,Z3261⟩⟩,⟨⟨(R u84 Z1027 84),(R (R Z4767 u8 8) u72 72),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u106 (R u98 Z1752 98) 106),Z6072,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨(R u113 Z2604 113),Z6896,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3540⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33385 ok33385)
