import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s22739 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117659287601196) (lf 57349) (lf 57349)) (node (lf 15771984011) (lf 1107982274886811662) (lf 15771984011) (lf 15771984011)) (node (lf 1728595) (lf 1044943972181147718) (lf 1728595) (lf 1728595)) (lf 66528305946681)) (node (node (lf 145138219294726) (lf 1135017068535447592) (lf 145138219294726) (lf 145138219294726)) (node (lf 105564995944616) (lf 7305649325995941199894) (lf 105564995944616) (lf 105564995944616)) (lf 15101305045) (lf 3178765)) (node (node (lf 954862087049461892) (lf 738675560972320788) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 516157) (lf 1044925280483213348) (lf 516157) (lf 516157)) (lf 7047274535) (lf 3342663)) (node (node (lf 125906229469349) (lf 1071986464089030764) (lf 125906229469349) (lf 125906229469349)) (node (lf 565315) (lf 127555160834104) (lf 565315) (lf 565315)) (lf 7986913395) (lf 783718705078321192))) (node (node (node (lf 1089541) (lf 116560312827956) (lf 1089541) (lf 1089541)) (node (lf 130304007577765) (lf 792716007721582612) (lf 130304007577765) (lf 130304007577765)) (node (lf 134704470319301) (lf 9076897090125446414440) (lf 134704470319301) (lf 134704470319301)) (lf 2072701)) (node (node (lf 13624254603) (lf 1117015864970772532) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025198314593337380) (lf 140749300744214) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 140752589668572) (lf 3473695)) (node (node (lf 100615985488019) (lf 96768030367780) (lf 100615985488019) (lf 100615985488019)) (node (lf 1400987) (lf 9002902910864219226148) (lf 1400987) (lf 1400987)) (lf 15503777959) (lf 3162467)) (node (node (lf 88859811120682653817520134) (lf 7231871349203642138632) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377215173) (lf 130853695766616) (lf 125908377215173) (lf 125908377215173)) (lf 112434676557187076642734132) (lf 819754099167117364))) (node (node (node (lf 11074117765) (lf 136352327729216) (lf 11074117765) (lf 11074117765)) (node (lf 34637770711055) (lf 747678907909849108) (lf 34637770711055) (lf 34637770711055)) (lf 118211661586583) (lf 140753999085790)) (node (node (lf 25840603750407) (lf 123159531028564) (lf 25840603750407) (lf 25840603750407)) (node (lf 65424767508519) (lf 1044917583902081046) (lf 65424767508519) (lf 65424767508519)) (lf 1892515) (lf 3457325)) (node (node (lf 156136825651212) (lf 1044926383417786406) (lf 156136825651212) (lf 156136825651212)) (node (lf 12685058221) (lf 1153055656032239652) (lf 12685058221) (lf 12685058221)) (lf 1925227) (lf 3416479)) (node (node (lf 31338833174537) (lf 140746615619592) (lf 31338833174537) (lf 31338833174537)) (node (lf 8486466154191170060422) (lf 108857557303352) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 134705544077493) (lf 136353133387896))) (node (node (node (lf 9597689991) (lf 16913268860) (lf 9597689991) (lf 9597689991)) (node (lf 131404458746023) (lf 891794095985967124) (lf 131404458746023) (lf 131404458746023)) (lf 1007709) (lf 3187075)) (node (node (lf 14161207443) (lf 1098963530357309448) (lf 14161207443) (lf 14161207443)) (node (lf 1107986125593821334) (lf 9002758795676143108132) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 7852564517) (lf 3350935)) (node (node (lf 352291) (lf 10402594872) (lf 352291) (lf 352291)) (node (lf 1564855) (lf 1153029267886997542) (lf 1564855) (lf 1564855)) (lf 139104127393965) (lf 1671363)) (node (node (lf 128104447385737) (lf 8707529813608332689422) (lf 128104447385737) (lf 128104447385737)) (node (lf 1053954476615417994) (lf 140753326932024) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 16577880279) (lf 136350046027806)))) (node (node (node (node (lf 1106053) (lf 98967723868206) (lf 1106053) (lf 1106053)) (node (lf 11068532865973856059428) (lf 140747018272782) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14295916691) (lf 9076843028238220197958) (lf 14295916691) (lf 14295916691)) (lf 13872496543862660726840)) (node (node (lf 110512261111943) (lf 123158725492780) (lf 110512261111943) (lf 110512261111943)) (node (lf 12148170899) (lf 747680005273993238) (lf 12148170899) (lf 12148170899)) (lf 16980353237) (lf 3162391)) (node (node (lf 10256632915856606773254) (lf 891797948303196180) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 417835) (lf 140748494667812) (lf 417835) (lf 417835)) (lf 7986798663) (lf 3359063)) (node (node (lf 125906229436549) (lf 792711608869699592) (lf 125906229436549) (lf 125906229436549)) (node (lf 1614019) (lf 135251742343224) (lf 1614019) (lf 1614019)) (lf 16577880243) (lf 112161461657640))) (node (node (node (lf 4630585349) (lf 105565330604086) (lf 4630585349) (lf 4630585349)) (node (lf 103915460010125) (lf 6125057704176870785044) (lf 103915460010125) (lf 103915460010125)) (node (lf 1098999269653364932) (lf 1153056760375722092) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 114852565098911132447113276)) (node (node (lf 1155085) (lf 963880283634581558) (lf 1155085) (lf 1155085)) (node (lf 134702322573461) (lf 1062931982679736342) (lf 134702322573461) (lf 134702322573461)) (lf 827427) (lf 3260709)) (node (node (lf 118208171532423) (lf 90170356072484) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575917) (lf 1062939679261392932) (lf 4362575917) (lf 4362575917)) (lf 136904835915977) (lf 3309929)) (node (node (lf 100616656707719) (lf 9002758780282980319240) (lf 100616656707719) (lf 100616656707719)) (node (lf 7822338331541218279556) (lf 1062977067220303976) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 139104664576213) (lf 954870335466537012))) (node (node (node (lf 13221798021) (lf 1835208) (lf 13221798021) (lf 13221798021)) (node (lf 11142328850567594852366) (lf 891809493175287828) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 135804116066455) (lf 135255903944894)) (node (node (lf 96217938911367) (lf 698139315229851656) (lf 96217938911367) (lf 96217938911367)) (node (lf 93696104730989123407855654) (lf 8707908120375079010326) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1990851) (lf 3506479)) (node (node (lf 1288081174635470870) (lf 11812167736) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1564735) (lf 1044931881714122790) (lf 1564735) (lf 1564735)) (lf 16040943819) (lf 3539325)) (node (node (lf 57728185999397) (lf 9076861008551869251592) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595147913) (lf 1107994367903711288) (lf 128106595147913) (lf 128106595147913)) (lf 9150688575524852891828) (lf 1135023665269669972))) (node (node (node (lf 10134610055) (lf 7084333443002902364200) (lf 10134610055) (lf 10134610055)) (node (lf 8781505959783715651750) (lf 1071938082557329428) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1810635) (lf 3285391)) (node (node (lf 3556941843) (lf 96767426265100) (lf 3556941843) (lf 3556941843)) (node (lf 31339772813353) (lf 882802294994272292) (lf 31339772813353) (lf 31339772813353)) (lf 15638241477) (lf 3473729)) (node (node (lf 1400995) (lf 135250333057080) (lf 1400995) (lf 1400995)) (node (lf 1581121) (lf 1044926379995103270) (lf 1581121) (lf 1581121)) (lf 1135037413930401964) (lf 1835075)) (node (node (lf 8560081976655523119240) (lf 738668407972724750) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 121509793800333) (lf 891820484265033796) (lf 121509793800333) (lf 121509793800333)) (lf 16577781943) (lf 105564391079976)))) (node (node (node (node (lf 1597573) (lf 13691633710) (lf 1597573) (lf 1597573)) (node (lf 97318390292645) (lf 1062927584633487374) (lf 97318390292645) (lf 97318390292645)) (node (lf 8929188018558074372242) (lf 1099005860212703320) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 141303956283625)) (node (node (lf 13490266249) (lf 1008905284254859310) (lf 13490266249) (lf 13490266249)) (node (lf 16308920467) (lf 96767090032662) (lf 16308920467) (lf 16308920467)) (lf 778271) (lf 3375389)) (node (node (lf 12282159251) (lf 738675561106538518) (lf 12282159251) (lf 12282159251)) (node (lf 1548467) (lf 8707745998485074772004) (lf 1548467) (lf 1548467)) (lf 16577798375) (lf 3277145)) (node (node (lf 8412526037914533249156) (lf 7231862342004387381256) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1613893) (lf 1044942877501489220) (lf 1613893) (lf 1613893)) (lf 68727329415221) (lf 819749701120606252))) (node (node (node (lf 2483200005) (lf 15033876534) (lf 2483200005) (lf 2483200005)) (node (lf 6936768500368374268044) (lf 7305649324896429572116) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1098999269653250196) (lf 1153060609204256956)) (node (node (lf 94567463469188) (lf 954873085050912832) (lf 94567463469188) (lf 94567463469188)) (node (lf 846776247694688404) (lf 882787996242837526) (lf 846776247694688404) (lf 846776247694688404)) (lf 1892581) (lf 3211559)) (node (node (lf 10134659209) (lf 1098968479434702884) (lf 10134659209) (lf 10134659209)) (node (lf 499765) (lf 8707908128071660404772) (lf 499765) (lf 499765)) (lf 128108474212521) (lf 3277175)) (node (node (lf 8486322024707362447522) (lf 96766150770696) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1630279) (lf 1071986465498316908) (lf 1630279) (lf 1630279)) (lf 139104933028053) (lf 963877534855512118))) (node (node (node (lf 2617319431) (lf 16644669560) (lf 2617319431) (lf 2617319431)) (node (lf 105015240155303) (lf 891794094777892884) (lf 105015240155303) (lf 105015240155303)) (lf 1108003719927611542) (lf 17249018081)) (node (node (lf 95668115988618) (lf 96767426232328) (lf 95668115988618) (lf 95668115988618)) (node (lf 135801968418983) (lf 9076897045045469675542) (lf 135801968418983) (lf 135801968418983)) (lf 7315726437) (lf 3359031)) (node (node (lf 12819095695) (lf 127555161251944) (lf 12819095695) (lf 12819095695)) (node (lf 4228309039) (lf 891803990382542886) (lf 4228309039) (lf 4228309039)) (lf 8389501035) (lf 11274616867)) (node (node (lf 97318121824421) (lf 8707529812508821061644) (lf 97318121824421) (lf 97318121824421)) (node (lf 1044945627757707400) (lf 130849266401336) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 66528440148023) (lf 98966650126366))) (node (node (node (lf 13355901063) (lf 1008905283852206120) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959233624260750) (lf 1153049057888632852) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1826971) (lf 3449251)) (node (node (lf 10182981059645083369476) (lf 747682759824424974) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524279136297) (lf 1062946280089419812) (lf 66524279136297) (lf 66524279136297)) (lf 15906676901) (lf 3195205)) (node (node (lf 29139809902597) (lf 1071964473856475204) (lf 29139809902597) (lf 29139809902597)) (node (lf 175926223028284) (lf 8707908129171172032550) (lf 175926223028284) (lf 175926223028284)) (lf 909359) (lf 16912449603)) (node (node (lf 1400875) (lf 8560027918612425900046) (lf 1400875) (lf 1400875)) (node (lf 1062962225558880396) (lf 1071964470836396100) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 66528440393833) (lf 136350717116456)))) (node (node (node (node (lf 1597575) (lf 138550143057966) (lf 1597575) (lf 1597575)) (node (lf 130303739125925) (lf 9076861011850404134926) (lf 130303739125925) (lf 130303739125925)) (node (lf 64327403610133) (lf 1108015258624950360) (lf 64327403610133) (lf 64327403610133)) (lf 136905708437736)) (node (node (lf 2885787659) (lf 112163609280564) (lf 2885787659) (lf 2885787659)) (node (lf 31339638464533) (lf 1044931880640380950) (lf 31339638464533) (lf 31339638464533)) (lf 14967038111) (lf 3522845)) (node (node (lf 14429708439) (lf 882790749182656534) (lf 14429708439) (lf 14429708439)) (node (lf 1564843) (lf 891802892078989348) (lf 1564843) (lf 1564843)) (lf 16040911047) (lf 3490139)) (node (node (lf 56628540153895) (lf 9002749773083725561864) (lf 56628540153895) (lf 56628540153895)) (node (lf 11953940565910645915652) (lf 1107994371796418630) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 68727329300533) (lf 954857689941966892))) (node (node (node (lf 10000343173) (lf 13691781184) (lf 10000343173) (lf 10000343173)) (node (lf 8707709974640019669132) (lf 9076536755975767752724) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 65426915254295) (lf 17249001711)) (node (node (lf 112161729912964) (lf 1117015865776078912) (lf 112161729912964) (lf 112161729912964)) (node (lf 9002857884217955877012) (lf 891795195497594902) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1876131) (lf 3457321)) (node (node (lf 1302683) (lf 91269867438118) (lf 1302683) (lf 1302683)) (node (lf 1024061) (lf 9003074047650059616292) (lf 1024061) (lf 1024061)) (lf 1049465172316979368) (lf 3187075)) (node (node (lf 1384489) (lf 74772696727560) (lf 1384489) (lf 1384489)) (node (lf 127008023044231) (lf 891820483057057848) (lf 127008023044231) (lf 127008023044231)) (lf 136905641074869) (lf 116561655005219))) (node (node (node (lf 4764852231) (lf 138552693194836) (lf 4764852231) (lf 4764852231)) (node (lf 131403519221903) (lf 1098959680723943444) (lf 131403519221903) (lf 131403519221903)) (lf 189121973370964) (lf 141304224751809)) (node (node (lf 10134659219) (lf 85221278679048) (lf 10134659219) (lf 10134659219)) (node (lf 135801968320663) (lf 7305658340891777351716) (lf 135801968320663) (lf 135801968320663)) (lf 7852630117) (lf 3277113)) (node (node (lf 1843393) (lf 135251742646390) (lf 1843393) (lf 1843393)) (node (lf 12953575599) (lf 1098969576328593446) (lf 12953575599) (lf 12953575599)) (lf 130307900154029) (lf 12885450816)) (node (node (lf 128104984289447) (lf 76971719983116) (lf 128104984289447) (lf 128104984289447)) (node (lf 1663051) (lf 1099005860212703288) (lf 1663051) (lf 1663051)) (lf 16712130791) (lf 13691502622))) (node (node (node (lf 1188972292462395396) (lf 7896026211044618059816) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 106114751766697) (lf 6125057705276382412822) (lf 106114751766697) (lf 106114751766697)) (lf 999920077649821850) (lf 3211529)) (node (node (lf 12147925125) (lf 1044920335231418382) (lf 12147925125) (lf 12147925125)) (node (lf 66524816023593) (lf 140749300858916) (lf 66524816023593) (lf 66524816023593)) (lf 1892455) (lf 3162439)) (node (node (lf 88255274414894044026257412) (lf 127553751547992) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197728433) (lf 1153051258119880742) (lf 141300197728433) (lf 141300197728433)) (lf 909421) (lf 819744752982736926)) (node (node (lf 11611234443) (lf 792724803412082702) (lf 11611234443) (lf 11611234443)) (node (lf 909383) (lf 1153049061109858372) (lf 909383) (lf 909383)) (lf 66528440295481) (lf 105564659515436))))) (node (node (node (node (node (lf 155653) (lf 15033794604) (lf 155653) (lf 155653)) (node (lf 1417261) (lf 78071231610894) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 1071965570348023878) (lf 5839167571) (lf 5839167571)) (lf 66527500640313)) (node (node (lf 145138219294724) (lf 1117015864165466152) (lf 145138219294724) (lf 145138219294724)) (node (lf 1466419) (lf 8560027923010472411158) (lf 1466419) (lf 1466419)) (lf 15101305037) (lf 3195149)) (node (node (lf 1237015) (lf 747682760227078164) (lf 1237015) (lf 1237015)) (node (lf 499763) (lf 1062939679261130788) (lf 499763) (lf 499763)) (lf 7986864231) (lf 3375445)) (node (node (lf 125905424130181) (lf 1099008061853302892) (lf 125905424130181) (lf 125905424130181)) (node (lf 581699) (lf 129754184122424) (lf 581699) (lf 581699)) (lf 16577896691) (lf 810740302842593320))) (node (node (node (lf 872488965) (lf 15033860148) (lf 872488965) (lf 872488965)) (node (lf 103915728511117) (lf 7305586274501646270484) (lf 103915728511117) (lf 103915728511117)) (node (lf 117112149942421) (lf 9076870070726705397868) (lf 117112149942421) (lf 117112149942421)) (lf 14020088513050675347516)) (node (node (lf 13624270987) (lf 900825490804703286) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593337364) (lf 891795194289520662) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 843877) (lf 3490079)) (node (node (lf 118208171532435) (lf 90170355810340) (lf 118208171532435) (lf 118208171532435)) (node (lf 855787295240175770) (lf 9076689887159191650340) (lf 855787295240175770) (lf 855787295240175770)) (lf 1908841) (lf 3178857)) (node (node (lf 88859811120685952352403462) (lf 747672310840082440) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111478853765) (lf 134152230699096) (lf 117111478853765) (lf 117111478853765)) (lf 139104933028083) (lf 109963243708468))) (node (node (node (lf 13221601413) (lf 138551351017536) (lf 13221601413) (lf 13221601413)) (node (lf 61026049777679) (lf 8560036929110215540756) (lf 61026049777679) (lf 61026049777679)) (lf 135804116164759) (lf 140753999085758)) (node (node (lf 2080497671) (lf 1117009269511618644) (lf 2080497671) (lf 2080497671)) (node (lf 65424767508503) (lf 1062931982679998486) (lf 65424767508503) (lf 65424767508503)) (lf 1990891) (lf 3359023)) (node (node (lf 1302559) (lf 1062940781927301158) (lf 1302559) (lf 1302559)) (node (lf 16980091061) (lf 96768163774502) (lf 16980091061) (lf 16980091061)) (lf 16040960235) (lf 3441021)) (node (node (lf 57728185999399) (lf 1153029265873731592) (lf 57728185999399) (lf 57728185999399)) (node (lf 1035945575395639430) (lf 1044943972181000248) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 9298276040563618513108) (lf 963886879429279828))) (node (node (node (lf 10134560903) (lf 138555109113976) (lf 10134560903) (lf 10134560903)) (node (lf 131403384938639) (lf 8560181044298291658772) (lf 131403384938639) (lf 131403384938639)) (lf 12765696389844770111562) (lf 3195139)) (node (node (lf 14161436819) (lf 1107970729612066824) (lf 14161436819) (lf 14161436819)) (node (lf 1107989974220062870) (lf 9076545771971115532324) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 6778560549) (lf 3375425)) (node (node (lf 417827) (lf 127553751547960) (lf 417827) (lf 417827)) (node (lf 12819226783) (lf 891803991590617126) (lf 12819226783) (lf 12819226783)) (lf 1135037413930598604) (lf 14362001443)) (node (node (lf 128104984289417) (lf 6051207674188580175886) (lf 128104984289417) (lf 128104984289417)) (node (lf 130305886871749) (lf 140753461166136) (lf 130305886871749) (lf 130305886871749)) (lf 16577880247) (lf 138549069316126)))) (node (node (node (node (lf 1138821) (lf 100067235512366) (lf 1138821) (lf 1138821)) (node (lf 11068532857727317475340) (lf 8560172033800502018062) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16309215443) (lf 9076861042636729712710) (lf 16309215443) (lf 16309215443)) (lf 141303956300021)) (node (node (lf 11342520453) (lf 954875282731991084) (lf 11342520453) (lf 11342520453)) (node (lf 16308936883) (lf 7305658333195195957270) (lf 16308936883) (lf 16308936883)) (lf 16980353229) (lf 3211543)) (node (node (lf 10256777044238822162438) (lf 1044920335634071572) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1007659) (lf 7305793448880598712356) (lf 1007659) (lf 1007659)) (lf 7986798631) (lf 3424599)) (node (node (lf 6641602578041397330052) (lf 6125057697579801018376) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630403) (lf 17181311032) (lf 1630403) (lf 1630403)) (lf 16309182643) (lf 963862685005709347))) (node (node (node (lf 1409392645) (lf 13423263798) (lf 1409392645) (lf 1409392645)) (node (lf 130304812884133) (lf 792723704303091732) (lf 130304812884133) (lf 130304812884133)) (lf 990909030104334484) (lf 141304224719085)) (node (node (lf 1206988890263601156) (lf 123158725574710) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 103915996881045) (lf 1098960780235571222) (lf 103915996881045) (lf 103915996881045)) (lf 843843) (lf 3309861)) (node (node (lf 118209782145159) (lf 1044925283906158628) (lf 118209782145159) (lf 118209782145159)) (node (lf 532541) (lf 1071946878650351652) (lf 532541) (lf 532541)) (lf 128108608430249) (lf 3285391)) (node (node (lf 100617059360903) (lf 1153012773199069192) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412634141899923931268) (lf 1071984266475061352) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 139104664576181) (lf 1116991674574110772))) (node (node (node (lf 1105927) (lf 16913072252) (lf 1105927) (lf 1105927)) (node (lf 11142328850567594819598) (lf 96766956077076) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1108007568553951430) (lf 17249050873)) (node (node (lf 783713206178758790) (lf 698140414741495816) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93696104730989123407855638) (lf 9003056025554968707094) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1990819) (lf 3391797)) (node (node (lf 1288081174635470862) (lf 107763951951940) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 4362592311) (lf 1098975077242667046) (lf 4362592311) (lf 4362592311)) (lf 16040943787) (lf 3383707)) (node (node (lf 57727112224777) (lf 1153051256106614792) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595131529) (lf 140750776483896) (lf 128106595131529) (lf 128106595131529)) (lf 9298262528114529304756) (lf 1135043456478969976))) (node (node (node (lf 11208351879) (lf 9150368779262130241576) (lf 11208351879) (lf 11208351879)) (node (lf 8781442908838841073806) (lf 8707908119275567382548) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1810587) (lf 3318163)) (node (node (lf 3556941829) (lf 85221546852364) (lf 3556941829) (lf 3556941829)) (node (lf 66524279136309) (lf 891809494249029668) (lf 66524279136309) (lf 66524279136309)) (lf 15638241445) (lf 3522881)) (node (node (lf 1466531) (lf 891820488761327684) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702584) (lf 1062940778773020710) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1135037413527748780) (lf 1835203)) (node (node (lf 1044928033423917192) (lf 7231862345302922264590) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130305886822541) (lf 9076689904751377694788) (lf 130305886822541) (lf 130305886822541)) (lf 16577650871) (lf 13691584552)))) (node (node (node (node (lf 1138823) (lf 117659421818926) (lf 1138823) (lf 1138823)) (node (lf 97318390292621) (lf 1071934784022446094) (lf 97318390292621) (lf 97318390292621)) (node (lf 1744981) (lf 1108013059601662040) (lf 1744981) (lf 1744981)) (lf 1153058410315284712)) (node (node (lf 900812293645844612) (lf 1117015864568119342) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8929043885775664726162) (lf 882802294054748182) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 15101321431) (lf 3391773)) (node (node (lf 14429642899) (lf 747682760361295894) (lf 14429642899) (lf 14429642899)) (node (lf 1548459) (lf 8781532974780047196196) (lf 1548459) (lf 1548459)) (lf 15638257863) (lf 3293529)) (node (node (lf 8412526040113556504708) (lf 738665111585325064) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1459221260487139394) (lf 108863463030854) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 68727597867093) (lf 109962706837548))) (node (node (node (lf 4630683653) (lf 136351656640566) (lf 4630683653) (lf 4630683653)) (node (lf 8707709976289488486564) (lf 738671708655091732) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1761367) (lf 1153060609204125884)) (node (node (lf 112159649513604) (lf 963880284305670208) (lf 112159649513604) (lf 112159649513604)) (node (lf 1098981675319574692) (lf 8560172038198548529174) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 1925349) (lf 3260711)) (node (node (lf 1237129) (lf 1107975678689460260) (lf 1237129) (lf 1237129)) (node (lf 8389107765) (lf 8781695104366632828964) (lf 8389107765) (lf 8389107765)) (lf 136904835670185) (lf 3309943)) (node (node (lf 8486285992611741450374) (lf 1044931879700856840) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027736550504384708614) (lf 1108015262517346412) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 139104933028021) (lf 109964048203811))) (node (node (node (lf 4764803079) (lf 16913105020) (lf 4764803079) (lf 4764803079)) (node (lf 97318524477583) (lf 81369766494228) (lf 97318524477583) (lf 97318524477583)) (lf 1108007568553853078) (lf 17249018049)) (node (node (lf 95668115988614) (lf 85221278416904) (lf 95668115988614) (lf 95668115988614)) (node (lf 135801968418967) (lf 792724804888477732) (lf 135801968418967) (lf 135801968418967)) (lf 7852597349) (lf 3424567)) (node (node (lf 8191210140077751713934) (lf 129754184507500) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228309023) (lf 91265371144230) (lf 4228309023) (lf 4228309023)) (lf 8389500973) (lf 11275624488)) (node (node (lf 92919941079177) (lf 792723703766220812) (lf 92919941079177) (lf 92919941079177)) (node (lf 1044945627757707400) (lf 134148203937848) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 113038991888536552793096246) (lf 100066161770526))) (node (node (node (lf 13356032135) (lf 9150395800859894513704) (lf 13356032135) (lf 13356032135)) (node (lf 97318524526761) (lf 9003074038853966594068) (lf 97318524526761) (lf 97318524526761)) (lf 1728715) (lf 3514795)) (node (node (lf 12147925139) (lf 96767426281486) (lf 12147925139) (lf 12147925139)) (node (lf 35737953542185) (lf 1071953479344177188) (lf 35737953542185) (lf 35737953542185)) (lf 16443547845) (lf 3260741)) (node (node (lf 88253503491431971867082756) (lf 108862053744710) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 175926223028280) (lf 8781695105466144456742) (lf 175926223028280) (lf 175926223028280)) (lf 16040943791) (lf 16913031292)) (node (node (lf 3154485291) (lf 8781388847497343172622) (lf 3154485291) (lf 3154485291)) (node (lf 1062970472097464460) (lf 1107993268392230980) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 66528440393817) (lf 138549740404776)))) (node (node (node (node (lf 1204363) (lf 100067638165556) (lf 1204363) (lf 1204363)) (node (lf 130303739125901) (lf 9076897040647423164430) (lf 130303739125901) (lf 130303739125901)) (node (lf 64327135043605) (lf 140753326932056) (lf 64327135043605) (lf 64327135043605)) (lf 140754200477928)) (node (node (lf 5033287691) (lf 954873084245606452) (lf 5033287691) (lf 5033287691)) (node (lf 64325255864357) (lf 1062946279149895702) (lf 64325255864357) (lf 64325255864357)) (lf 1826975) (lf 3359007)) (node (node (lf 12282159239) (lf 85222218203158) (lf 12282159239) (lf 12282159239)) (node (lf 1564827) (lf 8560181053094384680996) (lf 1564827) (lf 1564827)) (lf 16040911015) (lf 3539291)) (node (node (lf 56628003266567) (lf 1153011673687425032) (lf 56628003266567) (lf 56628003266567)) (node (lf 117111747322053) (lf 140750777352262) (lf 117111747322053) (lf 117111747322053)) (lf 68727329169461) (lf 963864889196724268))) (node (node (node (lf 11074084997) (lf 116561118134336) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488437388) (lf 1153011674492731412) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 65426780905495) (lf 17249001663)) (node (node (lf 1171471) (lf 116561924390996) (lf 1171471) (lf 1171471)) (node (lf 1098981675319459988) (lf 8560181045397803286550) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 1925351) (lf 3162411)) (node (node (lf 1269907) (lf 882796796832153638) (lf 1269907) (lf 1269907)) (node (lf 12953559221) (lf 9076861023945032040484) (lf 12953559221) (lf 12953559221)) (lf 9150634525732254580904) (lf 3219847)) (node (node (lf 31338833174565) (lf 1044909887320424456) (lf 31338833174565) (lf 31338833174565)) (node (lf 1035945575462789314) (lf 1044942872669356088) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 139104664461525) (lf 136352864952440))) (node (node (node (lf 2617434119) (lf 15034138710) (lf 2617434119) (lf 2617434119)) (node (lf 96218744414351) (lf 140747420925972) (lf 96218744414351) (lf 96218744414351)) (lf 1549304248486510676) (lf 141304224555201)) (node (node (lf 12013707411) (lf 1044920334828765192) (lf 12013707411) (lf 12013707411)) (node (lf 855784546461073558) (lf 747687704002871332) (lf 855784546461073558) (lf 855784546461073558)) (lf 7315693637) (lf 3359035)) (node (node (lf 15033958558) (lf 17181311131) (lf 15033958558) (lf 15033958558)) (node (lf 1581247) (lf 140748628885542) (lf 1581247) (lf 1581247)) (lf 139104127590605) (lf 1638435)) (node (node (lf 128104447402121) (lf 8560172032700990390284) (lf 128104447402121) (lf 128104447402121)) (node (lf 15772262603) (lf 1108013059601662008) (lf 15772262603) (lf 15772262603)) (lf 16712130775) (lf 116558836432926))) (node (node (node (lf 145136138895364) (lf 900825489865179176) (lf 145136138895364) (lf 145136138895364)) (node (lf 97318457409704) (lf 792723704437309462) (lf 97318457409704) (lf 97318457409704)) (lf 8389369941) (lf 3260681)) (node (node (lf 14295408773) (lf 1062934733740933134) (lf 14295408773) (lf 14295408773)) (node (lf 11511308769138242404404) (lf 882795691481956388) (lf 11511308769138242404404) (lf 11511308769138242404404)) (lf 7449944167) (lf 3211591)) (node (node (lf 99517413531813) (lf 129752774836312) (lf 99517413531813) (lf 99517413531813)) (node (lf 17248559293) (lf 1153055656166457382) (lf 17248559293) (lf 17248559293)) (lf 909417) (lf 954852741804097566)) (node (node (lf 15772000427) (lf 8781397854696597929998) (lf 15772000427) (lf 15772000427)) (node (lf 581647) (lf 9003074065242245660740) (lf 581647) (lf 581647)) (lf 66528440164409) (lf 13423181868))))) (node (node (node (node (node (lf 155655) (lf 136350985551916) (lf 155655) (lf 155655)) (node (lf 24741897609229) (lf 1098956382189060110) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430150867) (lf 1098987168514900038) (lf 14430150867) (lf 14430150867)) (lf 13872496543863466164280)) (node (node (lf 11342520455) (lf 9298275998224501112872) (lf 11342520455) (lf 11342520455)) (node (lf 3691421747) (lf 9076536757075279380502) (lf 3691421747) (lf 3691421747)) (lf 16980386013) (lf 3195157)) (node (node (lf 47830836371463) (lf 96767426330644) (lf 47830836371463) (lf 47830836371463)) (node (lf 499755) (lf 1098968476816965668) (lf 499755) (lf 499755)) (lf 7449927751) (lf 3424597)) (node (node (lf 99517413499013) (lf 1108015261108060268) (lf 99517413499013) (lf 99517413499013)) (node (lf 614467) (lf 130853695766584) (lf 614467) (lf 614467)) (lf 16443662547) (lf 864783491727163427))) (node (node (node (lf 1409359877) (lf 136351522422836) (lf 1409359877) (lf 1409359877)) (node (lf 130304812916909) (lf 8559964871516177481748) (lf 130304812916909) (lf 130304812916909)) (node (lf 134705007206597) (lf 9076897092324469669996) (lf 134705007206597) (lf 134705007206597)) (lf 14020088513050675216444)) (node (node (lf 13624500363) (lf 112163609296950) (lf 13624500363) (lf 13624500363)) (node (lf 99517816152213) (lf 82469278122006) (lf 99517816152213) (lf 99517816152213)) (lf 942181) (lf 3178789)) (node (node (lf 118209782145171) (lf 882795697320525860) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548349) (lf 1153030367264423972) (lf 1548349) (lf 1548349)) (lf 8121032745) (lf 3211625)) (node (node (lf 100617059377319) (lf 8560036922513145774088) (lf 100617059377319) (lf 100617059377319)) (node (lf 125908377247941) (lf 135251742343256) (lf 125908377247941) (lf 125908377247941)) (lf 136905641320661) (lf 112162266964020))) (node (node (node (lf 11074183301) (lf 1671368) (lf 11074183301) (lf 11074183301)) (node (lf 11142112669538808283150) (lf 8707610881700160389140) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 135804653068487) (lf 140753998954686)) (node (node (lf 3154370575) (lf 129752774959212) (lf 3154370575) (lf 3154370575)) (node (lf 65424633159703) (lf 1071939182068957206) (lf 65424633159703) (lf 65424633159703)) (lf 1925315) (lf 3408175)) (node (node (lf 1288063580368977934) (lf 1071947981182058534) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 16980091053) (lf 882802295128490022) (lf 16980091053) (lf 16980091053)) (lf 15906726091) (lf 3473789)) (node (node (lf 57727112241161) (lf 140746615881736) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147973) (lf 1062958370958917688) (lf 128106595147973) (lf 128106595147973)) (lf 9298276040563618513076) (lf 963886881576763476))) (node (node (node (lf 11208302727) (lf 9150341752166807830558) (lf 11208302727) (lf 11208302727)) (node (lf 131404458745999) (lf 9002902902068126203924) (lf 131404458745999) (lf 131404458745999)) (lf 1827037) (lf 3219847)) (node (node (lf 7748434236364146507923) (lf 140747891343368) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 1153012775078117412) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15906709733) (lf 3408193)) (node (node (lf 1351843) (lf 129752774836280) (lf 1351843) (lf 1351843)) (node (lf 1564847) (lf 8560181054193896308774) (lf 1564847) (lf 1564847)) (lf 1135037413930598572) (lf 14362894422)) (node (node (lf 792726454291169416) (lf 6125057700878335901710) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 112713566560397) (lf 1108019656671526968) (lf 112713566560397) (lf 112713566560397)) (lf 135805995245751) (lf 98967321215016)))) (node (node (node (node (lf 1204357) (lf 105564793733166) (lf 1204357) (lf 1204357)) (node (lf 11068532865973856059404) (lf 891790797451083790) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14430134419) (lf 9076897071433748742214) (lf 14430134419) (lf 14430134419)) (lf 136905775554793)) (node (node (lf 13490004101) (lf 963882481986748460) (lf 13490004101) (lf 13490004101)) (node (lf 12282388627) (lf 8560036930209727168534) (lf 12282388627) (lf 12282388627)) (lf 778327) (lf 3277079)) (node (node (lf 84023517546408279781031942) (lf 1062934734143586324) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11585104751533025017898) (lf 882795692824231972) (lf 11585104751533025017898) (lf 11585104751533025017898)) (lf 6912794663) (lf 3178841)) (node (node (lf 8412526040113757855906) (lf 792723703497785352) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1663171) (lf 891820490170613828) (lf 1663171) (lf 1663171)) (lf 1108019665060905138) (lf 783720904101576748))) (node (node (node (lf 2483134469) (lf 13691699254) (lf 2483134469) (lf 2483134469)) (node (lf 130303739076749) (lf 738671706507608084) (lf 130303739076749) (lf 130303739076749)) (lf 1098999269653364884) (lf 139104664527037)) (node (node (lf 112711552835723) (lf 1135017069474971702) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702859460757) (lf 1107967979624529942) (lf 134702859460757) (lf 134702859460757)) (lf 843811) (lf 3326245)) (node (node (lf 7896026205551422750854) (lf 1062939682415673380) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8389140541) (lf 1107975676206186532) (lf 8389140541) (lf 8389140541)) (lf 136904835899593) (lf 3482023)) (node (node (lf 127005875364007) (lf 96766150508552) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670170696942895236) (lf 1108013063494090856) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 134706483601589) (lf 1135006073083625524))) (node (node (node (lf 1006706695) (lf 14228750420) (lf 1006706695) (lf 1006706695)) (node (lf 97318524510375) (lf 1044931880506163220) (lf 97318524510375) (lf 97318524510375)) (lf 999917328870719638) (lf 17249050849)) (node (node (lf 86871016292486) (lf 738675560167014408) (lf 86871016292486) (lf 86871016292486)) (node (lf 93696104730988573316399126) (lf 9076843001849941131286) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 8929278100447367282850) (lf 3424565)) (node (node (lf 10551960982613777367054) (lf 108863463579718) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362592303) (lf 1107982276497424422) (lf 4362592303) (lf 4362592303)) (lf 1071986469458493610) (lf 10940039198)) (node (node (lf 57728185999369) (lf 1153055654153191432) (lf 57728185999369) (lf 57728185999369)) (node (lf 127556839325892) (lf 127550328864824) (lf 127556839325892) (lf 127556839325892)) (lf 9298276040562678857908) (lf 92369580261406))) (node (node (node (lf 13355835527) (lf 900818892795314216) (lf 13355835527) (lf 13355835527)) (node (lf 8781505959783715651726) (lf 9003056024455457079316) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1827027) (lf 3326211)) (node (node (lf 5704425477) (lf 1062934733606715404) (lf 5704425477) (lf 5704425477)) (node (lf 35737953558569) (lf 96768029818916) (lf 35737953558569) (lf 35737953558569)) (lf 16443613413) (lf 3547567)) (node (node (lf 1351717) (lf 1044942876092203076) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702584) (lf 1071947978161979430) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1957999) (lf 16644333688)) (node (node (lf 1044931881915957384) (lf 7305649321597894688782) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1062970472097464516) (lf 1044942872669519940) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 9150697582724241866934) (lf 116559507521576)))) (node (node (node (node (lf 1204359) (lf 15033810990) (lf 1204359) (lf 1204359)) (node (lf 130304007577771) (lf 1098956382189322254) (lf 130304007577771) (lf 130304007577771)) (node (lf 64327403610181) (lf 1071986461069115480) (lf 64327403610181) (lf 64327403610181)) (lf 1153058410315284712)) (node (node (lf 1138699) (lf 900819993112264756) (lf 1138699) (lf 1138699)) (node (lf 1482805) (lf 891809493309505558) (lf 1482805) (lf 1482805)) (lf 1843423) (lf 3440925)) (node (node (lf 10671546503) (lf 96767426347030) (lf 10671546503) (lf 10671546503)) (node (lf 1548443) (lf 9076680879959936892964) (lf 1548443) (lf 1548443)) (lf 15638257831) (lf 3342681)) (node (node (lf 1368103) (lf 8560027915313891016712) (lf 1368103) (lf 1368103)) (node (lf 1459212463387459588) (lf 1044943977013116998) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 68727597867061) (lf 112161730093100))) (node (node (node (lf 4630814725) (lf 138550679928886) (lf 4630814725) (lf 4630814725)) (node (lf 8707655931444491223180) (lf 8560027921910960783380) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 65426915254343) (lf 1153060608667254972)) (node (node (lf 112161729912970) (lf 123158725656640) (lf 112161729912970) (lf 112161729912970)) (node (lf 1098981675319574676) (lf 8707745990788493377558) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 1990885) (lf 3326247)) (node (node (lf 1220745) (lf 140748495478820) (lf 1220745) (lf 1220745)) (node (lf 499757) (lf 9076843009546522525732) (lf 499757) (lf 499757)) (lf 1117020816129425608) (lf 3424633)) (node (node (lf 8486322021408760414342) (lf 1098975075229401096) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127008023060679) (lf 140753327489132) (lf 127008023060679) (lf 127008023060679)) (lf 136905641205973) (lf 109964048228416))) (node (node (node (lf 1543626759) (lf 15034122324) (lf 1543626759) (lf 1543626759)) (node (lf 131403519221927) (lf 1044916484390191124) (lf 131403519221927) (lf 131403519221927)) (lf 66526426882133) (lf 17248821441)) (node (node (lf 783713206178758790) (lf 882790748243132424) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 105015642742935) (lf 747687701855387684) (lf 105015642742935) (lf 105015642742935)) (lf 7047258181) (lf 3178809)) (node (node (lf 1581215) (lf 130853696135278) (lf 1581215) (lf 1581215)) (node (lf 4228243487) (lf 1044926379994841126) (lf 4228243487) (lf 4228243487)) (lf 139104127639757) (lf 12080930868)) (node (node (lf 128104447402149) (lf 7305649320498383061004) (lf 128104447402149) (lf 128104447402149)) (node (lf 127556839325832) (lf 135247849783352) (lf 127556839325832) (lf 127556839325832)) (lf 16712130803) (lf 105563719991326))) (node (node (node (lf 7305658333200028598407) (lf 900819992306958376) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 106114751783085) (lf 9076861015148939018260) (lf 106114751783085) (lf 106114751783085)) (lf 1728667) (lf 3547567)) (node (node (lf 14295408787) (lf 85221681070094) (lf 14295408787) (lf 14295408787)) (node (lf 66524816023605) (lf 1098975077108449316) (lf 66524816023605) (lf 66524816023605)) (lf 16443547813) (lf 3293509)) (node (node (lf 88255274378863047984037892) (lf 1062958374113345606) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 175926223011896) (lf 1153049059096592422) (lf 175926223011896) (lf 175926223011896)) (lf 16040911023) (lf 774708756708950046)) (node (node (lf 90068884478223274941366282) (lf 9002749776382260445198) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854107422429315212) (lf 9003056050843736145988) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 66528440393785) (lf 98967589650476)))) (node (node (node (node (lf 1335443) (lf 105565196386356) (lf 1335443) (lf 1335443)) (node (lf 103915728511141) (lf 6051207677487115059220) (lf 103915728511141) (lf 103915728511141)) (node (lf 102762974726248130400632900) (lf 1108019656671527000) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 140754200461544)) (node (node (lf 9597722763) (lf 1135017069340753972) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864341) (lf 1071953478404653078) (lf 64325255864341) (lf 64325255864341)) (lf 17248821471) (lf 3408159)) (node (node (lf 14429642887) (lf 1062934734277804054) (lf 14429642887) (lf 14429642887)) (node (lf 1466539) (lf 8707755005684329529380) (lf 1466539) (lf 1466539)) (lf 16577781959) (lf 3318163)) (node (node (lf 88858040197222780681601030) (lf 792724803009429512) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125907840344261) (lf 127555160834136) (lf 125907840344261) (lf 125907840344261)) (lf 112434676557187077582389332) (lf 1116987276527599660))) (node (node (node (lf 13221568645) (lf 117660629778496) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 792724803814735892) (lf 1433647) (lf 1433647)) (lf 103367511432038939215151126) (lf 17248936159)) (node (node (lf 25840603750411) (lf 117661436018774) (lf 25840603750411) (lf 25840603750411)) (node (lf 1499191) (lf 8707754997987748134934) (lf 1499191) (lf 1499191)) (lf 1990887) (lf 3375405)) (node (node (lf 1269899) (lf 891803996086911014) (lf 1269899) (lf 1269899)) (node (lf 12953559213) (lf 1153051257985663012) (lf 12953559213) (lf 12953559213)) (lf 1117020816129196200) (lf 3375485)) (node (node (lf 22542605918217) (lf 1062924286098341896) (lf 22542605918217) (lf 22542605918217)) (node (lf 963880284776317062) (lf 1062957271447273528) (lf 963880284776317062) (lf 963880284776317062)) (lf 139104664461493) (lf 116561923440675))) (node (node (node (lf 4764917767) (lf 138552827412566) (lf 4764917767) (lf 4764917767)) (node (lf 131403384971431) (lf 8560172037099036901396) (lf 131403384971431) (lf 131403384971431)) (lf 189124053770326) (lf 1157563659344150720)) (node (node (lf 14161191059) (lf 1062934733338279944) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974220161190) (lf 8560036937906308562980) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 7315693605) (lf 3391803)) (node (node (lf 303139) (lf 107762541953080) (lf 303139) (lf 303139)) (node (lf 12819292335) (lf 8560172046994641551398) (lf 12819292335) (lf 12819292335)) (lf 139104127590573) (lf 1671203)) (node (node (lf 97318121808009) (lf 9076861010750892507148) (lf 97318121808009) (lf 97318121808009)) (node (lf 13758980235) (lf 1099008059235991608) (lf 13758980235) (lf 13758980235)) (lf 16712130743) (lf 117658348077086))) (node (node (node (lf 1188972292462395396) (lf 9150449844055423057960) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 105564995961004) (lf 738672806019235862) (lf 105564995961004) (lf 105564995961004)) (lf 761941) (lf 3293449)) (node (node (lf 14295670933) (lf 1071941932995690510) (lf 14295670933) (lf 14295670933)) (node (lf 11511308765289750364200) (lf 891802890870915108) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 7986815079) (lf 3260743)) (node (node (lf 95119098552453) (lf 130852286480472) (lf 95119098552453) (lf 95119098552453)) (node (lf 17248559281) (lf 107763951239224) (lf 17248559281) (lf 17248559281)) (lf 893033) (lf 1116982328389730334)) (node (node (lf 11745452171) (lf 96766553161742) (lf 11745452171) (lf 11745452171)) (node (lf 909327) (lf 9076861041537218084932) (lf 909327) (lf 909327)) (lf 66528306077785) (lf 13691617324))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 138550008840236) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403915789) (lf 1107963581578018830) (lf 59926403915789) (lf 59926403915789)) (node (lf 16309199059) (lf 9003056051943247773766) (lf 16309199059) (lf 16309199059)) (lf 13872496543863466033208)) (node (node (lf 13490004103) (lf 918833291573231660) (lf 13490004103) (lf 13490004103)) (node (lf 12282405043) (lf 792724803948953622) (lf 12282405043) (lf 12282405043)) (lf 14832804045) (lf 3277077)) (node (node (lf 47832447049751) (lf 85222083723284) (lf 47832447049751) (lf 47832447049751)) (node (lf 516139) (lf 1107975676205924388) (lf 516139) (lf 516139)) (lf 7449927719) (lf 3539285)) (node (node (lf 125906229502117) (lf 1108016360619688046) (lf 125906229502117) (lf 125906229502117)) (node (lf 680003) (lf 134152230699064) (lf 680003) (lf 680003)) (lf 16577880275) (lf 109962438402088))) (node (node (node (lf 2483101701) (lf 138550545711156) (lf 2483101701) (lf 2483101701)) (node (lf 130304007577741) (lf 8707538824106122330132) (lf 130304007577741) (lf 130304007577741)) (node (lf 134704470204565) (lf 1153055660864077932) (lf 134704470204565) (lf 134704470204565)) (lf 14020088513050138345532)) (node (node (lf 7453250302387237781643) (lf 954873084379824182) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702322573477) (lf 1044917583901818902) (lf 134702322573477) (lf 134702322573477)) (lf 827459) (lf 3195173)) (node (node (lf 100615985488007) (lf 891802896575283236) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362575925) (lf 1044925280483475492) (lf 4362575925) (lf 4362575925)) (lf 13282196222757368004648) (lf 3260777)) (node (node (lf 96218610196615) (lf 8707610875103090622472) (lf 96218610196615) (lf 96218610196615)) (node (lf 117111747289221) (lf 17181311064) (lf 117111747289221) (lf 117111747289221)) (lf 136905641320629) (lf 954862087988478004))) (node (node (node (lf 13221666949) (lf 14362935382) (lf 13221666949) (lf 13221666949)) (node (lf 11142328842320922066958) (lf 96766955814932) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 122609976533143) (lf 140753462083774)) (node (node (lf 96217938911371) (lf 698136016694919176) (lf 96217938911371) (lf 96217938911371)) (node (lf 93694038668630720082395158) (lf 1098960780235833366) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1925283) (lf 3457327)) (node (node (lf 1288081172555022350) (lf 11812429880) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1135012671898681516) (lf 96768164036646) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 15906726059) (lf 3506557)) (node (node (lf 31338833158153) (lf 1153049057083326472) (lf 31338833158153) (lf 31338833158153)) (node (lf 110514274869385) (lf 1098987168514752568) (lf 110514274869385) (lf 110514274869385)) (lf 9298276040563618382004) (lf 1117009266760155220))) (node (node (node (lf 13355786375) (lf 900825489194090526) (lf 13355786375) (lf 13355786375)) (node (lf 7010555477762724118670) (lf 1044916484390453268) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1810643) (lf 3260675)) (node (node (lf 1220629) (lf 738675560435449868) (lf 1220629) (lf 1220629)) (node (lf 35737953558581) (lf 96768029556772) (lf 35737953558581) (lf 35737953558581)) (lf 16443580645) (lf 3440961)) (node (node (lf 1368227) (lf 130852286480440) (lf 1368227) (lf 1368227)) (node (lf 1564831) (lf 9002902911963730853926) (lf 1564831) (lf 1564831)) (lf 1067481769849749676) (lf 1835171)) (node (node (lf 1044931881915957412) (lf 792723703900438542) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 130306960629957) (lf 140753863868472) (lf 130306960629957) (lf 130306960629957)) (lf 16577781975) (lf 100066832859176)))) (node (node (node (node (lf 1335429) (lf 13423198254) (lf 1335429) (lf 1335429)) (node (lf 11068532865973856010252) (lf 1044913185855569934) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 16309182611) (lf 1062977062656868440) (lf 16309182611) (lf 16309182611)) (lf 141303956300009)) (node (node (lf 110512261111941) (lf 1135019267827138604) (lf 110512261111941) (lf 110512261111941)) (node (lf 16308953267) (lf 8707610882799672016918) (lf 16308953267) (lf 16308953267)) (lf 6376054815) (lf 3326231)) (node (node (lf 10671546515) (lf 1071941933398343700) (lf 10671546515) (lf 10671546515)) (node (lf 1564861) (lf 8560172045895129923620) (lf 1564861) (lf 1564861)) (lf 16040927463) (lf 3211609)) (node (node (lf 8412490009117514285188) (lf 738665109437841416) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1728707) (lf 107763951403076) (lf 1728707) (lf 1728707)) (lf 2007157) (lf 810742501865848876))) (node (node (node (lf 4630618117) (lf 117659958689846) (lf 4630618117) (lf 4630618117)) (node (lf 130304812884109) (lf 7231862348601457147924) (lf 130304812884109) (lf 130304812884109)) (lf 1098995421161226388) (lf 1153060609204256988)) (node (node (lf 112711552835717) (lf 112163609378880) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702322458773) (lf 7305793441184017317910) (lf 134702322458773) (lf 134702322458773)) (lf 106994141370981130044981282) (lf 3162407)) (node (node (lf 1237141) (lf 1071946881670430756) (lf 1237141) (lf 1237141)) (node (lf 4094074925) (lf 140748494929956) (lf 4094074925) (lf 4094074925)) (lf 136904835899561) (lf 3309941)) (node (node (lf 6715398561535624495238) (lf 882802293115224072) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8412670172895966150788) (lf 140753059053672) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 139104933028069) (lf 963870386754863158))) (node (node (node (lf 1543577607) (lf 1835212) (lf 1543577607) (lf 1543577607)) (node (lf 131403519221931) (lf 1098975076034707476) (lf 131403519221931) (lf 131403519221931)) (lf 1108007568553951382) (lf 17249050817)) (node (node (lf 95667109314694) (lf 747682759421771784) (lf 95667109314694) (lf 95667109314694)) (node (lf 100617327796375) (lf 9076861016248450646038) (lf 100617327796375) (lf 100617327796375)) (lf 1876069) (lf 3522869)) (node (node (lf 10671546511) (lf 11812429912) (lf 10671546511) (lf 10671546511)) (node (lf 4362592287) (lf 882796790993584166) (lf 4362592287) (lf 4362592287)) (lf 1941613) (lf 10603749406)) (node (node (lf 10920940896786378440740) (lf 8559955859918876213260) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 110514207752328) (lf 129749620555832) (lf 110514207752328) (lf 110514207752328)) (lf 2023543) (lf 94568603549726))) (node (node (node (lf 11208417415) (lf 7822230227550390878248) (lf 11208417415) (lf 11208417415)) (node (lf 8781505959783715618958) (lf 9076843000750429503508) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1827019) (lf 3350935)) (node (node (lf 5704687637) (lf 738675560569667598) (lf 5704687637) (lf 5704687637)) (node (lf 66524816023607) (lf 1044931881579905060) (lf 66524816023607) (lf 66524816023607)) (lf 15906676933) (lf 3178821)) (node (node (lf 29140078370853) (lf 1062957274601717828) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441187619047702584) (lf 140748629147686) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7449927727) (lf 16912769148)) (node (node (lf 1044931881915941000) (lf 738668410120208398) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 990904631520952460) (lf 1062957271447437380) (lf 990904631520952460) (lf 990904631520952460)) (lf 2039929) (lf 15033761832)))) (node (node (node (node (lf 1335431) (lf 136351119769646) (lf 1335431) (lf 1335431)) (node (lf 95119232770189) (lf 1107963581578280974) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972254741) (lf 1099008059235991640) (lf 48933972254741) (lf 48933972254741)) (lf 140754200477940)) (node (node (lf 1006739467) (lf 900825490670485556) (lf 1006739467) (lf 1006739467)) (node (lf 64324987412501) (lf 96767090294806) (lf 64324987412501) (lf 64324987412501)) (lf 1827031) (lf 3490077)) (node (node (lf 12282224791) (lf 85222217941014) (lf 12282224791) (lf 12282224791)) (node (lf 1564851) (lf 1153029267752779812) (lf 1564851) (lf 1564851)) (lf 16577847527) (lf 3359067)) (node (node (lf 30239724216359) (lf 8707601867903835865096) (lf 30239724216359) (lf 30239724216359)) (node (lf 1459221259480481796) (lf 1071965574777389126) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 66528305913909) (lf 112163273670700))) (node (node (node (lf 9463472261) (lf 13423345728) (lf 9463472261) (lf 9463472261)) (node (lf 8707709976289488486540) (lf 8707601874500905631764) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 48934106488855) (lf 1139544861982818492)) (node (node (lf 918828891447050372) (lf 1135017070146060352) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1098977826827436180) (lf 9076680872263355498518) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1876163) (lf 3424553)) (node (node (lf 10067542152) (lf 96768164585510) (lf 10067542152) (lf 10067542152)) (node (lf 8389107757) (lf 1153049058962374692) (lf 8389107757) (lf 8389107757)) (lf 1117020816129425576) (lf 3449251)) (node (node (lf 8486322024707295297670) (lf 882780298319167496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118210990497927) (lf 1108019660563857524) (lf 118210990497927) (lf 118210990497927)) (lf 136905641205941) (lf 13691846691))) (node (node (node (lf 2617368583) (lf 136353669906516) (lf 2617368583) (lf 2617368583)) (node (lf 105015240155279) (lf 1062930883168108564) (lf 105015240155279) (lf 105015240155279)) (lf 1549304248486510676) (lf 141304224751841)) (node (node (lf 1543675923) (lf 891797947497889800) (lf 1543675923) (lf 1543675923)) (node (lf 135802505322663) (lf 7231871364596804927524) (lf 135802505322663) (lf 135802505322663)) (lf 7047258149) (lf 3211577)) (node (node (lf 1843359) (lf 134152231018612) (lf 1843359) (lf 1843359)) (node (lf 12953575607) (lf 1062940778772758566) (lf 12953575607) (lf 12953575607)) (lf 139104127639725) (lf 12886237248)) (node (node (lf 97318121824393) (lf 96766419206156) (lf 97318121824393) (lf 97318121824393)) (node (lf 127556839309448) (lf 17180590136) (lf 127556839309448) (lf 127556839309448)) (lf 136905775538359) (lf 13423067166))) (node (node (node (lf 1122313) (lf 918834390816440360) (lf 1122313) (lf 1122313)) (node (lf 106114751783081) (lf 1153051256911921172) (lf 106114751783081) (lf 106114751783081)) (lf 1663131) (lf 3178761)) (node (node (lf 117110136283283) (lf 85221681332238) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524279119913) (lf 1107982276363206692) (lf 66524279119913) (lf 66524279119913)) (lf 15369543845) (lf 3342661)) (node (node (lf 88255274414891845003001860) (lf 1071965573368102982) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953559217) (lf 9076861025044543668262) (lf 12953559217) (lf 12953559217)) (lf 131407344877742) (lf 810737553727979550)) (node (node (lf 11745468587) (lf 9076536752677232869390) (lf 11745468587) (lf 11745468587)) (node (lf 1062970472097415308) (lf 9076843027138708570180) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 66528440295513) (lf 100067101294636)))) (node (node (node (node (lf 7158066364012550996100) (lf 13691682868) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390243469) (lf 6124994653782087483412) (lf 97318390243469) (lf 97318390243469)) (node (lf 102762974726248130400632852) (lf 9076861061328427384936) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1024123)) (node (node (lf 11476770955) (lf 9150539922645040398388) (lf 11476770955) (lf 11476770955)) (node (lf 64324987297813) (lf 1107982275423682582) (lf 64324987297813) (lf 64324987297813)) (lf 17248821469) (lf 3440927)) (node (node (lf 14429905047) (lf 747687708499165220) (lf 14429905047) (lf 14429905047)) (node (lf 1466523) (lf 8781541981979301953572) (lf 1466523) (lf 1466523)) (lf 16577781927) (lf 3514795)) (node (node (lf 88859811084653856798556166) (lf 747672308692598792) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112713432342661) (lf 129754184122456) (lf 112713432342661) (lf 112713432342661)) (lf 112434676557187077582258228) (lf 1135001675037114412))) (node (node (node (lf 10000375941) (lf 15033958464) (lf 10000375941) (lf 10000375941)) (node (lf 25841409253391) (lf 7305658332095684329492) (lf 25841409253391) (lf 25841409253391)) (lf 135804116164807) (lf 17248936127)) (node (node (lf 2080497675) (lf 963886881912307796) (lf 2080497675) (lf 2080497675)) (node (lf 31339772698647) (lf 9002902903167637831702) (lf 31339772698647) (lf 31339772698647)) (lf 1892547) (lf 3391789)) (node (node (lf 156136825651220) (lf 91269867700262) (lf 156136825651220) (lf 156136825651220)) (node (lf 16980123837) (lf 9076870031144286797860) (lf 16980123837) (lf 16980123837)) (lf 1117020815994978472) (lf 3391869)) (node (node (lf 57727112241189) (lf 1098953083654176776) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035937878814244998) (lf 140750642249784) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 139104664330421) (lf 116561924350036))) (node (node (node (lf 4765048839) (lf 16644833400) (lf 4765048839) (lf 4765048839)) (node (lf 105015105872015) (lf 8707745989688981749780) (lf 105015105872015) (lf 105015105872015)) (lf 189124053770324) (lf 3162371)) (node (node (lf 12013723795) (lf 1071941932593037320) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974220161174) (lf 8707610890496253411364) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 7852564549) (lf 3522875)) (node (node (lf 319523) (lf 108862053597240) (lf 319523) (lf 319523)) (node (lf 12819292319) (lf 8707745999584586399782) (lf 12819292319) (lf 12819292319)) (lf 130307497500845) (lf 1671331)) (node (node (lf 128104984289445) (lf 6051198666989325418510) (lf 128104984289445) (lf 128104984289445)) (node (lf 15772246155) (lf 1108015258624950328) (lf 15772246155) (lf 15772246155)) (lf 136905775308983) (lf 15033679902))) (node (node (node (lf 1188972292462395396) (lf 112163609182248) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 105564995961000) (lf 7231862349700968775702) (lf 105564995961000) (lf 105564995961000)) (lf 1024093) (lf 3326217)) (node (node (lf 117110136283269) (lf 698140415546802196) (lf 117110136283269) (lf 117110136283269)) (node (lf 11511308769138242404392) (lf 90165859516452) (lf 11511308769138242404392) (lf 11511308769138242404392)) (lf 7047274567) (lf 3293511)) (node (node (lf 99517145063557) (lf 1062977065811017832) (lf 99517145063557) (lf 99517145063557)) (node (lf 1153027620231151792) (lf 11811881016) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 1990771) (lf 774711505823563816)) (node (node (lf 15772016811) (lf 96766553423886) (lf 15772016811) (lf 15772016811)) (node (lf 7449665551) (lf 1153051260133146692) (lf 7449665551) (lf 7449665551)) (lf 66528306077753) (lf 116559775957036))))))
set_option maxRecDepth 524288 in
private def p22739 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35cc2e94d898a2a14da688c15f1a21361e6a682809b0b1bc420b873b0e1e117a6c1c0d7021532fe1298cbe897f12fc260801e9b031bc439d867900fd35fe1c584e500860f146bec3eb07550fa61f483e508f1359e2748d669af710fc23c4d798baa13326bbc0531aad35d61e285389ae71c743994d7189ca06e429b46f58a2214da0dac1670369167601484151a8a1674335c66b0de914ee28983c509d214ea6b7cd0100f535b604e80ce9ad7000c0854d118a1634426b4c5430acd020e1b283228103020400080829acf0f1429a4d658a8615da6b1c50f0aed3586349869c9abf07fc1914d019a021bc26aec0291a89356e0ec85369ab3057c28681a08d5f057c15f81a10d5e1ce433b80809aaf0e0c28484350765355612a8cbe9aa7011c09b4d51857e17fc14e86d51a61352628082bf0c0634c467f8d489a9f19dc03f4d4d8446084c1914d4b88de0fb26a4c4d10a4d351e2b284c30b8535161c084df082a0e62229c2950b911146228846d08a5324e0398c929a8710142274d418b0613cc2664d3f882e0e6269ecd3702151c861c487209a77013c085800300fd346601f8d189a730b146984d3785761bf269ac50908760eca33ec71d0cf90b8e28e806707810b86170831705c5339e0ae8ce69a67170c145856a9a63057c6624d2f82be07040cf8d0500fd3316280805b03410eee1c583ba8d67057c06b82bf0342042c346c6b305771cac34642b785760c4415b4c7780e631da2e6c3610c89171e2ee8cc48ad7173425a85c68ad315ac25985689a5b120c1fb46c18e5a1b02695c4ff0a4d34a60f982489a4f13dc0c94d258b061712691c58309e61712690c35d05b5347e265801e9a3b13bc1f5856a82eb0574016820702e906de28f81b699ab0d6466a4d1b8712120424183ae8dbf0c3437686de8da71cdc3694d19813a02ca68bc13d01653456203858c999702740664bad99962eb2689c16903f2007a688c2c103412f965f285ff0bfa2f525f2cbe50c063072687c25904fd343604a80ce9a170a1c1914d098bea17cc5e64d0782ce146c2664d0581a619da681cd03104e164c4104d038b2a165c42c46a780fa1a9c680c73b0cf133fe069872299fb01f437cc6f90e7219da65dc015197533ee20e8cf98e861c1639b870499ef13342c3847899eb143c29b4cf382ba31c40bc47358e86181c338c6710e690e5e1c0839699e31ce437c4cef88d611dc1f74ced82ba05d2311c61f0c4533ae287853499d30e0426a83968b0b161423c4ce78532135c018817699cb135429346d585fa1abc39c86d499c716fc3194ce1823212640a940b989360d9c32340b5816a002c05c4cdf890e0e6c1f74cdd892e17ac3224cdb86aa03140a54cb3869a32ca66cc5bb0b52133266bc35b092a19543228517067e121431a85430cc9334e24a8cd299ab07dc13a826c99a71954668c35b0c8d1c2e21e870b0d3d333e24586348ccb18cc31a858309da1332331c0070cca198a1e1c071078533362ea864508da16321e1c38b089214741e14c9f8892327a5d6cb9d170217ec5d64ccb99962dfc2fc8ba49997180c2fb8b8899930d943244cc789ae05d2662c3610c85330e16f844f050e10140804cc18842109423c4cbf82ce14540ec81b2993f0b6464f4cbd89ce14da65dc01b019932e61478322996f121c1f94cb5850e0b72659c32d06e11b5e65186d68e230d0c1a281928cd319a4388845a99631484657c38b023e0f0a36cc72b0db132b61c481650092007a397c4ef07ce0eba342c73b0d0919ae335872e91fb23f423c4cab89ee01241d54ca98e3a1bd2653c077026d32963878ca38e761a9a650c14f01a1327e2c185ec8d5b144c64c466f8cde1ab2053c13d014d0946128824d06451c9e3938c9d8e561c4264dc0a3019931d614e889e8d3731d434d43bd87160ef264cc38b077d325e28c852104d1324e1c58c92992b006c0964c938a420efa648c51f0369323e0b381b6991b07dc139826c991703d407d801e9913130c2e24c87890e10aa642c38b0785320e1c58521078532060b38521036d31fe37986878e561a1a63ec5830b8531ee24183ee8d9f31ac22c46758cea1b3a63cc73b0de131de29081b48e131d2c38446bf8e821afa63ac74b0e791c2e338870a98e709dc1bf4c718dea1c743554c6f867a3162636c45b18d71bc439d870e8d2b1b3439b869498d31bc439d872498cf04e409e80cc98cb150c2b24c638d9a1cdc3a14c6183ee09a229fc5110a6914f629e84b10a7d310e1b98746866b0cd46214c518662314262fc2e518bb0c741384c5b82d205ac1914c5983ee08da62bc3dd08f131561a285610c6d30de30f8c3698a701a40664c518c3e11fc2ca862498730d2c61c46bb8dca1a4e3a086928cc330ec1b641f58cc21aec0fa4c4f82f60d041184c4d8dca1b2e3a086ca98970e341c7847898931154201841e988f02bc0c28238988b039c2c7842c988711fc2a9862698830a1c61fc1f706820c8a61ec47f027d30ee39f86e498730a141654c3788fe1892390c4f307591a9635280d38e721aba068c0d10026034a375c6750dd512be3308721095d1b1e39686c68d871d2c3614c3581b2007a619c40508591cfe3a0873e986301840664c2f869e0dc4616c14b0d471b8c34bc74b0d3519ce38f86a286eb0d0411943738ce61a5a180c37506020dca615c3db07d9) (q (ReplayFast.packedGroup 6 0x4d41fd8aeb0f721cc458f47b995fa28c458c84e909ce2c2c21782b711362c82399c3bd02661ccc4f189f113de27b427f843700ba0ecc37e8c9d08ba180c4f447338e6601941de82e3006e024c0eb87b88e670ef41718133026a1ccc4f189df13d227c44f289ef1bd227b2415c4370d651cce39983fb15f91cce41583fb16362c645188ad903861cca6a0c6fd0576360a399c6030e6635046ef4d35814202ca669cafb145a2c0457f8d351b9122f60ed806501251ee61fd8aea8f6f0a3407246b199a62b9a171c6b102660b8c4f589e313de368c4f68437117a04d44ef84171b8e22fa171c6b102660b8c3a081351056342402a83fb161627545188381005e025c06b8417072a1bbc32f87b70f72371e2438cd7885611cc1f742e38d620b8c66b8d0987f62c6266bc13507f62c2c58d89d514622bf40178ce9082e180c6624ae383ae0194663482b87f62a021e0c43708722c8a171c6b10266019c17183c1026a0b84542805510562c345938b2d15b6335c57f482b80aa20ac59a8add058a37aa415c82b15f628b45838ad5070213541628d08905720ac56b8a2915c60e0426a82c31a1310e46c7482b857e20aa542ca8314fa29fc5428a7909aa015c39b4cd789aa1cda358c1330d6227bc68489f109d21d044f68cd70e62279a684c9e3007a368c4f6805d086e13fc1d986fd193a117422c85fd082634226d1c9e300ce0b8c1e089f713ca0b1421c82e111511ac61fd86b109d21d0401e83ad075604d40998a8116322bf458f850f0e62368c56c8dc7057e0b845918deb887222a2358c3bd007a04cc09a83fb15022c6c4ea8b1915fa28c402a80970c06035c01584a70d622b626f4c1c3057e10dc34646b180ca024c0eb8aea894f057c15f8d8b0386068435884a70cc5379e5408b1b16322bf456c8b2100aa0afc0e1860309a606826f2caff164e070c56d4de3884e1c821dec067077934d669a8b070bee2c023a0c0670e81378624d81529b8f121c27483890a1e371c2168473080e0fcc2a18d65099a0d940b482669b8f143c274860d0a692c7e1fd83fd163d36f61ee80a69b4b249c23c4c5f86ba317a6adc2bf05822a126a4c4e50a7135066be8b1c9137105c14e889a9a6b17ec3018b349a5f194429e4d09875a13cc4fa4cd787f60fe44f94cd395de070c5694cc784aa30e628d81b28e971a1c00343c18a420f023a0c51307811cee6258dbc8e73014469746af83821aba39bc5011b8d1b5602886d48e67070c6a447318a1e3692254c05b09511cb62728d5a8e570e246a0471f870634d238ec05f0e651c6e2f88d088e33057466346ed99ae334a314c61f0c5105e60ae817882e705740b9417782ba05da1c9c38107250e561c083948dc30b9c61c41a382be068a0cec15f03390ece1c183b2833f057c0cf43358c3e0cd2312c61f0c49189e30f86268d331bb434c46678e3e199a336c6e10cd919fe370867e8e271c7438946ff8e3a1bfa35cc72d0d711b3639b86cc8d6f1cdc35b430d8e820c3236ec74b0db91b463a586d08e2f1cac39846838e761a0a32fc7390cbd118e38d84628dbb1c5c23146678e32118a186c6dd0619001e33380068cbf197c003466d8cda001a6a3c62b09da351a6acc4c30ac9349e02f8d5885c70e2c17144dd82ca349a0bac4dd02e9338609c8ce099b7124466d4ce78392339a388c1650e211cbe1c4872e81cb04ec07241b382ce06ca0d8c16703610f861c683e0832705940c9419182ca06420c6c1650319063e0b2818e835f059c0d743a987120ea21d7c389075d0f061c583c0852705ac1494411871e10420c5c1650315054e09c8152986f0ce461b43ab87120eaa648c06f192136a628e8da8997f01ac65f4cdd86c23372640c073190132ae1c48caa98ab122c62a4ddf95b22c2c2808dc89bbb016402f89e49bb710142254cff83ae024a0d0c50102be33fc0d042a985520c8a11dc06502ce075c12981b2846b08d4189823a9bb30f1c64c4dd79a8a3316635845e8d1b016c0af8d830d1a33126eac0671931374e0198d3e9ba3146464c4d7d89de35f2620c35d1881373e0a780ca8d6b1b8435a4d8b8386362a6e6c3dd07e5372e2a184cc9b9300cc6728c691a7d35460e18d509b8f070c2fc8d1119ff33fc2934c9182ce0b646484dc58cc61bea347c68f021534fe1c084d51a7d370e014807e9b83050c0ad4dbf8d760daa6d8c3831b6136f62c2847901c210426ddc0dd08f10e661c083989b73057c0d04d8b82be14046c54db786860c8a0dbc06f02ce0b640db4db589a617f46954db3804a01fa6d8c437076536be0368c849b5b151423c4dab80e6320a6bdc4ed0a8618ac2b14445888a35ea6d4c38b00e211241e046b380b61aca6d3c487085936960f185389b4713a40ed85388dab070416086d51a211b6e3a586db0619359e2898d669b43035c6cfc417006603c26cec3410571366e2728d689b330a7420d80f098ef130c2bb4733857e3562378c3810de10efe1c5851307920efa218c16718ed10be217846708611bc620b803308b61c3c389873b0e3a1bc43998399094a174a6cbc0d7082e042c22d868f8d1e1b8438a4d958bbe11421d6c3890759364e25985768deb139c37a4d9188e611bc2254d8f8066105c06b83991b1b042c37786898e721a2264acc95019512a625484a31b170afc0d04d7d8712010c6be4d738dfe) (ReplayFast.packedGroup 6 0x43450c8057026a29d43548b3b00762f7c3018dc917fa13dc0c7821f13ba025c0158133159e035c25346a99832135c3548ce717bd1aa62808ca30e4a27bc29341dd983204d453a81b903c6077460f8bdf1676140435446ad82ee2cea0ebc0670d5906be1be8c288263019c1e48092821b27ac030810d037204c45fe878b183e00f404983c71816306458e8133159e017421b8b130dfa0aec6c182bd17be070c5bb8253035d04c65ef810d037201844c28131167600ec0eb8c1f03862ddc11d8253096206bc0c78191050e0874108832306be03420ebc1d7197e0f245bb8c191816143441589eb826a29d2415c68d13ee1bba0ebc10d03720184049803b16762f7c098c1c90376307c65f8b76821b04c45fe810d03ba2cec0f18c1f17be27ac01c8b1482630434048803d021a077459d81e3183e27b44ee802d09ae2f7c0eb8b77105629d46f18131184a2b3c14d805b02ee1a946c5482b821a2f7c0f18c1f1832077459d8b1d0d53339c651872513e11a1e34386a8821b018460c813514ea043460f878b17fa00cc4f5803b1676138c5ef829902ee1aa43438da113e51e2e01e83cb012504365ef8133163a306409a8a750c0637245fe8061007a024c1e38c0b070627b44ee802b159e114406b8b1300ba10dc41586fb0dfa1e2c5bb86630576094c04a810c93d701844f58c1f197e078c5bb80930792302c60c882b8a1a04cc09a8bdf159e20ac53a49eb963a27ac60c4b1d89f2140411d8b7693d727b44ee89eb1a6e31a44f84b1594ea339c3558ca91ba630624fbccf1162627ce0998ace93e307745ef8b3b0c06135c29349ef8c062f7a4f6c0610af6308c5d982591ad927ae2bd8c2313d330a45d9837d1a1d278e28081c5033d0fde02881c51b650fc61f8846907ed1a36019868c85c7098c28d8c8e8287098c61c410d835e032c15e8143021906861af82de8213042403281a105c6320c4f649df86fa056a171c1a102120b8c04889ef13d627cc282813313c6017421b8b130dfa0aec032813513be27a46c182bd058606d428f89f693d727bc048838300ca146c0da82bd026a04cc4ef89e300ba10dc6c182bb0dfa2c4c25184ff1b1e27c41e589ea962701746d84b0d8b461332378c5fb0de12c2e2c08d450ba61c5c3794a7d886e29f2583c35706fd2a1621b813314f529fe2bd8af294f30a1c15841a187f60682516c51f03651cde1478d1483431cdc0d08aea93eb07fc26649e589da187239bc10900ca075c6638c83163d06860848065190504260d0810913cd06861fd82e3021204cc09a81a107922baa0d0c3fb15a61ac402b873700ae2bb457583c703422a1457746f58a1e084e2728536821337a4084821313d227bc2f786030c0217ec4f889f50dea27da4eac43714f1084e1718213079204246f48d0907f60b8c1e48afd0bde18042fd8b210dea2c8a109c10905c6084c1fd89d484272b741098ada93ab015c39bc9d515fe2c9c39b89e493ab021c4ea8b1b0c062bf24f2cb19078e2c324eac3fd166632142fb851d0a322cfa109c60315a90426171810907920f2c10989e513de27b44f58ddd0a1a04cc4f1843707661bf464e813508b6105c4ef421385c604241e48a2d07f6084a346c41707290f0627383bd8a22183429b421385c604241e483cb16162c646f483bd02662a0402b813515fa28c415f8d9707822c941be828104fe0d9431c821304e10ef6171810907920f2c5858b1913aa015c0af8133026a2a043468a3082130ef408489ee94530d841914109877a042468443bd821228a44f289f113da0ef46ee813313c610dc1d987010d6a362c4f44a39993a1bf2517cd57086a1ee2514c109145228b61fd8ad89453042451483fb163528a608483bd05c60f341c48de9026604d41fd8b1f15fa28c46f38a81038613cc15f86b3163a0f042a185170b061d4c26647b98dfa327422e410982122b7417183c715ae2b6c50e81351451042617183c7021227c44f789eb0f7227a243cc51919091ee628081c319ca372439189df01a604c44f181a380b6362a084c2e3078e21e43dc8de5026628b409a8b0115060afc51a80d70066105c22f838100ae057c387870d18f2198c34480d30732042425180bd03451a3601980970d1928b61718879078e37943dc81c3026a28b450ecd851ba51ee658781c315f51a361c080d7082e197c3778394834306845878b3515061ee451a82c51b2d0686280868d09aa37240d08a1d058a28e2346ca7f162a28bc16284390d1921e602b82e3078e21e45938cd315fd21e617183c71bd221e409980570fe22a1409a8b0f146a105c3f6842f0c162cda542c50116261c8c06981350a022cb46c58a7f1b92287243cc057078e21e45838b35162a14046e38dc91ab604c451c4879878e04cc54282e1058a10e443c4de981220b8a6efc4810855334e39b8b0c9627149c26a857b162618e458b4b1d80ae068426883fb16392cb6580850115fe2bec5168cd31ba6372428e86ef0bde17f40698b051b72160c15e85ec9657120c1f6473789aa1cdc5968b2f0c7215ec5954b3387fa321428c8b329b8f135430181a09b47134c2ff85269a6f00bc67447b9964e10e459a473395da10e457b43bd8a02143458d42e3877a0b8c01b81330e661ee44f189ef13da10dc02e813513be22f44f489e5057e143444dcd831a6e0eca3dcc733077a))) (q (ReplayFast.packedGroup 6 0x13fc6c78c7685c701ac1714c77983e13fc02b89c913e619dc67883b30866034c0d78079159e31dc5bb8d2713c60af411e8cd3829e32560348c9498ef1b1459d86bd143307445d949f3835e015c03f89c8895301fc26b80270cf219dc65180d30e3205dc4f1832f03e612a2362cc1f0d8a302c02b89c9035e2f7c04084d7035e34aa362c057139206bc36289e98d561bfe33e80808d8b2ecc60f84d700ae272401381af02ee0a543628b7717be2ccc61286ff0cf6020237fcbdf00f219a403682e304b214646f346c580ae05b435e819503d512a6280805113c636e4142835109511af633489e900f112a618686c50491116e28786110a6d0eee24a864485ff00a46c08d44848300946d98d011a7d08fe37f8d8e835f01e433481b90776050e035814280f3116c03c419d8a02180c6724079847e2f7c02b89c9143201340d78bfd005201f433b80d30cf2328c17f8b7700f22b3c15f8d8b0952067460f823d1be62eca03cc12f00f108fe5ef807905fe2ddc0978159159e0b8415f8830835f116c0d78c18841b135c0138501009a19e433b8ca301a61c640bb89e31b720a14197823f04821b6c35e820c88b70bfc1ddcb7700ae334c4e441af9b860eec0d78c1e877719ec64e8079008e2864334850f09d20fec60583c5075a104c1dd843308b617bc67541af8cee034c17f8b7700ae272450c804d0a0236e40d78bde8d5b12f463b41af85fe2ddc03c82bf025e2b3a0b9c02513e501e603c81af176501e653a805713922f7c17f8b770382009450c804d0d5a128c03c86790cee328c069819f176608f413e82031bea05cc59d4df580ae272453a802505fe2ddc5ef81c11432013403c86790d06080c10f89dd012e02aa6f8c6e306e105ce14c81728d5b2ecc5ef82ff16ee015c4e481c114ea009450c804d00f219dc0698679194637c460f8df3047a0674334850f18f20fec6058c1913e62ff427483c50a7220dc0ef82e70d5937ce13f827d03be080c6768b3a9be3015c4e48a75004a0bfc5bb8bdf0382286402680790cfa1ca433b80d30cf2328c2808ce713c636e459d8bb30a4e08f413f827d05d60bbc0bd881c9b6b13dc6da4def8e7230a26f6c4f7009227b217fc2ff176537ae2238c849b87015c04089c8945313dc02483ae85ff0bfc33482550a36364c33482550a3606e40d98009036206e402b89c9130a2f7c0e38b3b031e064410e821109670a1c51442ff8cd2095428d8a190966307c0ec81b11b8619ec36c8deb19ea17bc5ef82bd05fe0da413f4deb9b2619a2259ca190966370e02b89c9009a373c4ee8dc31676009c03f4dc380ae27240e8821f0082063c27b8dc317f912ce33482550a3626146f58b3b03a206cc0d880090aee0d84259854b031e064410e8d0a9bd719a412a80571392146c26b80270cf2328c0bb829517be2ccc6128d2b18163204039867b1bcf3274611c669190a15dc21984c3096633746118c1908b6104c2e4864b0b9534ae33e8729184634aa6eec25304f5373e011804d00f936d602483ac9b1f2c4c60c46878d0e05da611c603183119a63348c1f0af6308a684c427183236d461246698cd22eca4f8c1d513e12cce14d8dea8e73139c30885348cd3308c6c781d916ee141c5ef8057139219a44ee80230e7234246e38a191a9e034c0cf8b331bcd371e28380231b8d363e68486691b9e37742748c2307f2363a6f5c4e102ed37761f8887e9b9f377459d8057139219a44ee80230e723424611807d0cf231e46f48dcf17f937a627183969bbb015c4e4866913ba008c6848c231bba13e4289851518162ddc1ff8a190e72015c4e48c191a9e034c678819f1626379e11e8de599422b3a6eecddd17fa13ac02b89c90cd2277401187391a1201f433c8c790a6e0e5c26f8c290c2230926eec4eb1846377429c8dcf878a373a6eecc230a26373e1fc8c0a9b8b03f415a4d9787b6153236bc28705bd0bf636b82fc8e73015c4e48051009a2ddc65f8a188d0f1a1c0784669984619a40ec8b770a0e015c4e4805103be2cec0138bdf1a12372450c809d0e7201fc33b80d316662b3c0348dce8e73015c4e4823d0e7119a661186691b2e2dda334cc230cd2308c2838057139201445ef8d09013a37746e28c0b00da0f145fe802900fe1ce433b823d01a6032c599814f159d37766ee8de3829e01a46654ddd832a2f7c56782e1057e21d26e4c50700a2371e121807d1a0a067a6e2c3f91845365e65f86689a1334246114d8f9816343e28985389a13343c6058d090cd136161e283aa9a1336146848c1e9b0b01b40dc8057139207145bb8bb304a6356e29081b29a1f015c4e483ff1432342460f81cd17bd342602b89c9176632fc5bb8cd383822f7a61cc6f900f52cfe32f8b358d0202aa599c05b057e36e2596c4f503212c96143835d05bd2c8e1a08c58963f044c0724b1d83c200ec03289f0962b13ac0c749f7806a138c4f982990dee19bc0bb49f3882e0e6202bc057176527c628a84eb13db06d40d981911882063a4f5c4f7032120ae18c82368d5313dc0c7410d886e306202bc05716ee2b8c611810d0cd30ff450c41dd843e063a02bc13303ba307c567805718160efe03383be80af04d453a8c19021a286402b850d162610dc37e82bb1b060afc5ef41dd83ba070c5ef44a78cd21bf21c1c0d7012e00ac1c18dc51625077628081dd1832) (q (ReplayFast.packedGroup 6 0x23ca3cbc175007200ec6778921120a0c5418f894705620a6440f417582e60c8418a8049007a08c449088d107ea05d239cc3fb11e505d601e88d10042253c39c81750a2a144c2888937129a256421a84528e7313941cf83c5129a0fe46b4895482eb00f446880491242008404086791946256c39c89571666251a0b9c79712a623a40b9894b007a2344024892107ea27a40ba43f5838e251a0b9c8e912a61e5c010847708d611d41c884db07ea24d41038921007601144688905129e10ac0b984170dee22ec33f808100f606e40298051009e253449b891519060ed408f81b4926b11ac23b839107ea1e5c18a8321046e383c0228905072211ac23a8935129d383e235847707220fd447489530f2e008418a8321046e383c468892109b6251c0e381750d5632a41cb4e0f924200e44828e0f0532251a707c315063e383a708ccf3072d383e1588886926b10ac20b888a926324d430889309c1b3834024803d1199383646a803b1249382e28a81b28f2f0c54190823708ee11ac4a988e91c160fcc49082070f2d382e23b813b08d604f40b28cad003e0fd43b044b7827604f40c78165096e007a704c34f06dd1e5e09d813d0f2a1e5c00f41e9878e0f140f44ce389120d0c67144a7886a129c6ab4e078a4201cc6f64e05834a07b21c7c38f07161132701c4ef09da10a2700c34b058e0dbc36986e69bff152423c4123824604a400f4dfd83fa09b26fdc389071a0fb26fcc5ab0b7a13326fbc3d7079e144c642420f88e611bc227420b841e0c1410541a983520b826fac54507c109be2ed84970c8909ae137831904d537ce20186dc9bdf06941704d8f8bd6363a6f3c4950ca237961b286469a13165419b85530c461d0c3a286cd0d82342232dc4850cb5370e36182449b6f147c0d84db3881a03926d1c1f3018a0922382c7050e85363e08f82de9b17125c6684d8189e2063a50cc0e71431196e32d86349aeb161c20842178b12085a39ac735186d343668682489a7713c40c64d2b8bba1912686c6730d9134260b7820906120a82680c1a504d1334e14282eb054110f6081840308aa10f232bc65718ef16cc3194c6d892a1922382c705083d06ae0d58d2098c7163c61b4c358666166c3124c2982860b82612c17b0561308e23783f28e0f13bc1d646678cce1d1a33ac6750e0d0db61b68c1f9876189a60cc47307e51826292860893df0a1419989ef0c4905361a9848f020e17440a682cb18171b4c34f4bfd8a3606c25efc40901c92ece0de8b4896ef1a643834b3b846213c40c84acf867211fc2a7862694eb10142264a198b1e0ad2164c197059127ce035801e93df318c15149e3863a08ca4eec3190465272623d85930c491d062c98c368df30a1436d46bd8a3a3752341c4f50319062e022818a8cd30694133445b89d60632229c0510a1a01fc37c83b2884b105c0198c6d07311086275823f8076063a114c3c90e8106be2748d74821b2ccc14d82fc81b3139c22d407989ce13a45fd405797be036411f866900f208a4086850f035e015c4e4807f0cf2328c5998def1849036608680d90d790b8e0348c3480f308a40d78057139201e403f823f821a1af402b89c9004e036659d81df176501e60868453078a302c35e81af00f2015c4e4867701a608fc013802500462cec53a89dd17be075404e8b770e3a2b3c03480d9195908fe0868453078a302c33b80d305c608fc5ef42e3845206bc03c8669047a098c5bb850d033d08fe08684530d0619dc67880d3078a302c35e82290cd2143c0d780790aee130c2a4854b05c62cec0ea823f16ed0b8e02b810d08a619e465186bd0a6614c40d780790cd226140b68b3303ca309417183610d8a109421084790c7a30a2362c5c90b860a1c6db46838cee33c4069810d08a60f146058229035e01e43348cbf04b22ddc5ef823f8a1a1c7469383b3047e2b3a229c10d0d7a14cc29886690a1e06bc03c805713922ff40148bb304b2077c5ef8b3b09c615dc26186830cf231e46518399166605dc209845318491a0e11489f2847f0af42198cd2845319a4086850f00f2015c4e4804b009e01440298acf16ee302c1318caf1901043635e805713921b1459d810d00a22862086cbb30d8a2cec60f866900f2015c4e4810d14ea00944f9867701a61af412c81d117be2ddc6c58de4842f036c149410d983e043460581af00ae272460c821717fa00a426a807f0cf219ec33e8c79193a1ca46a28c2513de1b1459d82af183e19a428c807900da06bc293850116ee098c6408c2317bd085e3628b3b183e1af410b85011431085e02b89c9035e261433480790d8a2cec022806d042e27740118c1f010219f439486790d0613dc5ef8da3184a0abc0c98bb30406096468680aa821b1b1459d8c1f00ae27241d88c77004200a40128bfd14ea13dc086822907aa0eb2086cc1f09fe015c4e48c7700462774086823d00f2027439480cf00d208fc5674229835e3422086c07900ae272463b802313ba02740148bfd0712009453a8021183e13fc3628b3b02ca06bc334810d07661bf438082bb0d6a19fc4f18b7700d60b8c00f82bd01b234ec567410d80ae272463b802313ba009453a802917fa00843628b3b00f219a44c2821700d204345674217813a13dc1c48165003e036c07981930452085c1918265019d286650c8b7698ef307c4f9867719e2) (ReplayFast.packedGroup 6 0x24e40b380650e4a1e2400f438f88ee04ec238846b08ea04f448889011246070c48f816700ca1c9400f842b124a0e2c1c78929082e1e1c6d244ab807606ba254c4e51a1d09ee09d813d098a131c00f420d8a2e15da0d7c2211b0105de2fd84a68197138414f8686811f09c413d4079819623ec255817700f223b4021808f078e019c25f8c98811f01e4476817700860e2406588fb011e24b446288dd004e013425481af09ae250c4b2807d0cf219dc1068ca301a625fc5998d111ace260c306898489af04ec09e816700e6007a254c97501960fec47d41af811e06bc496417788d611dc1f6896f019623ec047892d00f223b40b98d17040600dc46e804d02ee06be0e3896482ef138c01a86a719d9032e047892d00f223b423b846b027a04e44a98173040606bc0368177019625bc1f6823d04b2094c01a84e31a2e26044a180370a0e23740de80510ace33b20d7c953027206bc251c25901a106be4ba83f9130105de03c88ed0086254c0b9813d027201b406584bf04b209cc4c081af0af625fa0b9c47708d604f405a80b100860fb2047c07911da010409e8953043e02c203cc0a900f223ec04784a31285023e04788dd187205dc04788dd00f223ec23b846b01520fcc254897f09ae05cc0ef87ea89af01440ca806d00d21aba254c08f11ba008c028807d0cf231e40bb807911f611dc23580a907e604ec09e85231a6e25bc6568cab00da0f520bbc08f11ba008c03c88c5125a05dc4bf81cb09ae250c028857b0951135e03c88fb0152128e09e813900d605cc12980ca81ab094c06a417780f223ec0548177128632fc035800e82ef24b40bb896f011e23740de808f11ba0144011807911f611dc23580a907e601f433b80d319e2211409c83c512ea25ec2868d271b620ecc0cf82bd123a10cc11e8c9482ef023c46e802300f223ec6f489530dee32fc33f894300a206f403e408f80f223ec09e8139186101e623b846b01520fcc09d813d00f223740bb894307fa0fec4c08975071614640338c99079225fc047875f003d023e01d89e9011d05de03c88dd015201940b98ae3094501e6054807902ee003c03984aa82ef128c4b28079004604ec43b81b903a207646e7892d12fe19e426b8c79194605dc6f48b3319ce0a544b78983121a011c213810090ef09543de84ab87f625d203cc943187201e2251c3fd130101e66e78d05012e01344a184a3123a057c011847708d602a41f9831b063e373c33c8c7919460fec4ba8953191236e469884ab12fe198c06b890d12ca0b6c03c892d03be21da03cc47708d602a41f98de9166625bc03c80471b09322615f89648947250c011804d1912373c33c867718f20fec4ba84a301a636e415e8cfc8947128c280850b12fe26146d483c5072e25ba67ec04d027604e41fd897500e204b422480571a222592644c943187307044b249e9837e24b206ac13d027201ac06a48e788fe0ce431347bf87f225323dec0731ab51e8623f862686db11fc1b646af928624744ba89650a1a1aba3a5c74b01e11e5e2a1831b063e139437a8d070bae0b7a229c43708a51e261c5847108d611d409a81330856241c226891712ba257c4b084170f0f10dc3e247538a86358a392c13b027a0e2401e801e8e47192c319408f811e1faa352c5a30b1907560ea85368aff32242b244b7862a0c7c22d857f096d167618a831f0a2a075429b845b096e16cc2bfc0450569159e352819e8a83009c01188e689f3014c67e8d768993183c472402d8a86341a007c17311d2003c4a8894f128e180c01688d10046073404086790cfa31e4651872909920e241c5894b129a13fc67244c98c0613244a584d51a8a0674672854112ae24dc27c84fb12b213b42c181671b962552264c13b027a32b42648921003e135c0b385270a0224da016c00f12a2253c4a3860311d2159c0b28167124224dc0f3802d09ae072428087870a4e1c943918c790afe0e5c4a683c71295159e0078951129e251c2b38603027604f400f83890716252c4a684d5026a04cc4828915086e10922b3c03d007600e44a58921120a07244fb454189fa17dc29344c98092011c4908ce7120907a609d813d0992347a007c17308ee04ec235813d001e07a400f838907de253c1c4894b098a1394235847512b6158c3158957085210543df41e9929e23a40b28921005a0c541908231098e059c00784bf02e613942a081b90b3a159c67781e90796253446880530afe353a2cec167126e05944908315064208c426384e5063611ac18f85670aca14d467783ad0b62255c319860f128e0b74159895905360b043d045418a8223440b2892102ce24dc2ce81bb128d167623b846b0f0e0f2c1f787888aff059c49b805f0a1a0594490813b0272034c6788b1307662454219812d057a251c0dd8d268a8305944908167126e06f43a944bf827604f425f4175987235da007c17512961e5c468894f13d206e4010800f002205cc2728cef1ad215042a186f5099a158c2f7857f0c42168c4ab84df0b3915064a7894b07021394235831f08ea255429b895b0c22183c4ab84290b1a256426f84151a8a160426685030f7a1bbc2a084ae9ad3144c6b487398e7225326b4c321063604f409c850f0a2a09a406a49e9929e05d44a5879711a235a448289e90d1935a60108045124237a44f4c6f7126b19fc04048bb87fe)))) (q (q (ReplayFast.packedGroup 6 0x3564ac80198c72256a008c0790022006402c838311a101664a881cd128d00660dc84e500b20594047800f003205d428880d50a8635e437a40d592aa0e0c0dc8059011e234400780d500e6253403588ba82eb05d41c181b900b2023c468800f00de03520bac17702e9063606a88d082ef0e0c468851501a905d60dc84e500b2023c0078009032200641c188d102ca0c8418d831f08ea0b7c6b880d500d606c41368543099a169c2c640d5926e07044a3408f80820e3a02cc38311a20fd4490401180f2109406a801107061382008c0110ada03540dc8221035e0024190831b18ce023a008c0d5070606e402c84e10a1e150c2728315063e05940d78221008a00440c685651bf20ad202cc0d500b225140e0896681ab01640dc847708d612a41de84bf02ea03541c58073078a135c4b381c7125e01041f7856882eb06e425f83bd09ca145429b80590c1a12ac0d78221001212da06ac3bd037212fc4bb83830952129c4be847701aa11ac238847511fa01640bb854102e912fe28a8cc704aa00640378797036105d60268175130d05de06a847708e211ac23a81af008a116c0048d5511fa25f44bb8987121e25c44b3804d082e05da1dec1b9077a06bc020845b001233bc2b443bd89ca06e428a853701aa01641de84bf00e610c42ef8c84897f11dc238846b08ea13221dec4fb09ca06e428a85370952035423b847108d611d41de88ef097e24cc28189290bde14541c58073078a321426b8925086600845858930877b11c40dc851508ea0ef40398431190a142e08f844e877b01640e380d50779129e2538043079d13ee02c851503720af40d88255036a00240d784ab08e211d421880d508ee11ac264c3bd038e23bc25fc3ff1b4912ae49781c712cd0ef64af83ff11e9016627281b9077a145429b85ef09520e0c06a88d908e211d425588cb00de32446aa81b511c6237c15e850300b210cc225838b078a135c46a80211616238430888e480b3231c28a8c8511ae10d46aa88df0a0617bc46b80591aae1bf438b88e50ba618442c088e0895706e41de85150706035446384ab086206c446b825507fe237a255c3830372040c27283bd0a2a14dc18d831f09920b7a1dec383077a04dc1c181b909550ef61c181b9077a12ae2708045035d0ef61c181b9077a138422dc049035d0ef61c188c911b213940dc88d508b613840d78009077a234c467813b06360c7c09c82dd11c604b4160850b08661bc222dc38303720c5418f84e1056a088422d442580f20e0c21284bf095613ea25fc8d3097e236a212c383098a06e40b681af0442011400480210092331c6ee859d1c1a231c46988c911be236c46c84d50c06109421983ff1906235a2cec59d009a1a1c4bc896d121601ec33f86f70d191a1e02681cd120e25744b08d6f1ba5131626288db119e070c469459d91f2073447a4569844213c42ce856889c31a1c46688cf0376234a253c13d094d131626284e08d0f1a1c0e381c1123d1a1e49c81bd124513ee4b181cb124512ae0e684aa89c3258c0e28938898b07340e08940897f07240e688cc8957236c0e3892a895314546a444a7844e02c21c7c4f1045a063a1c1c133026a0e3c25381b9027611c423a813d070613141e583c9089a12a40b38065003e12fc270847508d610ac0dc88ff1236246420b8915062a0c7c25544bf88ea11ac21581b9062a0c7c484897312d6105c4a684ab895612fc15882990f511386270894f15c632fc4be83ff11ed138609e813b00ca059c00f84370ec912fe2558cbf021112a62388475089a06e418d831f05b612fc25482bf037613ec3438437010e1382343c47708e211ac23a894d0956369227dc94f095624a2270c13b027a1ebc3d8801e895311d4235842b027604f4481893f127a12a449d44c58372129c1c184e5117a024c0308067098a23c449e89370e620ffc4a244c5897e11c423a844d063e0c6c16d81b9057e06ec262894f129a10dc41744c589ca12ac398892711de0ffc49744bf8372244c0dd8915095624421c1c4bf117a0e0c49c44bf92c2241c48b813b08e211ac23a813d07960f24215895d089a257c254c417086e1f143e18087003d0e0e48b805b02be2584483847108ea024c030806711ea11344af84370a1a12a46be838311d512a64b0890708d611d4215895d082e22fa253c1b9007a131425f8917120e257449c896100b6105c04684a91a9214f44af85110bde129c4b444c589ca14540468538897f11d4235803d08560c5418f803b056201dc18d82db097e24a44888901123e383420b82bf011a229a25fc47508d610ac0dd890312760a6425f893e871f0e3c01d84c509c2258c49581bb1281138627081c90386247a270c923037e24e2262c03b007a06e426284e1122e241c4b08009006e003c571896709f600f44ae80211a7e1bbc67886891626257c6ad84311906094c15e843311ea159e02a8d8289c3002401d8077039224444808e0d09aa24a43018425086610dc6418926898b0c5418f82b11216258c495829912da242c2358475085625e425fc41710410e3e0dc813b062a11ac18f8475027a0e3c485896312a212ac158892b03760a644a0816700ca1c9400f896d085625e420b87a8871f06e41c784bf126e070c4a344bf827604f40b380650e4a007c1c583cd01250e3e0dc813b027a12ac1c781c9037e) (q (ReplayFast.packedGroup 6 0x22fa0bfc0f902fd25b6329892692d730ec61b48cd8ae22112348c8cd0d2125a614385f891a307245a446998d3223424b3c99f131607244d249438a1e250a4b2c5d109f3100c24784f8920f0cac483495f92be2bbc5d989b292bf257c0e281cb15a5258e030806504cd06ae08d81aa921f12dc05c849b0a2e243a4b0c9dd06fd257e4c681bf13392576158895b92aa1a643a48c6292ab039c4a9c33918792546329837e929f0a1c16d4931815224c2313c33908fe189a468c7490c51016602c88d09297170c159494599ea14dc4a1c5110c9125060818932927f065c1788b42923f247c4d5493d832e2d6a49dc53719ea14443214939882211e249bc2a5064524ce073813692630dcc1fa492f850e177416e492d882237fa495c065145924a603281b4859b302c166491386ca244a493c5dd096d249620a8bbe9247040c1c1491f933606fc4e341298252114248ec32d0c49246e2f586488b7316e448cc0fd056d245e2ba8cc8922715d42b988769223123c617490f989619920bfc17f056d24362df8686921723343714909834a12aa483c47d028124160968136920704cc7024901823a0edc22846e98dd20daa476c0fd051223b247fc16b1175189e3138c4307e923f62328c2291f707ec19145b78682061c2db82b291f30cb446948f78aa607cc10446bb8d7630f247ac135056d23ce1a6824b0cb632ca478c6e506e123be0c385b7056d23b60878bde91d7041c24788e986d62396351814885931b44361819705da0b22471c0a9196d238609d8289187d236e23f833911b604fa46fc24506120b32463c0c9118d23760c280f9056d236e6218c3685930b24184824480df01bc0d948d9869a32cc0f98dc30dc5235e067838291ab0c7413446bb8d760dc23c4c4870f11234e34b8df0919f0d0418e82a50461233634b8cda919712c46c947398e720c742a047398e7208da3dfc31d06260c843df48c9863a0c4c15948c7818e007a0c0c181012207ba462c28b0b1922fe15982b5008a063a38cc7190e9122ee144801e914f126c08a815290ef0d0461f8c5b05161332423c48707361aa4214484599b60d54686482f8e7e18a23afc5e90ebd1f1613487af04d9161e66484790a3a161c21f85ec8f870d942f485e30f7f316c4fa83228f63010458a47af80d606d23d4c28b0645051608381448f4312d425885ec8cd319a415c404380860eba3cbc3d7079a019c642478987360fb2106c4b7041a02e23c3c49b06ce19223b2c57509991d7e2f184cc8e9707ec6cb4679865a19e4180473981520fd2396c34f02951c7e2b98d968e331bac1b8471786be0c8a385c1fb0a99077602081dc8de3041c357c48f02911aa623983ec8d4f0e6c07e842e8d1b0a1c08b82de8d0f0e6c21746798dca1cfc3d04669863a08e232dc6c30dc5068614381a08c2305ec0f740d583a603522fcc3611b1d17de17b8d08833b070c0ce41f582c207d2254c34309510fd619c83f48be300d46f445d388f630d22e6c5191bd5169e28a872c8b3b017438f44d797ca17c42fc85f717a5075e27881d687170e2c26b456980921aa2210c33f0cb507860f0842089bb012426e4541867211fc349873f027e286461b4507834a3482281c4950b9913ee194836a89f31c2c0a444e189360d9c324811718520e0a264c09700561d2a25fc35d0cd112de24d83670c8912ae08b835f05b512a62d98630894f09a4136809d13e5114e1a089e30565109619689c887eb11fc0a043bd8ac2333a1c7c5d91af10e0e1b38de08487019467f41d7808208b40c9417787c60f9c23c415182a20d9406841758796075a06ac0650a3e37b203ec13b027a05d203cc5b10c65006600c88d102ee01e4121800f1a2e03541f5807c8487021c23884750486003c0338063089a253448a894f086e211a121c07902ee35f412140b789c602da121c07901aa01f2120c133089d05de0048037001d035609e822d016102de01a817680fb24844a580350705009e0d382668033004403c80b7129a009c121895501aa003c00c807c81ab01e406a8027048235f44a58383802201e409e80b1040608b449084e302ed090e05b87be804f008c01388e882ef0e5c6388cec80fb014c03e867707f633c447980690705035605b894d00ee00444a783cf02ee23a401183f909f203544aa417780f209041f58d16816f090c03688f306360e2c12084d70642099c49b8051016e144c008807902ee23a46e3838e82ef090c18d838b0482135c190806d04ce24dc02880b70a2601e4008802700fe19dc0698177071f35944aa42438716090426b893700a202dc0088079027604f4007801f004e35fc0b2894b1242138c03f867918f20e5a120c009001e00fc48280411242010c4a58011128e27dc4a7419f8ac602bc2b240b7816e25420bac1650082007a05bc175016e0024021803f0022252c482819f11e60134120894e833f04e466540b782ea090c1c78079027a02c405b8c71033d0e3e68b8174848705d40138078833f0fac674894a816f004403c8203045a1c644904027827a00840148027129624841f5822d016d05d6007824300d624dc1218175033e003c0348011129a2454229894e8707245438f8958848705d439c419f804623a20bbc507033e090c4794175801e01b40398071002224dc479895111d224540118dc91b9e255433b80d31a72) (ReplayFast.packedGroup 6 0x154c45e8961138609d447a8243145a1aac5728b41082a0e4c1b485ef0de61b64404829d026a28ea404c809032e0bea355c035037627145bd86ab082a32a41cc4a2d96122f9c01a841507321bdc3378179053e04d452d49c582f206ec14d8b7a9387306c27484eb0c1e2c5c5df81bb038e2d8412189c2917b154c0ac8802911b33cc1cc470582b2213a2efcbe1167a06ec5bc442f967a071c5f04377882a375a01cc039183613ac3078bd7165e071c0dd89c516de2e9c121c4e909ca14b412183f08073306c30784eb06ee154c5eb8b2f03762dbc5d38039038e271201cc52f09d214b4306851100ca22f40da8a2d0072177c13a89f3085e2234445888708fe100c077870486ef306c29784e509d61444307801116522f3c70781bb138a2dac5cf8065036a28b41bb8d6e9c1f2ca40e38bce9837056460d4961867a258260dc52f0fdd2ffe60d841517fd38362418d4b094118c619f8630986712046194dc5868205ec3344dad9c0636b42b14d6192a635840a44c1f850e37124bbc32d0aa6307c4bb4e0586ca190a700c5551b2d37c62ad85bb0c6d32ae1938caa9bdb031446647058ba6166c382490d81fa24326b1c3451ac505161a981448e3f07fc38f4d078522341a2e6c0710b9926ae19080190a9e0c5411b44a79356129a6dfc32b1b7d33f609d8cfc9b2b047c6ca42df861e0b7a6dfcdbf02812c7e0798b1e9bd313cc1d74de180260024058404387d6010a2a6c2010a9937761a186369a2b0c7414387c493c702cc0c289e30b3d0a2e1458d148e2f04e438b4dcf843e0fc258fc40d163d253e08f894e9b97139c27582b28d471a8c4bb4dc9868637e431b49b195da2d1c0de89b09b8f0a2414589389b870cac7044db1850e0d8416d486986aa21a258fc289163d36961a783709a2b16b468a4c2d86820ad256ec40b0bc2113a021c4ef008526ee1b085e31a1926561a78c2c931f1d7c3244967932a26ec4c781bf0396259a4ddc995039a070c4b3498f931e071456a4995932a26ec0dd81c712cd26ee5aa81bd137526565808add038226526c9c14f026d0ae618e83130571114e0c384e708a52d266c98b43169207344ce4d939b2626cc0e189ac9b2707140e08b809b1f0a2407980e49b0b01a4035894e9177316c45d83229aff30ec180494b82ca05ac4a54d7d80d2018409b491d8b1e1c6619687191239252e26584b912951986212832d0cc1275e5cf89d7040e2bb26bcc329065a201a58ac015001204022d2c5a51629243e1b3890e930f12244c340df8272037c0a94d77891233643194d718d062f9a34ac5970d2935be16882508c2b13942768614842f085c1914d6989ca31926b3c4f10325037e06f832285a7152c11c40df85a6037a46ac00b11a933de00580090199312e6258cf691730bcc17b88b89ac715742d786309a0b079c68281e4949f0a6c14c8a4e914f0d9c0da87af114d243e09c8c5b121d24ee24b8de48b130d6c19f893b09ce139431840df81be16241494bd386a62f4a61ec1111879356e19382a28dc3040c370432f83e60cbc1864d57866618a21dec3450779353e1a285a30c65351635189f49a7f0d141914cb79b4e11cc65b4d39814632da698c2310a8613c42b1469586621a52695c4f30d891a5634a8c228c0f174422a86069a4f006c00a80ce9a43177432448f3832a23ca68fc11705c1345e19e827906fd1be61a886f89a2317ac6a1495186b62542687c58b081a0a4a686c28f05b934261ae8c609a0f103c2c64cff850a33fa682c0910a6933fe1738e0081b7037c06d813699fb0a441914ced803600340594ce986560dc265fcc231886174a32dc65b048d01e624480788d2b03bc34a4cab85ea0dba64ac5d10dc1322604881369907122c6414c87822e0e0a639c35918e5320e2ad85af0c5d246e1b0891a961b122c66786330aaa156c5864c6781de165c15149878b6218ba493c64b124d235600480ce897f069425f826b063a261a0a3c147020637bc283863911a9318e34e8cda9207240c28344ab83e60d34122830d032a0a0c2554be386722f8a61ec28d0a0d30e61a684fa8aff2e1c2bf8b82858f0654163457f89da15fa270c5dd09c130d62758190860f04d4072424b83962e02123c24b060e091a2dac5b50b4a1d92617cc3d16120a7c61b4c298b6a1872611c33108fa03bc09f46f186a61bc2605c4b10b892f966db8bfd0c9127ae02489ea97c71a4c39f8c3d053a30da5e9c107091e0b2c6058148941305bc58443ff84aa2f2c50483ff17c52ece196896b92d60daa599c35904ea0dfa34ac6950545235e00d801511ad2c562da84cc8d3311fc19c869907e9168623783ee8b3f010401f82b0894b1684252859e84130ca410447658ae61d921e8cccb00da01841e8496f868625bc31b4243806e090a585c4bd0a6d28661ae892f04aa171a4fbc3b507a927d61a5836a93e713ac27382b693d310144eec39b190d271e27685648313062415b49878c72261a4d5c16902ce09a24d2c4970c91267e136826900d6332a4c5c0611995261e12e82dc930b096c6904983880a121c1cd8428824f12ec2b24121824e048400f4981867625424bfc287121125f613682670a3606d2391c3430b661c8a487c48b199e1554487497b881a11e24bbc32906e125d61b08d2a92e70ac427a82b48e2f0a1c38b497183e623324b7c2b309e2))) (q (ReplayFast.packedGroup 6 0x2cc1ba833b06b20a94191807d08d6278c23b83ed12c6061c01f83d501fa0eb24f1c35903ee02cc1ba833b054a0c8c09e89e28167153c00c8c4106b207dc58284b10abe34641338b29016606d2594cb0509ca04d43084b17931a2c360e68ae6960b0d642a7801903ee00fc4708b039226129a57dc4cd13f6143c1e640b380260024059496588aa2592524c481073631ec239842a9443292c510843714912b1e0ff8e00950f139c63e4a2d8cca191245ec5e70bc21332444c1f704ce316445e82308bbf039c2ef46f58d261cfc4a98c450c4918f632683430c65168624a84850c8a1994323456388fa03bc4444219843208ac19142c185860afc5a64215953e0b0454341e38db2078c2d081e30dea192c28784e50a86158c36c8971044e33bc11282150c7e078c37a8a2d0ca618f41918c5b04fe133412c82910b162b1c23480a714752b1e23c83dd14770234043801e8b43150c3a983650dea13942d08a3b14b618342d186450eca11c462d4a5b8c661194235864518b60e3a2d0c5630aca08941138cef18b60e3c32284650b4128ee112833f05010b8e04e803f05c528be1a28d4f1ac618d42ab84cc8ccb145c31a85430cc9140e2ee8502945b143c6a449fb8a86146426649f58bba186a305c32d1b4913264a984c907e916762c1860b0bd90e262ce843b1ae50b8e1c482e2894b0e2425249cd8712372247fc38911fd22ee1c488ba93970e246bb45a587121692090c389024127161c48b0c8ecb0e243b245b5871216d2463c389118d244e1c4891290ef0e2443b47bf87121efa3afc3890ebd1f0e1c487c2894f0e24253438f87120e3a03ec38900f900b61c4802c82470e2409149c38712322a4e0c3891bf126fe1c48d12937b0e2466c46ed87121bb2332c3890cc913361c484cc803f0e2400f49b7892e176c32046e9869a1b1c37449a7934e284c1fd8c02934f0fe41fe8a0c9337019c6ec41d183a2381a1d4c03d0751265e17389f48d671404359498f8c1615ac691842a92e313942b249618a2a076c494492f80a628ba197c32f0dc924961ad89a491a30c7418982b0918314f428880390a7122f61c484f1005922de1c4807d001d22ce1c489bb0ec922c624a8640915f19641de48ad86b209d463048ab8c9e33423b5c6590951072e48f81bd03962dd2358c6b10ed606ec46848a986b6190a3b5cb43037e2e021c4c3890ed5229e19d8b06914b0d0c63b48a3869e33a244ec2e7064e3514378489986760dfa44bc34d06e1225617783008d1b0d9c137435f86be1a32446c47d0b2e3122444cc2316ee107a422c1f3018a2112391c48b0e45220614282eb0ba22f4a43fc43b158d21ee0bd82b690eb0d8449743898ee60e22437c3f907f627ea3b9c485092a1934250438987121dca436c27518dd1c163828b9290cf124c22648098926128225fc361097d1ed624b847886ef00d41bb47b3891618ca1c6c38d12a51ec6143834118491d8619e827912a10e263b0838909061daa1c6cc4311cd0e261c683891bf60fbc2a786278152189a398c41b07311c165d2843b152d17fe2df8c1e821b17fc08646d9879613a439846d58a3a1caa355c0490716381a1b6c33906d919ae2fd86d489b304cc072439389b210541c946578aa6214a318c60d1a4916de1a68371060a0922297c0c512e112961ae898e87ff0d0c242865687030bbc4fa437789c6223210fc29b083221ba0efc3db07e505c60ef81708333087c2b44171843e1ec205bc03502f100e601c852d0c1e02dc0b888b7190622ba0b8c0b70a5e14b430781711102320c43f41718c1e183429684eb09ca13a405b852f03320bcc584860f0c1a14b427584e509d202dc297819905e62f5c0b884e90c1a183c2f78be706ee2efa0d9cb0515f6105457f4199899e17bc0d984a90702220417685dd03310e065eb8be7177e2c243188035094a19ac1cc41b3913a320c44c4199915a12a444a40b7807214bc27484e509d614b4267860d0a22183c0d986d90bba02dc43686ab05da225205bc5dd0c1e1444306852d09d61394274852f007206cc36c819910ea0b9c5df8be11612154c05b41998bba183c288860d0a5a13ac27284e90a5e00e40d986d9099e0bcc5c58bbf17ce2f8458483810b2215440ae85f10dde12bc1ff8b5b03321c1421985b687ff1ebc21883ff1b6d1c160de850d138208a45e546d9899e17743da887b112e1ecc2e788a305d20a145eb8bbf17ce2f8458486310b22154445888af0be2121c3778429095e10140cc88b316b6229c5e98866836706cc41b46ab977e2f845848553006a38420d9c2b701ce16e40d9834b065a1aea0d9c6ab036516de2ee85db115106ce45588c1050e06cc2db855311111aae2ee8e0d114918c64928be68bbf1a4c4a9442f936e10544df40398c1e183429684e5007218c442542fb88e611a4214424388da12820d9cbff184d012e0258997137a06ec4d3404b8096071c0e08ade80972c0c0de8b568073183c2728039176a183c27584e5183600e421789cb0e0a090c2ef40398c1e13ac27285110c1a133c2978c1b00721c142a988bd12c209d41b485ef138620240d98b09138200d42f881bd0dee012c5ad41b383661aac2f881c71b6e1bcc4e682bd0db20a6c17d41b393362d046ae802903821bdc572804b8cfe06cc025807a90131c14307860d099e13ac2728c1b0072) (q (ReplayFast.packedGroup 6 0x1dc41c284628c17120c250446382b21d621c3c5eb08a10e1623f8387070a187c24884630dd6182a434c59308f633ec2124809892a194425047cb86c205aa3e4c33b1a1512963b284a48f8f1dfc0a947c1890e236c61b80e70e8e24c466b47bf9116221c65f888e802f0d6c19f848b002d1eee21c843515451eb60fe80a68f570a1c61647a78f4e26e40de8afe8f4f06ec0e089928f4b011461a47a383ee09c23cfc31718b9059e1a7816685832a8c55684351549005e00b82c0858b005c16242fd802e0bf2182c01706090b8e00b82e28f3b005c51d479b802e27ea3ccc01711791e5600b8afa8ccb005c3324793802e28ba0b5c01702d51e4600b88b28dab005c36a44a5802e12923c7c01713991e3600b8c4a8f07005c4e545a5802e1692090c01702411e0600b89c48ecb005c3b245b5802e16d23bfc017118d1d7e00b875e871f005c1c74725802e1c92091c01702451df600b89c28ef7005c4e0472b802e1caa3bcc01713791bb600b86ec899b005c266401f802e007a065c4190062032a3bac49319091d9e1a185c8854f242c65941cb863611c432341c58396247c57281c5166d005e3b38775002e0a9a3bbc34109651dd63b987668edf0d8c69f476d891618da3abc065007613d44f6475585aa0b3c191474d81ae015432f474b851a36ca398c07313e1032e06b80ca8d7700e46144631892e18c2164c351059119061a986408d4f03bc446467980661cc2318c11f1a21060629881808c33120440445ff867a2cca2fcc3571969177e1a185fe8b43122c6f840b789c602da2cfc4e70c61160618c87be8a07194428144cb8ab21d2a260c35111bd12e618f8dc6894f0c9c67f4453866e23da199c4e508a50c1624b8cc9158e22f217ec497117a1912162c497067e0d6c16042c3851e1632160c64f145a22aa03cc64b00f10abe1ad865304dd08b61a7886882d719342d0416985ce0a146ad416799b6031434b86e306e20c1446641658b1e0b0200bc16902ca005c0b581570ede059c2fc861882cf11fc25c84cb0b8a0cac1b887190dca0ccc34982c482cb059c00b81690b020c3c4a781570c3205943b7847f06560dc42ef871882d3005c32884930bb60aba00bc0170ede0b0c0b4822d069e19e42a981570ee908b623f832b12d625dc2c7879d045a1e5433087990d4e1e4a0b4c2c305fa11fc195816902ca1304330896b1b7e0db41b7858f0b2a02a42a786e504721a4c1a089530f4e129c07386870f45130616182fd08fe0cac1a783010dca1cfc3a0859f0c490bf617e834f02ae1df217ec47f065605a40b2896b1b7e0db41b780a90a9e1b9411c87c10d260d044a9833301ce29243dd42c38eda11fc17782f905ea0b0c17e820309821e04284c34d12ed13061b484c10972059c0b2827d1a090bf6161816705fa1e343cd878f0f220d346598db102ae1b8c08187750d2e1aba17ec5090ea90b0e16182fd0d761e0c284c3410a111aee26084b902ce05941398d0485fb059c3cd878f0f221dfc6d8897f02061dd41a7848f11ca228a161c47f12ee0d3c17e401d869e25da00bc651092a1dbc0ab82c3003a005c4ba812d0c320cac3a6813701ce1aea3a6c47f02ca04d448e82b68caf100c2b145df8b1e1b942ef82b68b3f163c0b281570ef624642cf46558dca0e02320c10712c918661a7834b0ef10b164a982c181ce30ca10ac6190582085454842c1858a0b045a1461997120b0454f460f95ee2b9c2fd8aec8b3f1df42ca8776894f129c3d2458182d6059415880fd129514260b58165098f257415944a78b2a1f02199c3330f961eb42cb87c886670ccc3d385930f550e2657a8b4b037a26d21bacae7135a06f45a143338b2a166c3e342af898e130432282af0c810b0e0ac877305861dba17ec1570e990b0e3aa81570eae0ccc0b282fd0ca2140c16187790dca265a17ec7570ca20d3c199816506e21b94161c73f0d260ccc5f18c2e855f0d942bb42a782b21d5a152c29905fa339a116c79d0f1e16543cf419f8c1e14da0a6c995060102ce2898dae80fb069465a405980b22f3c2f98bdc80b317d42fd8c168083195c3fe402d805a26ac1ac88e103ee0cec18f859f094e0dfc05982b5056205ec06c807d12c6016432a87ee805b0d6447081f7029a00b41ba8187008100b61ac833b06fe02cc0a6822d056e07dc3d484ed005a067c15281551995067e04e822d056e13b431581f70a86067c6be88ba805b09b4016826680830104581414d98820d640fb833b0f52316c5918c4f046213c415782a7029a0614278835913e222b42a1850f10ed0a9e4fd8431115905361ac8c3f067607dc11882a706fe313c1c48619058604cc228814c87130d6431c88ad0a3e34520a6c359067607dc1188c4f030a30fc1578c4112fa056462d88e1118e02ec14187df0fde217c418885b05e20532161c3590676316c0fb8231030a23846278c41055e25f44638b2309e21ea405982c3005a1ebc28f892512090b0e19d81f704622c8c278891311590abe19d81f706b21ea405982a51afa2222152ccd500d622b2059c1f706760d6405988cf13560c8a059c35911c207dc19d837f007e129c0598375030e05ec15282af064601f458289e319ea17bc307812f128e25344ac8957122a14242c082c30711278e1ac81f701660dd419d82a5064601f44f18b0580da01cc13349e383ee) (ReplayFast.packedGroup 6 0x58e1b481628ccb122c3328ac70ebd168e1b2864b19061e4c3c083110b461d9456384cc8b47192c2d18ccc8f2712ec2ba88e482c71e4c0b188a093c715542ad875e9173199432246158c961852198c33118cd16be32585ae8f930d84690479391720bd4441406f86c232d436b806f0c9103ce07980f9003d1b762e385dd0b6a185a30ac3650f2611946f286450ae61f222ebc4050db916be4ba85dd0b8e11b423285750ae6175c26685af0c2a18ba4bbc47f12ed267e3cc876890e30bbc45e4563880611542b1416385f221c20b0c16102c61b6a28dc3430a35107e201841e8ccf100c33389c892b7061400f494d891a37ca0b5c34302d52346240842c8deb0ce437a48c982f6313c464895b11a124de66a899f19ee28b2197c34d05ce0a141978c388c6f1d7c324455d868a1574273863691f70f5c28983ce8993035c26448f98b2a0bd45d9471782420d8a2abc3410e2d12a61a0864b0b6612a46b1855713c5061e0bd83410e2e07e41b08287027223ec0c381850ebe04843c3894d070523c60fe851a915b06b445642c7858e09c2452c65911491b762448e030b75100620086dc83d706940f5451b86ba342a0c4c957003d01be28d806e81ff170407f8188836f06dc22548bd86a622f2445c0331b310aae15589368f93192c478475786ba23e2398c3c711151a961ab87c883a7074c3ab42a58c060a922ebc5d70d4919e63068a8689bf0e2c398407d86ba01f2255c4df0cf10ca619484aa93c7192c52d47958a861e52474c34f11d10a960e482a4821b0724086473986821ce22a6c3df0a9926a64f985369237125c48d85eb13511ed64f187b48e731cfc39c4aad8a26112a551c4d71821205e062881694cf2c7c3ce4a4b807a0eba524ca670386290239ccacf0e7128ee2f5811f05c10e9624383a508551ace0e186b29353098c17049a3881a0b0a1c3c11f070d26861da851108a126662328d4a9323125c48d495987aa0f3c2748cf480c7018c0338a748f4f125c53a474b8bca13320f6c40b03d906de0db844c824b04943a542c3892e11320f6c5e5058507960f6895903c910be5bf8b9d03862d1a20dc41b174506ce0d9842f13461e9c0dd89a1082a26a23d3c999082a2642217c1c703822b8456d841515ad06ce0d98a3b0f4e06f42174a3b96b22d4c20a8b4e945f00f46f44a2d84ea07dc19e8b3b10d9222623a89e282fb07dc49888891b7a05f467e801e919305ec4648c4e93471e9c4d149fb9972251a4f8ccfd128d278e6878322939b1a5440e4119893204641b149cb81a224124e2c341188d1aa623386a8938703f44f449c18a3a14441ea49bd811a04da07bc0f713b925fe31c897e9373101422580711a8526d62898450932b122c3c749938b261c624bfc4cb0f3125f63b2830492f7197466e496b8122364a4b2c5eb05c1258e4c1895b13d12576227844b023a374220dca4b08362e3a4acc4eb0a691dbe0fb876e90af340c42b494f903a20ec65f884287470e8c1e94857929e215a40dc82110ae206c3ed4957827625ea48ec40b128d241648e80ad003d020e0fb808290370d3c65542f385e624143f242f385e60bb440d412b8256049400f494d828625324a7c8630b3620924a6c28705c9252e089820e928f157c2ac84cc923b247400f493183ee09cc118441f8b26107a3e3c5290a5a13321b1c3630f8d247e6ff84ca923b26fc6de491988161632485c11d121524565fe8db71249242e089801e920b0b9c3f3423582f6313c11a862b119123e60d28d0c91ef0e6c1e748f19ac60e3a475c4cb09990536177814c91cb0e3c702485d89ea08e23c9c64b1ac61e4c6a787650bb23812003c2bb000d216e2ea8764907b15c4694481381c2104235dc6bb071d1d3625a8d5889c3045c27085dd1bdd1ce634987388d37314434d8cda8983065c12384c10ada173c4544385870a1d32264c3850991001e1c280068cdb0e14336465f870a197a257c385095d198e1c28662900311ec2cd8d568fbb120c40444bf879a14743cb40df91f6037c6938292828f069425f80bb028d1d8e1028b0886ef2d544a1853709ce13a42758b59169e2b542ca859306ed13ee19a8c3b09f51bb61a2816a898f0d040bd8287098d030e42d87dd0dda20f4195834f1002030c1a287630ee2204c48583708ec73704376c6ed0187124442e885b02b220f41a788f910020d3c19c82030ec6052c0a480bf0186237c47840bd80aa02f446fc69311c92006400877310b51bb6376885a9003200442e88df107a007623f801c91cb0e1419c847f12a6050406b802b167d237e0ac885a919f0bdc504402d84ea00b23eec1570fb923361cf8df68c8f147446642fd892e0bf22ddc497080a122431786350b760bf6187831505fa37fc32348cd990a0f0c463c06d07051a9614786a4918b0a3c3b248bd865623aa45dc3610bc619223b4c40b11891a5614282eb0d290e161c2876886ab15c41aa8da29167022c61e8085003d054e21c8bea824712640918152911f31340b446658c72199217dc2fb07dd22361b38ce091170f2c60041658e7e1a4c4a98165186d221e2498d428efb1df400f83a7085521de2df8c548f830c6c18a816a8ee30d940b5475998a20bd46bf45638b2e158a313c39b0f82163c42382fb0a9e189c66f474f85de19821c2c38502ae1d3a1c2c7730709118e6f08df6870b))))) (q (q (q (ReplayFast.packedGroup 6 0x6d640180190aa6218419f876c8317060c41182750d06062c69d837d17c229dc14e8c26830706d443082751006060c2b4816d0aa6239c3a286c1041602a41f8884e836b0cec0c1837d199e213a0c1c54f0fde004413a837d1b020024278833b049e24ec05c80c319ee213c0c185b1095222842e9885483070d643a681270b0209c435281b482e709dc0ac8814824f12c409340418c06117a00cc0410842213a007c00f116e0c8418a80190a9e08cc0b94163909e056c41f832b0ade045c64380bb02c60d7c3c382e10ada065413185510cb6225a0b1c56f190e02ec08b883f0bd2164421289e30966031c064871f0ebe26540b18c3d121222cc00f831103061db427381ea896715bc41f8117190e02ec2c8842513c617a409c881906c236144ca83430966080406744258ade218432e885f10322154212856d05f20a1c39e87490fde141c36186eb0b6e20522c8c56f022e20fc2c8886110be206417c82871b6203f43f78507032a182440a88d9100516462b785df103115be41f885f05de20c22a8c89305ea2242299c85f10621fbc49f881489930e3443044af879600f41d6423b8a4208ea1ddc60314390bf61b087651a010b9e202848509261f042dd85d708f2151417e87990f0622c428c8dda852f124426441bf852e0b9c1dd81bf154e10dc5e143bb96a210dc54442e7979a06fc5a9429795fe29f457e41f583ee34c462c41e58bd61c5a0d8c5e7122d05160ab85030a5214cc296819b03621f740cd8503028a066c408414581a21fac41687d9032e15c406289f9048e09fc36482af0ce60514061419b8ca2066c0eac3650775066e42d8de681d713ac0ea40e983ca14f2060c83f10620b9c41140ab861e20aa04cc47f065a187c6e18dbf17660db437186e50b2216642a886c302c21a4c4a980e901d60a5c36d809901561a0432f81f5095e03042b7819a817f02fc0a446e18ba21b82264c34f08fe0cac6e184c911d11e261cd87890c5610a202cc6390a9a1e6202bc05900ad1c6e5c385fb176d135e38d8aa309ae2f642fd8c208e37163c38d84d7182618045ed42178c7617ac10b48ad96fe2e045be8a47111f374c20b86ce9033208c41f82f510bd1e9624b89968773208c1dc8860864f0c9c4474667891e0d7630f847b0ccd0b6e1ae81a51bde0b6c31c82708ed702446fb441f88aa33e420f45d38fbe217c32088308773174c42a41a98772114208dc11b03511c5e095844e8d770d044788a2d050e29e40d5895a8bab0f644a640df86ce192c49383450c2a12dc2ea80de8d1b07e404e8d388c3b0f6c3cc45d998be231417245a586b616942ba88ac851b0a3438b45a583ee09d419e886d135627ea260c1f704ea24da06fc49b01bd0b4e19e86530ec20b4a254c35b09521872232c10709810836062881880f302e41068549096e17646b2876b0d1a126c09c848b00f218bc39d88d685a717744ba85c713ea185c3a9850f08ca0b4c2d2446588ca11b44f587a5085516d62b985b50d76185a3e4c52f1031156e1f58dbc859b0a141a982cc8aab156c2aa879885bf0c4416f411182221eda32ec49b01721f2432e43a38a460e8a4cbc639089d257631c895c914b176c4ae89b68ceb229433a45f9867617e220fc47b083d264e25a899e83970c540e5476f82721dba0fdc0e303f507e605681f886ef17bc1bb414786ca051a0bec27302f9261e23d899280d701ac52d488f911e265a1d2c3a51a4a369a309c1110c25100620086f4914b04f445242e586c20b92455c101027636ea07dc12f01f603d41b148a5890e11e41ee8674874f121c005800901f60e9c33a813708e600dc1f7476b8c9602e41068543130d19662f58dee86630a141758330847f08fc15b461d914a11943bc86590ed616cc30e8d9b1155132637186e50d261a5c30f814b02c21322558c54f003205da543c6411051296e21881b50a2a0f524bec43112fa06d2516c287035603cc478c13d11e10ab632e84b685530ab415444ab895631fc44540f7881203da494c431125225f628f8450849f0d943b2824f0f5124962ba85e7124925be2338c188113147c1384075834e022403a49418a5614c4266492d97e610ec55848e5867631ca471c0710c8d22e60fe8dbc9143193c6714793899205220dbcc81036d1df639e87470d2e0dcc0a4894112a502f600e80bc8ef722543fb44c980aa132409f47798916229203cc49b027201e2149c4bd1815066e0cd824683f7162c14940df827208340fd80de8c8f191c43c87868c130d043bc438f85e2182203cc64b091601e464180b9096e0e3c356892c8ef3061c53c41f983f236f23b4c36709511a9e2c082688ceb121c3be40bd869e32cc37186e50d2e052c05e81488ccb153c47140bf817e015446f45cb868e0c8a238c471039206ec5b844719662070c56f446b8d5a232c2e541cb88d611c445c81ca85b70c6418e82da8c8707c46f64613851a03d45ef45f9850e372c29b8d890a2217e2166c107059a1bc2230c8fb0ef10cbe230832e8b63122c14385b11bba25bc4f1807c8b630d0c1b285bd0cc90cc63538675066116ae35688ba80f3192c64180790b62261c188830f199a15541c784cd0c86143c3094305860a15542ad897d0f3216ac3b443058916377438f89950b7a15d418246658b5619943b28cb5158e06b43bd46a38d4605223c0c4910291) (q (ReplayFast.packedGroup 6 0x213a030c155107e20541a680ff100603ec195807902c60dac37286930d96321c08780bb022a215446a857102de213c43b8c550ac21a34411858f0242033c151806112650456195847d184604fc41180e70c11043e0b1883f10be218447c8bb312a6208c2c780e7030d03fe087885501f6045c03c815502c620fc64380bb01fe045440a40ff81f6321c09c807910be246c06480ff0186158c28d8822822b0d340f98c390dc61b943618693048a308c0ca8db11045043e10180fb02aa20fc03c81630602213c37186e5190e1b0c05d810f102a09f44a48328821f184c08b83a70efd03ee0aa883f00f2217c41888950dce19c437286cb0d261b8c368849b021e200c427811510461a5442a80fb109227a434380c30b1e174464a8169124503ee19580e701f604fc1978814822b01e442f8155107e20c444a86e50e7e043c401833510c2213c24586e70ce21afc34986e30936058c08a83430232030c424890d10aa11f4303858f0eda0adc15a854f02da12e410483d90616253208cc07910be055441f8831112a1b9439f810f10060cd4430884f0dc61b0c1a5888d060a02ec41e8814821f055441f807910be20c444a86e70ce21b9434986e302c6091c087814f022a05ec0618b1f1afa364c42489bd012204644be827f0a6505ee05d85d1109205ec42a88ed1b26024404687ef0efe0b2440a417b8ba2181c22a858f071e0adc0bd87ee822b20fc19580e701fa04fc23e8854821f0d040aa883f00f2217c41888950dc61b441b3834b02c604e444683830186040c08a812f021e1744165828306460ac40c289be848f055441f807910be20c444a86e30da2208c123888d07061b840614247907e217c418834b104623e4430869510aa225437386710dca1b2c24d814f048e21240b4858f18aa213a0b4c16905ba039c4b587ee848f173c2e88d430185082e10188230fde0bdc6b888ce81bf18e414587648183080c13c87ef032e0ae203cc24702aa0abc03c824706ce126c418883f06960cac09c80df10c2187c23f80c1109e2ecc1b6836f1b7e163c2a786e30dca02a436886930e7e254c0738cb707720d0446e887b11de150439c8283051209fc186877f06c6244c10540c190c220c441f834b01820bb43f7847f06560dc438c86e50b1e1a4c4aa887a81bf1da406f42af848e249c43082af107e091c27085dd190e197440a8d1f017615b447942af82aa091a03cc24700f20abc4938860855f01e44018247055e20544b6847f0a1220fa157c62100f2091c0648c8680f3091c0aa82af1062200c123883f01820d2c27d88610c96213c2d18078855f20c4157834906960d4441f804b13010abe401824702aa20fc4bb88610e46213a123c84f048e194c0ad424782b60abc061835b0fbe091c11e85a30bfe012c430880312a222642a9831310460b4c42a86dd0b6a20c445482690b9e065416642d39846310c4004247855e030c3ef88150ae2336c062852f0d3a1a8434f88030d261b1c36988af0ec221843f783f50152091c23281951062177443a85c70c2e0b4c23542ad80da21e2154c0a506450a3e1b287650d4d03fe18e898481930554064828f0c8e030c43080c709c2058c156885f0b9e178c18188550c261dfc154882301fe1d9432e42a9860621542ca8c510e8619c442486050f3a0e8a147c4e112f50a360fb876f068a158462a8615051e0a3438f82a9015e21742e443038b26115439a42fd94fe2bba16ec52505ee1812074c1a513760c44189850705fa240c099853101d10b1e5d485791755082e081820a857314941bb4235919208d443042b3807a354a154c5a10b521292153c53711f614f213bc88510ca21f4153886a84eb157c1ce8d2c84df1d7c16e42518f762f22127c3610c6d093621a843715990926242855c846714ec0388df6845b08b44c341ff914a119c40441eb88fe187c37184010dc9061e0c382b90aad060e242863c82e7123c3c9416f86120c0c374824881732ed42be8bae809705cc40a80b90096060c3f7816f10620ba417888230952217a0b7c33f036a208c17b85af10bd02e60b9881506fa0066430804b0fde006400882751006060c05c816f10460cec0f58831050e286412885f908e107ae1ac82751006218405c816f10460cdc178885f0b72055442a84c90fbe11ec07381eb056e1a742c7882e82df05bc17b82e910be20c436e85c710aa09542cd84710f22139c59c40b9817207fc41140b980220cec119893b017238143ef824d050e1f0c27682b2849b173c0618275024e1d344018861066e20c42f6810706a61bc434e85b90e7e2154264847f09f210643144233867609d412a824f1ad2259c27688f483ff09d417b82e910be20c42e3874d0eca35a44f2404b86fa1fbc025882304ea200c0c18a0880971fbc00c801103060cec0258a79056e07fc2d985bd0b7e21541be833b02aa174c127893b018507fe0c1833b00960ac414182b70b1e29e4418801904ea200c430861f066e0df40aa87df06a611fc34c86290e7a1d8c36d404b8032039c264804b06760df43d9884e809709d40c180190fde00441ac82a9049a07fc427804b138e1de431581350b12259a025c1350095082e0f88309058d07ae1378a1901861bc4418401984ea200c2a780190aa6218419f837d199d06d65168a788317153c0da418384ea060c3418d3b0316) (ReplayFast.packedGroup 6 0xd946fe4155802e04fc27b80491a360e2c0a4804b025a0ebc039801f081237d423c412d8a4201cc1f583e307ce22e400b8173003d012e27b804909be0e2c0e881410a42266c039804b002e346c09f84a1025a04dc0b6810101ba05520b6c521133604dc68d813f094201cc21181558f4a21e2096c4f70092137c1c581d10d5605240d2814104ba012c0c98017027e346c250815902ae01cc0ca810310f21104485815503f208dc3888651103e20e425387d3069e129c41a88f91065012e27b8049071614844cd86ab1926137c0e88149034a0504130825d0c220aac09b85cd04ba01cc00b8d1b094204b443c890b1b7a012c1d7412d82ae01cc05881550036110409641558716346c09f83e91a6a11e20a4c0490716074426f816d04c605240a0c141058d05262908daf029228a41f3816d04b6097c024838b09ee14844cd816902f611b40aa8187032608ac4f8418785120aac6d9417b87ce0f8c23c840b128e1374155813682e7321409f895682db052451480490716148427b8c8102da05bc0b983e302f611140688499034211e448e819282f714846d7417389ee0524514816d02de14846d78c810a4201cc6b6896f11fa0fcc22783db0e9505be241801682db32042908073195d05a6220844702ed05260a4842302c6012407a8155871601cc00f80a3002e04fc23c41498a42266c09b8049071614840b18073029e05540a441638902005a0adc22b0ea905262168deb029105562028dae8293326c660414784be0b5464041418af615f45d8413f8a4201cc3ba4121902e1f8208cc2a7022f0f5c0674115890a005a087cdab1b5e099a082c3d5019d03fe038887881bf121c23f83390d261cfc37a814111ce11cc33240cf81f6037c06788b481f7056400b40bf869e25dc37186e50d2e02fa06fc84902ae037c1a6832b06e21b8c34b8cdb0fad037e06f880e81d30dc4371861f02c211fc3ac86e50d261a5c0b9891081bf03ec074801d01bd03ee42487731095037e06f87d681d30d9442480e90dda1fea074c32b01be03a43728da50fad03a642580df06561d6c3eb834f11a602fe248834f017e1cb206fc1571091033e0ac88368193119c12140c79076195c40e40c18f6e1e7203cc1fb0b950186247834f065a187c48883710dc61b9434b81610d2605241fa8105012e237a025c3a101bd00b61b28c6c80331c84279872b19820f6c1d5401781820d6c00b8815009600b46c5856d092e01843ef80c700f2217c00c8d17108a200a00cc81506b620c43f78be505e224f200bc0170c420304064833b005a239400c837e802f012c0608861092e005c42740c980f200b4060804b018e217c41888230d2a215420280c906b6125c322882310be21842ca847f0d2a215417589ef01ce0e9442740c989120b12063c04b005a3372025c0c3018200b403087df00f2033c411804b1062174c37888550d3a338c349873f10c230dc2c788e70a9e0fd4054818b018e21b440a404b818200b40308079114e012c07d80c8819f030c060802d00c21f7c03c885f052a220441880cf10c21654628873d0d2e0d6c42f8cdb102a012c2ff8b0710060c4c1058d010aea03a207dc35b0fbe22840e588550ba6190c35240cf80f2217c03087df110220c4060802d067e2c1c025852f10060ef4427402d805a0306030815a805b01843ef8079005a20c40608815009603ec4118491019d03ee060804b102a00b44188079050e06ac19d835710be28b40da8973116e357c3e1826f035a03ac5d640cf90be1f7c14a83570c9e2184628873d0e8e1a5c1b9814707ea1fbc05485f710060dec2d281f50981030603087df00f2217c06088230c9e1a6c43040c1805a20c4143833b00c21f7c32780c0819301843ef828706760306430854118c500b6016864f10c100b603c80610fbe00b411e82bd10be187c19c835b0192208c440869505d6165462880c310aa1cf43a18747092e101437c86cd06e606dc0f881f319a60fd4401816d01520cf40608230819301843ef802d0d2201e403087df067200b411e8353057a217c1fa89530152039c06488550c82272406187450e921b0407d87ef122a0bc40cb80ce81f70cec19c861f01f503264a980e707ea02a419d83390c3e0d4c063873d0e861d143a486970d6e1b0437880c3019203ee07d880303e6114c36f816d05060ac207dc2790469033e03089df1685032624b835b047a0af442f87ef122a0bc42928197039e05b415b8b550b822512063c95301ce0fd4054833b067211fc42f83350c4a239c401858f0a9e37143f782f10a4a065c66d86a10d72073c0b68668805b20541ac804b057a01843ef807910be193c43080c70fde0bc406480e7005a208c440869518a217dc06188550e8e200c24b8925080a0dcc19e81f70f8a25741fa8963015207d2016c85f0fde1494430804b102a00b4401855317062e0409389a88193218440a80c910bd031e03c80610fbe193c430881510be031c064c38d11b6154c2ca8803005a208a063c64f10c20ce430f881506a6217c06380c910460a14175859518a21cf43a187470db61b341b982a107ea05b405482051262200a064c861102a0d4c0168803066a1cf434b878101ce040c6448848818f188442f833d06760de440188230aa60bac2ca857e80c303fc40180fb027201840fb849b190e03243bb80c7051a))) (q (ReplayFast.packedGroup 6 0x94577851300a22b4c3d7892100e2382c12d8755064a05a4002814f00e2005c0a38c9b18f5051e00b87d9023e056406189111071001604081b915da00bc4c6816915d20094577802903ca07b422f870f18f21a146ae839915ea136c578851300e200bc4c6802915da248403d8005009a01444f38ad3028e0b8c3d78e0b14560b3c12d8d9f002e0c8c14a81590c5a08bc1a341ed83da2bb20f2caed02d22ba433d8c9d03da117a040caed005e26340b48071019e02040edc67b193a11742198df682d3033c017898d004a2bbc1e2814380ee2baa012c02f131a2c340a18729004a07920a1c1db03de00bc06781430736148c490852709a6134457a8af107aa05a41f183e70e76173417e41ef805e148c28084fd15a62bdc0f78c90804b00bc4c6802504110796389867d005e263457681e515a6117403f84331b56014c57541e5805e2634028807e83b700bc4c68ae903b6079401484d519ca31a41cb41e5805e2c5a0edc523005e033c1e984fd07862bda0a1c02f0a46050c0f28ad312be08140ed41e5805e26340a1852315ce07bc0e68c9115ee13f40f28527040b134417e8af11af62be20f2c02f131a073437f8728828700bc4c680cf0a462bd4269814315d601c457381ef039a076c5698cb114b5076e017898d0a02082c2934143805e01dc4c6402f819e00bc1e38aeb07962bbc27f820515da050c53d8ae70c0611743868cf1046d050e067802f078e2bac1e58aef09fe08145768b130dfa32740fd845c805f033c576802f02860f240f24143805e2bac06783cd02862bb4282850d15e62b4c0ed8ae70c022bd406c8af882872bac574820515da04cc53d8b130dfa32740a14237840a0ecc1fd83f900be279c5798ad304c632820f6c4170411050e0f6841708b100be574820515da00bc4e9823715d6050c3dc8aed162629ec1fd8de313cd050e0678ae9046e0f34575850d15a6076c0a183fb13cd08de06783c915de2bb409a8a2b07762b9a017cae915da08140178237082e07b211bc23708ad08f622f823798d60e52102c4330212033c1028aeb07920ab417e4205950a2bb20e0caed038207960fd8aee8383005c57680cf0c1e070453d843715d60f244c681e515ce180457a87730cf203f42cf41f583ea2bda0fdc60315cd07b609a8a2a838304cc0e0898c83cb329c0e0c07715d607046d4407780ee033a0e0c07707862baa03bcaed03f607b40dc8077086e070453d4077876201dc08281ed037207ec0f281c199222b4c0e08ae683cb07b40dc81fb03ca07fe1e08af483cb079457484e9002e07ec0298aed15ce0acc3008d1b01861174249870d094233c410241f189fe17f40ff41ed95ce07b457a8aed03e229ec21b860108ba08d649a871483db079457481ed002e07ec1d88077020a109c3b9867883e304bc0f6c05315da28ac012807f0cf632740f88af5083207b20f8c1fb00ee27040f28ae90762041427480530b06183433b8cf115f208140f885368463160c306845f08261dcc2e1422b8192219a105c7290cfa0fdc104c12f145508063018200840b0ecc282863915e5080627f81ff88ba28e41d941fb95ee2bb449781f58bf62b9a0f9c415198a35720f8caed086610dc2f68a7b05b234120f6c45f0c022b9a0f2c3b100ee0e441e741438a0a1434579814315a506d616081b5178210ec5ea41b5886e09420aac1b502a905862b48b2b011e31ea0a5c64d0779006e006801b081a06c204dc48f069e0cb430f874103a2199c39e874701da1a5c0b083730d5e052c1fa809b070a2cd20e8c41f1391060e2748cea82f70e6c3c4867508520f6c0438460818f005c326817b018620e4063890f0f962a1c3ea40c782f6030c22a81cf08260d0c063417b802e193466e88290306121420985ef107207442c1855502f616f44e641d1802e193441c83bd0ff212dc0ea87d50a5e20320c1c0170c9a121424a862f0c660c3c32281830186155441c4183802e12143268633092a0c3c3228183103a18bc198882913c620e20e7c58f0b2e164c40e8183108506d60da887f1839072e09e813b0f3906de1a082368033124c00c8a74836b10dc21a8ad082b724b45f440a582b60292087cc97021d06c624b81e4835b0d3c6b041ab8c9a0b9a0d2c11f0cb103ae28a80ea8343130c4c94115822a1e3a0cfc4e9095d060e0c18016832f125c0d8416b82d6005a0c9c3ff002d05f60be8c8c8317002446640198902124c4438405186614742158c99001200620c3c20d0fc5051600b84970bb6194430d814503fd05ee31a87670c5d05ce20289b91a86044c33a416d8e0a10dc21a8a9e82b70934560843b182505566068c05157e114421c80c2829314440cf412d952a1c1421c8b98814b2aec60084391811012e29084f70092137c1c581d102aa05040398149002e346c09f804b190205b41d7812d0a8a133464283e103da179405285ad041e056c0c9412d825a11e20b6cd1b190a04ac26683db12ae007c100855b0a9904ae0f685e50b0a083c1ee812a82ab012c290857702aa005c09f84f70092346c1c5804b19020524290807307b637fc642840d088a110448284dd06c21b5a0aac017027e13dc0248d1b0716012c2908073075e15dc6ff812d880a3212025c14900920e2c27b804b025a0ebc0aa879b080e005c68d813f094219346d6415580920e2c0e8814902aa) (q (ReplayFast.packedGroup 6 0x29c68e81e904fa323c128843f0882269410a8317061e22fc04880c5131227f44ff89f90cd62802128c3cf079a024410941e9840a01840b7814503260d9413682710b4e0f320c2c01304bd01d6030807b02c208140b781f503422c7c485801f00ea251c4bf81a880eb018403d8161163e007c48580fb040a05bc0fa814502fe11cc0d0896902d2055c2a780b104121c1c480879d076e04dc12880e7029201d405d814d871a218c42188350922053203ac075029e0e343e4417f80c208140b9c13d02e5058607c817f11ba0adc2b283db02c105ce0a282051216007c22683b704ea099c3838116827b05bc09e8c5680f70814030816f03ea0514276862b02e6351c2b58d330b862c7c1a0840b04b604bc08e82b1030a241400f81e902a201ea0b9c20500c205bc0fa81450c5613b40b98d251386033a0b4c06102ae03ec3ea80cf028a055c2a787e100821f8c313838d0fb603bc0b487d112d21f4a13ac2050d7a0902137c2c302660412133c205038202f455642638faa1f6c3f087e302d21f4a130c7e10fc60e34169816901ce1f443d587d284bf251c482819701a1097641288210fa2209c40e834f130d0936202824c84b7081456e4251820a045c277879b02de08141f1895707d609441db839f099a007c13d8547014e161c068409981321f32128c9a113ed028e0e080bd1369005e0518016808b011400b415982b2005a080c101002d0926124801680ff01fc00b40398072005a040c081002d08ae115801682c3058400b424d9bbe005a0a5c14b002d04fe09f80168033006400b42479656005a122c8d1002d090e30580168193032400b423984ea005a11bc7dd002d08d640480168463186400b422f8a06005a105ce0d002d082663d8016840b124c00b41ff892a005a0fdc64d002d07d6250801683e7127c00b41ef893a005a016c02d002d07b600b84830a1e1d4c615857683cf12c41d641e58e4e149a0edc06710f1075613482ad04cd07360df81c903762a320e0c53d01be14d20dec00506ea06ec0e3899c835b2d140de89ae824707e4091419b80da326a0c9ccc90c3a1112051c0a3013a31ea022c651069e25dc0a7401b932205941c383b50aee152c6b285eb1202005c28189690c6215ac1b0801b0926047c4b282df0f7a32240488cc3056600fc02283d71a5a08e46aa819310a2215c38d419393ae1efa0b2c165070d05ae20c8c7482cf2f0c0cf8bb882cb324c51d4099869e1fcc04c87e4817b14f406f853e80c3018407d883880c3005c05e850310a2070440f836102d6214c0ab87d9003a1ff426387eb05f2059403080c2817b070440f81570fb220b405e885105de22f4061816510a605ac1b281671021059619581570fb23824372834f002e19840b2884c817b070440f81570fb21d7400b8193028a214c061801d091e041c3fe80bd035a204407388ef0335070600b81c102ae1f6407d8839069e23e43b98852838303ec41c885102ae1f6400b8503028a20b444e80c283570d3c351416d9a0a037c0f3415987e625bc1f8820f07b61b54433414f802e20140a780c301f61fe40ac832b02da1ffc3268807139232fc3a487f50dd625a43bd416d900a053c06180fb0ff20cac00b81ab0c62201c3fb81650ca9056600b814f018605b43ff880501f61fe40ac88071af205943728cdd07021fda0b6c80501f61fe40ac8807029e030c66e87f702d30d2c3a7415981f6053c061880502b21ffc00b87f919ba1fdc17786950fea0d0c3b8827d171505660d58016829f053c07d87f8829f20140a788071af2055c3e7834f013603a20a7c14f0fea005c1a181590f961fda0abc157002d05660a787f502b21f3c1b3816a82b321c4402414f900a005c0ab87cf069e23e43b98806818b03144054043808605020a3c49b08f104b60b6812c8203120c6e640398a1e14f429c8d2f007204020a1ca170bea2852080c8b103aa232a06fc531019d020608b83f118f615144b8407f8c9a075203dc2a908f101de47188c70c8d014e28385cf0879014655084371735013e24382fa805f037c34e4029805217ec2f98a048053286c3008a06804b0aac08040238d6a1c52002c0cf00462b9c017898d00a22b4c0298aeb0a42013c53d80050bde2bb430085fb15ea327c57b4023800a2bb40fa802f131a050c012802315de00140e0802f131a2bb41e28ae900520bfc03f8af50cf6327422c84130cf201063b98016804b06e4017898d0286008c5778005038200bc4c68aed078a2ba40128af51aba1054367402580460f045774023800a07ec5764005805e2634573802515de0734576800514f6013c011807f0cee19ec0698c9d034611745698433086e36ac5754023805e2634573802515de2bb4011802913a62ba403b80410826010c2be8af080ef073411a404d8d1e1172012c02f131a001453d804f15da009457b8733125e2bac067845d078a1c54574867f005201ea012c0cf005e263401281b915da01341e28ae903e607fa026c02f02862632012c02f131a050c0028a7b004a2304017898d009e2bb41e28ae9005207cc03f8af50cf6139c3068c9d0462220a012c0cf0a6200bc4c6800514f6013c576807715d60f14574802903e601fc57a867b193a08c400b4005805e26340a18aed005e26340b48ae9019e01c4014800503b601ea002c081037200bc4c6804d13ce) (ReplayFast.packedGroup 6 0x15403dcb6b0af22db202ac079000204cc0018bd1057e2b12001c00100f200340ab83fd00aa262c0014055934e0efc02a407980f2018203ac20508d201d41074079801a04cc0b7824700f2083a02aca110afa283a01fc001026a0064099892902ca00fc57183870792051466e800d049a01044b486390f4a15ac35484d70836230a01fc135026600644948165057a00d4000803f14d22b1401980d70866003460a84db072e1bbc344810b00aa01745098c03079201ea01fc133003224a40b28001007e0f24006857b0af2303a03dc23b028100fe0998019125204d409281650f3a072c15e8035000203ec2198451058624ac28f82d705a211cc042807b007e2f04529805d0a0a226a045cd3d076502160fe87ad1b0e09b203dc253152d00fe04a803f00aa01745068253172500fe15e803f14c214141d986fb18f201ec2f88a3280f72c741e6403f8066035c085868b05761a1433186fd111612b40ae83b31632074c6024035806a00040068bf10af22fba01ac001003200d401b800d17de00fc098857d17d901e610280758c7207d201fc13308a218e41154035801a000e1f880608003033c03a8019026604d421983c9011a0034000800300f2295c2be8a548007000403a800d07922eec2be8bbc800301d400681cb011a0f240338019026604d40ab8433000600d40008ab301ae01ec5ae815f057e016c6c1804d0d1618042fd8bf917ea2fdc0f9843f088a326c505803f0cc600ac01889db161e02845338b2c807f07cc006808d026a025404b879d13b62c7c676803f0296263a03dc433026a04cc03a83c9001a000c01a80190396000455980d7076a019c4be82bd024a1e7404a807b1416159c02a868b009a18045fa81d3161e0574018866280f70f2411d8b9080030ed403384330c061174387870d0d0a328c069868919ce15f45888ab501ae068c5af897d03a60af45fd8d83053a106400080f0806b29742be8a5e800701d400681cb011a0f241da8067026a093400c813302ae10cc03c80350c061174387871318f21ca40ce85f10afa000a01fc0b1016a02841234003886611743878c7909aa291451b8a271a6e25f40e989d1057a29cc1e8841513c20e6402a8003009900d6219813300320f24046800d00f2072c09a8a6b09b600fc536807b146a17c401a86f30dee3274337845d0bde17ec5388a6f03e6111404280410ad5021614a8b1f02f21e7410380a1139d01ee09a8433026600641e4808d001a01e4535803f14da28940e5806709ea2cb403d8a66807f0e4c300803e80f729ac26d83b5086627b452182bf00b601ec22e85ef0c0217ec5388a6d14de07cc63e844507be045203dc70f0e1a31e43448d6b072d01e620b888f006611643878c790d0a0e6426784e309b62b245988da1052a064203ac1330586119c239800d07da018202cc20503e9006602c80850e4a01840b7809102ca022c099813501f6081400681f500321e9c22882c3134636d4390896f003e0adc04f80ad008218ec03c401981220214392808b026604d464c801903cd01660068061012204cc10286a904ea113202bc11f164a006a023c2150fcd00fe635845c805300a44f9801382ae00a458f800f001a0814020803f08a2112c099811d0816170c15b80cf01d60104102844b0816170c06483cf145232b44b78ccb015a05c42b4852b051e053c02280570026154c0c340458fc2218c0228840807f010458f8511017a14dc6448091023a0f3c10284430cf20adc514813d195900a600780f9001a081409a812f058608ac228846708e611d4288863901460f3c27480590f1a0ebc079870b1bc225ba007c061001e27a4067400f846210140b18205026a04bc07e80f51a86033c4c1839b02f6167c08b400d80c201ec0068983019d00360208009801a03ec03080090abe01ec27884e509de045c09a82b7026612c40a28157086637546448281000a22b4527825c801b002427284ef00170f34067400980c208140b781f5028a003c4bf80290c7e00fc05780091b2211441048133073e060c082400982ae33dc03080af00120034005855900f6051428c879b193215dc48c879d073e0c440be8118807f0184102816f03ea25fc03d803f0f36102c6838172807f0184102816f03ea25fc0ab8d91089611444ab840b030a242a014c061040a05bc0fa800f12fe01ec0ab802d134a034418b81f91232251c01f89570052241448581a8807f0184102847307c636441208513022d00a60078061015e08241cf80ce802700a40a18a02801f01d407d820500c205bc0fa814502ae0d1c2b28c6507b6151c4c8801300120314053800f008e085c01f8cee801f0184102816f03ea031400480fb028a26441a3815719ee029c31d87b51112003c140827d011609c409b81d9089209ba053c127005a09f464780a6818b00ec0eb84dd0101029e093816d04262eb43588276802703ec102806102de07d40a283db12ae26442a38347024e01ec455817f1ace22241b2863b02a209f4009890b003e114409b89011ba9004e00281270866004c0538c8f1a3a05b41098bad115a1ac4527887280eb03ec1028061028a01ec0b481570a9e2c7c4b481a102c205fc03a818518ca033c06280bb01a23324221814d026a024411f414d826e039c0a640c58aca151c6328127002611d423980fb028a25a414a807b02d2)))) (q (q (ReplayFast.packedGroup 6 0x45c025839d073e15a42628b4903ba06bc4b788fd123e133428c851d00a902de1108dce816b1334265818e814f0df402ac02d04fd01460288005038e07244d94051800a092c4d64047879e033a01ec16f190a133400a83db127100c60678091008e00d401e803100aa01440e580ce80ab058c0f9872f0171014601881330002030c0968051173a2e9c2bd86391741014601881330002030c096813500a207bc053857d0af602d421b8a9d1536145c2778543099a1e3402a83e3149502d631c8b96808f00c4067803300620f340008133097e36ac1708046814f2e5421b8a98806302dc06781330796029c05a8091086608a409a812d006214b427287a103fe0184354813d018100c605e812d0a22052429b85ef00c2105c0b7820b048611bc1f7808f000a00c411e40bd971a10dc54940b5816a0f2c0cf84e902ea00fc007853f018604cc38240b5816a02de00080c2816b033c1e48091171e2dfc0998a97025a035c1e084ab1745029e06783c9026a00040618133144100ce08b83cd026a00040538033148e29340e18dab1479029e0008dab085d00ce08b8135000200cc05b80a68067045c1e68001016a2e440198417047a02de25f8bac816b00041dd81c31b562d12053cb7d1702287452340a3896a2c2a050c8570711027e28781c1026608cc4ac409786ca15cc27289710f36086c113825b021d02560bb83ae81170d3c4c380e8810b055c3ea407b826606fa03cc16f07e5018e17988290fd20ba440e405f8fb620ec14b885880bb017417c82ed1065017642082f11051016e22a840310d100fe11b803e80ab101c2c18244807f0ea40b18234805717c463880b680470a043d1827e8033056c00c8435086e2ada00cc153155d001e09680c2800704cc0da4001826a04cc00c8001006a1e9c22882c3134611d42058003000e008c01f879d001a01340158b1916c61cc4530892912560b5c01882bd1b2a07f40868d2b180900ae00c8001026600d43d3803f13461e74006804d0046001c00182c3081611d40cf8451026a10cc02a892912560b5c15e8d9503fa34ac15b802b163628c4590860302d500ae02d8a63180e0a64015405b8c060a940e48a65053621ca02acb65147e2b643018ce7194a1172026c569145202b4080403f8046001c00180010266006401a87a7033e00f409a81651b6a1c844948ad916ce2a2c5b18b65147e07240654023819e10cc09a81330002006401a87a7033e000c003803f009a268c22880fb0f3a0034115809500462dac2be8b688047015454680230a0a18e45b9402381ae01740118b130df61bf464e845d08b20bbc178878501da198a02ac60309fe11743868cf1076601742be8a8e809b290450f8a4300ba080201fc1330032000401a84510bd624a2015c6010832227a011c05d1135001e00180010266006401a87a7033e04d4219800716a6294c5528bc1179a24a406b805d09fe0af404540078266006400080351346033c3ce809500060b0c23a87a7033e11441c881350866008c0b38b5514aa2a9c06a892901ae017458082bd1b0605740188006804704cc00c8001006a268c067879d00060b0c205847508a21e9c09a802316a2294406a892912560b5c57e8d9503fa34ac15b8bc70bfa106414f889e804704cc00c8001006a033c115800d13461e7400182c3081611d4239846708a21e9c09a843309fe008c49482bd1b2a00ac517803f15562964589805d1a8100fe0f8805d0afa2aa2015c92b03fa0b5c28f820508660e743c686c50a9a2b8c5488b8700ba07c2011c433151201740f88b59145e056404e863910dd000e067802b0046143402f800302be04cc00c8001006a0b0c23387a7033e268c228813501f610cc3ce83b3001a08ac37d86fd193a1164026803f154d0136219805f03e20134517857d17b90136080809d015a0a0431c89fd07fa2e1201fc095033e295406b84190cc62f640188a2f02b200fc580402b8046143402f80030266006400080350586119c3d3819f134604d407d8433019e1e741d9800d0dfa1c0415d8c9d0d6a1174300860300560afc38e8d83037629345368a35145e06640ac402b806a0b0c23387a7033e2b2c5178159015a0a0454c4023800600040998019006a1e9c0cf803d026a00ac01181651b6a1c8415b804d00aa298c58d8c070376032a02ac2bf03861f9a026ca2315762a0455f81c3043d008e0158003000204cc00c80350f4e067c4d1813508661e74006802315762af43018501038613440f2845c804702540af82c308ce1e9c0cf843300b60afc0118a6301ae360c026868b0c02198c6038031145e056458d803f815a15a2011c6030346008c22e402b8266006400080350f4e0e440b3800d0afa2f12001c019000200d40998135000600ac5e04035807a019c1e38092805700f410284330056024c0318067033e1c8455c8a6118023544602402b878e1cc455c86b314c1000e000813307621e9c0cf8003158200342be8ac28007000409983b10f4e067c286805f026a10cc00183b3057e065437e870105761ad40858db901ae2922001c00102660ec44d1850d00be057c00c81350866294c06b80cf07661e7438080950cda00ac01889d915fe06645bf400180f2003401f8035000204cc09a843300aa01ec0018a69158a305402d84db0066035c6c6839680ab01e4006803f0002) (q (ReplayFast.packedGroup 6 0x90c31f839f046e07e4482879d03fe04144ac89430aee07dc1398026800f128c0038ccb193601e2003c1ff048618e44808069000d00be017885910c6158c413402f90ae15ac19586230e921bac40d820304c20b4c04d8824802700bc0098165005e03ec0098cdd03f6210c2f5862700ae253a009c0fb002601044218627019d004e061802f01f61234019822f108220ec063884302ae1f543a083390e7a0744361870901ce004c3d88287029e0d54406805300f900ce0ff802f01f61fa400185ab0bc601fc421861f045e028c25e88410a4a030c0b780cf0f2e0e441cd883b08aa100c0e7847b12f2304420e85850baa1c0a017c0fb010a20a41a9816f008208d442188410066030c32081070d5e00bc41d40338082210c0b78235108220a41a98001001e20ec3a084910ef900760ff82430036030c0ab836904fa00c40a78005008a00cc42c801d0fb500ce0ff8369004209f422a8b7f05ea09742d580d10302170c4ff8ba30b26061a015c139028d00a60b18428804b058c0f540218f9a1fc43f987e9045a1fb200cc1030e3e065c12d84cc802f045c0ed83cc802703bc40e4005800612d40dc80a3020a04641cf80050026257c0b7813f1b5610c41c5812a8027000c25a81b902320e7c051810502de004c02c8dab0389004e0b781b904fe000c0518105096a07bc4b38dab071609540c94005800612d40dc81190ad2004c13f821106ca0012009c003096a06e408c80a3020a012c5a44005896a05bc05b81dd08b608744f583f308ee1ea2001c0050372000c067815700260f34023803b09d607843e381cb002e2c7401080b719ea09aa009c0cf000600140dc804913d615a41a0801903f2004c0828087039623fc041802181f606e413f80308027001407d800309ee01240dc8569019e0e6c00c8013011e27ac294802901861454288850f037207fc4a180c5063602ac09688130129004e067839b000606e44f584f702de03ec00283e503ba00c40828021063607fc11b801303ea11e40618149082203840964021800a06e400184f703ba00c408281ff046e251200cc0cf0736000c0dc856913d6012427b8157000a32ec06886bb03ee0064082806b004201340668c53005605c40128265016a27044d08006804b04dc0c68024805707dc0b783f3036e11dc12b82ab1af90086067815701a2000c0dc856913d632ec35d801900d60014082845b128e143c1b28c60803305bc0678157000606e4043898b19360fcc22d80308007033c0108003003225840ab81b900ca1e2c28a813501f6023400b802b0502251c48286a9022100ae01880208033008400c8030802f005c61840198042000c00281b9003200ac2888033079600fc29e403382ae03ec140827f0002030c09a8033044e089410483dd186204cc3cf82e1036a0ac4031403382ae03ec140827f026a1aa41f8898b015a033c099879f01ca1e72015c15701f60a04019827f099a251c27483f11316030200cc0fb050200cc101827f0002030c01c82590a1e078c36c87c70212082c65e8639026600640aa81b5053600aa019c3db0996156436c8246804300840ff8242804300140678003037208dc4ac8021008e13a40dc814901f60152010c04709d206e46c481bc8007001408281330002030c0018037000a06e40ab898b0042019404983cd02120e741f58033036a147c4958581099a365c66380308067019407d8001018600140dc81c9006202941408cc70a3e23aa010c1bf006a0082001c005020a00040618003006604cc0df80358392070c56d89d515b100ce0828001018601ec0828001018604cc010c021039a06ec5b4843716c900865938b1b086e2a0a001c005020a00c40678005079a0e7408280fb0002030c0dc827f0502094c04781090a3e00840e480028043000406181330149001602f80330a4206e40288035019e0014010896680bf03ec0678051073a06e401a8005004200cc0b784cd011e0f6c033805f07e501460dc80cf000a0084019820908de014428c851d0a42090c05386b080a3033c00281b90042014202ec37d0501014608b80010f2d008628983c504120fc41ed87c704250016002803300ba03ec01081b905020142033c1b90502257a010c1b9050200046d586b0800b03ec06783c50a260174019816f037200142668c2b0502008402fc00d1b5500861df81bc800b0f141df846309ce13941e28999048e1aa402f83bf07ba133c058843303720084140800513620e240d684150d9e0e5a02fc1b91b5610c42f5850a80bb00cc067816f037202bc05680bd00ce144c4a386a918561f1c266805d1b5606c4218405d8416091c1df80ad015e01741db801f00be0df40de405f88ee06e40de822304fe036c041405d89ce211c124820b077e06e411980fb014201dc31c8df7036604dc1708b15052a017402f40a18166092427383bf0372031419980a0818b09fc060c3650045019e05e80ad015e00cc06781b90182019c00f80fb026a00040ab8dab03b60f443588023044e0c5c35484d88183045c05ec1b9006a00cc06783c502de02bc05683e5017236ac4b340b9840a0edc0c4408f82de13344a381de806706e4067808f006500ee0b7803a811f05bc28983c509d6133401dc3db1856023c1044033819e06e405c8067078e00ec0008c850962063c05b8032817303ec067816f0372) (ReplayFast.packedGroup 5 0x1aa2008c043097d00260ff8007002a04ec1218237029605bc31c863f0012004401380c310f2008401180e31a9a04b2011c1ff000e00540b782430c7200440138879029608dc31f8009027637fc1f4800b128607b44a088e1197a215c011402183fe005443c813b02de0082013c1ff12ae044c03a402383fe090c31c8015027608dc0b780c310f20554010c0e11bfe0fa40058941013d00460ff814b046e001c12186390c7e002411c85c3011e250c28c83cd020a00444b7844b0186008442b813302a900860998d8e802307fc09d814b02de0f8c0bb895701ba038407180c302aa08646ce885680131ab468388e10ad5001e009814b046e001c008815700420fc411c8cef0a9e1e543568913001200bc061402183fe055c12180110c7e18e4003801302960da411b80af015a0cac00f879d1202001408b8047018600dc07f8dab03ee025c0ea824704e60f643e687f10fda199c3f9401182ae07fc008813d000e090c11b814b00260da43ce8005022e011c013863b0056007c01a83b700da01cc06f87a10042008c684402b831602bc00683f0804f07fc0038011027a004c1b4879d022e08dc00284cb02963324324803700420c5c18c8df7003e25042c6800d138a15aa008c1ff000e090c23986a90412157c05780ad0072007c3c38034800f07fc121839d073e0044003803919921e1c01a89ca800f07fc008800707c60e7c1ce816f005604f401a801e802307fc009814b0656001c1f1854f046e05bc01d8027005605dc558801104e600243e687f30fe2022c061402783fe0e7401d876503ee090c31f80070ab2153c1cf8013029608dc23a858b0816244c04180c3044a043c013877f005d00ee0ff82430c72001c1f1855902de15dc3568519004e32840688451082200aa01cc97f1ae9001e1cf839d000e055c01a801f120a0274080403580260da411b8087000a00d40168036806b07fc0098369046e021c002814b0656132c1278263048618ec4bf80c3006600d43f9808b0fe100d60fb81a704e609a2019c14b0065001e0ff839f073a090c0b78639000e130c25d85490e3e000c04780ad003e00d401b802b0252104201bc2370296004c1b480211202030c08d82630067004c1958237006500d60ff801302960e74195808f015a0e7c1b4823702de02e40388073018601dc01e831f05ca098c019c911041a022c090400783fe090c31f839f000e14642bb8033006a066c0368ccb00f100d60ff8007078e004c1b48237073e090c31f85190aee00cc00281f70c720e740a58905076e01c4039810f0bb209cc13187510fe602fc451403380ee1dfc0914007804e055c003402783fe))) (q (q (ReplayFast.packedGroup 4 0x30c0a5823702de005447d84cd080e0a2c2c289dd07b2039c009832b091a0dc437180170d2e0c9c37887d0802f009441a401580421714008c0f70f39002e0ff80030736001c01182430c7e005c0f680d903ee1d941398407021e277409a88f6801307fc1cd8243046e052c00486390016004400a80238962139c3cb401583fe17143b280fd0f6201ba008c4bd0d5a1d5c65e879680170e6c42387370abe1e52004c1ff06c20e6c26586491176093c2f484bf128e139c4234007801e000e0ff824302de001c0058957129625fc1ce81ff0016004c1b48007001205bc4ab89911296178400184cb0296080c0ab8001163e045c4a080630131002e0ff800b0472004404780090996093c0618007046e052c009836902ae32ec131803306ca07dc044802c8023001c00a84bd081e0a446428011020a04cc183401183fe001c00484cb001608e412780c3046e052c00983690146055c65d826300660d94646400b83fe001c00a813b046e004425e840f190a0fa4005804700430244051401183fe004c0a5832b0186001c00a813b046e05bc001801108f20fa41ec876b0fda1fcc3f8848d06b900460ff80c30012132c00382370296004c1b480e3004212c4127801106ca0d9c0198262802307fc0048007027619246a68943002100862668947073a) (ReplayFast.packedGroup 3 0x33c00680130082000c11b814f00020e741a7849112ee06ac00c87c88003004c0018237029e01046bc8369000e000404080a902ae003c00682470016098c1a78da50dca25dc349890710b1002e2f5811f041d0006000800783fe000c0678243000e0026048805d0061001e00180cf0082118c0404003819e07fc11b824300060e6c0038009001618ec25f89430b3a17b420380288017000c1cd800b108e00a402785590abe101c20480af015a133400f808711f5002e0ff800700060e6c11b814b001619240a881f9002a1e5c08b8011052500560ff800b0c9205440fc834906361e1c26580030736001c011858f0012)) (q (ReplayFast.packedGroup 2 0x1040018243002608dc0a7800906d20014005834f00020e6c4bb87f3000e030c24681ab020635e448880bb05b60072005c1ff000e030c067823700260da400182430082055c022800107360e443f1805b0fb5001e0ff80cf0006090c009823700120da40ab800500020e6c020800704c61f340d2801a800f) (ReplayFast.packedGroup 1 0x6103fe004c0018237029e01041b4824302ae011400380c300160d3c4bb800110e220d2000c1ff019e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22739 : (runProg 6 (evenMask 217) (s22739,get4 s22739 0) p22739).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h40 h56 h64 h72 h76 h80 h92 h103 h108 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u38 := (R u56 (R u40 (R u39 Z2033 39) 40) 56)
  have u36 := (R u56 (R u40 (R u39 Z2036 39) 40) 56)
  have u48 := (R u56 (R u40 (R u39 Z2038 39) 40) 56)
  have u8 := (R u56 (R u40 (R u39 Z2040 39) 40) 56)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s22739 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4807 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1088 93),(R Z7116 u24 24),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2083,(R Z7776 u108 108),Z2083,Z2083⟩,Z3068⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u36 36),(R Z5380 u36 36),(R (R (R Z166 u8 8) u12 12) u36 36),(R (R (R Z166 u8 8) u12 12) u36 36)⟩,⟨(R (R Z1253 u72 72) u120 120),Z7311,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,(R u109 Z2356 109),Z3372⟩,⟨⟨(R Z510 u78 78),Z6178,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1468 29),(R Z7516 u92 92),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2579 49),Z3651⟩,⟨⟨Z924,Z6674,Z924,Z924⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7637 u24 24) u92 92),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2895 49),Z4258⟩⟩,⟨⟨⟨Z35,(R (R Z4831 u8 8) u72 72),Z35,Z35⟩,⟨Z1134,(R Z7176 u24 24),Z1134,Z1134⟩,⟨Z2170,Z7840,Z2170,Z2170⟩,Z3158⟩,⟨⟨(R u65 Z227 65),(R Z5644 u48 48),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1329,(R (R Z7342 u24 24) u64 64),Z1329,Z1329⟩,(R (R Z2482 u104 104) u108 108),Z3464⟩,⟨⟨Z550,(R Z6354 u24 24),Z550,Z550⟩,⟨(R u93 Z1496 93),Z7536,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2617 113),Z3765⟩,⟨⟨Z960,Z6808,Z960,Z960⟩,⟨Z1752,(R (R Z7669 u24 24) u108 108),Z1752,Z1752⟩,Z2972,Z4422⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4856 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1165,(R Z7220 u108 108),Z1165,Z1165⟩,Z2230,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z317,(R (R Z5769 u36 36) u48 48),Z317,Z317⟩,⟨Z1369,(R Z7377 u108 108),Z1369,Z1369⟩,(R u113 Z2514 113),Z3531⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z6426,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1531 93),(R Z7565 u64 64),(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2681,Z3875⟩,⟨⟨Z997,(R (R Z6838 u64 64) u92 92),Z997,Z997⟩,⟨Z1815,(R (R Z7698 u92 92) u108 108),Z1815,Z1815⟩,Z2992,(R Z4610 u38 38)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4896 u8 8) u48 48) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1192,(R Z7258 u108 108),Z1192,Z1192⟩,(R u45 Z2300 45),Z3318⟩,⟨⟨(R u65 Z447 65),Z6018,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1410 u92 92),Z7498,(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u49 Z2531 49),Z3613⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z6506 u92 92) u108 108),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z7596 u64 64),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,Z2780,(R (R (R Z4016 u8 8) u38 38) u72 72)⟩,⟨⟨Z1031,Z7048,Z1031,Z1031⟩,⟨(R Z1920 u103 103),(R (R Z7726 u64 64) u92 92),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u127 Z3037 127),(R (R Z4781 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4813 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1117 u24 24),(R (R Z7127 u64 64) u92 92),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 Z2116 109),Z7785,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z3077 u64 64)⟩,⟨⟨Z177,(R (R Z5468 u36 36) u48 48),Z177,Z177⟩,⟨(R u93 Z1286 93),(R Z7321 u92 92),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2361 109),Z3422⟩,⟨⟨(R Z533 u12 12),Z6198,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1477 29),(R (R Z7521 u64 64) u92 92),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2589 49),Z3716⟩,⟨⟨Z929,(R Z6736 u24 24),Z929,Z929⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7641 u24 24) u92 92),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2934 113),(R Z4278 u38 38)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4838 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1138,Z7202,Z1138,Z1138⟩,⟨(R Z2183 u108 108),(R Z7848 u64 64),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3183⟩,⟨⟨Z247,(R Z5666 u36 36),Z247,Z247⟩,⟨Z1343,(R Z7348 u92 92),Z1343,Z1343⟩,(R u49 Z2494 49),Z3493⟩,⟨⟨Z556,(R Z6374 u108 108),Z556,Z556⟩,⟨(R u29 Z1502 29),(R Z7547 u108 108),(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2662,Z3799⟩,⟨⟨Z970,Z6815,Z970,Z970⟩,⟨Z1760,(R Z7673 u24 24),Z1760,Z1760⟩,Z2978,Z4444⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z4863 u8 8) u36 36) u48 48) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1172 u24 24),(R Z7229 u24 24),(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z2235,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z343,Z5962,Z343,Z343⟩,⟨Z1382,Z7383,Z1382,Z1382⟩,(R u113 Z2518 113),Z3542⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z6451 u24 24) u92 92),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1553,(R Z7572 u24 24),Z1553,Z1553⟩,(R u113 Z2719 113),Z3879⟩,⟨⟨Z1004,Z6876,Z1004,Z1004⟩,⟨Z1854,(R Z7703 u92 92),Z1854,Z1854⟩,Z2996,Z4666⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5329,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1196,(R Z7274 u108 108),Z1196,Z1196⟩,(R u109 Z2315 109),Z3324⟩,⟨⟨(R u14 Z465 14),(R Z6054 u24 24),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1415,(R Z7502 u24 24),Z1415,Z1415⟩,(R u113 Z2551 113),Z3617⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6526 u92 92),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1606,(R Z7612 u108 108),Z1606,Z1606⟩,(R Z2784 u120 120),(R (R (R Z4031 u8 8) u48 48) u72 72)⟩,⟨⟨Z1038,(R Z7084 u92 92),Z1038,Z1038⟩,⟨Z1968,(R Z7734 u108 108),Z1968,Z1968⟩,(R u127 Z3043 127),(R (R Z4788 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4817 u8 8) u38 38) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1122,(R Z7153 u108 108),Z1122,Z1122⟩,⟨Z2133,(R Z7820 u108 108),Z2133,Z2133⟩,Z3089⟩,⟨⟨(R u76 Z187 76),(R Z5516 u48 48),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u93 Z1299 93),(R (R Z7332 u24 24) u92 92),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u45 (R u39 Z2397 39) 45),Z3451⟩,⟨⟨(R u76 Z541 76),Z6238,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1485 93),Z7526,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2603 113),Z3729⟩,⟨⟨Z933,Z6796,Z933,Z933⟩,⟨Z1712,(R Z7646 u24 24),Z1712,Z1712⟩,Z2953,Z4322⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4844 u8 8) u48 48) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1142,Z7206,Z1142,Z1142⟩,(R Z2188 u108 108),(R Z3206 u125 125)⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z5710 u36 36),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R Z1354 u92 92),(R Z7355 u108 108),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u113 Z2506 113),Z3500⟩,⟨⟨(R u76 Z593 76),Z6390,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z7552,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,Z2670,Z3855⟩,⟨⟨Z984,(R (R Z6822 u24 24) u108 108),Z984,Z984⟩,⟨Z1765,(R Z7678 u24 24),Z1765,Z1765⟩,Z2984,Z4492⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4873 u8 8) u38 38) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1179,(R Z7239 u92 92),Z1179,Z1179⟩,(R Z2239 u108 108),(R u127 Z3296 127)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z5982 u24 24),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1401,Z7395,Z1401,Z1401⟩,(R u49 Z2523 49),Z3572⟩,⟨⟨(R u80 Z758 80),(R Z6470 u24 24),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1564 29),(R Z7579 u92 92),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u56 Z2736 56),(R (R Z3985 u8 8) u72 72)⟩,⟨⟨Z1016,Z6912,Z1016,Z1016⟩,⟨(R Z1867 u104 104),(R (R Z7714 u92 92) u108 108),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z3009,(R (R Z4771 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5347 u48 48),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1200,(R Z7282 u64 64),Z1200,Z1200⟩,(R u109 Z2321 109),Z3333⟩,⟨⟨(R Z483 u12 12),Z6118,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1422,(R Z7507 u24 24),Z1422,Z1422⟩,(R u113 Z2555 113),Z3633⟩,⟨⟨Z897,Z6554,Z897,Z897⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z7618,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u56 (R u39 Z2797 39) 56),(R (R Z4043 u8 8) u72 72)⟩,⟨⟨Z1042,Z7089,Z1042,Z1042⟩,⟨(R Z1973 u104 104),(R Z7750 u108 108),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z3054,(R (R Z4796 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4824 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1128,Z7165,Z1128,Z1128⟩,⟨Z2152,(R Z7825 u108 108),Z2152,Z2152⟩,(R (R Z3102 u92 92) u108 108)⟩,⟨⟨(R u1 Z200 1),(R (R Z5608 u36 36) u38 38),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1321,(R Z7337 u24 24),Z1321,Z1321⟩,(R u109 Z2421 109),Z3458⟩,⟨⟨(R u76 Z545 76),Z6254,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1490 93),(R Z7532 u108 108),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2613 113),Z3739⟩,⟨⟨Z945,Z6803,Z945,Z945⟩,⟨(R Z1736 u36 36),(R Z7658 u24 24),(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2964,Z4342⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4850 u8 8) u38 38) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1146,Z7213,Z1146,Z1146⟩,Z2199,(R u127 Z3242 127)⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z5744 u48 48),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1358,(R Z7363 u108 108),Z1358,Z1358⟩,(R u113 Z2510 113),Z3512⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z6406 u92 92),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z7558,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,(R Z2677 u120 120),Z3866⟩,⟨⟨Z989,(R (R Z6832 u92 92) u108 108),Z989,Z989⟩,⟨Z1811,(R Z7688 u92 92),Z1811,Z1811⟩,Z2988,(R Z4561 u36 36)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4887 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1184,(R Z7245 u92 92),Z1184,Z1184⟩,(R (R (R Z2264 u12 12) u36 36) u48 48),Z3303⟩,⟨⟨(R u65 Z434 65),(R Z6002 u108 108),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1406,Z7492,Z1406,Z1406⟩,(R u49 Z2527 49),Z3585⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z6486 u24 24),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1581 93),(R Z7585 u92 92),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2770,(R (R Z4007 u8 8) u72 72)⟩,⟨⟨Z1022,(R (R Z6985 u92 92) u108 108),Z1022,Z1022⟩,⟨Z1871,(R Z7720 u92 92),Z1871,Z1871⟩,(R u127 Z3030 127),(R (R (R Z4775 u8 8) u38 38) u72 72)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z5357,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1238,Z7307,Z1238,Z1238⟩,(R (R u109 Z2328 109) u125 125),Z3352⟩,⟨⟨(R u76 Z499 76),Z6146,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1431,(R (R Z7511 u24 24) u64 64),Z1431,Z1431⟩,Z2575,Z3642⟩,⟨⟨Z908,(R Z6630 u108 108),Z908,Z908⟩,⟨Z1647,(R Z7626 u64 64),Z1647,Z1647⟩,(R u56 (R u40 Z2843 40) 56),Z4206⟩,⟨⟨(R u93 Z1076 93),(R Z7095 u24 24),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u40 (R u39 Z1983 39) 40),(R Z7758 u64 64),(R u40 (R u39 Z1983 39) 40),(R u40 (R u39 Z1983 39) 40)⟩,Z3061,(R (R Z4802 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4808 u8 8) u48 48) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1095,(R (R Z7121 u92 92) u108 108),Z1095,Z1095⟩,⟨(R u45 Z2084 45),(R Z7778 u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3072⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u36 36),(R Z5409 u48 48),(R (R (R Z167 u8 8) u12 12) u36 36),(R (R (R Z167 u8 8) u12 12) u36 36)⟩,⟨Z1254,Z7314,Z1254,Z1254⟩,(R u109 Z2357 109),Z3373⟩,⟨⟨Z512,Z6182,Z512,Z512⟩,⟨(R u29 Z1469 29),(R Z7517 u92 92),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u49 Z2586 49),Z3707⟩,⟨⟨Z925,Z6678,Z925,Z925⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7638 u24 24) u92 92),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2921 113),Z4262⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4833 u8 8) u48 48) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1135,Z7179,Z1135,Z1135⟩,⟨Z2171,Z7844,Z2171,Z2171⟩,(R Z3180 u64 64)⟩,⟨⟨(R u65 Z233 65),(R Z5653 u36 36),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1330,(R Z7344 u92 92),Z1330,Z1330⟩,(R u49 Z2490 49),Z3465⟩,⟨⟨Z551,(R Z6358 u92 92),Z551,Z551⟩,⟨(R (R u93 Z1499 93) u125 125),Z7537,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,Z2628,Z3793⟩,⟨⟨Z962,(R Z6811 u108 108),Z962,Z962⟩,⟨Z1753,(R (R Z7670 u24 24) u108 108),Z1753,Z1753⟩,Z2973,(R Z4430 u36 36)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4857 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1167,Z7221,Z1167,Z1167⟩,Z2231,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R u39 Z318 39),(R Z5799 u38 38),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1370,(R Z7378 u108 108),Z1370,Z1370⟩,(R u113 Z2515 113),Z3536⟩,⟨⟨Z724,Z6430,Z724,Z724⟩,⟨(R u93 Z1533 93),(R (R Z7567 u24 24) u92 92),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2708 113),Z3876⟩,⟨⟨Z998,(R Z6847 u64 64),Z998,Z998⟩,⟨(R Z1817 u103 103),(R Z7699 u92 92),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2993,Z4650⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4901 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1193,Z7259,Z1193,Z1193⟩,(R u45 (R Z2312 u13 13) 45),Z3319⟩,⟨⟨(R u65 Z452 65),Z6022,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1411 u92 92),Z7499,(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u49 Z2532 49),Z3614⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6510 u92 92),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1593 93),(R Z7598 u108 108),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R Z2781 u120 120),(R (R Z4025 u8 8) u72 72)⟩,⟨⟨Z1034,Z7054,Z1034,Z1034⟩,⟨Z1956,(R (R Z7729 u64 64) u92 92),Z1956,Z1956⟩,(R u127 Z3038 127),(R (R Z4782 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4814 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1118 u24 24),Z7131,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u109 Z2121 109),Z7789,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3079⟩,⟨⟨(R u76 Z181 76),(R Z5474 u38 38),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u93 Z1287 93),Z7323,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 Z2363 109),Z3424⟩,⟨⟨(R Z536 u12 12),Z6210,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1481 29),Z7522,(R u29 Z1481 29),(R u29 Z1481 29)⟩,(R u49 Z2590 49),Z3719⟩,⟨⟨Z930,Z6793,Z930,Z930⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z7642 u24 24) u64 64) u92 92),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2939 113),Z4289⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4839 u8 8) u36 36) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1139,(R Z7203 u24 24),Z1139,Z1139⟩,(R Z2184 u108 108),Z3195⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z5667 u36 36) u48 48),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1350,(R Z7350 u92 92),Z1350,Z1350⟩,(R u49 Z2497 49),Z3495⟩,⟨⟨Z558,Z6378,Z558,Z558⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z7548 u108 108),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,Z2664,Z3823⟩,⟨⟨Z979,(R Z6817 u64 64),Z979,Z979⟩,⟨Z1761,(R Z7674 u24 24),Z1761,Z1761⟩,Z2979,Z4458⟩⟩,⟨⟨⟨Z88,(R (R (R Z4866 u8 8) u36 36) u72 72),Z88,Z88⟩,⟨(R Z1173 u24 24),(R (R Z7231 u24 24) u108 108),(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R Z2236 u108 108),(R u127 Z3291 127)⟩,⟨⟨(R Z347 u72 72),Z5966,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1383,Z7385,Z1383,Z1383⟩,(R u113 Z2519 113),Z3564⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z6454 u24 24),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1554 29),(R Z7575 u24 24),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2720 113),Z3881⟩,⟨⟨Z1005,(R Z6877 u64 64),Z1005,Z1005⟩,⟨Z1860,(R (R Z7704 u64 64) u92 92),Z1860,Z1860⟩,Z2997,Z4722⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5337,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1197,Z7278,Z1197,Z1197⟩,(R u109 Z2317 109),Z3326⟩,⟨⟨(R u14 Z476 14),(R Z6058 u92 92),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1417,(R Z7503 u24 24),Z1417,Z1417⟩,(R u113 Z2552 113),Z3619⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6534,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z7613 u108 108),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R Z2786 u120 120),(R (R (R Z4032 u8 8) u48 48) u72 72)⟩,⟨⟨(R Z1039 u92 92),Z7085,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1969,Z7739,Z1969,Z1969⟩,(R u127 Z3044 127),(R (R (R Z4790 u8 8) u38 38) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4820 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1124,(R Z7154 u108 108),Z1124,Z1124⟩,⟨Z2136,(R Z7821 u108 108),Z2136,Z2136⟩,(R Z3099 u108 108)⟩,⟨⟨(R Z190 u72 72),(R Z5578 u48 48),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1304,(R Z7333 u24 24),Z1304,Z1304⟩,(R u109 Z2409 109),Z3452⟩,⟨⟨(R u76 Z542 76),Z6242,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1486 93),Z7527,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2604 113),Z3730⟩,⟨⟨Z934,(R Z6799 u108 108),Z934,Z934⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z7653 u24 24) u108 108),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,Z2958,(R Z4330 u36 36)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4846 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1143,(R Z7208 u108 108),Z1143,Z1143⟩,Z2189,(R Z3207 u125 125)⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z5711 u36 36),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R Z1355 u92 92),Z7356,(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u113 Z2507 113),Z3503⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z6394,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1507 29),Z7553,(R u29 Z1507 29),(R u29 Z1507 29)⟩,Z2674,Z3856⟩,⟨⟨Z985,(R Z6823 u24 24),Z985,Z985⟩,⟨(R Z1789 u36 36),(R Z7680 u24 24),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2985,(R Z4513 u36 36)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4874 u8 8) u38 38) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1180,(R (R Z7241 u92 92) u108 108),Z1180,Z1180⟩,(R Z2240 u108 108),(R u127 Z3297 127)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z5986 u92 92),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1402,(R Z7489 u24 24),Z1402,Z1402⟩,(R u49 Z2524 49),Z3575⟩,⟨⟨Z776,(R Z6474 u24 24),Z776,Z776⟩,⟨(R u29 Z1565 29),(R (R Z7581 u92 92) u108 108),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u56 Z2749 56),(R (R Z3986 u8 8) u72 72)⟩,⟨⟨Z1018,(R Z6947 u24 24),Z1018,Z1018⟩,⟨(R Z1868 u108 108),(R (R Z7715 u92 92) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z3023,(R (R Z4772 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5349,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1228,Z7284,Z1228,Z1228⟩,(R u109 Z2322 109),Z3337⟩,⟨⟨(R u76 Z488 76),(R Z6122 u24 24),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1424,(R Z7508 u24 24),Z1424,Z1424⟩,(R u113 Z2556 113),Z3637⟩,⟨⟨Z904,(R Z6574 u108 108),Z904,Z904⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z7619,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u127 Z2828 127),(R (R Z4044 u8 8) u72 72)⟩,⟨⟨(R u29 Z1044 29),Z7091,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1974 u104 104),(R Z7752 u108 108),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z3055,(R (R Z4797 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4826 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1131,Z7170,Z1131,Z1131⟩,⟨Z2156,(R (R Z7826 u64 64) u108 108),Z2156,Z2156⟩,(R (R Z3103 u92 92) u108 108)⟩,⟨⟨(R u1 Z207 1),(R Z5610 u36 36),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1322,(R Z7338 u24 24),Z1322,Z1322⟩,(R u127 (R u109 Z2424 109) 127),Z3460⟩,⟨⟨(R u76 Z546 76),(R Z6266 u108 108),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1491 93),Z7533,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2614 113),Z3741⟩,⟨⟨Z955,(R Z6805 u64 64),Z955,Z955⟩,⟨Z1749,(R (R Z7659 u24 24) u64 64),Z1749,Z1749⟩,Z2965,Z4346⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4852 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1147,(R Z7214 u64 64),Z1147,Z1147⟩,Z2209,(R u127 Z3244 127)⟩,⟨⟨Z300,(R (R Z5754 u36 36) u38 38),Z300,Z300⟩,⟨(R Z1359 u92 92),Z7364,(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u113 Z2511 113),Z3517⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6410,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1527 93),Z7559,(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z2678,Z3868⟩,⟨⟨Z991,(R Z6833 u92 92),Z991,Z991⟩,⟨(R Z1812 u103 103),(R Z7691 u92 92),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2989,(R Z4578 u36 36)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z4889 u8 8) u48 48) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1186,(R (R Z7247 u64 64) u92 92),Z1186,Z1186⟩,(R (R Z2266 u12 12) u36 36),Z3306⟩,⟨⟨(R u65 Z440 65),Z6006,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1407 u92 92),(R Z7494 u108 108),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u49 Z2528 49),Z3589⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R (R Z6490 u24 24) u64 64),(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z7587 u64 64) u92 92),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,Z2777,(R (R (R Z4009 u8 8) u36 36) u72 72)⟩,⟨⟨Z1025,Z6995,Z1025,Z1025⟩,⟨(R u109 Z1905 109),(R Z7721 u92 92),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u127 Z3031 127),(R (R Z4777 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),(R Z5363 u36 36),(R (R (R Z163 u8 8) u12 12) u36 36),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z7308 u24 24),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,(R u45 Z2335 45),Z3355⟩,⟨⟨(R u76 Z500 76),Z6150,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R Z1436 u12 12),(R Z7512 u92 92),(R Z1436 u12 12),(R Z1436 u12 12)⟩,(R u49 Z2576 49),Z3644⟩,⟨⟨Z920,(R Z6634 u108 108),Z920,Z920⟩,⟨(R u80 Z1648 80),(R Z7631 u64 64),(R u80 Z1648 80),(R u80 Z1648 80)⟩,(R u56 (R u40 Z2846 40) 56),Z4226⟩,⟨⟨(R u93 Z1077 93),Z7103,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u40 (R u39 Z1984 39) 40),Z7760,(R u40 (R u39 Z1984 39) 40),(R u40 (R u39 Z1984 39) 40)⟩,Z3062,(R (R (R Z4803 u8 8) u36 36) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4810 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1101,(R Z7125 u92 92),Z1101,Z1101⟩,⟨(R u109 Z2110 109),(R Z7779 u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u76 Z175 76),Z5415,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u29 Z1255 29),Z7318,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2358 109),Z3413⟩,⟨⟨Z530,(R Z6186 u24 24),Z530,Z530⟩,⟨(R u29 Z1470 29),(R Z7519 u92 92),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u49 Z2587 49),Z3710⟩,⟨⟨Z926,Z6682,Z926,Z926⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7639 u24 24) u92 92),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2927 113),Z4269⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4835 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1136,Z7182,Z1136,Z1136⟩,⟨Z2179,Z7846,Z2179,Z2179⟩,(R Z3181 u64 64)⟩,⟨⟨(R u65 Z239 65),(R (R Z5663 u36 36) u38 38),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1341,(R (R Z7346 u92 92) u108 108),Z1341,Z1341⟩,(R u49 Z2492 49),Z3488⟩,⟨⟨Z554,Z6362,Z554,Z554⟩,⟨Z1500,(R Z7538 u64 64),Z1500,Z1500⟩,(R u56 Z2646 56),Z3794⟩,⟨⟨Z967,Z6812,Z967,Z967⟩,⟨Z1755,(R (R Z7671 u24 24) u108 108),Z1755,Z1755⟩,Z2975,(R Z4434 u38 38)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z4859 u8 8) u36 36) u38 38) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1169 u24 24),Z7222,(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z2232,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R u39 Z320 39),Z5935,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1380,(R Z7379 u108 108),Z1380,Z1380⟩,(R u113 Z2516 113),Z3538⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z6434,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1535 93),(R Z7568 u24 24),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2713 113),Z3877⟩,⟨⟨Z999,(R (R Z6868 u64 64) u108 108),Z999,Z999⟩,⟨Z1847,(R Z7700 u92 92),Z1847,Z1847⟩,Z2994,Z4652⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5205,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1194,Z7262,Z1194,Z1194⟩,(R u109 Z2313 109),Z3320⟩,⟨⟨Z455,(R Z6026 u64 64),Z455,Z455⟩,⟨Z1412,(R Z7500 u64 64),Z1412,Z1412⟩,(R u113 Z2549 113),Z3615⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6514 u92 92),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z7599,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R Z2782 u120 120),(R (R Z4028 u8 8) u72 72)⟩,⟨⟨(R Z1036 u92 92),Z7082,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1957,(R Z7730 u92 92),Z1957,Z1957⟩,Z3041,(R (R Z4786 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4815 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1119 u24 24),(R Z7138 u108 108),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 Z2122 109),Z7794,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3080⟩,⟨⟨(R u76 Z182 76),(R Z5475 u38 38),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u93 Z1292 93),Z7326,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u45 (R u39 Z2393 39) 45),Z3427⟩,⟨⟨Z538,Z6214,Z538,Z538⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z7524 u108 108),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,(R u49 Z2591 49),Z3725⟩,⟨⟨Z931,(R Z6794 u24 24),Z931,Z931⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7643 u24 24),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2942 u125 125),Z4314⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4840 u8 8) u38 38) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1140,(R Z7204 u92 92),Z1140,Z1140⟩,(R Z2185 u108 108),Z3202⟩,⟨⟨Z283,(R Z5670 u36 36),Z283,Z283⟩,⟨Z1352,(R Z7351 u92 92),Z1352,Z1352⟩,(R u49 Z2498 49),Z3496⟩,⟨⟨Z564,Z6382,Z564,Z564⟩,⟨(R u29 Z1504 29),(R Z7550 u108 108),(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2668,Z3830⟩,⟨⟨Z980,(R (R Z6818 u24 24) u92 92),Z980,Z980⟩,⟨Z1762,(R Z7676 u24 24),Z1762,Z1762⟩,Z2982,Z4462⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4869 u8 8) u38 38) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1175,(R Z7232 u24 24),Z1175,Z1175⟩,(R Z2237 u108 108),(R u127 Z3293 127)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5974,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1386,Z7386,Z1386,Z1386⟩,(R u113 Z2521 113),Z3566⟩,⟨⟨(R Z750 u13 13),(R Z6458 u24 24),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u29 Z1555 29),(R Z7576 u24 24),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R Z2731 u125 125),(R (R Z3982 u8 8) u72 72)⟩,⟨⟨Z1009,(R Z6882 u64 64),Z1009,Z1009⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z7712 u92 92) u108 108),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,Z2998,(R (R Z4768 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5342 u36 36),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1198,Z7280,Z1198,Z1198⟩,(R u109 Z2318 109),Z3327⟩,⟨⟨(R u14 Z477 14),Z6082,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1418,(R (R Z7505 u24 24) u108 108),Z1418,Z1418⟩,(R u113 Z2553 113),Z3620⟩,⟨⟨Z883,Z6546,Z883,Z883⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z7614 u108 108),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,Z2787,(R (R Z4038 u8 8) u72 72)⟩,⟨⟨(R Z1040 u92 92),Z7086,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R Z1971 u104 104),(R Z7748 u108 108),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z3049,(R (R Z4792 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4821 u8 8) u48 48) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1125,(R Z7155 u108 108),Z1125,Z1125⟩,⟨Z2150,(R Z7823 u108 108),Z2150,Z2150⟩,(R Z3100 u92 92)⟩,⟨⟨Z194,(R Z5588 u36 36),Z194,Z194⟩,⟨Z1307,(R Z7334 u24 24),Z1307,Z1307⟩,(R u127 (R u109 Z2411 109) 127),Z3454⟩,⟨⟨(R u76 Z543 76),(R Z6246 u24 24),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1487 93),Z7529,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2605 113),Z3732⟩,⟨⟨Z936,Z6800,Z936,Z936⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z7654 u24 24),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z2959,(R Z4334 u38 38)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4847 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1144,Z7209,Z1144,Z1144⟩,Z2197,(R Z3208 u125 125)⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z5712 u36 36) u48 48),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R Z1356 u92 92),Z7357,(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u113 Z2508 113),Z3506⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z6398 u64 64),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z7555,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R Z2675 u120 120),Z3860⟩,⟨⟨Z986,(R Z6826 u24 24),Z986,Z986⟩,⟨Z1799,(R (R Z7681 u24 24) u64 64),Z1799,Z1799⟩,Z2986,(R Z4515 u36 36)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z4884 u8 8) u48 48) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1181,(R Z7242 u92 92),Z1181,Z1181⟩,Z2245,(R u127 Z3300 127)⟩,⟨⟨(R Z352 u103 103),Z5990,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1403,(R Z7490 u92 92),Z1403,Z1403⟩,(R u49 Z2525 49),Z3581⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z6478 u24 24),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 Z1567 29),(R Z7582 u92 92),(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2768,(R (R Z3998 u8 8) u72 72)⟩,⟨⟨Z1019,Z6950,Z1019,Z1019⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z7716 u92 92) u108 108),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R u127 Z3026 127),(R (R Z4773 u8 8) u72 72)⟩⟩,⟨⟨⟨Z139,(R Z5353 u36 36),Z139,Z139⟩,⟨Z1229,Z7285,Z1229,Z1229⟩,(R u109 Z2324 109),Z3339⟩,⟨⟨(R u76 Z489 76),(R Z6126 u92 92),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1426,(R Z7509 u24 24),Z1426,Z1426⟩,(R u113 Z2557 113),Z3639⟩,⟨⟨Z906,Z6582,Z906,Z906⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z7622 u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u127 Z2831 127),Z4194⟩,⟨⟨Z1065,Z7092,Z1065,Z1065⟩,⟨Z1975,Z7756,Z1975,Z1975⟩,Z3056,(R (R Z4800 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4827 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1132,Z7174,Z1132,Z1132⟩,⟨Z2157,(R Z7830 u108 108),Z2157,Z2157⟩,(R (R Z3104 u92 92) u108 108)⟩,⟨⟨(R u65 Z221 65),(R Z5615 u36 36),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1323,(R Z7339 u24 24),Z1323,Z1323⟩,(R u80 Z2471 80),Z3462⟩,⟨⟨(R u76 Z547 76),Z6274,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1493 93),Z7534,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2615 113),Z3756⟩,⟨⟨Z957,(R Z6806 u24 24),Z957,Z957⟩,⟨Z1750,(R (R Z7667 u24 24) u108 108),Z1750,Z1750⟩,Z2967,Z4358⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4853 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1148,(R Z7215 u24 24),Z1148,Z1148⟩,Z2212,(R u127 Z3245 127)⟩,⟨⟨Z314,(R (R Z5755 u36 36) u38 38),Z314,Z314⟩,⟨Z1360,Z7365,Z1360,Z1360⟩,(R u113 Z2512 113),Z3527⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6414,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1528 93),(R Z7560 u64 64),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R Z2679 u120 120),Z3873⟩,⟨⟨Z992,(R Z6834 u92 92),Z992,Z992⟩,⟨(R Z1813 u103 103),(R Z7692 u92 92),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2990,(R Z4593 u38 38)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4892 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1187,Z7251,Z1187,Z1187⟩,(R (R (R Z2267 u12 12) u36 36) u48 48),(R Z3316 u120 120)⟩,⟨⟨(R u65 Z441 65),Z6010,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1408 u92 92),Z7495,(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u49 Z2529 49),Z3591⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6494 u92 92),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1590 93),Z7591,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2778,(R (R (R Z4013 u8 8) u38 38) u72 72)⟩,⟨⟨Z1027,Z7029,Z1027,Z1027⟩,⟨(R u109 Z1906 109),(R Z7724 u92 92),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u127 Z3032 127),(R (R Z4778 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5370,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z7309 u92 92),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,(R u45 (R u14 Z2336 14) 45),Z3357⟩,⟨⟨(R u76 Z501 76),Z6154,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R Z1437 u12 12),(R Z7513 u92 92),(R Z1437 u12 12),(R Z1437 u12 12)⟩,(R u49 Z2577 49),Z3647⟩,⟨⟨Z921,(R Z6638 u108 108),Z921,Z921⟩,⟨(R u80 Z1652 80),(R (R Z7633 u24 24) u92 92),(R u80 Z1652 80),(R u80 Z1652 80)⟩,(R u56 (R u40 Z2852 40) 56),Z4242⟩,⟨⟨(R u93 Z1082 93),(R (R Z7107 u24 24) u92 92),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u40 (R u39 Z1987 39) 40),Z7761,(R u40 (R u39 Z1987 39) 40),(R u40 (R u39 Z1987 39) 40)⟩,Z3066,(R (R (R Z4804 u8 8) u38 38) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4811 u8 8) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1114,(R Z7126 u92 92),Z1114,Z1114⟩,⟨(R u109 Z2115 109),Z7784,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u76 Z176 76),(R Z5434 u38 38),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u93 Z1281 93),(R Z7320 u24 24),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2360 109),Z3417⟩,⟨⟨Z531,(R Z6190 u92 92),Z531,Z531⟩,⟨(R u29 Z1474 29),(R Z7520 u92 92),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2588 49),Z3715⟩,⟨⟨Z927,Z6694,Z927,Z927⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7640 u24 24) u92 92),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2933 113),(R Z4274 u36 36)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4836 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1137,Z7183,Z1137,Z1137⟩,⟨Z2182,(R Z7847 u64 64),Z2182,Z2182⟩,(R Z3182 u64 64)⟩,⟨⟨Z244,(R Z5665 u36 36),Z244,Z244⟩,⟨Z1342,(R Z7347 u92 92),Z1342,Z1342⟩,(R u49 Z2493 49),Z3489⟩,⟨⟨Z555,Z6366,Z555,Z555⟩,⟨(R u29 Z1501 29),(R Z7546 u108 108),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R Z2652 u36 36),Z3797⟩,⟨⟨Z968,Z6813,Z968,Z968⟩,⟨Z1756,(R (R (R Z7672 u24 24) u64 64) u108 108),Z1756,Z1756⟩,Z2976,Z4442⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1171 u24 24),(R (R Z7227 u24 24) u92 92),(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z2233,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z340,Z5958,Z340,Z340⟩,⟨Z1381,(R Z7380 u108 108),Z1381,Z1381⟩,(R u113 Z2517 113),Z3540⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z6450 u24 24) u92 92),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R Z1552 u78 78),(R (R Z7571 u24 24) u108 108),(R Z1552 u78 78),(R Z1552 u78 78)⟩,(R u113 Z2714 113),Z3878⟩,⟨⟨Z1003,(R Z6873 u64 64),Z1003,Z1003⟩,⟨Z1848,(R Z7702 u92 92),Z1848,Z1848⟩,Z2995,Z4662⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5258 u36 36),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1195,(R Z7272 u108 108),Z1195,Z1195⟩,(R u109 Z2314 109),Z3323⟩,⟨⟨Z459,Z6046,Z459,Z459⟩,⟨Z1414,(R (R Z7501 u24 24) u92 92),Z1414,Z1414⟩,(R u113 Z2550 113),Z3616⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6518 u92 92),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z7602,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R Z2783 u120 120),(R (R (R Z4030 u8 8) u48 48) u72 72)⟩,⟨⟨(R Z1037 u92 92),(R Z7083 u24 24),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1967,(R (R Z7731 u64 64) u92 92),Z1967,Z1967⟩,(R u127 Z3042 127),(R (R Z4787 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1121 u24 24),(R Z7152 u108 108),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 Z2128 109),(R Z7818 u108 108),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3083⟩,⟨⟨Z183,(R Z5479 u38 38),Z183,Z183⟩,⟨(R u93 Z1293 93),Z7327,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u45 Z2395 45),Z3430⟩,⟨⟨(R u76 Z539 76),Z6218,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1484 93),Z7525,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2602 113),Z3726⟩,⟨⟨Z932,(R Z6795 u92 92),Z932,Z932⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7645 u24 24) u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2946,Z4318⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4843 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1141,Z7205,Z1141,Z1141⟩,(R Z2186 u108 108),(R Z3205 u125 125)⟩,⟨⟨Z292,(R (R Z5708 u36 36) u38 38),Z292,Z292⟩,⟨Z1353,Z7353,Z1353,Z1353⟩,(R u49 Z2505 49),Z3498⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z6386,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1505 29),(R (R Z7551 u64 64) u108 108),(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2669,Z3848⟩,⟨⟨Z983,(R Z6819 u24 24),Z983,Z983⟩,⟨Z1763,(R (R Z7677 u24 24) u64 64),Z1763,Z1763⟩,Z2983,Z4490⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R (R Z4871 u8 8) u38 38) u48 48) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1178,(R Z7235 u24 24),Z1178,Z1178⟩,(R Z2238 u108 108),(R u127 Z3294 127)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5978,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1400,Z7390,Z1400,Z1400⟩,Z2522,Z3570⟩,⟨⟨(R u80 Z755 80),(R (R Z6466 u24 24) u108 108),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1556 29),(R Z7578 u92 92),(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2734,(R (R Z3983 u8 8) u72 72)⟩,⟨⟨(R Z1011 u24 24),Z6911,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z7713 u92 92) u108 108),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,Z2999,(R (R Z4769 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5345,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1199,Z7281,Z1199,Z1199⟩,(R u109 Z2319 109),Z3328⟩,⟨⟨(R u14 Z478 14),Z6114,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1420,(R Z7506 u24 24),Z1420,Z1420⟩,(R u113 Z2554 113),Z3632⟩,⟨⟨Z894,Z6550,Z894,Z894⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7617 u64 64) u108 108),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u56 Z2794 56),(R (R Z4042 u8 8) u72 72)⟩,⟨⟨(R Z1041 u92 92),(R Z7088 u108 108),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R Z1972 u104 104),(R Z7749 u108 108),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z3052,(R (R (R Z4794 u8 8) u48 48) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4823 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1127,(R Z7156 u108 108),Z1127,Z1127⟩,⟨Z2151,(R Z7824 u108 108),Z2151,Z2151⟩,(R (R Z3101 u92 92) u108 108)⟩,⟨⟨(R u1 Z195 1),(R Z5598 u36 36),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1317,(R (R Z7336 u24 24) u108 108),Z1317,Z1317⟩,(R u127 (R u109 Z2420 109) 127),Z3456⟩,⟨⟨(R u76 Z544 76),(R Z6250 u92 92),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1489 93),(R Z7530 u64 64),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2612 113),Z3733⟩,⟨⟨Z941,Z6801,Z941,Z941⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z7656 u24 24),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z2962,(R Z4336 u38 38)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1145,Z7210,Z1145,Z1145⟩,Z2198,(R Z3209 u125 125)⟩,⟨⟨(R Z298 u78 78),(R Z5715 u36 36),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1357 u92 92),Z7360,(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u113 Z2509 113),Z3510⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z6402 u24 24),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u29 Z1509 29),(R Z7556 u64 64),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R Z2676 u120 120),Z3861⟩,⟨⟨Z988,(R Z6829 u92 92),Z988,Z988⟩,⟨Z1800,(R Z7685 u24 24),Z1800,Z1800⟩,Z2987,(R (R Z4553 u36 36) u38 38)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4886 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1182,(R Z7243 u92 92),Z1182,Z1182⟩,(R (R Z2263 u36 36) u48 48),Z3302⟩,⟨⟨(R u1 Z408 1),Z5994,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1404,Z7491,Z1404,Z1404⟩,(R u49 Z2526 49),Z3582⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z6482 u24 24),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1580 93),(R Z7583 u92 92),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2769,(R (R Z4006 u8 8) u72 72)⟩,⟨⟨Z1021,(R (R Z6975 u24 24) u108 108),Z1021,Z1021⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R (R Z7717 u64 64) u92 92) u108 108),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,Z3029,(R (R (R Z4774 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z141,(R Z5354 u38 38),Z141,Z141⟩,⟨Z1232,(R Z7286 u64 64),Z1232,Z1232⟩,(R u109 Z2326 109),Z3351⟩,⟨⟨Z495,(R Z6142 u108 108),Z495,Z495⟩,⟨Z1428,(R Z7510 u24 24),Z1428,Z1428⟩,(R u113 Z2558 113),Z3641⟩,⟨⟨Z907,Z6586,Z907,Z907⟩,⟨(R u80 Z1646 80),Z7625,(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R (R Z2836 u103 103) u120 120),Z4202⟩,⟨⟨(R u93 Z1070 93),Z7093,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1976 u104 104),Z7757,(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z3060,(R (R Z4801 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z4829 u8 8) u38 38) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1133,Z7175,Z1133,Z1133⟩,⟨Z2159,Z7835,Z2159,Z2159⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u65 Z226 65),Z5635,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1327,(R Z7341 u24 24),Z1327,Z1327⟩,(R u80 Z2477 80),Z3463⟩,⟨⟨(R u76 Z548 76),Z6350,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1494 93),Z7535,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2616 113),Z3763⟩,⟨⟨Z959,(R Z6807 u92 92),Z959,Z959⟩,⟨Z1751,(R (R Z7668 u24 24) u108 108),Z1751,Z1751⟩,Z2969,Z4362⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4854 u8 8) u48 48) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1160,Z7218,Z1160,Z1160⟩,Z2229,(R u127 Z3246 127)⟩,⟨⟨(R u39 Z315 39),(R Z5768 u36 36),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1368,Z7367,Z1368,Z1368⟩,(R u113 Z2513 113),Z3528⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z6422 u108 108),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1530 93),Z7562,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R Z2680 u120 120),Z3874⟩,⟨⟨Z993,(R Z6836 u92 92),Z993,Z993⟩,⟨(R Z1814 u103 103),(R (R Z7696 u64 64) u92 92),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2991,(R Z4596 u38 38)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4895 u8 8) u48 48) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1191,Z7252,Z1191,Z1191⟩,(R (R (R Z2268 u12 12) u36 36) u48 48),Z3317⟩,⟨⟨(R u65 Z446 65),Z6014,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1409 u92 92),Z7496,(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u49 Z2530 49),Z3596⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6498 u92 92),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1591 93),Z7592,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2779,(R (R (R Z4014 u8 8) u38 38) u72 72)⟩,⟨⟨Z1028,Z7039,Z1028,Z1028⟩,⟨(R u109 Z1917 109),(R Z7725 u92 92),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z3035,(R (R (R Z4779 u8 8) u48 48) u72 72)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z5373 u36 36) u38 38),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R (R Z1252 u72 72) u120 120),Z7310,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,(R u45 (R u14 Z2339 14) 45),Z3359⟩,⟨⟨Z505,Z6170,Z505,Z505⟩,⟨(R Z1438 u12 12),(R (R Z7515 u92 92) u108 108),(R Z1438 u12 12),(R Z1438 u12 12)⟩,(R u49 Z2578 49),Z3649⟩,⟨⟨Z923,Z6654,Z923,Z923⟩,⟨(R Z1654 u92 92),(R (R (R Z7636 u24 24) u92 92) u108 108),(R Z1654 u92 92),(R Z1654 u92 92)⟩,Z2893,Z4254⟩,⟨⟨(R u93 Z1083 93),(R (R Z7111 u24 24) u108 108),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z1996 39),(R Z7762 u64 64),(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z3067,(R (R Z4806 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22739 ok22739)
