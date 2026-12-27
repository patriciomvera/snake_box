import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s32833 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 9445804919216218685488) (lf 57349)) (node (lf 1035923583015338118) (lf 1135023667417153620) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 141300197744817) (lf 7527136368864564609070) (lf 141300197744817) (lf 141300197744817)) (node (lf 1876131) (lf 1130537660177088582) (lf 1876131) (lf 1876131))) (node (node (lf 2885804043) (lf 3408207) (lf 2885804043) (lf 2885804043)) (node (lf 61026049777679) (lf 7084360455804573614104) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035269) (lf 8265060179407863906358) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 6493929531958414721038) (lf 7449976939) (lf 7449976939))) (node (node (lf 29139004465171) (lf 107212852977692) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702591025301) (lf 6715398554930970476572) (lf 134702591025301) (lf 134702591025301)) (node (lf 5704933445) (lf 138552693194836) (lf 5704933445) (lf 5704933445)) (node (lf 139104664330421) (lf 8781442895090918227990) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12416393367) (lf 963864889196724268) (lf 12416393367) (lf 12416393367)) (node (lf 499755) (lf 12214255656) (lf 499755) (lf 499755)) (node (lf 1728715) (lf 1130533258909286422) (lf 1728715) (lf 1728715)) (node (lf 141304358953199) (lf 9445777891021384646692) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1597575) (lf 3359023) (lf 8707800052675719594040) (lf 1597575)) (node (lf 3020251147) (lf 16913031292) (lf 3020251147) (lf 3020251147)) (node (lf 1614019) (lf 117659421818926) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 1130534364192292972) (lf 7852630117) (lf 7852630117))) (node (node (lf 11610988683) (lf 3490139) (lf 11610988683) (lf 11610988683)) (node (lf 8781442908838841073806) (lf 7379562404179991855128) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928551661581) (lf 8265042170506912530496) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639725) (lf 7231952417295469838350) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 86321931657349) (lf 900803493190197272) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424633159703) (lf 100066027552796) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269653364884) (lf 1130504670935449612) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577781975) (lf 9445831926520331796502) (lf 16577781975) (lf 16577781975))) (node (node (lf 990895282651824268) (lf 963877534721294388) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 2056363) (lf 14227767336) (lf 2056363) (lf 2056363)) (node (lf 15101305037) (lf 1130533259848810532) (lf 15101305037) (lf 15101305037)) (node (lf 141304359002305) (lf 9445525690541763067942) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1613957) (lf 3211577) (lf 9445624786226239815748) (lf 1613957)) (node (lf 90671650296583557193433100) (lf 774702701744554008) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8412670172896167502018) (lf 7896071253637961613364) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9003074085041038983332) (lf 6125057699778824273932) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 3154239495) (lf 3309933) (lf 3154239495) (lf 3154239495)) (node (lf 105564995961004) (lf 9371864807339775852568) (lf 105564995961004) (lf 105564995961004)) (node (lf 8707854107422429315212) (lf 123158187999296) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139654017663206) (lf 9445471637450629873684) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 47832447000599) (lf 1143997876692082712) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968320663) (lf 116558702215196) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553951430) (lf 1130504671069667342) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140753999134904) (lf 9002803831672416895012) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 303139) (lf 963875879145463872) (lf 303139) (lf 303139)) (node (lf 16980123837) (lf 7822239236948668891180) (lf 16980123837) (lf 16980123837)) (node (lf 15101321431) (lf 1153059504457252902) (lf 15101321431) (lf 15101321431)) (node (lf 3318163) (lf 9076861025044543668262) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1368199) (lf 3227973) (lf 9003056051943247773766) (lf 1368199)) (node (lf 8707709976289488486564) (lf 7895981166252251250712) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535120453701) (lf 9298167918430513791028) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911047) (lf 8707691942095406694412) (lf 16040911047) (lf 16040911047))) (node (node (lf 14027202701) (lf 3375485) (lf 14027202701) (lf 14027202701)) (node (lf 64324987412501) (lf 900805692213231644) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436448841) (lf 139651399532616) (lf 5436448841) (lf 5436448841)) (node (lf 68727329169461) (lf 8560181044298291658772) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14429642887) (lf 107213926793256) (lf 14429642887) (lf 14429642887)) (node (lf 31339638497305) (lf 1144008871808172072) (lf 31339638497305) (lf 31339638497305)) (node (lf 1549291054145634376) (lf 1130512368053829652) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 114852675792889672658419772) (lf 9445615761434799013924) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1026915284114751620) (lf 954875276826345539) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575599) (lf 116559775957036) (lf 12953575599) (lf 12953575599)) (node (lf 123709958095056) (lf 1130534360702631992) (lf 123709958095056) (lf 123709958095056)) (node (lf 3326229) (lf 9002893910262034235440) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 155655) (lf 3326245) (lf 7674728341350577111096) (lf 155655)) (node (lf 31338833174565) (lf 14362632278) (lf 31338833174565) (lf 31338833174565)) (node (lf 141300197695665) (lf 105564793733166) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892515) (lf 1130531063778312272) (lf 1892515) (lf 1892515))) (node (node (lf 13624254603) (lf 3244369) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943850287122169870) (lf 8264952076524132401176) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1044949476249747652) (lf 9298113876334496874550) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906726059) (lf 6789140487533087719438) (lf 15906726059) (lf 15906726059))) (node (node (lf 29139004465157) (lf 89620398538776) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002857885867424759956) (lf 8264925057125391384604) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7852433477) (lf 138552827412566) (lf 7852433477) (lf 7852433477)) (node (lf 69826975260727) (lf 8781478923887937257494) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1286173) (lf 11543273516) (lf 1286173) (lf 1286173)) (node (lf 516139) (lf 1008911876090232872) (lf 516139) (lf 516139)) (node (lf 1810525) (lf 1130494776941264932) (lf 1810525) (lf 1810525)) (node (lf 9445881521099733975230) (lf 9445795905419894161444) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1597587) (lf 3178801) (lf 8707908139066776682552) (lf 1597587)) (node (lf 15772000427) (lf 1144052854756982908) (lf 15772000427) (lf 15772000427)) (node (lf 1613893) (lf 9298167915131978907694) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 1130538762238869612) (lf 7852564517) (lf 7852564517))) (node (node (lf 10537246853) (lf 3162467) (lf 10537246853) (lf 10537246853)) (node (lf 1450033) (lf 8265006119719660945432) (lf 1450033) (lf 1450033)) (node (lf 100344827939109294114947084) (lf 7896125303430559924288) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307497500845) (lf 8560181040999756775438) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117110136316053) (lf 954846689523949592) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104703966975552176150) (lf 7896071240443822080028) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1761367) (lf 1130531059214909452) (lf 1761367) (lf 1761367)) (node (lf 17249001717) (lf 7674593222366639472676) (lf 17249001717) (lf 17249001717))) (node (node (lf 12751913102) (lf 1135006073083625524) (lf 12751913102) (lf 12751913102)) (node (lf 4362575917) (lf 1135030259721961512) (lf 4362575917) (lf 4362575917)) (node (lf 16980353237) (lf 1153059504323035172) (lf 16980353237) (lf 16980353237)) (node (lf 17249050849) (lf 7305793449980110340134) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11074183301) (lf 3391803) (lf 9002947964452679057476) (lf 11074183301)) (node (lf 90673421238057828838834188) (lf 900803493189976088) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8412670172895966150788) (lf 9371810779537410097204) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274567) (lf 7674584201973245181964) (lf 7047274567) (lf 7047274567))) (node (node (lf 1171591) (lf 3277173) (lf 1171591) (lf 1171591)) (node (lf 7717953587) (lf 9298113859841822457880) (lf 7717953587) (lf 7717953587)) (node (lf 6376005703) (lf 139650862661696) (lf 6376005703) (lf 6376005703)) (node (lf 139654017630382) (lf 7305703368091958116372) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 10256777044238889312262) (lf 864780749122306076) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9076626847213796245654) (lf 9371909845535072895004) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568553853078) (lf 1130531059349127182) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056315) (lf 7305739405685070168100) (lf 2056315) (lf 2056315))) (node (node (lf 1400995) (lf 12885450816) (lf 1400995) (lf 1400995)) (node (lf 12684992669) (lf 7896071249239915102252) (lf 12684992669) (lf 12684992669)) (node (lf 1827031) (lf 1130517867491098672) (lf 1827031) (lf 1827031)) (node (lf 3547567) (lf 7305739412282139934768) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 3162439) (lf 8781713142954398154832) (lf 13355835527)) (node (lf 8707709976289488437388) (lf 9371720692151699734552) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729796874311) (lf 7379562420672666271798) (lf 57729796874311) (lf 57729796874311)) (node (lf 15503777959) (lf 7305793435686459179020) (lf 15503777959) (lf 15503777959))) (node (node (lf 1543675923) (lf 3473789) (lf 1543675923) (lf 1543675923)) (node (lf 64324987297813) (lf 1008892084880736284) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085556937) (lf 9298113888429124780108) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443662549) (lf 8781695095570539806740) (lf 16443662549) (lf 16443662549))) (node (node (lf 1677910037) (lf 109962102112296) (lf 1677910037) (lf 1677910037)) (node (lf 11511056563710483300376) (lf 11677319208) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1549291054011318296) (lf 1130534358286712852) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 141304224653533) (lf 8781541981979301953572) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 30239724216359) (lf 13691543628) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564855) (lf 9298122878036193493036) (lf 1564855) (lf 1564855)) (node (lf 843877) (lf 1130512371275055172) (lf 843877) (lf 843877)) (node (lf 3326231) (lf 8707755012281399296048) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1106053) (lf 3260711) (lf 9002893914660080746552) (lf 1106053)) (node (lf 57728185999399) (lf 15033172003) (lf 57728185999399) (lf 57728185999399)) (node (lf 1153027620231151792) (lf 109962840309806) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1990851) (lf 1130538760359821392) (lf 1990851) (lf 1990851))) (node (node (lf 1155085) (lf 3211609) (lf 1155085) (lf 1155085)) (node (lf 97318524477583) (lf 7084369463003828371480) (lf 97318524477583) (lf 97318524477583)) (node (lf 13758980235) (lf 9298122883533751631926) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 8560027918612425900046) (lf 1941613) (lf 1941613))) (node (node (lf 83418980840614172431630340) (lf 783715955561054232) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1499191) (lf 7822230220953321111580) (lf 1499191) (lf 1499191)) (node (lf 102762974726246480931749908) (lf 139653010145376) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13798700558169410289718) (lf 8560172038198548529174) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 33537050976269) (lf 864786790463569966) (lf 33537050976269) (lf 33537050976269)) (node (lf 1548467) (lf 954873077803057192) (lf 1548467) (lf 1548467)) (node (lf 6510321693) (lf 1130511269615927332) (lf 6510321693) (lf 6510321693)) (node (lf 70927023841377) (lf 6789194543922755797030) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 2483134469) (lf 3424565) (lf 9445795916415010439224) (lf 2483134469)) (node (lf 8633859947400709554314) (lf 7379400274593406222360) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926681079912863791333380) (lf 9372080992216517935150) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 1153059509289091182) (lf 15638241477) (lf 15638241477))) (node (node (lf 13758603405) (lf 3211625) (lf 13758603405) (lf 13758603405)) (node (lf 35737416605737) (lf 7822320290746845429784) (lf 35737416605737) (lf 35737416605737)) (node (lf 130306155323589) (lf 7896161332227578953792) (lf 130306155323589) (lf 130306155323589)) (node (lf 1067481769849749676) (lf 6125057704176870785044) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117110136283269) (lf 1008895936929988632) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107957911) (lf 7527172387765978988572) (lf 101717107957911) (lf 101717107957911)) (node (lf 7986667591) (lf 1152998479011733516) (lf 7986667591) (lf 7986667591)) (node (lf 17249001657) (lf 9445480653445977653284) (lf 17249001657) (lf 17249001657))) (node (node (lf 122058542596238) (lf 900819991971561526) (lf 122058542596238) (lf 122058542596238)) (node (lf 4094074909) (lf 7822203208151649861676) (lf 4094074909) (lf 4094074909)) (node (lf 16980353181) (lf 1130511269750145062) (lf 16980353181) (lf 16980353181)) (node (lf 1157564759124213952) (lf 8781541983078813581350) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 1543626759) (lf 3522875) (lf 9445777908613570691140) (lf 1543626759)) (node (lf 130303739125925) (lf 10200875032) (lf 130303739125925) (lf 130303739125925)) (node (lf 98531217821732469624815622) (lf 109963242962996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798663) (lf 7674593209172499939340) (lf 7986798663) (lf 7986798663))) (node (node (lf 1171597) (lf 3211639) (lf 1171597) (lf 1171597)) (node (lf 12148170899) (lf 9298122867041077215256) (lf 12148170899) (lf 12148170899)) (node (lf 7449747471) (lf 112163608428616) (lf 7449747471) (lf 7449747471)) (node (lf 16443662547) (lf 7231952420594004721684) (lf 16443662547) (lf 16443662547))) (node (node (lf 10268893319) (lf 963859940924637212) (lf 10268893319) (lf 10268893319)) (node (lf 35737953558581) (lf 9372080982320913285148) (lf 35737953558581) (lf 35737953558581)) (node (lf 5839167513) (lf 1130538755930636302) (lf 5839167513) (lf 5839167513)) (node (lf 2089211) (lf 8781478931584518651940) (lf 2089211) (lf 2089211))) (node (node (lf 29139809902597) (lf 1144019866924638272) (lf 29139809902597) (lf 29139809902597)) (node (lf 1564735) (lf 7527172396562072010796) (lf 1564735) (lf 1564735)) (node (lf 8657838175) (lf 1130537658700693552) (lf 8657838175) (lf 8657838175)) (node (lf 3260685) (lf 9002839867066505691184) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1253511) (lf 3293511) (lf 9445804936808404729936) (lf 1253511)) (node (lf 34637904994343) (lf 7379481339386699038744) (lf 34637904994343) (lf 34637904994343)) (node (lf 7047028805) (lf 8265006136212335362102) (lf 7047028805) (lf 7047028805)) (node (lf 1621353597059760168) (lf 8707800028486463782924) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 5570224147) (lf 3383707) (lf 5570224147) (lf 5570224147)) (node (lf 93091568025196665124454420) (lf 6715389547731715719196) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123159329734856) (lf 9371909871923351961676) (lf 123159329734856) (lf 123159329734856)) (node (lf 16980549861) (lf 7674584207470803320854) (lf 16980549861) (lf 16980549861))) (node (node (lf 204823) (lf 117658683621416) (lf 204823) (lf 204823)) (node (lf 106115288719513) (lf 954862082686615592) (lf 106115288719513) (lf 106115288719513)) (node (lf 104576584825608356753915930) (lf 1153059503249293332) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9445872513899808129212) (lf 8560226089090658467876) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 56628540203047) (lf 963886874261880899) (lf 56628540203047) (lf 56628540203047)) (node (lf 2089151) (lf 9371954890327439704108) (lf 2089151) (lf 2089151)) (node (lf 876647) (lf 1130534361507938372) (lf 876647) (lf 876647)) (node (lf 3473693) (lf 8560226095687728234544) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597573) (lf 3375405) (lf 8707755016679445807160) (lf 1597573)) (node (lf 57728186064937) (lf 1135030262339436640) (lf 57728186064937) (lf 57728186064937)) (node (lf 565315) (lf 112161863598126) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 1130537662458789992) (lf 7315726437) (lf 7315726437))) (node (node (lf 9887652997285959254020) (lf 3342681) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 131404458746023) (lf 7896026202248525037592) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928551710789) (lf 138550679928886) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792233005) (lf 9076536752677232869390) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117108257235091) (lf 819738699561877528) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424767508503) (lf 7527091322972686172188) (lf 65424767508503) (lf 65424767508503)) (node (lf 121510330671253) (lf 1130484879725854732) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880247) (lf 8781541974282720559126) (lf 16577880247) (lf 16577880247))) (node (node (lf 103364630315148) (lf 1144009973803499566) (lf 103364630315148) (lf 103364630315148)) (node (lf 1564843) (lf 1135017065582231592) (lf 1564843) (lf 1564843)) (node (lf 8389369933) (lf 936838887815544859) (lf 8389369933) (lf 8389369933)) (node (lf 1729453183866994784) (lf 8707655927592038826022) (lf 1729453183866994784) (lf 1729453183866994784)))) (node (node (node (lf 4630814725) (lf 3408183) (lf 8560181070686570725444) (lf 4630814725)) (node (lf 26941055082509) (lf 8264843990133075312664) (lf 26941055082509) (lf 26941055082509)) (node (lf 125908377215173) (lf 9371765743541136310324) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676901) (lf 6051171644292049518604) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552966797) (lf 3342697) (lf 112711552966797) (lf 112711552966797)) (node (lf 106114751783085) (lf 7896125281440327368728) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707854109071898132676) (lf 8265105220901695832128) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 7674584206371291693076) (lf 1957999) (lf 1957999))) (node (node (lf 7822230218758660702340) (lf 10201096216) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802102669479) (lf 7822338307344378200092) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426780905495) (lf 738668412469018638) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443580601) (lf 7674638258362913259556) (lf 16443580601) (lf 16443580601))) (node (node (lf 6510092313) (lf 900825489529700416) (lf 6510092313) (lf 6510092313)) (node (lf 8389107741) (lf 7379508371979579588652) (lf 8389107741) (lf 8389107741)) (node (lf 8523620447) (lf 1130533259983028262) (lf 8523620447) (lf 8523620447)) (node (lf 3219847) (lf 8781587019075087368230) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764917767) (lf 3522881) (lf 8707800060372300988486) (lf 4764917767)) (node (lf 130304007577741) (lf 7084324427007554584600) (lf 130304007577741) (lf 130304007577741)) (node (lf 1035937878814244998) (lf 116560312827956) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577798375) (lf 8707655913298387664908) (lf 16577798375) (lf 16577798375))) (node (node (lf 1712271) (lf 3342711) (lf 1712271) (lf 1712271)) (node (lf 1482805) (lf 138548666662936) (lf 1482805) (lf 1482805)) (node (lf 12322848423588385046542) (lf 8265105225299742343240) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 9224480056519836713138) (lf 7674728321559367811092) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782161559) (lf 10469531676) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953558553) (lf 900814488306286632) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510256201) (lf 1130500273425743892) (lf 6510256201) (lf 6510256201)) (node (lf 70926889558125) (lf 7674728330355460833316) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 88255274414891845003001860) (lf 13422362659) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228309039) (lf 8265060173910305767468) (lf 4228309039) (lf 4228309039)) (node (lf 8657838161) (lf 1130512370469748792) (lf 8657838161) (lf 8657838161)) (node (lf 3244303) (lf 7674728336952530599984) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1646745) (lf 3457357) (lf 9076897092324469669996) (lf 1646745)) (node (lf 61026184060943) (lf 8264925054926368129048) (lf 61026184060943) (lf 61026184060943)) (node (lf 13490512069) (lf 7896107283534492270646) (lf 13490512069) (lf 13490512069)) (node (lf 1621353596925313064) (lf 9445804899425009385484) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 12013723795) (lf 3506559) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447589) (lf 7895981168451274506268) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295916691) (lf 117661971955796) (lf 14295916691) (lf 14295916691)) (node (lf 16443547829) (lf 9445471638550141501462) (lf 16443547829) (lf 16443547829))) (node (node (lf 3825410069) (lf 1597480) (lf 3825410069) (lf 3825410069)) (node (lf 12953526453) (lf 900819985864507432) (lf 12953526453) (lf 12953526453)) (node (lf 2056413) (lf 1130511268676403222) (lf 2056413) (lf 2056413)) (node (lf 115457138711704186634747966) (lf 9076734923155465437220) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 88859811120685952352403462) (lf 14228414548) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8657575993) (lf 7084369475098456277038) (lf 8657575993) (lf 8657575993)) (node (lf 1892581) (lf 1130517868967493702) (lf 1892581) (lf 1892581)) (node (lf 3211553) (lf 9445777897618454413360) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 90117) (lf 3227941) (lf 9445831940813982957616) (lf 90117)) (node (lf 1035927981061849222) (lf 1144030862041055299) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 106115557171377) (lf 7822284274044454305838) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925351) (lf 1130538759688732742) (lf 1925351) (lf 1925351))) (node (node (lf 5033287691) (lf 3440975) (lf 5033287691) (lf 5033287691)) (node (lf 91276186993368266130636814) (lf 7379508360984463310872) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14027399365) (lf 112162400469046) (lf 14027399365) (lf 14027399365)) (node (lf 109412288176133265261412394) (lf 8781325797102559870990) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 29139004497941) (lf 734172511369134104) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322458773) (lf 7379481341585722294300) (lf 134702322458773) (lf 134702322458773)) (node (lf 7852433491) (lf 139652204838996) (lf 7852433491) (lf 7852433491)) (node (lf 134705544077493) (lf 9002803823975835500566) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12416393365) (lf 963864884029186092) (lf 12416393365) (lf 12416393365)) (node (lf 499739) (lf 900825483422728232) (lf 499739) (lf 499739)) (node (lf 2056403) (lf 1130537656955863062) (lf 2056403) (lf 2056403)) (node (lf 141304358887615) (lf 8781713118765142343716) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1204363) (lf 3408175) (lf 8781587028970692018232) (lf 1204363)) (node (lf 7181033515) (lf 17046986878) (lf 7181033515) (lf 7181033515)) (node (lf 1630403) (lf 9298122879135705120814) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 1130537662727225452) (lf 7315693637) (lf 7315693637))) (node (node (lf 13758472331) (lf 3539291) (lf 13758472331) (lf 13758472331)) (node (lf 8781505959783715651726) (lf 7527136356769936703512) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939109294114947140) (lf 109964048269376) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307900154029) (lf 9445561706144642564110) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 99516339658901) (lf 900827138058944536) (lf 99516339658901) (lf 99516339658901)) (node (lf 93694038668630720082395158) (lf 9297978754052024352796) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098995421161226388) (lf 1130511268005314572) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577781943) (lf 6494001601647080685604) (lf 16577781943) (lf 16577781943))) (node (node (lf 12819030159) (lf 1008905283517022260) (lf 12819030159) (lf 12819030159)) (node (lf 1126004373065187498) (lf 1135023662652096552) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 16980386013) (lf 1130534359360454692) (lf 16980386013) (lf 16980386013)) (node (lf 17249067233) (lf 8560118003799113007142) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 10000375941) (lf 3277113) (lf 8560226106682844512324) (lf 10000375941)) (node (lf 90673421238059478307651620) (lf 810731499300388888) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7822338331541218279556) (lf 8265006135112823734324) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 6493992581253686394892) (lf 1892455) (lf 1892455))) (node (node (lf 1215997189164187654) (lf 3285391) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1466419) (lf 7896161310237346398232) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898083468) (lf 9298167925027583557696) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1144045712696983726) (lf 6494001592850987663380) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10256632912558071889926) (lf 89620666974236) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 7010591510958326464662) (lf 9371900838335818137628) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 999917328870719638) (lf 1130511268139532302) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 135256306679992) (lf 9076590807967389319204) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 319523) (lf 1008911880586788928) (lf 319523) (lf 319523)) (node (lf 12685058221) (lf 7896026213243641315372) (lf 12685058221) (lf 12685058221)) (node (lf 17114603743) (lf 1130504673351368752) (lf 17114603743) (lf 17114603743)) (node (lf 3350935) (lf 9445795906519405789222) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1630343) (lf 3260741) (lf 9445777909713082318918) (lf 1630343)) (node (lf 8707655931444491223180) (lf 8264916047727113371672) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 4899528773) (lf 9371954894725486215220) (lf 4899528773) (lf 4899528773)) (node (lf 16040911015) (lf 8781478918390379118604) (lf 16040911015) (lf 16040911015))) (node (node (lf 1712305) (lf 3391869) (lf 1712305) (lf 1712305)) (node (lf 31339638464533) (lf 918820090991149084) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223437) (lf 7896161338824648720460) (lf 6510223437) (lf 6510223437)) (node (lf 13724936101522781798484) (lf 8781541973183208931348) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14429905047) (lf 107214061027368) (lf 14429905047) (lf 14429905047)) (node (lf 35737953443865) (lf 819750793317302312) (lf 35737953443865) (lf 35737953443865)) (node (lf 1549291054145634328) (lf 1130517865612050452) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 114852675792889672658288700) (lf 7674737337554715590692) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1026919682161262724) (lf 963882476215304259) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1581247) (lf 9298113870836938735660) (lf 1581247) (lf 1581247)) (node (lf 140752589668572) (lf 1130537659237564472) (lf 140752589668572) (lf 140752589668572)) (node (lf 3162391) (lf 9445615768031868780592) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548871) (lf 3162407) (lf 8560172056890246201400) (lf 548871)) (node (lf 57727112241189) (lf 14362001475) (lf 57727112241189) (lf 57727112241189)) (node (lf 869299194305118384) (lf 9371810776238875213870) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990891) (lf 1130533262801600592) (lf 1990891) (lf 1990891))) (node (node (lf 11476787339) (lf 3424597) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122137102) (lf 98966247473176) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1663051) (lf 9371900852629469298742) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 7231862345302922264590) (lf 16040943819) (lf 16040943819))) (node (node (lf 46732801187861) (lf 107212584583192) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 95667980976156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5704818709) (lf 139652339056726) (lf 5704818709) (lf 5704818709)) (node (lf 69826975031351) (lf 9445561710542689075222) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1946329101) (lf 13087637548) (lf 1946329101) (lf 1946329101)) (node (lf 417835) (lf 12885426216) (lf 417835) (lf 417835)) (node (lf 6510321749) (lf 792723697592205339) (lf 6510321749) (lf 6510321749)) (node (lf 9445881521099197104318) (lf 9076870031144286797860) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 7158066364012550996100) (lf 3244337) (lf 8781695115361749106744) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 702645107438092312) (lf 11745452171) (lf 11745452171)) (node (lf 46734412161093) (lf 9371954891426951331886) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 1153059509154873452) (lf 6778560549) (lf 6778560549))) (node (node (lf 11610988677) (lf 3195235) (lf 11610988677) (lf 11610988677)) (node (lf 26941189365801) (lf 105563317338136) (lf 26941189365801) (lf 26941189365801)) (node (lf 100344827939107644646129676) (lf 112163071557696) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127393965) (lf 8707800029585975410702) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 99516339626117) (lf 963859940656201752) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407757334) (lf 105563585773596) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5839151175) (lf 1130533258238197772) (lf 5839151175) (lf 5839151175)) (node (lf 16577896681) (lf 8560036937906308562980) (lf 16577896681) (lf 16577896681))) (node (node (lf 14899396750) (lf 1144013269854871604) (lf 14899396750) (lf 14899396750)) (node (lf 4362575901) (lf 16912449576) (lf 4362575901) (lf 4362575901)) (node (lf 14832803997) (lf 792724797103849499) (lf 14832803997) (lf 14832803997)) (node (lf 17249050817) (lf 8560172046994641551398) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13221666949) (lf 3440955) (lf 9445669822222513602628) (lf 13221666949)) (node (lf 90673421238059478307602444) (lf 918817891967893528) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1630279) (lf 7822320306140008218676) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 8560027917512914272268) (lf 7047274535) (lf 7047274535))) (node (node (lf 11745222791) (lf 3309941) (lf 11745222791) (lf 11745222791)) (node (lf 3691405331) (lf 9371900836136794882072) (lf 3691405331) (lf 3691405331)) (node (lf 7449747527) (lf 9372081002112122585152) (lf 7449747527) (lf 7449747527)) (node (lf 1144045712696983726) (lf 8560081965106489327636) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10268893331) (lf 878307490923020316) (lf 10268893331) (lf 10268893331)) (node (lf 9076653869361651826838) (lf 123155772080156) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 1062927584632987662) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1024123) (lf 7674674287159932289060) (lf 1024123) (lf 1024123))) (node (node (lf 1466531) (lf 13087801408) (lf 1466531) (lf 1466531)) (node (lf 16980091053) (lf 8265006130714777223212) (lf 16980091053) (lf 16980091053)) (node (lf 2089183) (lf 1130531061630828592) (lf 2089183) (lf 2089183)) (node (lf 3178765) (lf 8560118009296671146032) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208417415) (lf 3211591) (lf 9003074071839315427408) (lf 11208417415)) (node (lf 1433647) (lf 6641611576436974796824) (lf 1433647) (lf 1433647)) (node (lf 7047028807) (lf 7527136373262611120182) (lf 7047028807) (lf 7047028807)) (node (lf 9076870068535266164902) (lf 8560172032700990390284) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3422724115) (lf 3506557) (lf 3422724115) (lf 3422724115)) (node (lf 93089501971846011145191444) (lf 10469310492) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14027432137) (lf 9371900864724097204300) (lf 14027432137) (lf 14027432137)) (node (lf 16443662517) (lf 9076861015148939018260) (lf 16443662517) (lf 16443662517))) (node (node (lf 31337759301653) (lf 109964249595944) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115288719541) (lf 819754091852234792) (lf 106115288719541) (lf 106115288719541)) (node (lf 761931) (lf 1130537656821645332) (lf 761931) (lf 761931)) (node (lf 9445872513900345131228) (lf 9002902910864219226148) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 56628003282983) (lf 13690830915) (lf 56628003282983) (lf 56628003282983)) (node (lf 17114325175) (lf 9371909854331165917228) (lf 17114325175) (lf 17114325175)) (node (lf 942181) (lf 1130517868833275972) (lf 942181) (lf 942181)) (node (lf 3375389) (lf 8781541988576371720240) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 9445615772429915291704) (lf 1138821)) (node (lf 31339370061861) (lf 15033720928) (lf 31339370061861) (lf 31339370061861)) (node (lf 1153027620231119024) (lf 7822338317239982850094) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1990819) (lf 1153059507275825232) (lf 1990819) (lf 1990819))) (node (node (lf 24740957888523) (lf 3227993) (lf 24740957888523) (lf 24740957888523)) (node (lf 131403519221927) (lf 7379517368183718068248) (lf 131403519221927) (lf 131403519221927)) (node (lf 15772246155) (lf 9371909859828724056118) (lf 15772246155) (lf 15772246155)) (node (lf 68726792478797) (lf 8707601871202370748430) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 83418980840616371656237060) (lf 783709902542848024) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 31339772796967) (lf 7896017197248293535772) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470319301) (lf 139654889193596) (lf 134704470319301) (lf 134704470319301)) (node (lf 13798732086115580952630) (lf 8781532967083465801750) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 51129237020685) (lf 1008901984982138926) (lf 51129237020685) (lf 51129237020685)) (node (lf 1548459) (lf 963880277192015912) (lf 1548459) (lf 1548459)) (node (lf 6241820749) (lf 891802890870751259) (lf 6241820749) (lf 6241820749)) (node (lf 70927023841345) (lf 7305703377987562766374) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 4630618117) (lf 3473717) (lf 9445804923614265196600) (lf 4630618117)) (node (lf 1417261) (lf 7526974227183351070744) (lf 1417261) (lf 1417261)) (node (lf 97926681115941660810297348) (lf 7896026217641687826484) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 1130538762775740532) (lf 15638241445) (lf 15638241445))) (node (node (lf 13758734477) (lf 3228009) (lf 13758734477) (lf 13758734477)) (node (lf 11215908654132681343016) (lf 7896107267041817853976) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 114912724033677) (lf 8265096213702441074752) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135037413930401964) (lf 6493992585651732906004) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 6641530511650192507012) (lf 1008889885857701912) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015777091751) (lf 7896107269240841109532) (lf 105015777091751) (lf 105015777091751)) (node (lf 5839052823) (lf 1153059502712422412) (lf 5839052823) (lf 5839052823)) (node (lf 16577798329) (lf 6789194542823244169252) (lf 16577798329) (lf 16577798329))) (node (node (lf 4362313753) (lf 1008906383028650038) (lf 4362313753) (lf 4362313753)) (node (lf 8389107765) (lf 7895990184446622285868) (lf 8389107765) (lf 8389107765)) (node (lf 1826911) (lf 1130512369261789222) (lf 1826911) (lf 1826911)) (node (lf 3162371) (lf 9002902911963730853926) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617368583) (lf 3350935) (lf 9076861041537218084932) (lf 2617368583)) (node (lf 97318390243469) (lf 1143997876691861528) (lf 97318390243469) (lf 97318390243469)) (node (lf 127008023060679) (lf 7822338320538517733428) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986798631) (lf 9445480640251838119948) (lf 7986798631) (lf 7986798631))) (node (node (lf 11879440525) (lf 3252619) (lf 11879440525) (lf 11879440525)) (node (lf 16308936883) (lf 9371909843336049639448) (lf 16308936883) (lf 16308936883)) (node (lf 7449698319) (lf 7896161336625625464904) (lf 7449698319) (lf 7449698319)) (node (lf 16443662515) (lf 8560117993903508357140) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282175639) (lf 1008895937198424092) (lf 12282175639) (lf 12282175639)) (node (lf 31339772813353) (lf 810742494416699432) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510272585) (lf 1153059502846640142) (lf 6510272585) (lf 6510272585)) (node (lf 2056435) (lf 9002839860469435924516) (lf 2056435) (lf 2056435))) (node (node (lf 88253503491431971867082756) (lf 918844286085726280) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592311) (lf 7896107278036934131756) (lf 4362592311) (lf 4362592311)) (node (lf 8657838161) (lf 1130538758212337712) (lf 8657838161) (lf 8657838161)) (node (lf 3293453) (lf 9076626843361478115376) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1646727) (lf 3342663) (lf 9076861061328427384936) (lf 1646727)) (node (lf 26941189316623) (lf 7527055291976643887128) (lf 26941189316623) (lf 26941189316623)) (node (lf 7047094345) (lf 105565330604086) (lf 7047094345) (lf 7047094345)) (node (lf 13282128667113555558440) (lf 8781587004781436207116) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10134659219) (lf 3408255) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740197) (lf 7084324429206577840156) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728595) (lf 123158993305676) (lf 1728595) (lf 1728595)) (node (lf 16980549845) (lf 8560027923010472411158) (lf 16980549845) (lf 16980549845))) (node (node (lf 3825410071) (lf 117660831105064) (lf 3825410071) (lf 3825410071)) (node (lf 12953526455) (lf 1008905279020367912) (lf 12953526455) (lf 12953526455)) (node (lf 1827037) (lf 1130493676490096662) (lf 1827037) (lf 1827037)) (node (lf 9335178535360133824700) (lf 8707800041680603316260) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88859811120685952419553314) (lf 963886881576763476) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1581121) (lf 138550008840236) (lf 1581121) (lf 1581121)) (node (lf 942183) (lf 1130537660042870852) (lf 942183) (lf 942183)) (node (lf 3490077) (lf 8781587024572645507120) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138823) (lf 3391789) (lf 8781541992974418231352) (lf 1138823)) (node (lf 89464347826477860678582308) (lf 1144037461594194016) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 581699) (lf 9298077843139431333934) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 1130538761970434152) (lf 7852597349) (lf 7852597349))) (node (node (lf 9887797112474035109892) (lf 3359067) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 131403384938639) (lf 100065759117336) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162629) (lf 139650191573046) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429788191944845590572) (lf 9445471634152094990350) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 99516339626131) (lf 864780748853870616) (lf 99516339626131) (lf 99516339626131)) (node (lf 30239992635415) (lf 7822239228152575868956) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704470204565) (lf 1130493675819008012) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783975) (lf 8781587010278994346006) (lf 17114783975) (lf 17114783975))) (node (node (lf 120956816359564) (lf 864790095440904244) (lf 120956816359564) (lf 120956816359564)) (node (lf 2056383) (lf 1144024264971190312) (lf 2056383) (lf 2056383)) (node (lf 6241755165) (lf 936838890701586468) (lf 6241755165) (lf 6241755165)) (node (lf 1729453183866765376) (lf 8781442903887011250214) (lf 1729453183866765376) (lf 1729453183866765376)))) (node (node (node (lf 1155205) (lf 3424567) (lf 8707755023276515573828) (lf 1155205)) (node (lf 59926672416805) (lf 85772107743256) (lf 59926672416805) (lf 59926672416805)) (node (lf 117111478853765) (lf 7379562419573154644020) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547845) (lf 7674485122781442850828) (lf 16443547845) (lf 16443547845))) (node (node (lf 7527046286980775231620) (lf 3506539) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702701) (lf 8265060162915189489688) (lf 11879702701) (lf 11879702701)) (node (lf 8117504253868195217548) (lf 117660629778496) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735087) (lf 8560027921910960783380) (lf 8523735087) (lf 8523735087))) (node (node (lf 7822230220957683957892) (lf 13087473688) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802102669463) (lf 7896125283639350624284) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038389123694614) (lf 1130493675953225742) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17248886969) (lf 8560081973902582349860) (lf 17248886969) (lf 17248886969))) (node (node (lf 158333969596440) (lf 900825483422752832) (lf 158333969596440) (lf 158333969596440)) (node (lf 12953559221) (lf 7822230229749414133804) (lf 12953559221) (lf 12953559221)) (node (lf 778327) (lf 1130534359494672422) (lf 778327) (lf 778327)) (node (lf 3260675) (lf 8707908129171172032550) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4765048839) (lf 3547567) (lf 9002947965552190685254) (lf 4765048839)) (node (lf 103915460010125) (lf 7379472332187444281368) (lf 103915460010125) (lf 103915460010125)) (node (lf 8486466154191170060422) (lf 117659824472116) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257863) (lf 9445525676248111906828) (lf 15638257863) (lf 15638257863))) (node (node (lf 14027202703) (lf 3449251) (lf 14027202703) (lf 14027202703)) (node (lf 64325255864371) (lf 139648178307096) (lf 64325255864371) (lf 64325255864371)) (node (lf 12322920488879407054862) (lf 117661166649416) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 2007157) (lf 8560172037099036901396) (lf 2007157) (lf 2007157))) (node (node (lf 12282159251) (lf 13087506460) (lf 12282159251) (lf 12282159251)) (node (lf 31339772715033) (lf 954857684640038952) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510256153) (lf 1130504671472320532) (lf 6510256153) (lf 6510256153)) (node (lf 70926889558109) (lf 8560172045895129923620) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 125906229502117) (lf 13422362691) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341879) (lf 112161729380396) (lf 8523341879) (lf 8523341879)) (node (lf 141302345490641) (lf 1130517868027969592) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178773) (lf 8560172052492199690288) (lf 3178773) (lf 3178773)))) (node (node (node (lf 109961364422788) (lf 3490125) (lf 109961364422788) (lf 109961364422788)) (node (lf 25841409253391) (lf 95667712540696) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107132035271) (lf 109963377180726) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257865) (lf 6051198666989325418510) (lf 15638257865) (lf 15638257865))) (node (node (lf 14161207443) (lf 3539327) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447573) (lf 94568469331996) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 9298122900026426048596) (lf 14430134419) (lf 14430134419)) (node (lf 16443416757) (lf 6494001593950499291158) (lf 16443416757) (lf 16443416757))) (node (node (lf 466969) (lf 864785697394393132) (lf 466969) (lf 466969)) (node (lf 12416622745) (lf 918834384642424872) (lf 12416622745) (lf 12416622745)) (node (lf 1827027) (lf 1130512368188047382) (lf 1827027) (lf 1827027)) (node (lf 115457138711704186634616894) (lf 9445669804630327558180) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 100617059360903) (lf 14227767363) (lf 100617059360903) (lf 100617059360903)) (node (lf 8657575985) (lf 100067235512366) (lf 8657575985) (lf 8657575985)) (node (lf 1925349) (lf 1130531063107223622) (lf 1925349) (lf 1925349)) (node (lf 3244321) (lf 8781713125362212110384) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 155653) (lf 3260709) (lf 9445840948013237714992) (lf 155653)) (node (lf 8486322024707295297670) (lf 1008923975214694486) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 141300197728441) (lf 7896071250339426730030) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990887) (lf 1153030364848939078) (lf 1990887) (lf 1990887))) (node (node (lf 9597722763) (lf 3457359) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169894) (lf 7527082313574408159256) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15638012101) (lf 7896161326730020814902) (lf 15638012101) (lf 15638012101)) (node (lf 16040960235) (lf 6125057700878335901710) (lf 16040960235) (lf 16040960235))) (node (node (lf 46731190542357) (lf 702645109250031640) (lf 46731190542357) (lf 46731190542357)) (node (lf 6936804533563976614036) (lf 7822203199355556839452) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135158293) (lf 9372081013107238862932) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298262528114529304756) (lf 9076590800270807924758) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 101165338640532) (lf 963877534184423468) (lf 101165338640532) (lf 101165338640532)) (node (lf 1007677) (lf 918839882200645672) (lf 1007677) (lf 1007677)) (node (lf 2056395) (lf 1130538756467507222) (lf 2056395) (lf 2056395)) (node (lf 9445881521099734106334) (lf 9003074047650059616292) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1335435) (lf 3457327) (lf 9002947957855609290808) (lf 1335435)) (node (lf 11745468587) (lf 17046683715) (lf 11745468587) (lf 11745468587)) (node (lf 1663171) (lf 9371909855430677545006) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 1108015258624950299) (lf 7315693605) (lf 7315693605))) (node (node (lf 95118293049483) (lf 3318163) (lf 95118293049483) (lf 95118293049483)) (node (lf 8781505959783715618958) (lf 7822284261949826400280) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344237589254090412032012) (lf 9371846814931498893376) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127590605) (lf 7305793436785970806798) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 117108525703317) (lf 918823944382414872) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104730989123407855654) (lf 9371765730346996776988) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002017000365523092) (lf 1130512367516958732) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577650871) (lf 6789149506826970382372) (lf 16577650871) (lf 16577650871))) (node (node (lf 14966841495) (lf 12080930868) (lf 14966841495) (lf 14966841495)) (node (lf 1548349) (lf 14362001448) (lf 1548349) (lf 1548349)) (node (lf 15101304989) (lf 1130537657895387172) (lf 15101304989) (lf 15101304989)) (node (lf 17249067201) (lf 8781478932684030279718) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 11074117765) (lf 3309881) (lf 8707800059272789360708) (lf 11074117765)) (node (lf 90673421184014633310388236) (lf 819738698689347608) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8412634141899923931268) (lf 105565196386356) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 6789140486433576091660) (lf 7449944167) (lf 7449944167))) (node (node (lf 1171595) (lf 3482023) (lf 1171595) (lf 1171595)) (node (lf 3691421747) (lf 8265096191712208519192) (lf 3691421747) (lf 3691421747)) (node (lf 5436432455) (lf 9371954901322555981888) (lf 5436432455) (lf 5436432455)) (node (lf 131407344877742) (lf 6789194534027151147028) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10256777027746147745798) (lf 774708756574732316) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9076653869361651925158) (lf 117658213859356) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553951382) (lf 1130512367651176462) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140753999036600) (lf 9445525689442251440164) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 1351843) (lf 1008913531800387648) (lf 1351843) (lf 1351843)) (node (lf 12685058205) (lf 100067101294636) (lf 12685058205) (lf 12685058205)) (node (lf 1843423) (lf 1130511270421233712) (lf 1843423) (lf 1843423)) (node (lf 3482023) (lf 9445831935316424818726) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10134610055) (lf 3293509) (lf 9076861042636729712710) (lf 10134610055)) (node (lf 8707709976289488486540) (lf 94568200896536) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729259987013) (lf 138550545711156) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781959) (lf 9002839847275296391180) (lf 16577781959) (lf 16577781959))) (node (node (lf 114361021612172) (lf 3416479) (lf 114361021612172) (lf 114361021612172)) (node (lf 64325255864357) (lf 954848888546983964) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750395977) (lf 8265096220299510841420) (lf 53331750395977) (lf 53331750395977)) (node (lf 13724904574675183108148) (lf 8560226080294565445652) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7896026202252887867526) (lf 100066497314856) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11511025036863824265240) (lf 900815587817930792) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1549285556453179416) (lf 1130531059751780372) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 114852675792889672121417788) (lf 8560181053094384680996) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8412526040113556504708) (lf 1008918477656555596) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114341567) (lf 9371900847131911159852) (lf 17114341567) (lf 17114341567)) (node (lf 140752589668560) (lf 1130538758749208632) (lf 140752589668560) (lf 140752589668560)) (node (lf 3211543) (lf 7674737344151785357360) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 155659) (lf 3211559) (lf 8707746009480191049784) (lf 155659)) (node (lf 31339370061863) (lf 14362894422) (lf 31339370061863) (lf 31339370061863)) (node (lf 9445602264933595545776) (lf 7527172397661583638574) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1925315) (lf 1130534362313244752) (lf 1925315) (lf 1925315))) (node (node (lf 13624270987) (lf 3408215) (lf 13624270987) (lf 13624270987)) (node (lf 97318524510351) (lf 9297969744653746339864) (lf 97318524510351) (lf 97318524510351)) (node (lf 630859) (lf 8265105215404137693238) (lf 630859) (lf 630859)) (node (lf 16040943787) (lf 7305649321597894688782) (lf 16040943787) (lf 16040943787))) (node (node (lf 83418980732527781374738436) (lf 774708756306296856) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857884217955877012) (lf 9371729701549977747484) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7852433429) (lf 9372081014206750490710) (lf 7852433429) (lf 7852433429)) (node (lf 13798732086116386390102) (lf 7305793441184017317910) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 4093878285) (lf 1144008871808360492) (lf 4093878285) (lf 4093878285)) (node (lf 94905178124558540946620442) (lf 1135012667535654952) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321741) (lf 1130500274499485732) (lf 6510321741) (lf 6510321741)) (node (lf 9408965512754617893054) (lf 9445804912619148918820) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1089541) (lf 3375413) (lf 9003074058645175894072) (lf 1089541)) (node (lf 15772016811) (lf 6346382606463792283672) (lf 15772016811) (lf 15772016811)) (node (lf 97926681115943860034904130) (lf 138550143057966) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906709733) (lf 1130537662861443182) (lf 15906709733) (lf 15906709733))) (node (node (lf 13758472325) (lf 3309923) (lf 13758472325) (lf 13758472325)) (node (lf 35737416622125) (lf 9298023787849274884120) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827939109294114897932) (lf 9298077853035035983936) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135037413930598604) (lf 9076861011850404134926) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 117108525670533) (lf 963853888912908312) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730988573316399126) (lf 9298023790048298139676) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5839151127) (lf 1130534357749841932) (lf 5839151127) (lf 5839151127)) (node (lf 16577896633) (lf 8707610890496253411364) (lf 16577896633) (lf 16577896633))) (node (node (lf 14899724438) (lf 864791194952532022) (lf 14899724438) (lf 14899724438)) (node (lf 8389140541) (lf 17046683688) (lf 8389140541) (lf 8389140541)) (node (lf 16980353229) (lf 1130500274633703462) (lf 16980353229) (lf 16980353229)) (node (lf 141304224555201) (lf 8707745999584586399782) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13221798021) (lf 3473723) (lf 8707908145663846449220) (lf 13221798021)) (node (lf 97318390292621) (lf 963853888912687128) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839069255) (lf 7896107282434980642868) (lf 5839069255) (lf 5839069255)) (node (lf 7449927751) (lf 8707601870102859120652) (lf 7449927751) (lf 7449927751))) (node (node (lf 1433743) (lf 3342709) (lf 1433743) (lf 1433743)) (node (lf 7717969971) (lf 8265105198911463276568) (lf 7717969971) (lf 7717969971)) (node (lf 5436399631) (lf 7896125307828606435400) (lf 5436399631) (lf 5436399631)) (node (lf 7986913395) (lf 8707655917696434176020) (lf 7986913395) (lf 7986913395))) (node (node (lf 100615582834835) (lf 900827138327379996) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653868811560468630) (lf 138548935098396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510272597) (lf 1130533258372415502) (lf 6510272597) (lf 6510272597)) (node (lf 1040507) (lf 8560118002699601379364) (lf 1040507) (lf 1040507))) (node (node (lf 1351717) (lf 1135012670153392192) (lf 1351717) (lf 1351717)) (node (lf 16980091037) (lf 105564659515436) (lf 16980091037) (lf 16980091037)) (node (lf 1843297) (lf 1130533260654116912) (lf 1843297) (lf 1843297)) (node (lf 3195149) (lf 8707691961886615994416) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355901063) (lf 3227975) (lf 9076861048134287851600) (lf 13355901063)) (node (lf 26941189349415) (lf 6715398552731947221016) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436416069) (lf 7822284278442500816950) (lf 5436416069) (lf 5436416069)) (node (lf 1908841) (lf 8560181039900245147660) (lf 1908841) (lf 1908841))) (node (node (lf 5570207763) (lf 3539325) (lf 5570207763) (lf 5570207763)) (node (lf 93091568025198314593337380) (lf 1134992876326158364) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101206733) (lf 8265105227498765598796) (lf 15101206733) (lf 15101206733)) (node (lf 139104664576213) (lf 6493992586751244533782) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1677910037) (lf 112163272884264) (lf 1677910037) (lf 1677910037)) (node (lf 101717107974297) (lf 900818886352863272) (lf 101717107974297) (lf 101717107974297)) (node (lf 761883) (lf 1130538756333289492) (lf 761883) (lf 761883)) (node (lf 9445872513900345131196) (lf 9076689887159191650340) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 30239321546759) (lf 13691805772) (lf 30239321546759) (lf 30239321546759)) (node (lf 1564847) (lf 123156845821996) (lf 1564847) (lf 1564847)) (node (lf 827459) (lf 1130531062973005892) (lf 827459) (lf 827459)) (node (lf 3391773) (lf 9002902917461288992816) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204357) (lf 3326247) (lf 7674737348549831868472) (lf 1204357)) (node (lf 57727649128485) (lf 15033172035) (lf 57727649128485) (lf 57727649128485)) (node (lf 1153027620096901296) (lf 7896125293534955274286) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 8929278100447367282850) (lf 1130533264412213352) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 24740957888517) (lf 3277145) (lf 24740957888517) (lf 24740957888517)) (node (lf 131403384971431) (lf 7527091320773662916632) (lf 131403384971431) (lf 131403384971431)) (node (lf 1053954476615417994) (lf 123157516910646) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792478765) (lf 8781388847497343172622) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 86321931657363) (lf 810737553325326360) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772698647) (lf 98966515908636) (lf 31339772698647) (lf 31339772698647)) (node (lf 117112149942421) (lf 138004682096667) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783987) (lf 7674737329858134196246) (lf 17114783987) (lf 17114783987))) (node (node (lf 85837127663780156267462668) (lf 11678277678) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056381) (lf 1008916274136809512) (lf 2056381) (lf 2056381)) (node (lf 8389369941) (lf 891802894427799588) (lf 8389369941) (lf 8389369941)) (node (lf 70927023611969) (lf 7674638259462424887334) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 2483200005) (lf 3506485) (lf 9445831945212029468728) (lf 2483200005)) (node (lf 59926403964965) (lf 7822122132363240767512) (lf 59926403964965) (lf 59926403964965)) (node (lf 117111747322053) (lf 8264961099116549947444) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443613413) (lf 1153059509691744372) (lf 16443613413) (lf 16443613413))) (node (node (lf 95118293049477) (lf 3260777) (lf 95118293049477) (lf 95118293049477)) (node (lf 1369121227842879528) (lf 109961363914776) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 130306960629957) (lf 116561118134336) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298226494919463764140) (lf 6789140490831622602772) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7822122132367603810436) (lf 1008913529116033048) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105015777091735) (lf 8265042150715703230492) (lf 105015777091735) (lf 105015777091735)) (node (lf 7986667543) (lf 1130485979371716622) (lf 7986667543) (lf 7986667543)) (node (lf 17248985321) (lf 7231916400593078714404) (lf 17248985321) (lf 17248985321))) (node (node (lf 6509797401) (lf 12215148598) (lf 6509797401) (lf 6509797401)) (node (lf 4094009373) (lf 95669054717996) (lf 4094009373) (lf 4094009373)) (node (lf 6510338135) (lf 1130517866820010022) (lf 6510338135) (lf 6510338135)) (node (lf 3187075) (lf 8560226090190170095654) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764852231) (lf 3375425) (lf 9445795923012080205892) (lf 4764852231)) (node (lf 130304007577765) (lf 6420241640352802766872) (lf 130304007577765) (lf 130304007577765)) (node (lf 118210990497927) (lf 8265060178308352278580) (lf 118210990497927) (lf 118210990497927)) (node (lf 6912794663) (lf 6789194529629104635916) (lf 6912794663) (lf 6912794663))) (node (node (lf 14026924173) (lf 3277175) (lf 14026924173) (lf 14026924173)) (node (lf 12282388627) (lf 123155503644696) (lf 12282388627) (lf 12282388627)) (node (lf 7449665551) (lf 8265096218100487585864) (lf 7449665551) (lf 7449665551)) (node (lf 16577880275) (lf 8781478922788425629716) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429659287) (lf 1008913529384468508) (lf 14429659287) (lf 14429659287)) (node (lf 31339772813337) (lf 819749693805658152) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510272537) (lf 1130493676355878932) (lf 6510272537) (lf 6510272537)) (node (lf 2056427) (lf 9445561718239270469668) (lf 2056427) (lf 2056427))) (node (node (lf 88255274414894044227608610) (lf 963880284506996808) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362592303) (lf 109962706092076) (lf 4362592303) (lf 4362592303)) (node (lf 794705) (lf 1153059505128341552) (lf 794705) (lf 794705)) (node (lf 3162383) (lf 9445561724836340236336) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1253509) (lf 3375437) (lf 9076870070726705397868) (lf 1253509)) (node (lf 61026184060967) (lf 7822203197156533583896) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912455614661) (lf 9298023804341949300790) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282128667113555558440) (lf 8781713105571002810380) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 12013707411) (lf 3441023) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740181) (lf 7527046286976412385308) (lf 101716973740181) (lf 101716973740181)) (node (lf 5839167571) (lf 138552156323916) (lf 5839167571) (lf 5839167571)) (node (lf 16980549813) (lf 8781388851895389683734) (lf 16980549813) (lf 16980549813))) (node (node (lf 3825410069) (lf 327715) (lf 3825410069) (lf 3825410069)) (node (lf 12416639129) (lf 12080021544) (lf 12416639129) (lf 12416639129)) (node (lf 1810643) (lf 1130500273559961622) (lf 1810643) (lf 1810643)) (node (lf 2089087) (lf 8781587017975575740452) (lf 2089087) (lf 2089087))) (node (node (lf 88859811084653856798556166) (lf 1008922877850550356) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362543153) (lf 139649520484396) (lf 4362543153) (lf 4362543153)) (node (lf 942187) (lf 1130538759554515012) (lf 942187) (lf 942187)) (node (lf 3522845) (lf 8707908134668730171440) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204359) (lf 3457325) (lf 9002902921859335503928) (lf 1204359)) (node (lf 1400875) (lf 16912769148) (lf 1400875) (lf 1400875)) (node (lf 614467) (lf 7896161322331974303790) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 1153059508886437992) (lf 7047258181) (lf 7047258181))) (node (node (lf 9887797121270128132100) (lf 3391835) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7010555477762724118670) (lf 9297978751853001097240) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535388872717) (lf 7527172407557188288576) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429720636300764741676) (lf 7231916388498450808846) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 117108525670547) (lf 864774695835664408) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424633258023) (lf 7896026204447548293148) (lf 65424633258023) (lf 65424633258023)) (node (lf 1098999269653364932) (lf 1130494775330652172) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17114783959) (lf 8781695096670051434518) (lf 17114783959) (lf 17114783959))) (node (node (lf 120958896808084) (lf 954862087988478004) (lf 120958896808084) (lf 120958896808084)) (node (lf 1466539) (lf 954875276826345512) (lf 1466539) (lf 1466539)) (node (lf 8389369885) (lf 1130517866685792292) (lf 8389369885) (lf 8389369885)) (node (lf 17249067261) (lf 9002803832771928522790) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1220741) (lf 3473719) (lf 8781541999571487998020) (lf 1220741)) (node (lf 59926672416781) (lf 9297861658262689251352) (lf 59926672416781) (lf 59926672416781)) (node (lf 125908377247941) (lf 7527136372163099492404) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547813) (lf 9445372553860781031436) (lf 16443547813) (lf 16443547813))) (node (node (lf 1171471) (lf 3195245) (lf 1171471) (lf 1171471)) (node (lf 12953460911) (lf 112160387203096) (lf 12953460911) (lf 12953460911)) (node (lf 8707800064226900869260) (lf 9298122889031309770816) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203773485231) (lf 8707601874500905631764) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7822230220957885309060) (lf 1134996726496591896) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 100617327796375) (lf 112160655638556) (lf 100617327796375) (lf 100617327796375)) (node (lf 122609976533143) (lf 1130494775464869902) (lf 122609976533143) (lf 122609976533143)) (node (lf 140753999134952) (lf 8707655926492527198244) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 158336117080088) (lf 918839888039215168) (lf 158336117080088) (lf 158336117080088)) (node (lf 12953559213) (lf 98967589650476) (lf 12953559213) (lf 12953559213)) (node (lf 8523604055) (lf 1130537658029604902) (lf 8523604055) (lf 8523604055)) (node (lf 3285391) (lf 9445777892120896274470) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1171591) (lf 3178821) (lf 9445669823322025230406) (lf 1171591)) (node (lf 130303739076749) (lf 7527046284777389129752) (lf 130303739076749) (lf 130303739076749)) (node (lf 1035945575395639430) (lf 9298122882434240004148) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257831) (lf 7305739392490930634764) (lf 15638257831) (lf 15638257831))) (node (node (lf 1450125) (lf 3187075) (lf 1450125) (lf 1450125)) (node (lf 29140480991253) (lf 9372080980121890029592) (lf 29140480991253) (lf 29140480991253)) (node (lf 12322920488879004368910) (lf 123158724870216) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 68727329415221) (lf 8781532965983954173972) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14429642899) (lf 1134996726765027356) (lf 14429642899) (lf 14429642899)) (node (lf 35737953542185) (lf 963864884028997672) (lf 35737953542185) (lf 35737953542185)) (node (lf 5704851481) (lf 882786895388696596) (lf 5704851481) (lf 5704851481)) (node (lf 70926889558077) (lf 8707745998485074772004) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 810742502000967812) (lf 13423370312) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8523341871) (lf 9298077842039919706156) (lf 8523341871) (lf 8523341871)) (node (lf 141302345474257) (lf 1130531062167699512) (lf 141302345474257) (lf 141302345474257)) (node (lf 3195157) (lf 8707746005082144538672) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1138699) (lf 3539277) (lf 1138699) (lf 1138699)) (node (lf 61026049810447) (lf 9297942723055982067736) (lf 61026049810447) (lf 61026049810447)) (node (lf 14027399367) (lf 7822338321638029361206) (lf 14027399367) (lf 14027399367)) (node (lf 15638241481) (lf 6051207674188580175886) (lf 15638241481) (lf 15638241481))) (node (node (lf 945853788350218387) (lf 3211649) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 101716973625493) (lf 9297933718055750565916) (lf 101716973625493) (lf 101716973625493)) (node (lf 8929188018558074372242) (lf 9371909876321398472788) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664461525) (lf 8781397859094644441110) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10268893333) (lf 918828892922937388) (lf 10268893333) (lf 10268893333)) (node (lf 12953526425) (lf 963870381587218472) (lf 12953526425) (lf 12953526425)) (node (lf 1827019) (lf 1130517865746268182) (lf 1827019) (lf 1827019)) (node (lf 115457138711704186097745982) (lf 8707908128071660404772) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 819750800901554310) (lf 14228676692) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 96718788228421268288241712) (lf 9371765740242601426990) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1990885) (lf 1130533262130511942) (lf 1990885) (lf 1990885)) (node (lf 3277089) (lf 9076861030542101807152) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 286725) (lf 3309861) (lf 7305793459875714990136) (lf 286725)) (node (lf 26940786663461) (lf 1008923977362178134) (lf 26940786663461) (lf 26940786663461)) (node (lf 141300197728433) (lf 8265006131814288850990) (lf 141300197728433) (lf 141300197728433)) (node (lf 1892547) (lf 1153059506604736582) (lf 1892547) (lf 1892547))) (node (node (lf 11476770955) (lf 3539279) (lf 11476770955) (lf 11476770955)) (node (lf 91277957880799342247591950) (lf 7896017195049270280216) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 15638077641) (lf 116560447045686) (lf 15638077641) (lf 15638077641)) (node (lf 15906726091) (lf 6493992582353198022670) (lf 15906726091) (lf 15906726091))) (node (node (lf 46732801155093) (lf 878287699444989976) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759972) (lf 7895990175650529263644) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6241820693) (lf 123159664394326) (lf 6241820693) (lf 6241820693)) (node (lf 2023543) (lf 9445525681745670045718) (lf 2023543) (lf 2023543))) (node (node (lf 237595) (lf 11544059948) (lf 237595) (lf 237595)) (node (lf 516147) (lf 954868679756480552) (lf 516147) (lf 516147)) (node (lf 1126021967398977738) (lf 1153059503383511062) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 9445881521099734106302) (lf 9076861023945032040484) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1335443) (lf 3522863) (lf 9445669815625443835960) (lf 1335443)) (node (lf 11611234443) (lf 17047249022) (lf 11611234443) (lf 11611234443)) (node (lf 1728707) (lf 123156980039726) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 1108015258960576620) (lf 7852564549) (lf 7852564549))) (node (node (lf 112710479093899) (lf 3514795) (lf 112710479093899) (lf 112710479093899)) (node (lf 8781505959233624260750) (lf 7896071238244798824472) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827885064449117683724) (lf 7822338327135587500096) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127590573) (lf 8560172033800502018062) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117108257235077) (lf 918817891968114712) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104730989123407855638) (lf 7379562406379015110684) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269653250196) (lf 1130517865075179532) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9372058511608756486326) (lf 7305658340891777351716) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 14966841487) (lf 12080144436) (lf 14966841487) (lf 14966841487)) (node (lf 4362575925) (lf 15033172008) (lf 4362575925) (lf 4362575925)) (node (lf 14832804045) (lf 1130538757407031332) (lf 14832804045) (lf 14832804045)) (node (lf 141304358772929) (lf 9445561719338782097446) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 13221601413) (lf 3359035) (lf 8781587035567761784900) (lf 13221601413)) (node (lf 90673421238059478307651596) (lf 864774695634141208) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8412670170696942895236) (lf 9298023803242437673012) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986815079) (lf 7305649320498383061004) (lf 7986815079) (lf 7986815079))) (node (node (lf 11745222795) (lf 3195253) (lf 11745222795) (lf 11745222795)) (node (lf 3557187603) (lf 116558433779736) (lf 3557187603) (lf 3557187603)) (node (lf 5436432399) (lf 138551351017536) (lf 5436432399) (lf 5436432399)) (node (lf 139654017663150) (lf 7231916391796985692180) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 84023517546404981246148614) (lf 810737553593761820) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925142) (lf 9298122869240100470812) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108003719927611542) (lf 1130517865209397262) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140753864818872) (lf 7231952429390097743908) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 1368227) (lf 12886237248) (lf 1368227) (lf 1368227)) (node (lf 16980091061) (lf 7527136367765052981292) (lf 16980091061) (lf 16980091061)) (node (lf 17114587351) (lf 1130512369932877872) (lf 17114587351) (lf 17114587351)) (node (lf 3514795) (lf 7231952435987167510576) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208351879) (lf 3342661) (lf 9076870049835984470086) (lf 11208351879)) (node (lf 8707709974640019669132) (lf 9297933715856727310360) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436416071) (lf 139650057355316) (lf 5436416071) (lf 5436416071)) (node (lf 16577781927) (lf 9445561705045130936332) (lf 16577781927) (lf 16577781927))) (node (node (lf 1204243) (lf 3441021) (lf 1204243) (lf 1204243)) (node (lf 64325255864341) (lf 963856087935942684) (lf 64325255864341) (lf 64325255864341)) (node (lf 1513262256791060552) (lf 116561923440716) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16980549875) (lf 8781587009179482718228) (lf 16980549875) (lf 16980549875))) (node (node (lf 1253401) (lf 107215269134376) (lf 1253401) (lf 1253401)) (node (lf 11511056563710617518104) (lf 918829986595848232) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1549291054145536024) (lf 1130533258775068692) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 114852565098911132447113276) (lf 8707755005684329529380) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1368103) (lf 1008918479804039244) (lf 1368103) (lf 1368103)) (node (lf 12819292335) (lf 117659287601196) (lf 12819292335) (lf 12819292335)) (node (lf 140752589652176) (lf 1153059505665212472) (lf 140752589652176) (lf 140752589652176)) (node (lf 3277079) (lf 8560181059691454447664) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227943) (lf 8781532985775163473976) (lf 77978150488493595035746308)) (node (lf 57727649128487) (lf 1144031961552699459) (lf 57727649128487) (lf 57727649128487)) (node (lf 1153027620231151800) (lf 7896107279136445759534) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925283) (lf 1130537660848177232) (lf 1925283) (lf 1925283))) (node (node (lf 909820592747806859) (lf 3178841) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 131403519221931) (lf 9371756720948718764056) (lf 131403519221931) (lf 131403519221931)) (node (lf 15772262603) (lf 117659958689846) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 7674584203072756809742) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 83418980840616371656237074) (lf 774702703288090648) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 9002857885867424645268) (lf 7379508363183486566428) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135043605) (lf 138553498501216) (lf 64327135043605) (lf 64327135043605)) (node (lf 13798732086116386258998) (lf 7674728322658879438870) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 6241361933) (lf 864786796906020910) (lf 6241361933) (lf 6241361933)) (node (lf 1564861) (lf 918844280247222312) (lf 1564861) (lf 1564861)) (node (lf 8389402717) (lf 1130504672546062372) (lf 8389402717) (lf 8389402717)) (node (lf 2105473) (lf 9445831934216913190948) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1409392645) (lf 3391797) (lf 9076861034940148318264) (lf 1409392645)) (node (lf 15771984011) (lf 6420169582758764707864) (lf 15771984011) (lf 15771984011)) (node (lf 97926090784102505085681668) (lf 139649654702126) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443580645) (lf 1130538762373087342) (lf 16443580645) (lf 16443580645))) (node (node (lf 11611119757) (lf 3178857) (lf 11611119757) (lf 11611119757)) (node (lf 35737416622121) (lf 9371810764144247308312) (lf 35737416622121) (lf 35737416622121)) (node (lf 130305886871693) (lf 9371864829330008408128) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135037413930598572) (lf 9445795893325266255886) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 117110136348821) (lf 963877532842246168) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107957927) (lf 9371810766343270563868) (lf 101717107957927) (lf 101717107957927)) (node (lf 6376054807) (lf 1130537656284774412) (lf 6376054807) (lf 6376054807)) (node (lf 17249001705) (lf 8781397866791225835556) (lf 17249001705) (lf 17249001705))) (node (node (lf 14899724430) (lf 864791188510081078) (lf 14899724430) (lf 14899724430)) (node (lf 4094074925) (lf 7084333445201925619756) (lf 4094074925) (lf 4094074925)) (node (lf 14832738461) (lf 1130504672680280102) (lf 14832738461) (lf 14832738461)) (node (lf 17248821441) (lf 8560181054193896308774) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1105927) (lf 3506491) (lf 8781695121958818873412) (lf 1105927)) (node (lf 130304007577771) (lf 1008889885857480728) (lf 130304007577771) (lf 130304007577771)) (node (lf 5839052807) (lf 8265042163909842763828) (lf 5839052807) (lf 5839052807)) (node (lf 7449927719) (lf 8781388846397831544844) (lf 7449927719) (lf 7449927719))) (node (node (lf 11745222791) (lf 3162487) (lf 11745222791) (lf 11745222791)) (node (lf 12282405043) (lf 117657945423896) (lf 12282405043) (lf 12282405043)) (node (lf 6376005647) (lf 8265060189303468556360) (lf 6376005647) (lf 6376005647)) (node (lf 16577896691) (lf 9445525680646158417940) (lf 16577896691) (lf 16577896691))) (node (node (lf 118207768879251) (lf 954852741669879836) (lf 118207768879251) (lf 118207768879251)) (node (lf 1515577) (lf 139648446742556) (lf 1515577) (lf 1515577)) (node (lf 5839167561) (lf 1130534357884059662) (lf 5839167561) (lf 5839167561)) (node (lf 2072827) (lf 8707691955289546227748) (lf 2072827) (lf 2072827))) (node (node (lf 29140078370853) (lf 1144019869408149568) (lf 29140078370853) (lf 29140078370853)) (node (lf 9298023808193998979228) (lf 9298023798844391161900) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 794719) (lf 1130534360165761072) (lf 794719) (lf 794719)) (node (lf 3244301) (lf 8781478938181588418608) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13356032135) (lf 3260743) (lf 9445795929609149972560) (lf 13356032135)) (node (lf 26941189349391) (lf 7084333434206809341976) (lf 26941189349391) (lf 26941189349391)) (node (lf 57729796874309) (lf 7896071254737473241142) (lf 57729796874309) (lf 57729796874309)) (node (lf 1621353597059760200) (lf 8707754992490189996044) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 3422740499) (lf 3359103) (lf 3422740499) (lf 3422740499)) (node (lf 93091568025198314593337364) (lf 1144000075715117084) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101206729) (lf 117661435084876) (lf 15101206729) (lf 15101206729)) (node (lf 139104664576181) (lf 7305649325995941199894) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3825410071) (lf 116561319460904) (lf 3825410071) (lf 3825410071)) (node (lf 12416639157) (lf 918833285130780712) (lf 12416639157) (lf 12416639157)) (node (lf 778267) (lf 1153002877058244628) (lf 778267) (lf 778267)) (node (lf 9445872513900345000124) (lf 9445624768634053771300) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 30239724199943) (lf 1144026463994478659) (lf 30239724199943) (lf 30239724199943)) (node (lf 17114325167) (lf 9298167914032467279916) (lf 17114325167) (lf 17114325167)) (node (lf 827427) (lf 1130533261996294212) (lf 827427) (lf 827427)) (node (lf 3440925) (lf 9445624775231123537968) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335429) (lf 3424553) (lf 8560181064089500958776) (lf 1335429)) (node (lf 57728185999397) (lf 15033983072) (lf 57728185999397) (lf 57728185999397)) (node (lf 1597507) (lf 8265060175009817395246) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 1130534363923857512) (lf 1876069) (lf 1876069))) (node (node (lf 42334217805837) (lf 3293529) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403384971407) (lf 7822239225953552613400) (lf 131403384971407) (lf 131403384971407)) (node (lf 1679437) (lf 9298167919530025418806) (lf 1679437) (lf 1679437)) (node (lf 68726792429613) (lf 9002749776382260445198) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 99516071190675) (lf 819744752580083736) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424767508519) (lf 9371756723147742019612) (lf 65424767508519) (lf 65424767508519)) (node (lf 134705007206597) (lf 1130481581190922252) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880279) (lf 8560181045397803286550) (lf 16577880279) (lf 16577880279))) (node (node (lf 103914386137229) (lf 11677491246) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564851) (lf 13422362664) (lf 1564851) (lf 1564851)) (node (lf 6241820701) (lf 1130512369127571492) (lf 6241820701) (lf 6241820701)) (node (lf 70926889394241) (lf 8560081975002093977638) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 4630683653) (lf 3359031) (lf 7674737355146901635140) (lf 4630683653)) (node (lf 59926403964941) (lf 7895909108658213191704) (lf 59926403964941) (lf 59926403964941)) (node (lf 112713432342661) (lf 100067638165556) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676933) (lf 1153059509825962102) (lf 15906676933) (lf 15906676933))) (node (node (lf 112710479093893) (lf 3309929) (lf 112710479093893) (lf 112710479093893)) (node (lf 1369129474381414440) (lf 7822338305145354944536) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 130305886822541) (lf 9371900858127027437632) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135037413527748780) (lf 7305649324896429572116) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 7822230220957885309074) (lf 10939990040) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101717107859607) (lf 109961632350236) (lf 101717107859607) (lf 101717107859607)) (node (lf 47834326425623) (lf 738668406630473742) (lf 47834326425623) (lf 47834326425623)) (node (lf 17248985273) (lf 7305703376888051138596) (lf 17248985273) (lf 17248985273))) (node (node (lf 6510092317) (lf 1135007172595253302) (lf 6510092317) (lf 6510092317)) (node (lf 8389107757) (lf 7084360466799689891884) (lf 8389107757) (lf 8389107757)) (node (lf 794719) (lf 1130531060959739942) (lf 794719) (lf 794719)) (node (lf 3195139) (lf 8707800042780114944038) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617434119) (lf 3408193) (lf 8560226107782356140102) (lf 2617434119)) (node (lf 103915728511117) (lf 6715389545532692463640) (lf 103915728511117) (lf 103915728511117)) (node (lf 963880284776317062) (lf 112162266251316) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040927463) (lf 7305703363693911605260) (lf 16040927463) (lf 16040927463))) (node (node (lf 1450127) (lf 3309943) (lf 1450127) (lf 1450127)) (node (lf 8929043885775664726162) (lf 9371954879332323426328) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12322920488879407054918) (lf 116561655005256) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16577880243) (lf 7305793440084505690132) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615582834823) (lf 10940022812) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953558569) (lf 864785690750451752) (lf 35737953558569) (lf 35737953558569)) (node (lf 5839069209) (lf 1130494775867523092) (lf 5839069209) (lf 5839069209)) (node (lf 2072701) (lf 7305793448880598712356) (lf 2072701) (lf 2072701))) (node (node (lf 88255274378863047984037892) (lf 1008916280780783688) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523358271) (lf 7822338316140471222316) (lf 8523358271) (lf 8523358271)) (node (lf 1056865) (lf 1130511270958104632) (lf 1056865) (lf 1056865)) (node (lf 3211535) (lf 7305793455477668479024) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1646725) (lf 3440973) (lf 9445804952201567518828) (lf 1646725)) (node (lf 34637904994319) (lf 7895990173451506008088) (lf 34637904994319) (lf 34637904994319)) (node (lf 128106595147973) (lf 9371810780636921724982) (lf 128106595147973) (lf 128106595147973)) (node (lf 1621353597059530792) (lf 9076861010750892507148) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 14161191059) (lf 3473791) (lf 14161191059) (lf 14161191059)) (node (lf 134702322573461) (lf 7822194192156302082076) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430150867) (lf 139651667968076) (lf 14430150867) (lf 14430150867)) (node (lf 16443547861) (lf 9076536757075279380502) (lf 16443547861) (lf 16443547861))) (node (node (lf 204821) (lf 1335336) (lf 204821) (lf 204821)) (node (lf 106115288703129) (lf 864791188308672552) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810635) (lf 1130504671606538262) (lf 1810635) (lf 1810635)) (node (lf 70927023792239) (lf 9002947946860493013028) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 88859811120682653817520134) (lf 14227767331) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 70922862534705) (lf 98967723868206) (lf 70922862534705) (lf 70922862534705)) (node (lf 106994141370981130044981282) (lf 1153059506470518852) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178785) (lf 9003056039848619868208) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1335431) (lf 3522861) (lf 9445624779629170049080) (lf 1335431)) (node (lf 3154485291) (lf 16912449603) (lf 3154485291) (lf 3154485291)) (node (lf 680003) (lf 116559910174766) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 1071986461069115419) (lf 7047258149) (lf 7047258149))) (node (node (lf 10537246859) (lf 3473755) (lf 10537246859) (lf 10537246859)) (node (lf 8781505959783715651750) (lf 9371765728147973521432) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928820162573) (lf 7896107289032050409536) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639757) (lf 7305703364793423233038) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 117110136283283) (lf 878307490654584856) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307581975) (lf 8264961085922410414108) (lf 34638307581975) (lf 34638307581975)) (node (lf 990909030104334484) (lf 1130500272888872972) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17114783927) (lf 9076861016248450646038) (lf 17114783927) (lf 17114783927))) (node (node (lf 120958896808076) (lf 963869287243235380) (lf 120958896808076) (lf 120958896808076)) (node (lf 2056371) (lf 13690830888) (lf 2056371) (lf 2056371)) (node (lf 15101305045) (lf 1130531060825522212) (lf 15101305045) (lf 15101305045)) (node (lf 141304359002337) (lf 9076590809066900946982) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1351813) (lf 3178809) (lf 9002902928456405270596) (lf 1351813)) (node (lf 59926403915789) (lf 9371648634557661675544) (lf 59926403915789) (lf 59926403915789)) (node (lf 117111747289221) (lf 7822284277342989189172) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369543845) (lf 7674512144379207122956) (lf 15369543845) (lf 15369543845))) (node (node (lf 3154239499) (lf 3244397) (lf 3154239499) (lf 3154239499)) (node (lf 12953460909) (lf 9298077831044803428376) (lf 12953460909) (lf 12953460909)) (node (lf 8707854109071898132620) (lf 9371909865326282195008) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203773452463) (lf 8781388850795878055956) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1237015) (lf 1144003925751349272) (lf 1237015) (lf 1237015)) (node (lf 135801968418967) (lf 7896161312436369653788) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116066455) (lf 1130500273023090702) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153056760913526968) (lf 8781442902787499622436) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 158336117375000) (lf 954868685058244672) (lf 158336117375000) (lf 158336117375000)) (node (lf 12953559197) (lf 9297969755648862617644) (lf 12953559197) (lf 12953559197)) (node (lf 1040479) (lf 1130538757541249062) (lf 1040479) (lf 1040479)) (node (lf 3293443) (lf 9003074048749571244070) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1237127) (lf 3195205) (lf 8707908146763358076998) (lf 1237127)) (node (lf 6936768500368374268044) (lf 7822194189957278826520) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1646665) (lf 123157382692916) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 8560117989505461846028) (lf 16577847527) (lf 16577847527))) (node (node (lf 1712269) (lf 3219847) (lf 1712269) (lf 1712269)) (node (lf 64324987412517) (lf 774704900767809564) (lf 64324987412517) (lf 64324987412517)) (node (lf 1712209) (lf 138551887888456) (lf 1712209) (lf 1712209)) (node (lf 68727329300533) (lf 7674737328758622568468) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12282159239) (lf 1144003926019784732) (lf 12282159239) (lf 12282159239)) (node (lf 35737953542169) (lf 11543085096) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510157849) (lf 1130511268542185492) (lf 6510157849) (lf 6510157849)) (node (lf 114852675792889672658419804) (lf 8781532974780047196196) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1026919682631049378) (lf 1144024264971190339) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12953575607) (lf 7896161321232462676012) (lf 12953575607) (lf 12953575607)) (node (lf 1153045214564942032) (lf 1130533261190987832) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3277077) (lf 8781532981377116962864) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1006739467) (lf 3359055) (lf 1006739467) (lf 1006739467)) (node (lf 34637770711055) (lf 9371729699350954491928) (lf 34637770711055) (lf 34637770711055)) (node (lf 15638012103) (lf 7896125297933001785398) (lf 15638012103) (lf 15638012103)) (node (lf 128108541542600) (lf 6124994650483552600078) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1220629) (lf 3244417) (lf 1220629) (lf 1220629)) (node (lf 134702591025317) (lf 9371720694350722990108) (lf 134702591025317) (lf 134702591025317)) (node (lf 1744981) (lf 123159530176596) (lf 1744981) (lf 1744981)) (node (lf 139104664461493) (lf 6789194535126662774806) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 101715094462613) (lf 954857684640227372) (lf 101715094462613) (lf 101715094462613)) (node (lf 864792845495992472) (lf 1008906378532012072) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056415) (lf 1130531059885998102) (lf 2056415) (lf 2056415)) (node (lf 115457101795695841518534718) (lf 8781695104366632828964) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1035927981531652258) (lf 1135023665269669972) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 106115691389105) (lf 7379562416274619760686) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876163) (lf 1130534361642156102) (lf 1876163) (lf 1876163)) (node (lf 3178789) (lf 9445795912016963928112) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p32833 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14c422851ed852644a28f5c3f123d3172c0d651e786421cc47bc42578c960c548dc915723b5093612b824d0745479686a886aa3c70c0409c51e1914a204a8efc87123af475c33751dd8afa12e28edc6190ce9476632f87270c161b2a8ebc8a5116d47568a688aea3a713547ba51d186763de28e7c27503e9454e20c86270a1210ca2a4c42308f2454a2a3c5470af615228e6c06f21e9472e27b8544a3931b3c31d8614a38f142c21951c1a37a47040a3508b8842422a8e2c3212371470e20d8451028a47068d6886ea37f14cc55951bd8ca214e4228434b8cca018c22d434986920e5c1a551bb80a205128a2c1c1228946e60e191b0a36f1dd413586c6a36b030c40791b391a61f628d8c64b00ae07da8d7c811235b230c3f3430f80d21162185c30f07220c2a8d5c59f235317042f050d380de434a623c1550b921512468c5f70e1a22ac46f88d0976f2efc62383b7176d2efe1d683a707522efa8d3c5790ae60fac3c4512d8e3e44b28d2c1c5008a07728d1c36106a60d7454851a181e604ca8cfc59f0bc11ade01180a721291ace35b85fb0d6546762d084c2a33723a440ec8c5103946660cd80f32129207e42d881ea32f192433a51958e523dea8c9c7290a41464610f828883cb18fc0f245158a2a161a8c7c38f231b17140d7420587d20fb4102518b87ce0d0a8c4c7510d8d4216144874d2109075e0e08031047e075a8c3c0f3027142868508586a2f304748bc51858cce08128c1c7af0bc9179e210859f0b4211222f2c5e70ae617928c0c8fb22ff0e3442d8850a2fb0c9c8bdc8f51077236c41d51798b5606728bbc5c50bc145d6435917391be231a8b8c2f5026545be0e48227005545b618b81f6a2d70f84205516984d61b128b3c01f0c29459620d805b08a1201640288c9918623228b1c04b026945860e386630c29457e331806104014576459882b91a620aa8adc67322b307d48abc6c9115d20a646e8828a2ab378c1718d6a9117239c46d888aa2a7010422346d58c2a1d4c36a8586a2a30f541fe514f875a1d82218c4190861453646e8868a2970c5c5bc51498382075a3b0c74b0ec11d7e3a5875e8da31d4c3685147883218742378430946b062c51a46d18da2161a8a2c2e30c3e00d40ec51438c3a11c433a47018e021dba8a0c0f3026944fe246858d094944ee2e583f10f1542361f4908c8dfb169c21a84ba8ddb1bf437686148ad70edc34c8764895b170c89d44a7894e15ac256513d8e9e16a43798772a2771d443d3913987ca1e2a89bccc11a221e4c68747718b5a1dc209ec74f0ede1dc436786350c2904de09b8015027944d60068005093a026a20ac1c5007e18f417f81e2882710541c784128f73012c22147b7801e1ee43db51338d161252881c06d22651b663a887150f1215ec36c42b9857242b2005c00b0002440a899c4230a7e199422e51318c3e075a897c1c7066e080a896c3eb0f0d145e28985170b0d44ae32e8202a253071c32e82008f7b191433b47b5907e210c3da87bd119e22d4893c7110bd619d2882c00b00024412892c5a7097d448e37d8742a243108c23d865b08b5447e0258138a23b237445751158f7a22542b240098012000488a8364a23703cc0b2478d8ea21e3288cc8c31085445e27b8586a22b04443ee8840896b18dc25a8448a227444433a50c78012000486347dd91be1f723e0c7c11195444640088b0a21f18fc0268444a21b229443250c78222431c2b2480191be2002885c47b1013196c87d47c38f862022884c899021a1f863e187e0a20f023c01551058c3a19d48618432a20715948648432a203230c44a50ff8b0e0e540d050fd8846115a87dc42308b143d621190f4a11318e43584885a112221287cc87f11c143de3a882050cc6199c3c650f58cd21162879c667040543c627485e0a1df04b408e802a824f0464093802aa0f716ac83d50ed8b4e147a875d0cf145543a6211845ca1cf108c334845ca1cb071c3348204a1c70efc2084cc38f461e943ce8cc2a1c321843e7c8d30f9d437e1e08410a1bb16ac092852690ff23c443f50db90c6436646187de917f234c45f50c7a18e1f7247fc8d311fd435e3a78770a1ab237c42f50d38cd2080a868c8bf11a621823e2c7c51109206e472881a910720ec46d8882a19f16bc866c3bf033d432e43288a5100d432642f90c791be224205cc5af01711fbe41888db0fdd43062d890c08f0f1d443c350c58cea430e42f88df116143061e6819ea17f42cc85ec6850d5d42ee41888db11cd42e632f86c0a16f089414f50b58c0a182c36050b38bf217ec36050b1826210fc29350af91de2382856c3bd081542ae1bb907ea15307240e583a2a14f089413250a58e9e0f2c3558772a11f1d2c847509187a642423f6c8e50fd9428e84c83fca14303ec0d6482f91ca20ba84fc425084e161a84ec2cf213708941e183a2a133238c42b5097878a048c0ce5095833e066c1e28138a1270a241c58326a1230b14193508f8b3a1d8a846c1530359422e31d84468d93237440546c78d8e180c364485991f60ff43e4c7c910b1209e3e4882691531ed445485f6a10b42143be5089918a23da843c289210b23dc412c8c5104920864788820a10703cc015508189ee1482471c8e511c523be47888eea0ff0eec205507d8786098205cc0b90fe70f240cf47c78f8e1fca83dc1250339) (ReplayFast.packedGroup 6 0x483646187e7241a4932911ceb91e9621147bc90eb80c243ca861c0372286430c8e34845809e11ac29891ef10d621c443488df114a23743e688b7108a223c2b284ff0a1a142c7bb8f590c7610840208449092e43ac79c80dd01ae3924747802f031601fc04d50eb89fe013c10c83f524460da4523810b21d5482e0a3871124161fa293ac21122da49ce8ab8674a1e7071c1a090f2a383106c8e04205838e08140d446b78b5e1ada8ffc1c723fd471e20c861d238d49c62988b92a4cb013c12c84b724ca1ac2937c321224d49b61f883a2a4d7186c92ccf790e5a3dda6cec41b24b100266ce84ff00120b9c28b8f76a4d31b442c380fb09f9146603790e68a2b146428a5267809e19d48ed861b1ee63ddc8e492658d0a1ef47ba5263883210ca930c1c303ed48960e1864b2449093e344824ea447011c911518580d6071c1a09184a44710840278649232e476c30b92231ee5449e32581c303ee205442988b911b2449a92fc7b523f1495e0e39256a4bb1cdc7bd525b8f7a22d4461884323f149662998450a39f070c8e75257866e434a92ac0890b0d494e30e86450ce5494630d9196a3ff199c8ff524f8d0e161a926c0e902da051a423c183108d482622f90faa3a7108c036853f08b53dc62d38520940b196c895404f940a3dc432d804f08be44ae211806308b1323632b867e940b3d8c502805d1d1e3dc48e9924d1ec522f646f88bc940b3d8c027845f1ee2482439d87331ef63de423185311eb2010403d818106ea3bc42a385e50bae3234502832122563ca2904cf63009e117c7b884631eb218c490480d71d1e19fc8e9c65723a548267b8804f08c63d6422f80411e963ce4926865d0cb23ca47bc807b00b6083418b916d02ce4822926cf71009e118c7ac845f2491492e0bd8366a49318c433f52478c4e143c37247d591ba1f5290bc23d0c46128490d482990520ad2904c80b11ba20fc8fc4847807a01ea006c00d0285149e47888470719013e29380630a4e013c7b88f63242e017c0308ef11e52195439987391ef23ddc29991ef0d9a0c84904524582e2470a538d21f14e14906074816d0a1600dc088523d8282114290fc3ed0351485e7b1841b009e3d2c02f80611de23ca418a865502e64902305c60b0d89470629c8319238147d618a91f4912f106444b45279ee2149c559c4230cb611fc22c4a83838e434a4eac72506911b8e0be807a8a4f3dc47b185270e761ccc39c8f7b1ef23ddc32885310d9a2754778818123e63ca402d91ef10d621c443488df114a237442f88c711ae223c3868a8300f612147ac86270a121b8c3c88560950700b402091531eb12756328841b00b246f443888a511ae1c4418883211e52071c89545279ec63d2c90b8a830cf612147ac8ab31e5205ec7ac89d51e96487c7a5872f0e563dec7bb85090bca0fe42eb85691552224420988df01ba217c724803322a5148e29185750a4d2ace7a5817b038e080c1a08f790a621944188820113aa106c44b8eb901e600f491e845100aa3a3c063893b0055225e28580370aca224444b88df114a217c46b84330bd61c42541cf63242e27547a58ab31e5201ec01e8eb902f22a0c395921fa48a3de2627c05b243d2ace7b181c70cba080c03d8341008200f47bc8f591d7214c4285817915622acc27b851f0ae615024eacf4b02ce05f44ea8f29248a3de403c8c4ea48b195402d8531062e48f48f74c4f9d723d2c397872b1ef617947bb830b0bae0b9c62749d582ce106c0e3865d040608041888341029a05647bc86510a6248f422880551d1e01e44ea8075247f031c015523d90e221a445288dd11ae223c388828d0d9a491a90bcf4b1ec6106c778805902e614cc90b8f290caa0c5491f5217a48a3d8c77892170a663d2c0b9867b038e080c91e8acea48f3ddc39a8f7aa48b01e490b524381d2142c0a385650fd2214c44c52179de23d2c0b78ef11ec6485c7948f4b062a195402c841b248314cc91fc45110de230c3f38148a42f3bc47b181c70cba080c90b923d237d2a0e75c8f4b1eee0c2c1738a82a42f19740e382031ec648f4778853313aa19740e3820304020f9c7a58075030a06a490b80c71e7200ac1fa80f5193e0d1c3978412a47b1c942a3523b82ee3ae28e8c5290a6247440b25239806603a4285818b0219470e02a841b0a6611448e1886d001a234c3ec80c2a46f10842235235a3c211428fbc0d723ed48ce2d5819aa46317ec362522f8b0215f42a0522d877e0662414c829101548ae01b850b01d210cc0a3922990ba489e46e87e28bdf17bc2f49225862a07da911c4b70891484e2108047242548862f685eb0bd214e48de8319241321c4904871085eb0bec17a83a2a43f47bc8f0916d838645b2389c317062a1c4c7bc521d90be142c46f88910ad1486e340869ca4330c0409b5217852244a290ac41b064246f48fa91e1a3c221c2909c4b708890a362eb8566849f0a34127808b0461484638a8614a41f1c44906c311040511de23b867ea417214c46c48ab91be22ac2fb5209914a235a903c1c704051f063e08864919f237446752058e4a1172901c0870055480601180baa2db194c8b651ff8672080a8fec6850d8947ee0bf911aa3f30fd41b347138a7e3bc209dc19702751c3e38985f30e1d47de26a8e8ea3eb070c32a81f6a3e7197489751f185363dd28f7c41b0ca2)) (q (ReplayFast.packedGroup 6 0x4474031804f108e01ec75c80411eb2466620c861d08e248aa8afcef11e52015c101804f1e9622e4108831508be46e440888c30fce05cc0a4911d884644727b9c70d1ee922e677882030846013c7a581731ee63ca40e1864b04220c548d8881510a6226445c91430cea3d6430b84790a9213fc2b2911d8a5214d41a58f789ee7080c031866921f6013c88e81c7040619a4031820105263dd432290d306223bc47a5817308f23d6430e8f731ef214d40a487e7118622d43374f73838e080c33480631ee6434a88ec04f1e963ce410c82030cd2071c778817321a60c4488e8f790c8e14d492f511d80c63dce211920490db013c10c925a90d300dc8e347d9841e488a386c66121f512de32392732389080e101923b23863bc4027820302ce00f4079870d0c2e186c30c861d1eee3dcc7ac851b084204d422484b5096e4252386d1c31de203cc01e805f22be013c7b1846b0e1a080c0b38649083619b4485821100f63d2c24491f701ba035c8e88f751c923a3c228807f10e221a443688a511ba234c46b888f0fb2447427f85610bae030c7bd81e90dd61cc43878f78a23b10840798139026a0dbc8cc81650aea15cc2d785410e3a42cc224490b8c92242c88e9196a38705c4101515f840648ec386804f1e72083c8af8ef100be3d8c324846b0406059c079890b11ba22bc93b515f809e3d8c235870d040605cc8af921524d63d2a8e0c6372425457e0e186490836465c45788dd101621a491e81f6a13b0f9c84e4a43914e213a386cf290406479c75c870d24a117ae8ed8f79009e17ac7bd873714851c360308847009e19b42448421007a05c48e18ef08bd701840e3804f0e1a19bc7ba85eb0cc6483a14cc061038e457c331829505324702928c203246b05ec7a5522584660262910c2d90271479e0bb8202a3b701848ff519590a62052375c26b0eea1aec223c6c71ee9080e223804f1ec6192420d846b0dd6060c0be8f4b1de214cc2288871114a204c1018f2910870844912420380c2071c0278f630c92106c23584470dd605f4778853308a221bc46187e71086199c10183110291210e0278f6308d6111c375817d1de214cc324841b08a221bc46187e703063d2c7bc831902911bae375804f1ec611ac324841b10864654778853308a221a443788dd1186223c3f385670bae05248f38f7aa32b210c375804f1ec611ac223803d0c92106c02f80f323a211444388869114a237445b888f0aca159c27f914102720c041b78f7723f649442e4820f1e72175c06e8f7b212a1cc42ba854090871bac0278f6308d6192420d8f4b0422210c7788533246a4892421cf4b1ec6013c23586eb0422111c01e864900be03cc4218f39121623744579143232e49448ed8f590c2e3ddc7b9842124ca146c25a90952281242e0e1841b101621a48ca81f69087111c079805f1e963d8c027846b0dd608446278f79007a192420d866d22b23dd403d89091216197c244884324cd465622883110a520592375cf2900c2013c7b1846b0c921bac8ff8f790a6247bc43888a5116e235c337806123fe3de402785eb0c361c447bb83112329470e0e3833701e647ec0fe802b0b9203143dec3ed035d1bae03081c7009e3d8c23584470c92106c7a592591de214cc228886f11861f9c3758f3901ae3a3c8e1826b02920c440fe46eb809e192420d846b0a66114443888a5116e071c10c86eb0f7a450c8cb80291eea3d64910866324ce3de292ccf4b00c200f47b1804f0cda03cc92c8871114a22dc3758f3900f643cc244874301ba108431d851b228211242d790948dd7013c23586490432450c8cb925123b61ef47ac86171eee3dcc7ba84210a361a1488f86eb22c14966030804f08d6192420d845123de14a47bc834102c947e6073802aa383080c19783a2908722bc45a88dd118621a442184510a52059418891f8a2b3083c0e187bd04ea4562562c18b0135111e8e08f29088e3ae47b192591de206045625259809e11ac324841b0a661144434886f11ba230c44787e70aca4934286832124b12b167b191c11e52111c75c92791ef21cc43968f7b1eee143493d8f3901ba179472485d703162b149198a38a4f7013c235864924ee22d446188950bae15a293cc04f08d614c48f7886911ba223c2b2850d1eee0a3639b828d1ef549de1078676a4170c84905525d81ae3a3a911c1c304ea456a906c41b006e143c21991d7a3ae21928e0c4471d72013c7b1864900c247fc7bc846b0a6247bc438886910de229446e88c3116e235c44787e70aca14347bb919506220cdc9268ef0a32b01848ff8f79038e013c10186631eea4974386c7770cde17ac3864a439eee211630d866e888f3d8c5218f29108a013c7a5821108d63ae42238f7706160b9c03c8b6c888f013c324846b042219dc02786491d7211ac10890c31eb218ec0208421189e3de445a88c3112a01e48ca844694873d8c0278f4b08d63ae4324841b038e01845218ef101d214cc8e084511ef221bc333920c948701847b18845009e11ac75c90f31ef214c48f7886911ba223c2b284ff0a1a142c7bb8f590c7610840208079088d2116027846b1e9621147948211189e3de452187291ef617942eb8a4e94873d2c75c8f7706160b9c521519589fe15a42eb9194908b013c7a5846b1d72192420d81c700c221147bc866724463bc4299845110de) (ReplayFast.packedGroup 6 0x19243da924a810700247b1820300aa3a3c1ff80770106016c79481c70102017c2198457066e3d2c0ba8eb901e60314066802b0c0e080222bc1c7089f03340fe4433889e29321ffc08300123d8c10180551d1e020402f804f00f60344020803d1c923d6475c818b08ca2b84524923303322e441e2810716d90a3627b8540810700247b1820300aa3a3c040804f03023d2c04182190519020e03c804f00123d8c101805b1e5202040be8eb90c9211ac8618f59008210840e380551d1e017c041814f02b200ac06381fc86cf052c0154083889e2e4a004c0090102020c92b92348107013c7948367041e3ce492e8f29009e0d9c1078f3904223d2c04184791eb2117c004816700a605dc75c83ff01ba07a4724807f006610cc06187d510b90d9e027808308f23d6422f8f290c96070c00481672186450c75c88b1115e237c46e885f10160d9c7a58433000200cc0fa8e4901ba3ce413980d11d1d0d9e0bd800881070024040805f02f63d2c423923a8013020c040805f21ea020c00487d71e9509a6020807a80130204041805f009e3ca432582110e120d9c79480830846020402f84570e26013c1088269010205f475c80830846017c22b814f08b217e4304853d00821524222802b092200221b3cf290106108c040805f08ae1c4c027821108b219847ba85f90a52440c7bc864b22da449c40a880b08e2214c46e8f591132236441f85490e221c3c1b384ff0d9a1dd43bb83f30ac63ddc7bd85cd05211f5e040818100be013c03d8847008200ec75c8f591c92142c238818b156248cc518470980f6010401e8f591d72117623890c284d33d64238826885231bcc3d8408381063ca4334808100be108c0e3845d02c6434a041c04f0c96020c23c8f590c3a117c040826922063de4148803d01e60ffc0298e8f0e1214a400584ff0a1204e47bb82d906023d2c10887b506c91c2604080f3007a108c02f845d0c12111e062802a87ff02048818f7904d2013c32581c30c3a07dc93a820f1e963ce406b80dd1d1e392403f803307fe14a42198865114a204c46b81f90e1e09ac1408775088d10ce04080f3007a013c30e841908650ffe027864b0386108c040805f08ba19847ba8281236a07e2148c04f0c9611e47ac861d08be1f7c75c41f78c96070c93981f681070c440418a831e51020e23c8f5908be0204027864b22063de418b8f4b04d2020c0f69105218613fc2848eb91eee00f407991e28107117c23c8f59009e02048818f7904d20c5c7a5864b0622187402f82910fd23ae401e80f323f614a429e83ff0cea22d446188950aca13fc284808287ff0c4474783171e96013c30e820f03d23ce406e81af1c920ffc1f683f100fe0dfc53f80c305b20c0438487d71eee237c28488c70dc91fa622f84791eb2013c32587e78c3a1f7e8eb88688523117c23c8f59009e0204134864b03861874211805f05223ae401e80f323f6035c2298f39041e456433a8f75116222bc46f88dd10be202c3ef81f5005609ac30786c4852322dc027428d81ae3ce2134c04f0c9602040be81811d723d2c10890c281033bc41468f4b02de02040308ef104d201647b1866921f61f9c778826900b23d8c22f808100a23a3c33482911e720a347a58061038e21b48f88200852301840e3829104011f9e778826900b23d8c0408311150509a6146808100c2080c45c86692411098e131839304d117ae3928742851b3bc40b8804f1de217ac040806100b23d8c33491db1ef214d432390fb08be11e47ac861d001619bc28488b51eee230c44a828c8bd73bc40b88ef10102476c7bc8535038e080c869831110a2013c8dc845f0c8e05243f387e91186214c45a88d90bd5214604081c70406434c18880610cd2476c7bc8ef10a6a013c0c18eb923323d64375c47921f5020677881711de23ca48af80570406013c32581c31ee6117c23c8f590c3a02043758f39041e49cc8d846eb81023bc47948057009e192c0e188511ef214d40a487e70fd2230c429881111b207e4375870e81033bc4794915f01023a3c027805704063dcc23c8f590c3a117c32581c306423de44288f39041e09cc8ad48519de23ca48af805704063dcc23c8f5908be037439687311c923ddc7bd80330a12175c3f1d153219215a2040c04f00ae080c7b984791eb2187422f80630846192c06b8f39041e1f647ba80810cc211747bc852924dd020602b8203009e3dcc23c8f590c3a117c32580632376020475c803d01ae3ce410784230cca11743398529116222bc46f88dd10be1f8c3ef8145121247e23efc03d009e187420c8023010a392401984338866454c27f8083a3c63dda040c05704063dcc23c8f590832117c02781c31b363664074850b10d200dc42e885f10c6237446f88c30f661f8c44887df001e490408691c31d1e020c040814307620c6c18f838d10a2216c45185650ad214bc29685910ae1470e02b82031ee611e47ac804f08be22de4348865114a22dc30e864b01ae3ce41078672a37701e47b9511d80c643a2521c571071a290c4504f7380ae080c031804f223a470c0c18eb91ee63ce410791d1235f015c0e1924d235e46c27b9d1c303063ae492e80e900ae080c88e806323761f9c461881123a2015c1018063009e192c0e181f905023dca8e1c0570406018c8e191d186423de48e3c66521f5470e02b91b98406))) (q (q (ReplayFast.packedGroup 6 0x2cd646e80eb1ed2060c59a8f798b8a06aa667ce4703163ada59ac009116e01042668e470baa2cd4778819b0b5e333a59ace470baa3adc0c58b349ed3002446e8f6900c2039446b8f2a9ed3010407581850a36002446e88b7099a3bbc7b28f491e4e3dac02883150422186c0fb4f2b89a213347b4451b8a36422a46ec06321f9236e03188a6916f237403188b70c62323446d80089d7306a40d58397073215f407e91069c83172c0d848dd916e229c72048b78012237403188b699ab13347b24b318922023a462cd970b0d064e18a83171ded06463df881281d73de44628015032203ac01e803b0326002213fc62d0cfd064e02f816507d2229c0d785c519a9064602f80eb114e231402088c7001103b67938f49041a3cda075c8c500760104016801500be00247958f771ef205941f480eb21d60cdc0768e911d1a38e47458e890c92237c79c88d721aa3a1c45882191e9503b626684d11eca391c7ab8f6d1e923da479c864711ae435475c88b10ced03ae01e803b008200b400480eb1c723a2c73d849d035e15cc2be818b033612ec59840eb899a131c2678f651b2636547238f571d6e3c9c03f84191e72070c029885d10c21ecc3ea87cf01da03ac89a80c30326064413d827f1485423e75c8f489ef73d94793820f1e6d3de603a88c49e57017c7954f7780be43f27bad1571e953cae87e8f2b1eca11bc7ab4f6388e611b47ad48c580be43f446280091ec601ea7b9cf651d1a3c9c79b864b1eb21b2445786731e9618647ab91c11ecd3d8e0c08e89099a3d227acc05304e6192c0fa4f4b8c3a19ca79cc49d228d1b3e3a386cf0e893cae23484611eb53bc624b849d093e3d5c7b38ca18c6e1112462c05f001243f472088c51de232842f288db1e53195c33f87a32165328687e8ca1099a3a1c2ea8b9519b208342988e8521d63a62650c34f1e6e3a341fa84d10baa32847b484130cae19fc3d290b29de3002475d84cd1d0e3a4410c8b969d772e5c75ccf371d1f08647b248d38baa2e52462c05f21fa01ec0be8e41001203744628cd50bca239439a87a311a6237c725d0b31919234e1a7830b1d6e391c4698f6a99ab392c46f84cd191a39ec318862f0baa3a2c291850b19a9392e7468eb71c8e13442ea818b1ed22cd464692330c5e33542868f6a918b43f400488c511ae236a462c0091d1e23142668e851d2238e473d82110316392a462ce8f118a48cc0cd85af088613347428e911cf63a2c32a8eb184221172747cf271eca3adc72382110baa062c5ca8e4b91ca2b82720ce410011392632e92489c8322dc4638631191a236a6cdc09f005536660798165161f0fa48c64ab18f5e104a518c49d00661874862914691e31e8c2f248e58b4a066a46dc8db11bf13342658e9491bb43f445b800891b73a342688f6891b3236479d820d1e55236610882191e45235e14988d58cc60802469c18b05ce2c3a463c46d08ce3d5a462c5d5116e2e5459a88c504223aec0c58e4a918b3ac40c58e409187186433848bba1b2003a45cca3b036e2aaa45bc47308ce3d92456c66908b5229e32d845a914b427c93448a382da490a22bc06b08ad1f6632587d89143192c8ac489f8c9649d244ec1772471095e10882569137071c87b4081884202022f7c0570bdd226621091c8912b106c8de488980b647d243dc0f522e121e60e091308ad71d2c2b547018e9e1c02438c4e3227d21b62d390b08ecf1d2c3b341d5838207520e9c1c103a507660e081d8832b061c0ca442d883210b2217c419085d21a61a8909083f3070c0fc4451883611420fac1c303e907ce0e181f28ef31d343bc477f8e9a1dfa3bdc74d0ef51d8e3a587628ecb1d2c3b2477d8e9a1df242dc47110d11fd642d87f49093229c4244865914e21ea3dfc8a50f7d217e45288708fa722943e94853918a21e2418c8db1061205e46d8816902b239440a47bb91ca1eea425c8f1109520de478883690a3230c46a47fd91861ff2427c8d311111fee46987fa8f9b237c3e647b391ba1eca341c8bb0d0517de45685f68ae3228c2b8484d913e15c2425c89b0ae121264508570902b22742b8438d909e0e32405c84b07191fa6426838c8f7721241c6400f8f76003a3d9c7b3001d1efe3df800e8c4b16948bb434b88460d2a187c423061d07960e281e483af18940eb47d7884a44ca3b8c74f0ee11ee610b91448f6b10843dc42b987c20ae23c5c751227112d621084b48f1301ac8974231839208c23c2c7510f091dce3a887888edf1d443c54201838e08020ffc1c703fd1256212849483c707140f141df838a077a0f0c1c503c107f60e381fc88871084221444988421122347c7550d1d1db63a7876e8ed71d3c3b647138e9e1daa22dc42308b50b5e0e582d689fb109c27e41dd838a0772384c74f0ee5158e1dc908e888b108422244418842110229ec66523a5116603591f2849f0724127444f8ea244ea219c06f21c90ffe210910e840716b4852408380aa016c742408189661112027c39d07320d12004c04f0102017c0048f630406015402d8e8f1e52071c04180d71e7208641ff408380123d8c101805b1e52071c02a8e8f0102017c04183ff9e960cdc227408380123d8c101805b1e52071c02a8e8f0102017c0418311089d020e04080091ec6080c02a8e8f01ae3ce41fa805b1e52020c29483ff08be017c8798f79009e) (ReplayFast.packedGroup 6 0xc7e7a48eef1eda0d24879422f80123664079816507d206bc2b9857d0b9612ec4f389e500563cac33d808f045e1b02147d1530e563daa075ce4700663adc667850b01364384217400f81d600b4244800f1d0a3a4474690a5010600b422f80090baa0a3c73e81710a66422a18dd10110dd0a3e02f80090baa0104210802d08be237c18d8e890302037471c831f02ee39ec07991fb066a0cec0d78e990afa172c8f7828f229a3d7c749431f863e3a648f785311ee50c7e19d91fb02ca1cb473d80e71d2e00bc0c5850d1de50c6e02f80090baa00b4108817b00f203745278e391b3239ec472818b1455003e075800921ea00b4075848900124294451800f19a9050e30c91de801f1f7c0298041005a117c00484d1098e133c2668d931b2a365c2ea8a931dde05c406e8e47001e050c45a8ebf21a63de4566414382e246b43fe9101037a159c2b48189031a063c86985350a5a13fc43d8137102a15c409a82fb11e6039c0a1831f06361cc48bf877f0bca08749368ad6801f3adc0748eb700a6070c7238ccf00fe00bc0de89050ffa003a549c4cd0baa3cac020842100be03747238ebd01e647ec1f481af0afa172c1478f67093e1864549428f8d0a1b1c360828f0c12441a75ec4cd1c8e01fc2ea8ccf1d6e05dc01781bd0ff21fec3e68893013615a424b849f1d793d7e4578e4e9d7b13fc22486370c763af42868f849deb0e4c0cf4ebf8e5a21147b548a381d6002466a80eb0fbe228a727c6190cdd228e00484cd1e920844421c17b14a11f7e03c802c81d7002403180eb14e23a12075c02d08f2117c00480eb1d223a2c325861d01ba38e48eb8f388f330cc40b2414980ae210a075c799005a11e4031845f001203ac45180dd0fbe292402984d121d219943308ef51f16393c0b883210a6a3ce491481488fbf018c06e84230fbe00f48fd80f3066a06bc874857b0ae615f4304802b011e0e4c0cf91a122820c0428e47df80c6134452490e90c96187433087df1d7d34e6458866e926717540bb8d38914700b4031845f001206040c1805309a243a433286611d7e3bd47c583210a6a228a482c90511ca24ca779d1090ad103ae016847900c603ac0044d39a43a216a69bcef302e2227e2ea90f68f3300b423c806308be00243aec05309a2292487486650cc23e2c7af889f1ea112de028864b0cf23cd430e9143096e07dc45a8f4322021cb47a085090e623d142e98569028215823adcf751eb11a0e18884511d2a106c69b8d3923de14ac74c91d90e5a1dd43c08e971d36186c2e987990eb21d743ad8849071a1a0c16688aaa23719e488d8f348cf319e47ac511b8c96014c30e914308ba07dc45783110d923d6477691fb1d6543ce0b983190a6a2a627bfc3f11e5f172c0d74b358622446a538c4d121d2198479746798d9219e2524c4d121d219847bf48b78c3a07da0b5d0d51162450a075c4d121d219847af402d966a29c4030807b007603940168009166a22dc538806101d639f44568e8d00f60104745803b1c7200f473d816b1d2247b446f416b80b243cc29c8e9923fe3a2446f816b11ae292410c8e86805b29c40308b35005a01ec01d88ad224e0022016ca7100c222b459a800900f600b4020803b007a13347b28f571c8e3ce424e807f10c21f3c667809aa25f186c33a4f3980663ce2792c4cd001129c653880eb1cfa22dc59a88dd1d1a05c48df8e7c94e32cd446e88b701d600242668eef1e4e3c940b88a709527139c42788b30cdd29c653881a903d20fa45494f259e4a44ba898c5351e8544be5248b9302822de2893c0e523da3caa887c041220b18c422250f79ef2293a87ac4cd1e4d429632586551ec94246030807a9e9b06a41f483ed03f93aee1df819c99b30f8c0d44b3591ba2cd474680eb1cfa14cc75d88b70012175466c85e51e52237a778c03722a52cd675d80eb1de22cd407588b711ba037475d80091e9a133439990909e9b002426685d501da3de45ca4ebb91ba22dc0b380eb00123aec73e90a51d213aee7a688dd116e2cd4075800901ba3aec8ed84cd21213bde2988ef6a1233bbc2ea90d31ef2336275dc009099a3aec7a44f4d91ba22dc0b380eb00123d3473e8e911d0a3a34325805b0a664242845c4511ee721bc88085669e9b237445b8b35001203742668f7b1ee53c961f481a8918f0b4407e48b7801222dc4634ef180c219741024ccd838e198c903802b05aa03f2646c7390a41236646c8f4d1e4a083c7994b35966a03ac00488c71de238e47458e7d21163a3402c853321e63a4400488c71d1638e424e8ccd191a1754316919d19b143ce01986491e72479422850e58a3e160425d4ef180123bc446d80eb1e5606ac2e58e4aa1b715f42f050c380c2235a778c8dd00122cd446390c3007a13347ab8f651c8e175477880331e724366430884f09cd430e00480eb166a237486184cd1eae3d947238eb700663ce486d889ca1a714cc29a8f6ca187133477750b1909e21827b1c31504222de244fc61d113d231e4638063114e3d8a59ac0eb166a22dc00490b11d2218c4646c8db1d1a002464688dea16339f40b3908b214b3a3402c85330c924246228886f220217542b3508b9cfa018c1a588ad1d323a14190853518f20dd41a44b35966a18c400488db191a3caa75cc1ab0af63ae27b4c445088618ec2904679915e17a633c85e90ced)) (q (ReplayFast.packedGroup 6 0x2cd47e0925708b2122403d4b35845e3ff429684cd20e6419423f807a95c308bc7fe8a93159a017c01c862b0472452440188070f9e44343c08ac524c610c477584ff093a05f48a0906d0312036404c807f1d592b360e6822f1ffa00f401d80751dd639dc131823902ee2902562c50b24c52aee0be8181205e0b8c7754ab38df6148a549c215040e084c8398fc108b240ba53cc80920e519e622f822f1ffa11e423f847d20a641cc836820f0cf129c6299846708a1292631591492196498a422c22f1ffa086410a902f1f0e10544229078940b444c43c49e78cba18cc4f2d2070402078c84e81e0926718fc0f14889877a102c43dc39904c91f7e8c087788eb718fc0f0422f81c6035c756906d0fbe1d6c77580d71d5a038c06e906d1cee05dc0c585d5099a4194444822f0fa21ff40de422f8eb63bac06e8e77005e035c756807f0316038c836887b045e026c829849700820ffc88784431f0e41cc919820b15c1241612981e091ff051c29988dfa22a21ba44bc03f03b921ee44b887a91af1c3483a48d5806e106407488bb2481225e22f847308ce41cc50290648ce3200445886708eb7035c756803d0eb63c7c0be889720ca038c451c4cd20d9225e02f80e300f6222683680d71d5a117c23c847f20e6130c3ef475b8eb621ee071906c8eb71d6c83980d71d5a1334832884380c62aca3adc0d71d5a11cc3ad880f899a41923adc4df01ae3ab43ad87df9f82430c26890748eb7018c3ad847909851d6e0f3813f108e1d6c817478188e241cc236846320da442c832475d869e0d2418a8b7c8eb70d247b146ed82460f1435bc5af03391a0e30f86748cf3192c0688677946239da261d06d20a6130c756852d1ffa187432586751162435479c80dd1ced194601c926303b213fc910452d8c961d6a261c20f041608447fe8f87205e00fc4998eeb05fa037406b81dd1cee3ab4119803300fe127479c90e1013912f641c8326888f12f42bb84c285f703cc223428f85362352102c5331ded051e02c8d9c805b1b9c30a4003840a000c016845f00120a3c74687df0a5a39f402c85330ca2476c74c889510de46b446f8d3b00c2198c8618299240e0c449268e7b007a0bec0728171032e051c07381328ca308141478e8d0a5a39f429987df1d1205cc567452d8fbe08141478e8d000600b400490eb1d321944030845f0baa14c42968e910cba121422c92071d163a24188817b159a225c6cc8e7a8a5b43ac74c853100c2237c33190c3240e3a1c19b8e8902f6086452644cf86e2102a264c81d0fd10cf63338200863f14d438842059e4a0812136c6030d59081600184c9051e3d94102826d1e91081632e806108b20812136c00300c213241478f650cba081413684c9001200b42ea828f07ea05ec3ef80031eca1974030920704020f9c2428f571b2e117c19e8f2b052a0c7c1d18eb7007a366455483bf07764682264c7df00060024136866d051e0aa403084c91e56198c90383370409132684788431e91131e8698eee84db000c030826d0012000c03088d71e560a3e28c800284db439c79b4083841a2222007c3e30821000e004802d08be000c742800f1d0e0a3c7468083098a132c46f84c904da3a4400485d5098e3a642988ba51a0e08342f2873b1d11131e399872f1d1217941068ba684db083c2ea8655038619dc45888af11661b248a688ff24c207d48f7831104d609b41388e990d06476474487750f020fd43cd8e9a896f0834627428f9d0e117c23f806308f23a44745864b041e3d2c45888af21aa1b2442d8e7b21d219943308e991d2a471413a8e7d03e605f459a40039e4a000a076c62300fe00cc11e809d21c210c2001c00900063c9c0318a70800700b400787df051e11fc0768f3704e600242ea80031dde05c425b873b0bc912de90f8a78800700b400787df051e11fc0768f3704e612147ab800900a6117c02f8f2b096e05dc75b91fb06220cec7b6865303f2203440790d52366030c0019153099d12de02f802d08fe12147ab80090baa003c22f831f1d6e00f46cc80f323f624d453c893107d20394901829c863f195c28580370ad2131c4488497093643547b391530c5a1a147b5893712762b1c37686ac81db3cdc00485d51e9203b40bd852c851f0a3c3ef800f005a117c004831f00c611e433c86b71a6e12dc88d467980be003c016845f001211e433c86b789a22924874820f0cc23cfa33cc13f0012446c524428f801e2364016845f00120a3c03184790eb914b61fa8a4f2306291a18fcf7b051f3cdc33c8f6481d7126c8a3400f805a003c23f80eb1d0a3a340418655005a11fc746845f00120c7c73e8533051e0c6c228431f801200b42ea84851d1611fc746845f00be0c7c06e8e3900661274296817b02ee3a2473d91fb066a366419d81af1d3215cc2be8531097633b2296c05f098e13fc2858e7b007a36640798135126224d455d86b70055131e2b490c9085d0c7e0b3817d1cf600dc28585691122223c86a914d22a647bc74b872b1d3103ae016800f08fe03ac7928f2681d73c94075428f8baa05c42b3422f806e01fc24e8ac481d7014c0e1802d001e121423f845f00123d5c03b807900e603742ea8e4700fe00cc24e80eb045e3bbc0b884c7051e454c18f84cf8e723daa263c0330832217443088630f661f3c880856901ce44d427f81890269) (ReplayFast.packedGroup 6 0x19a4100909d03c218f43a18099029e03c47e0836f1505074e15a915d0bd1053e0df800d1f0e00fc0f1863d01e23f040a7874281e302640e9847d08f206fc83980f10cf2130a0a7c09900c600347c3803f03c617e487481d308f2414c31e90790a1211f40ee814f20da38a492b8a8304020cbc19982250746096c73b849d19ce13dc28e85730a89074e04c8063001a3e1c01f81d303c608be2fc90fa83a708bc7fe809900c606fc839800d1f0e00fc03d80f1172e0864107902f1f820db454141bf908602620a7c0b3088d03c604c806308be29e404c8063001a3e1c01f845f00f6108c117847108e6414c836863f246e037c0f181e102520f0c46e826509ee0e748b780ef829e03f204cc09920ca034406f88a31d590266078800d1f0e00fc73b809903c60f0c0774099a0ca06fc839846b0c9202640068f87007e18fc31e905320f21d0c019915310ba45340a381bd1e3d03be078822f214e099473b9065037e41cc2358649013200347c3803f1ffa076c1378fc1041e074c4b58ead00ba03648b7906d0cee414c07785e884df0e641ce806103fa01ec100836d068e181c0a6916e83a7083c1398b64837f0264832800d1f0e18cc0df846720da0364756867f0cae135483a41bf9c5200347c381bb1f8203c401f863303c60f0c04c822f1ffa06fc756805d01a201ec13283992156074c81783f5041a2e0a0e9ce7701e20f0c04c9065001a3e1c17e81811dd6066478f8547031614cc59941bfa0ca38a40068f8703763f0432a80f1007e18cc0f183c3013208bc7fe8273101e41b406f90a716ca49141068f1f205e06f602f818100f506ee01f806113cd043631981e081e30264832800d1f0e00fc0ee81e10c6618f4078807b06f61d0a078c00d1f0e18cc83986490c7e414c231822f1ffa018402f805d1f823c7c756827324890266832800d1f0e00fc1178ffd1c52117c03c80f120a606ec83680d901be121c7568e7720e600cc03f861d013207740f0863d20f2454c86a88b109aa465c83a8219041e40bc7e082f90531026632490531cee00cc0068f87007e08cc08681e30c7a41e48a9885d10c245343e7814701323c7c0c4818b23423baa086ce7720a600347c3822f078609941cc81bd082a0bf483c8eeb0a460664287810c837b3ff4817840b043205ec1fa8a4683774194078905300f201cc0068f87007e08bc7fe8e2909be12244f386331f82078c0f083c3037640bc10684cd1d5a034473b844702f6127452541bb81e2414c03c800d1f0e105417e90791dd6148c28784cd1d5a03440cc8e77021b05dc51a40f1890641b407881bb1d5903c624290730c9208bc241906d001a3e1c01f863f03c2078c1e1842100e6117c0688e7704ca45bc07788450bd103be07385d5116222bc45987dd229a213c0a384e71e3e125c07984491dd613fc0bb818b005e0432006c22f1ffa073400680ef01b203448368e7704c600c411c81bd20ca119c078848520e6085430f81c110f103c607780d920da0034068822f039a098c7fe8e77047206f4832846701e23c7c5498b58837b017423c880920da41cc2398bd481df00341178ffd1d5a03bc78f805f152606fc83680df1cee00c411c81d320ca09bc83988790ffe200c364882b1eb20adc7e083f5037909be241880883a73ab40df906d01be39dc03f822f1ffa08e4018800d090603bc78f8a9300be01041379073221e125c04e87d3100e074c55d807a84df187c43c846b038320044589196837f03bc78f8ead001a017c0dd84cd09a2235c83241bda4ae40ba077c00d1d5a03bc83681bb099a419403184d111ad06ee23c880e81e304fc83285470a66119c5e940ef827e3ab400681cd045e3ff406f84831cee098c11c817101863bac0778183205e084c1fa8cd916ad03be52d81ab1ef21724531855314c1030e03f8239006201440e080e9031602643e587d10fa61f543d987fd100e030c2f681bb055e4522006c1c1045e3ff482987f91e3e03bc10a8207042641cc7e0902f00c2003406c80df090e3ab473b88470e72014403f8eeb20f20ba446a400d8ff23c7c829817101de08bc7fe82071f82018410a90730cba481c188820104d6084c81780390c560734836846d001a3ab40688e7704c6111c5668239093a01e45e8400d8baa11b40b8800d0fee21740de8ac524c6454c0c48eeb09fe41e40c19218801b01443ea9227001a030a077d05301e201c43c0905301de3bac28580f100f200e41178ffd149208e473b80df20da06fc46940ef81e2060c07741bfa0a63bac2858b910b3e063e28f818d8af61782078c7f91e3e03c48368171113d03c63fc8f1f039a08bc7fe80df1cee098c11c8171148103be3fc8f1f20a600e43158419038208bc7fe8e251c4e40bc0b98ae120da036406f8ead1cee014403f823907ea45243ff88030faa1ecc3e787fb018603c40778099013a06fc246827704de063c0c685cf14852b863fc8f1f205e05cc829822f1ffa11b444f807907ea17545c18ab11729227e3fc822f159a034444f4acd89be414c0e68ffd1cee098c2238239093a29723fcd053045e3ff45498acd15c239dc06880df1d5a41b423685d5166a40bc1fa817b199e1fe40df4cd5807218ac56282e310ce1f0c0ec4ccf845e3ff454980390c5643544008ac524c6076477584ff05b22aec8c34b358302414c836846d00be)))) (q (q (q (ReplayFast.packedGroup 6 0x2b842514ef3864e3bbe8bd877a9dd712342514ebf8252148275ec5c30f3e178a5e9c3b317a61d8a74bc3c91d2d3ade27685e09d5b13e407e4e9983f6032c14e4e978b4a2aea74ac37d08153a4e057819904ca097c090863903c5096686085b104b2435a748c4f70a853a3605790c09d1707a41924e89815e0662742c1010bc939f62d185ec9cf7123426d4e77a1b612fa71cc129061138a61be84129c4f209441e4e2584e60c8a70fc3df06e6102a6cec5c5211936668cd82428fd30b140f487e9104a0a1211bc74d0e160b1411b4d9587be0dcc2074d93878208d23dbc3ed0f6d352e44284d69a6f16fc2468b8282031ebc080481f8d761df2080c101077a207a443c88709ad2f4e85d82ee97071df444284da94c713dc28e49f78732098247ec091032904063d7810091f310a407f851e910f22143bf487d825e067240fc3e3110e1042080c81f020120d634c8b4c903f0de451a47ef8dea1db23cdc4f3102912b642488f8820304042d187ad02110e36379876c846f46043bf4235857a0f8420841ed87c20a8a084c5c50bc5040653184ed09de12b408081091906315c67a8cf7058a0ebc3a583db0f5e23f411a81ed105a20d441887c711ce17141108ce70b2a1d9c2f185a5167a061c3cd8527046e065211ac6db0dc2339c2cf82210af6170428e8521009611142fe85f90c621c9c39e41ed875e07b41778b3d01fe169475d4109820212b4246810918ca344c2df8235169a16941df819f01c21ebc007423594c632641ed874d075e13bc26f81870312166c04b8b831a02167c1c684a9094a10a411a87eb032a03fc28f84f30af613dc40a85e31a1223cc3c782f18e161dea11ac59f030e298c64c83db0e9a0ebc162884b0a4e13cc11a851f0a3a03fc36d81950fde0bc21c6c59f030e0ebc27684ef10ea21f442587f509e6065407f810315b2148428f863b00ea1112084c48d020212b426f874b0b321a641db838d18ce16fc40f8b15030e025c254887510fa214c42587f511d213cc0ca87670a0a1b6c62c859f0211207e25686990b32123426f85a5077e067c04880e10952214c474856b0f1e003a1c6c3b70d32166424684ed0d66298c27784df071a2e0c40f876711d2214c254809716821ebc43bc5c50441207e1db848d0db6207c15e8ab1069e2f4c5908b410b3e1ebc2f189f715d615ec43b81cf0a4220c407f82c505d52f4e1db86990b32025c254887d10a61fd447481950ad6040c3c7837d17a62b1a40fc6db076e1a642cc881f043e2c2c60f87af012e2f4e2cf82210af6042240fc3b70d3216642468bd31a6e025c254887d0fea207c0ca82e9049134de59083d916152f4e24685c517a62d04667c7af04412f4e1db86990b321d2c0c38097095221d443e85270fea0b840ca49f78d32166425484a3012e10a45a088658b3e08842bd851c8f4f0b14293438d876e1a642cc874b09be16941df819f033a024406a80e101fe12a443b887d10a62194418881f11d21d9c2b5878f0822104c1e883e10d8e0e341c582df04910e361a782eb039e2da410f838d048e387c13c8d4a8bdb17042f141098a3a148421480ff17a6129a080c10907ca170c3d387730e0e1dd425684ed14c60fcc27785cd09be1c741108ccf091a17b46808c8713f627dc5a08c5902022e822f6c48d0b262e0c6288b1518ca316c21581870e961a642dd84f50bda128a5c1c593075e2e0c34c86e10ece23a447588530f8e128c676842b166d2e0e2c98cdf169a10ac04b8ced17061292676c3af0b26025c0858194999f3344677854f19cd23f61a98b9e8f6f03348c6479b8216339c110c59f0bc507b61da82ed039e2e7a084c7a707ca16941df819f01c21042080c1cf06a61a642cc83af058a025c254887510ee21f442988371062207c47482eb049215ac0848101071208843cd832511fa07b43db4bd3970606525cac0cd0545221e06d918c895b13b45ed8a6309be12b2413c827110d28d60718412895b2f145de8b5f06a60b1424683e30b8a06bc0d680cd017a04fc5da83d903d20c8c41e87c5146a12b43d387730d72136c2dd871d17cd28d65fa8a350b7e136a5c1c8530fe12d9601f807a966b19948954ae190ca23aa566c4950b0d2aee057819e95270f7c1b5907e94f301240ee4a6381c6296e1b98ab094871c1c1a34a35976a1aec5fa49e78b4a067a46dc3df06e2103a018c62b0061235e2858569220200dc4318ac491ab18cc469c03f03c1228e23f88da913f00e417c90cb22a521160329082901f19540fa48078b9206b23fec289104a1fa23fdc5c30ee51fe6034870c851f019c14747f78c9619d23ead16903e9182e302860a8fa718f40ef42b384e60aca23bc63108ed193e31f864e88f7012423d46518c5619423e8c5c9035d1b4e36982d68277010c09d47cb809218f418181e28f03138c56a468f808e110a346c61f006119e631f804d089108c634682308cef0bfc0f1464f809a48da040c6310902020228dc04b0a35020602380808bdb214c42644c38c9e473a23dc63306670bf40f142f985ca0be2197c06d101109be32d826e85f318a40ec4299891e1a3a13bc2cf068d09be23d830e84b7196c33f41c18cd208020dfd0c5086100c601882392291053e02b831524c103c631e81e2813300e423281c103b10036714800d1f0e00fc04c8063037e03c47e08a83029e) (ReplayFast.packedGroup 6 0x23bc178427b862609ea8d6cde71c3a085c6d447df8cce019c100427b87b20c5c13d87de91af18ac46b44fd89fa46b2946c05f02c94a2e41d8328a513018490352878e3e489a640c5092025305e60b81e919014a163928163068d4a0e2cc849f0ec9446e00881fc8867446c21981fd00d6151a940c28307160c8a44dc5cb07e2226a089c113192d424e2e5844f244e06b40d786b90e0e04fc05e9092a4ff0eb43b1527d878e1e3c3f7527b8df649e6094830aa13f1a441234ba9a13e04f240fc39904cd044e5d481e91851043e2df881e800b044c002810ea4ef15d42c084c0a4eb072c92c52738eaa08a41d146f98786076c37c8306863b0c74142436782a20d9a937c14b1d5948fe4718764819f033c91f4f9b83d23e6a936c1cd060949ae36687c0a4d3172c84650d1a1a21a72797c11b025600aa44dc89b00ce3cba918c5f92461499e0f483571f2149961ce8393060d498608b802aa4bf06b485081648f831f04778525d860e0c2402481e0a4b7285c5098614a4b30b44015523b8b4e10d491d851ca4a30e8c85482290c294936035889a8047008c0b2511da23a1222924c06103f9491e9139205089d49162e583f10f19490e35f8614a45716ac9155241817a06ba91ec3e907450a9e1f682a6920b0114482487d878a21f291dc58109711c8e09485228e331c643918614a4730f140ce4f5f8ef23d7a088c0350221478632a91e0813318ac04c4a3188de28c2296c46f0a5922de23888b6a43b0f8c91452018c8a393a889c62924392b161e091128dff138c37f425987960962538c05914e1292601c8a48806f00dc562479981f21e62178c3db05e145761e39200901f016c40741df8c7a077a7b1c5951ec543861e090e095770f2455d487d8b5621f275ec5a31d793d661078f58912b016444a42f787c6463207ac2f701e91d6e026875aa21f16c48ae48ad890a443a037c06f1159079602681e4a46b0f8c8b8522b833a067c04290ee85e316f417843eb8b860fac3b94779815e209a2b7c0b122b10c76477877d0ef215bc18e8526917701fc01788baa4530afc20852278b960fc43b94571891a164c2b84ebf8df63afa908c15307d20d0a900c6f50ed539061e083e322251b4e2d7819e8ca31aac3b843858e364842195c3f11c810ca6195838706510e0e1c283831099044628682e9022104ee0218197240204ea07ac0f50da5120e86a88010ca109a62418268a44700e43159262916f084445b522180be03cc0be8164a3c3051c8f0814ea43f1984360521d85d2076290cd27303e91f6630e84710fb1485605986ac8fab195402d86c90fa946ee1fb89caa29300e43159148a2cf00848b34481890246ea23ac4752375483e022920ea4270c8429a8c8e89b7013426d47c18f82491a907c63904ba0782904c03f09b5096e316825aa26f175c89b52058cbe1b1226dc25509b5480e035833703f919de33b81e305fa14828fcd0b1086147de2ce83b90ec947d60dc8952838301bc0e051f3a3fe15128f8c27517f520a613a8829098547b618a8b62917722ec08842b5847a0ad2865c0390c56432c01844b18c6e010424184b0a3cf1eac20850cba19610c28f2c65d04fd478e03c867ea3b30dd40ac8725068d474e3ce876ca3a30b945a94b6b893a2daa8e7c25f0d6511de32d8476a393195c36051c38a1225ba346c2150d1946fe02591a0a37b1a148b051bb8c6e12c28dcc6030d6146d63238674896312c42224b6b8ba633ca0b4c31716d5030e0b480c2813b01fc04e40ed894203b2460c8c1221a10c28d9c4870cfd281610a8a048ce3085433888788e0316a41e3870091bf14c446f91ee83bf0bfc0ef51b18c6e18d428e51ad8eaa1a2c2c34ab38b5602340428587072a067a098c131156546768608043226946660ae816100553e2e2dc874d030e164440a46ff8b1a3e2a377c6ef0dfe18528c5c3e90b92058c0d6518187d2054c0d4517b8b9205540d551718b9205540d6438187ba1aec842424b87d2057c0d4424584960e0412251698b561ea4379915ca2bf1a1c24a515d879a1db2829c5b120a544d62d89134a2b7048c185515787520ab48ab513b8b6244ea152c71d0b8e1dca150c2a507320a828acc1252465209e1e28826a2af087c123514589ea212a89fc5a5212d44ee0919134a27302c48605135879a0672899c0b10335449e41b882ca10f1aec843877ea237199c0ff51158dc20bba889c37d22131eac20751078782435a87bc3bb06ee103a87ac06703f943ce2e185e2a1cf20c417650e187ca1e84207506d87c20af420548278246066226dc63903c10a26144882709b541961f0906c91db0ed467686e10fea23b483250cfa2f61dfa862c5271032090a85dc379081d429631c81dea13b07a414142dd85ba0652847d0bb05d9422e2cf85eca10703fc0cc507f8f8e065283cc1df0c7a18e438450758162433a839c3c10f5608d2836c2bd2155419634c85990ecd414e1e690d6a05f170c3d185e28ad716642b54ffd879a41ea7e0c6e117a53e2e24684a89f0f1ea43f741fb83f6462a7bdc7bf0bed3dd61eb877a9ee70d748a844cf87be133a7b6c37d15613d8e1d986e10ec53d7e1e480af033204540908abb0aee01c4015916f1d263d2e06b808e9e5713b42d085e0815702ac050802a9e4f428c3b14f2587fa42643b24f1f87961ea42d1876c9def)) (q (ReplayFast.packedGroup 6 0x305e83585092089174e2ac8be0867b0cf420944e5957a299404b8a3a867b4d549a182bd057e28d406b80dd0bca0cf42e98b6b182e0d8455e8a65156a073c2728008982f31442af8a8a96d74c3462f45d3a01a2dac818433d946a179487b8071067a3f0c60b8fad0ba62dae8108b6b1cc1305e7ae8e4d0012000c796849d0bae1c9460b45d39f7e08241728fb70ba6317a9aac413146a03742235353888e037420953518b4e14742c092a701c213029a7c5a70a390bce15f82f29f7f40b41048fbe9f5b40341048fac9f8740c47c482091f854d36037872515051f8e28487e2a3bb13b48ee42f3877a0bca9a5c0b3057e098a9a4c67d268a2e5c5d3855f0aa6294491a8ba4a68f15645d353458202460a9a1c3bb2652103a9a0ca511742155c2cf851d09ee2e9287bd32921ed4cfe2cf8a62a3bb16848ee85de9edf3dbc2318f60a67b0f043b5533b8b3e4202927d1b10d5a1d5492750e7858a439a71cc2cf06da38e2883c7ab220d4cb637a932ca5eb1eac97a533987de1e1a14cc67b0911097634f829880cf019c894425184a215e412e452d841e14b2982c3cb26094a7e1df929ea4df0464937410f87ba043a889c035222548761de921c9217016c48547e987b21fa211bc3db046d3a4e1e48e928ebb04fc3ae42fb80ca0bea5fcc3db17f13ed610a82071f694c8e37d843b264614825fec3d707aa0f4c5fe5337860e49ee28d8304a47f0eb491f49f386f649ea08bc5530ab227ca077c11701dd327e2a68c9ea66b19a430a5333a1d61502998c76511c60f5c997c85707f909761e182fd04b94cb61e387089ce31a647385329872e0e3c18352b7838a4ca28b5c5b10e110b461dd916a823f0054168811f256d4cae797819ca653072413053278c721ad2077c4fb01dd1ed61ff84410f6a18ec1854eef8c5e18cc183432d87b63bbc1965325a64a2a942aa8cb0a64b156c2a68aa695934c94564855519f54c962ad854d15a1162e2c8858d0b162ce2377c3c70dde1c22056c0ad005503be16880ee86070ffc28f83030a394c8e08f802aa64349141f8853d035949461e192508f1b0e3c3c652618086498298fc63708814c7601e926100f54c6e0a69296a63312845e8531782aa150a92cc3c5215249641d146d381621b4a745c3d91d154c562c7858d0b1633a2989c57501f9008e00d8022a58f16ac55d46e98dd24b1a96bc5a925ad48a61c787729da70f949144e5f9cbe062c7695229877a48a2987c2ab261d4c4640d8242a61f087c142530d974e0d8456a424d849a003a192c83b06494c2e16292ee8e7f18b431a873ea61316ac0cf4c35867e0e8a5bfcc3516fe2dcc1a88b88a3f716ac28f49f787e21d441e690a913ed1b5e1f89287054a059219fc33f0dad093691383bf253e0fc42e581ad06764a547bf844f0ea21b5c1d1808b049a066415291faa60f0b5c1d153058d4e1bc43b546d781f21b5c16b53038c6a1c1205bc5af024202da980c85905e14bfe1d683511ec6426684c9150a5fb1bec71c517d8d7645f212cc259001d4ad61ed92b4a5f720bc17552f9974e073c5f652f78fa642943b552f587820e32979c3a705dd02de05b819aa5e30eb43b246d58cca1b52977c21f075e1eea007c3bf001d1d9e1d987668ec3238c3b092ed90361eec16f8242a5d7343c598cb3117d919461e58650a5d30f2c1d152e78c721ab2972c355064d1e9e1ec87a6a2fb0f6c95a870b028245f2867c3db219e0cb2971c51f0a421bdc22252e18c12183c36052df8dc216540838bd2a5bb0d5417552b58b7a4ad295dc6dd1155286695d8a18871b16a41c6521187160b0c9084e9587c63a5296dcd110d76309a189c3130509439e0a089d490170b541a34191883606423b8d0e710151a962d686a50de21c4a016c5ad0ee21db434f86a500594b6632d8614a5af1bcc38952d58f3a4a1a952c3e92549064602d8191101d4b4e3d28772852f0e8c045c297011548461a281e7050927561ed870b22fa0bc23efc2c519290e268c081530fbe4842145c63303c50a1e1458389050d0566392815913aa07042a352d18c66098a88ac10b22294b3e2ce810b1f814b3627b8c46a5971c6c33f52c98cb21c9a499c04d126530d69648c3506ba31c2964c35306ae310a963c6f70c294b1602280f08fdf0f1c3f752438afa06ba884c3c706f2442235ec6bd248509163488244a5870c240248306a5834adc01f8304894f129c570856a96631a6467940a78456029c59852bf88fe407a95ec6350d5d4aee4e1879314354ae67e68f33047e395295bc305256207828cdd19b04914ad6385877e82bf057c0ad802aa567474c035829ca3a70a8c14e8663240d445e1e386f523a508c62d391168117022c11849f78b62414c4fb8685089d4a161f49284a5630c1431e8308a55f0fa41a2523d859e48f2843c3070c7249727bdc5bf210d0c7601e813483e30f74410831c83df07c40f78f7aa55b087c12052ab8f4a4a1a954c3e3035d4a9e2d384b8a54b17240b181b0a547085c7cb47df8fbe0d1a950c5830af2147a5c1c5bf17052ea645f88b283f7055c0fd49f78e9e489c22785cb0cbe2ea212ec25d03410bce4fb840c84a30f0c1798250a53f0f8c207529d8cc61b0a94dc01b03f94a663989244a52f0b3c1a1425184a20e8a94ac1ad00ca06ba05ac3c3025602d40cc5293807a0662948c8e1251f) (ReplayFast.packedGroup 6 0x2e048b88e4c9663153c2a98ba7268227cc5d04131825e18cc395867d02622cc423684630a123d4c03080631f6608247b54f5390123dac82d821301c63fb275ac5a1205d2cc6098872f16613996318862d0e5e4772598c42b173e15642a78ba7174a16842f6413183a218c4319872b08da118c5988ba113e604c2598c63305e60744097849906ae2cc464389f30e252cc6397872b0e6619f4319862d0c620bcc09d833d03a204bc24c83630e4a1c7c1678307166239943c98d0313e62b6a732cf6f20ba084c0718fee9c9b0d5c1ac8a508e272e041b18a9a89332e2c65a89f315560d6c63987250aae32ea097c7130e5e1cac399862d0c6219f431982f302760cf481281d10e0e328c0978cd719024c243c98cdd21ee33848358551156a456c59b83d319021e4c67085c309ea16541d6830b01fe1424816849919a214be2d085e28933061c3a58699093212845ea81950df21fac1618837109614bc1934c81990240d2389c72b0e661cbc33e86310cb21c4c80693428e27404c2e9c46325f104c652893410abe2e9a097c63103a204c439587330c660c2c09789f30cfa174c808871308c60bbc80e45d38c620744098872b0e6618cc185812f13e61cbc316867d05e604ec19e8eb50ba6403438945d38ba61c4e55a81b3166d174e231901f05df018c03d41d18e5e1cac31882f303a231145ba85d31c9a1c4c1774e4d8a460d8c5458125162a06dc4328c5e8e271cac31885d31f5a19f40e88c5105e61cbc39986330c5a04ec19e8eb5201a11b481890271cca037c62b85a70981174e0e88b7505e63114397872b0e6619f4319862d0c6204ec19e8c590e26174c2848eb48ba731642e98c508e2719f40e88c5116ea0bcc62282ef0ba70d5c61b87250acb153c62d42ef8cfa07447268c5083a31cbc39587330cfa18cc316863105e604ec19e86170e0e0ecc2e98b9719460d740e88cd70dc2404481a850b0f26338487b871f0e3a31ec16282ef105a20dc4348533114640720e8c35d07661c1c27f852301fe15948088f53206a07443cb879324c6338487b88630e3e440463d8569058a0504177912710d1159627f835d1ec24a9c3ac8f5503a2454c43191010e2615840dc85648e27148c3898555156a04940db8b36a54f0d7481887970e27219466e45d38e5e1cac399867d0c6618b431882f302760cf42e9934726a61c4c7b0930d254e3d3c23681cf20422f3406f9354a61b1cbc39986330c5a18c4395867d05e604ec19e8f610cb21d64986872f05e60d4c1728c730e4a3dba7b0ceb505ca3d843ac8f5c8e271c4c953c35318e61c9465d855310ca3302389cfad0e2632ac2d392a701be13029a9d3470e561ccc318835d26861cbc39587330c5a19f4319863105e604ec19e934706ba19648069352a6ab038c131500d8e5e1cac399862d0cfa18cc31882f302760cf432c8759201a118c8959018a68f1cac318872f0e6619f4319862d05e604ec19e865917164d1c9aa8b8106a24d4c3cb8865174d4d561798b8b0e5e1cac399867d0c6618b4318813b067a1964392871f175a1e4c7b782e526a7404c818930d88c64c327b7c6310c66228c7b7534785e62e2c318872b0a461cbc399867d0c6618b409d833d0e0e39341a8835f17022944392871f024a2e945d68aeb0b7a1e4c2b190af1ee9393631887330e564d0a2e9c72f0e561ccc33e86330c5a18c4179813b067a174c5c58ba10dc239345c083512687404423193469c9b1c942a78ba48ba71cbc39587330cfa18cc316863105e604ec19e86590ba6393465a86e126860d4c63987252693153c65d534388c64d0a726c72f0e561ccc316863105e619f4319813b067a174c32c835d08c64d1c986903120321e4c451871d1c994d1e39587330cfa19649a1d12b20394c363ac92f9a256407a2e9c5d3196a0d74812d0111d6b404c3ac900c9ccb1d64250902701be399a389d02d202211b4250902501be39922e9c6e12022153c1ae835319761c94639413ba0a6457496b93050ed61a9438985a3027633046518559196904ee2e98b97166e314466b8bd519a20d7408581cf012e3ad409d8e448ba7174c9a38ba08ba7174c1ae92f918bd3d1e3ca8c668ba73d1c2e9900f25f3156462c4f479ea63d547a385090bae33fa807d2f918bd174e0e785d325f12cc61c783910a7a01bc1a1433d8e5e1cac399867d0c620bcc663833d19be2eac5988d010ab2153c6878d090e4a1c7464c835719be18c4316807123ba179467a80d9085642cc40490071d423efe26a900e9663148c0928b4d10ca06dc687433d99be2b642af85570aba343c684933f1a010bce316867d0e561cbc179933d19be4cf47428d0f0aa6157c684923515b10bce318862d0c661ccc397833d1f7e4c3474282f3146a104c06e84470ab22cc2986c72f0e6619f4319862d0c620cf451a82f317aa1a649a98cd0a61315343c890f799c21c7466d506b8e3e31ea7dfc33d0c6218b4319867d0c0217fc399872b0e5e43dc51a8fbf20d6179467f50f7867a18c431686330cfa18042ff87330e561cbc7df906b19ae157c563506b8a4600f403d801d082603749a181331f870efc9844fbf946a01c420982bf01ae03742238f2d0a46049c7d6808f07320e4c2074fad8b0215dc28e4f2d97c21a64673433da69218c431686330cfa1ccc395872f0679393663386e11a05))) (q (q (ReplayFast.packedGroup 6 0x197432c83451b7a38cc18b8b7aa173407475f896d01ce2e3c22587550ea6071424486330cf541ae80e8ebf1ac642e4950906b173a142420a8d6aa173126c24e909b9ace483c68c506ba03a112c07383950e9e0e7c0e292a120d618f431992b11ad61224825506b88961d543a9857f0b0641ac2a08d6d0a6225cc5c9829985321852835cd630eaa1d4426590b91ad1417631e87cb20ab0bfc95087049b7f05e429890c711bd23fe2988dbe801714c400588de82e705cc47f504b97322e443708b6ca06b477c44a502d91624802199c7550ea20a4e149929c809301241994a279442289c3c8925aa04f1aec670501d8afe0e6c06c81ae9a9f0e841ca8d4e8cf719ec30a4f0b8eaa1d3c3564ebf8b0a15e425d920f0971353e06f80e304c92dde80683fe845f35142688dfe8323132c6a740e781ce017402f839b0afe06c2073c22f08be039c21085ff0c0e3be433f8dfb08c637b2073c3a10b0a039c0c88ebe91770c541fa8b768323037c06c808e81cf00fc22f807b02ce08bc1d0839507360e7c2c181c50056039c80e8ebf01be036480982d9263a03f40c0814d2582474c1329249096206446d98d251a8a37a46b081c300a6106445d419188c6348c6a18db11b8a357c6eb802f00fe070c139820d03213afe22f803f00f608bc2bc85831e1624cc75f864ea04b11cc2338dfaa03b08bc22f85850af2482407180dd097e0ffc785cf0b08da118c6fc4f0b9bd2119c6f5422f88be16142bc822f20223c2c90480e301ba12fc1ff8f209e17117c01f806300f6108c1d08585038a3c2c06f80d9011e00ac80980ef11b9404e1d0839503ba078c31c82649e17117c11790111e42117c1179011007e018c03d84230eaa16142bf85790b06071431f8933166215247d986d50cc204a4290841508e63c2a808c03f00c601ec7b783a1073607146f6875b0c7e24cc598854907fe1de47d98661025202cc6db8e171aca34a48088dcb053e09d40c58b0aa023038c806c5850af2136c29f84be86cb05e41b24829841e014c414422f88e2117c031822f1ede117c031803f084607147d981e31b6e40342368e08a01b070c16c807b02ce10641d0858501b2037c6a48d29011e014c015931d01ce359445dc50b11753dbe0e286331edd3ece3aa875308464cd27d3c7510d81335e2848cd6997f32fc35d8c049f0f1d4c3a8866706821c9a732c7550ea239927b7c7550ea6108c96c4431894210c27b5c7551ec31d4490f4d858e1637946df83151b093d4e2358dd89e4311c42398dea9e170e841cd829f073e0d147088dc91b6a376c706831723e11196232846908de37a2232cdf908ca37aa77cc46b08e237a2751c4b11c4511f623e830e9ccf36d402d8df89ccb19843654c818cbe1b2a598c7550ea60714210863f0c2918863108509093610b2524c26b0d952326324864b1b6523066fe84b11bf1224624d862323f2139a433c20f00b62012432c053041e09cc40248638c764cea420c7951ee920fe28486270dc9201632592188fab0f1c2d18f868f870f9496947258b8a0f8c0d6471385fe4b12371c20923c11a761e1909b24e61b122f7c05f007a1b8a0a7c31506ca20fc0a786c90bdd053e420883f22e61b240a740058316001233ec45f093304bc24c42f985f2417423690408beb14345b842f98896119c17c45f184123e8209dc13b025e121424c453f84a61d6a24cc6590cfd04ee24c872f0e561ccc6409013206a04bc32c813b1faa14fc8d990268a7f14fc29488a3203e133406b8ea28a7f14fc2ea85608a7f189c44890d5085a454c24d849d007240c4733920f1ea904ee399872f0cfa409c2ea813a85e719548b2413b8e5e1cac3998c81206a404c31384990cfa409c09d8e67093a4364216413b8e5e1ccc33e902709321cac8098c81007604ec8189035241e3d5401c915310ce1f0c313869d05e617d40ec42f3a06a483c7aa803922a6219c3e1885d0d9219640e785f11f4e1c4c81984cb0986407c02b88a30a7e0bca389c68504fe1f5495f469d807229242fac2071f4e17c68758f0b0baa05c43f1413b8e5e1ccc33e902709321cac81a90130c4e320424d842d10c2218c45f88c90e261a742fa86e505b204ec1458f5482771cbc3958733190240d48098627093219f4813849b085a218445f87130d3a17c442e914d0cb229241038fa721d64a24785872514e204ea389c233047623547aa467d825e19648d945d3894200cc460921689331ccc39790130cb2117c2e9433da02a118c80442f9a096118c82e42f39e423c2c1798ef8829f1b942f9814e85e700e417c426f900a07620e8cfd10a123f1a09dc8a3203d04c63db86c4825f0bcc319867d0e661cac0e8812f02622e5c651836306ae2ad463d915b166e06dc6ce8cdc826304bc0e8872f0e561ccc319863105e62cc4137849906c60d5c3898f530aa604c4563886515a904c6397872b0c5a18c4399867d0c660bcc09d833d02620744137812f166212641b183570e263d4c2a989f3190e33fc732871f059e340c37c87931e5a41527a9ccf913e62b3a389c5590a9e341c5678d9d191d12669a4849884df1cbc39587330c6618c4179867d03a204bc5989265061618042ff87250e2612642ac855d19822aac2e0817d0bc617942ba85770a86018c13780df011e4c72389d32906ae45c43894b31a6522e2c5988ba50e4a) (ReplayFast.packedGroup 6 0x1d542c2857f0af207140a18e0f03be376c0038e0d0d02191490088b1115e22f486a869b0862349c1298dc9043225d445486cd0dba38445ba81db0da9001e02281c50ea61d5404e8df90846198430a81db1ede38240ef8ddb05fa050c1198deb0c3a039c2f488b121aa10c469382531b92001c3258db505260702003ce0f1bd64354704861d083215e43a785830a3a454c2848007085a2e8c5b886932575077e04e8df91ede38240a18e0f1bd6187407381df1b6a2a0c92b8311067235f4708831f8d9a191c33788af119e0c7a0efc09d1bf23dbc70481431c1e01141198deb0c3a106407381c30c96077c7068681240222c445e88ab0d361b343ac844a83bf08cc7b78e090c3a039c0ef88b121aa10c469382531b92083c732829384d6074a0efc64b0cdd050e04e8df91ede38242118deb0eaa1d4c3a781c50c7a1f2c7d986151ac6190c82a8db51d62376a022c09d1bf23dbc7048ebf01ce0e541cf80451a4e0a6470581431c1e1f2c0ef92c10fa5050e6f5861d0862435445886db0286376c9008e0d05260bf610c82111b92430c6da42998eaa1d3c99341439bd612840a186db1bd615e43a785830a3a142467441439bd6187421890d511621d6470987311c22191c3374045813a37e47b78e091bd6039c02291a503c20b6431e8e0f05320bf40a18d62889738443988e12853302746fc8f6f1c1201140f0863d241e382c75f87cf0527383c6f585790e9e160c28e8509173a2d6c34c8ba28287187477887c121aa17cc69c409d81ce407475f829912d6050c23d8e090c9218741498e0f0896027433d8d27234a1f3c17e920d1ac51f3e6ed821901ba372233dd01d1d7e0a644b5814308f638241498e0f0896382c32480e70c3a475c218444b81ce483c31c82551b9208641078ddb1b6a00fc8ed8049202638444b68d62813b08cc4b5901d028611ec704861d01ce382c04e8e0d0d0222540a1901d1c1611ec704809d1c1a1a042258ebf053225ac1498e0f0c3a192420d80e704a6372410c820f1bb636d48ed8e110d9a480445888ab0912276204ec143203a0a644b5847b1c12187432480e7013a349c1298dc90432083c6ed8db523b6198c7088789206a35f204ec143203a382c119896b08f6382430e80e707420e540488033094210c413288610f9e035c04e8d468527187407387550ea218f45718dc904aa24147058d27094210c443088bf170a08cc90d8e0d052636d4108867a970b18f44694ae3843219ee20a8dda88f7407475f86331e1618cc0a1896b203a112c07387550ea60714705867b1c1a11ec30a86590cba38447338ae31a4e03445bdc4d51a8d2b8e3118431140321748a691ee88f7050c80e8e0b0cf63834340896b0c4618cc0738019021a08cc23d8905112b349c2508713a1a210c223dc019021a050c80e867b05320e841ca826508f6384c389873b1bb51c4e6e4802107420e6c1068db501a20a8c894447b828640747058dc9003204341d0839504ca0e6c3c7847b1bb610348dd447b828625ac80e85790e9e160c23d87131ac61494707850f0eb2280233dc7550cae3e9a0a1c7550ea219ec8e4896b112a126c24e81431c2a483c694414395c619ec4b58895093a2dec0a1920f218d050e33d8ae312d6225424e814295c725ac44a849b093a407475f82551a56034c86c4895a03a3afc22580e715c51b063aa83a107361d4436086c70cc60a720a1c29916f6133432480e71a9a2dbc69f8663043235048ed87891aa234d40a1889496f70a6414780d11a3e083c68e4b6f9a9234fc1078d3c8cf7132c80e896b1d7e039c3aa8753038a4594710849b16de385c31989ed0cf633425b7c96b0996407475f91651c42126c22580e70cda2b8e2448cd092db0b64935496ba03a3afc3aa874f16de37b4319896d203a37ac571896b16de37b4319901d1bd63afc3aa8753038a195c30a80d11a46127c4f6496ba03a25ac6f542558eaa1d3c31c82550d692dbe80e8deb0532132c2668df11a860a3c6d8820f01ae371215bcdc5072a0e6c3a78dd708160ada4b6c6ad1bdd0a660738b97053243da4b5c4cd1a850a6614c901d01ce0714319896d1bd61d543a9896b0c2a195c571c4cb1be125b631987550ea607144bc867a8533407475f80e70eaa1d4c0e2829915c618cc5b7849b12da2e3a5b7cae30c662e1407f901d01ce2dbc95087530e9e1c14395873905b238446ed850b1b7d2dbe07f85790b061494707850f17412b8e80e844b01ce12245cb4299a03a3afc3aa874f053225be9738e0a85332e1407f901d0896039c3aa8753038a4a84571863d0a162e444b7829895c72e1407f92a1203a112c0738ae30cda12242858b9095c72e1407f92a1203a3afc22580e715c642e42878b91091245948e14ae381fe0e542bc8091093a06845ce8ae30a1e042c0828e1916de292c1bd8b7a970b15e42c1906b0f9614745c250b99c46483c697496d92da19ea5c2d0b9170a41aa5c6c3950af20bf40c1813701ba067a5c2d01d0f96383c2848ba0856f0fd45c68b850d320ada218c033086145963aa874f25cd42e683587cb203a3afc3aa874f2172126c8b286330d5a470e31987550ea6071471191c30c2a195c8eec4cb1c41459687b915b8afe0e6c893c5ef035943de80e844b091143662668d4ca18f133468b4b7b9bc625b43aa875307360e7c0e286330c2a)) (q (ReplayFast.packedGroup 6 0x3ac49982d901ce0bf420a814304ad0ce62bf80070c7e15242c1854109be19e480680eb0cda05ac073839b073e141c2868339082a0d143a2878f0896095e6e38dc31b5a095c6e9444b8e9e1d442168ba517022eb45d582f1215e1d7a216c20f043236ba18fcd611ab235b418f8d56867338046e88e331b7a0c7e298820f17490bf617e81431ba10bf630d81431b8e36b46e982b780b6094636691ef22ea1b920a1cba119f2083c47f8db281d705ac0038b31126618fc3ad84210afe0e6c2bc8583056e050c2428e151bf6483c26d8d2905fa105402482511c3214846b2850d01d60c7c32f8e1b0a8214c40c58b3e863f36dc6e583a107360a7c70b8275183d03ae6fd87550ea603aa17ec007028612140b58e1509b6372c15b8dfb166218fc21080e70eaa1d4c6ee82fd1b6e03ae8b080ea82870adc26f8007166224cc02680e707360e7c3278b7702860c7c6fd8dd90cb2197470183451b660c5c63d431f863e04a403d805d0d82064218fc395073e1bec18442fd841a313c2658e1b0cbe385a0a1c0070c9e0ffc31f8583082a050a15bc007085211e48084299899636ea0b5c0070eb61a441d08395053209940b582b581a21b020b5c0070eb61a441d08395053209940b580d1032105ae003875b0d220e841ca829904ca0ad40b58dfe856b001c3ad8479056905ae14c8691000e1d6c1d0839504ca001c15b847902d50ade003875b056b02cc1ff4191899a064214cc00709be403433c853f16ee24cc21083a10b0a15e42c181c501ae01cc04793228527448c49942578422313a12ac4cb1b8d094e2988ba4828701247b840ed800e18fc02685790b0619da075c4cb1c2d02766e384cb1b9d001e00384df1d7e02741d08395038a03ac3198f6f1bd223540a182571bfa099424d82530eaa1d4c076414381d602747b788d5046637a4319800709be3afc07381c504aa24146fe8d250c46126c2188861117e1d543a9921b1bfe03b632b89ed0c2903ae003809d01ce03ac6f482571bfa03b417e8d2481db0374003809d1bd237ec12b8dfd01ce371c0768d25028636cc29680d11a89050e04e80e7000e37a46fd82571bfa371c0768d250286094e6ff816b81a213446a24143851e1b02076c61d0ba603b40a18dff051e35120a1cdb31192094a075c0eb028605ac12b87551ec2388212bc00709be3afc8b24253841e28c20b5c00709be3afc07381c502d637bc31c825505323ecc6e282331b62083c13a81d282d7191400380e70c3a19bc45890d51e72216c0b590b90f96426a0b5c0e70c8a001c30e866f1162435479c84df1d7e07148a9800102d6483c31c82551f66347c3ec8d1c82d734ac06884d11a99050e0758423000e137c75f80e70eaa0e843a9839b0af2160c0e28e151bda483c31c82551a523ecc30a8dcb093a36dc3308e17053e09d46068b6708a601e41068c1514e637742a8816b0a3a304a075c423000e137c75f87550ea615e42c181c5028603ac6f68e170936198430a863d1c32147428484df0afe15e42f085d519c903ae0758df1038a1d4c3aa84230cc2185431e8df30c32018c01f80e7074216142bc85830a3a094c6d8864b0cde22cc45a882b22020a4c6e282b51bae084412b8d79056e03cc06e8f4b00550ade6eb8395073e357c95882e70be90ad600380e7171a357c2ea850d02ee15a2149c61910ca083c6a18e6501a209ac15a8d2284a707143a987550846198430a863d1be6186403180e71506430c188825324ae47fc6bc831f1be9094e6e2800709be3afc0738dd7043217a4459882b056d03ae0758063038a3ecc31e8a830cd243a42f5857f0b06495c8f940eb800e126c21184df1d7e039c3aa87530af2160c0e282530672198430a863d01d60a4c6de40eb8c9603ac10781df1ba103ae32586610c321d543a886731162435407580011492201219ccdbb1b9e083c5cf4253800e039c12980dd1a5a0bf601985d51121094e003849b0c32108c26f8ebf0eaa1d4c0e286610c2a18f412982fd1b79094e32581c50ea61d5421186610c2a18f400380e704a6475c8a3425381ce00cc8eb80e7085a14242f941df9c9e22c486a8620838309ac7324143800e137c75f80e703be186412983390936174c0e080d1089618f40a18d2e83832e7c15486b907420e6c15181c1183209e45b743398552186435c83a107360ce406882a31a8607044328db086730aa434883a1072a0994691849f047a2f6a129c00709be3afc129863d08f60ce406b84d11a850ce6073800709be3afc129863d08f6077c322833901ce001c0a190d51e7217ce06e8d2e8287050c310447b8af2160c6e28dd109360a4a129c1df007e001c35c84df1d7e0e6c3a881c51f66078422582531b8a42dc24d8cf70d763062225c03f03c208cc30c800701ce112c691849f24022ea490d444b807e078411986450c32001c073849b243622f419cc8b11c9d077e01f80070d02039c6f686230936077c6e5833903c2241411987131a510ce631e8e19000e37b424d84df1d7e0bf62bc85830525077e6f6800709be3afc2bc858303be18f470c82938a3a142467341df800e137c75f82a90d720e6c0e28fb311a636dc85b82751831076e7b58df082d71d4c3a7905c828743548164007a03a001a022c16b22a5001e3aa874f1d7e25bc02282331bd602746fc8f6f1c12187420c842301ce) (q (ReplayFast.packedGroup 6 0xc67f48f37047e395a017c07f005e00c40284145805e272a028c421084640e46f4845f0c0e17fc010801901c6036406f8fd71d4a39a403d80511eae078c4f28fa9041e09cc4b3896306ee0b42028c42108463f5c3038021042a1a3411c89670ffe258436483bd1eb2133c9038fa88063117c010801900f6108c2388dfb00fe181c2ff80210032014480b803101c63f9c109820d1eca27947d74031884611c46fd807f005e181c2ff8021003200c47b280e301b23f9c754896703c627948328faf04e6258a018c42308e201440188faf005e01fc30384230042038c06f8fe71cda259c100823905722582028c47100fe117c21180e31fce108c06c80df00a100c6238807f005e108c0188803105605147f380df01b239b4754823905650516071807e8063108c238807f0062038c7f34031884600c406f8e6c80ff108c19c841508c611c42369056805f0be419b841708d60be422f86070bfe1084071802f0cfe0fd47ed402f88be181c2ff802f0cfe0cf2017c0190042117c03d816701be0364071841708d60be42ff8421067206f44238fdb1d4e39ac7888edb00aa01fc29980e90316030c01781451eb61f940f087cd2449105e17c845f0bfe108c01080190842105c03d80df01c603642258e691fae3a9480381bd108e3c3476b80c31eae0dec0f1444b8846108407183f51fad105e17c833788be0cdc20a42f985f211b4238846308be108c19b80e320ad0be6231847108be181c2ff842305f20fd433f8fe685f311b4238846305f2108c20b90570e76405220bc41708e2118c21183391fcd105e06f80d908e2118c22f842308960ce4028cea9084639b403f80330bfe105c010801900f606f44238f171dc2227402880e90316030c3ed8f650f66078c4138900889711c4231845f0c0e17fc211867f202d0be617c80e30672112c229847108c6108c22583fb1fcd114e211842108a611ac1fd8fd688a70fec7ed444b8842112c231846b20a1112e2118421208211c4831442d8b8a10962d285e2867b108419e846308d6402a19ec4230842405c238900685f30cf4238842308c611b482b842105f210941fc9014867b108c21082f9082a10941fc833c884b0064010845f084610840de88470e721ccc2a385230bca045a20ac4230842105481c8473206d1056235846720850cf62118421067a119c80343f787da45c21b4c60d0c0e17fc3088a26822f045c503854f13e90ce622f83378c0e17fc33f431f8f4a487217fc7290a810a6621284270bb617742c34293857a2a4a137c54d13f9095e27189ec84a71fd42b842519e7211bc8eb42118c8e11c43f341738bf246e20b5c31704ea07ca0a1c629007209bc41f40eb80c2211a073c49d21950276068818100c23d32003c03924c500162c1857f01ce001c31f8b31013a050c1288ddb000a13fc33c900d1b9203ac704821902d619a43338df91c221504129416b8a9236d410c8df91cce313c4508e110cbe3832075c143013a001c00284ff0cf240346e482511bb62cc40738f6f0cb219746fc8e11096e36d2002c143013a09446ed80071662190c49982d901ce15fc1cd839f0b0600147048f6f0cb219746fc8e110a820d140b98dbf1afa48846b14005828602741288ddb000e2cc407380eb0f96358c0bc80051c1a1984331865f1bf2399c46f8e10800b02740a182511bb603ac3e58d6302f2001c49982d901ce1d3c3a880051b9208642f488b5223244041b4856907e60fdc2e687b11c25001604e814304a2376c07587cb1ac605e4003893305b2039c29f84db1a4e382c90088b10fba0012075c143013a09446ed80071662190c49982d901ce383c30d816b1c1a08448979201043203ac7054211813a050c0738007166224cc16c8e0f0c360e54128839f0612376c32188b1115e45cc8a686e50d9a384433286671bf236d47338173042207dc1798d7d062214a49104251813a050c00389330c7e15e42c182ff0092383c2908d630a1a0dec0bb8ac682d71984331865f1bf2399c1288e108287001c3ad84b11a9d03b6333874281d7136c6e4409d81d605ac0038b3101da095c333809d0286136c0e9409d813a001c12b8b310cbe19940b580e70526459421a8b96852747746fe425781da0274075866d0526001a0e9c42d1b5a08446e141439b7208446ef40ed81da027607584df000e1d6c1198b310c7e108407387550ea615fc3a885830a9219e4806809d22c2199c2a08299175a2e940a182570d76074a14cc57f000e18fc2a4858316620274333854101d6137c33c900d0eaa10843a99161053233e418f8dcf0432378420a80491c5a14346b4431f8afe001c31f85490b062cc404e86670a8203ac26f8679201a1d54210875322c21d4414c8d0b126615e43a784cb1b8e380c10c87771bb2381c1bc82fd8bc21ec214cc1430432095c26584d11bb2380c6a285351af60cdc22b42579bfe14c471741439b8e14c46e9409d89be001c33c900d0c7e1524075866d16620e841cd8143053e19ac12b82990139095e383872104ad0a6600380eb028618fc2a4820f053236ca12bc7490e9e1d445d08bad17562da45d285950b7e1aec1ee84f51bfe34543bf84c50959050e2bf80070c7e15242c18b310cbe150426f8679201a03ac336814306720c7c3e580490e85050e2bf80070c7e15242c18b310cbe150426f8679201a) (ReplayFast.packedGroup 6 0x384c031870d09620c3c22d8e311c56354c2a288c324ae22bc6e086c90502014c0fa425b8eaa1d4c318916721f507ce8e68dc08293146c6b840839bce00146d483a107360e7c0a48dd50426020c02e806100be354c14e8dc11b0e0d0c13991ec8107020c6e091cd0afe160c0f993331c0e05ac0f980051b52379c0a48dd504263e1c9388e3683e715fc1cd81ac82d700640e387550ea611ac2318e1d1bee19743188614810700146d48de702923754109816b1b0e07cc70380830dc62034400836483e700646c380571bce0c541cd839f03ce0d0c3aa875303e6199412d867d025e26c430a425b800a36a46f38dd504261d5470e8747116e259444c8df683e7361c0f380051b52379c6ea82130afe160c71b85450a6a1d720b5c1e71bce05246ea8395073610341cf816b102221440f9853d1c6e0d1432983170e8a00643aa8753114e196c29487110d9a38d4317861507ea26b20f9cde7029237540b5881310be204488c880d1002079c0028da904260e541cd840d0742381c12d81f31c620a7c13a836507ea2ffa1b2c0051b52119c23584631c2638746fb8081096234cc0eb8e2a84b7079c6f380051b5215fc1cd839f0b0638dc1a28541062e48846b882e306c907ce02d8655000a36a46ea821303820c441fa924a8383197c3a987510e4e14a4228846b0cfa38720b5c0051b52084c3aa875102d6381c02d880f098645b41358e31190238da0b5c0051b52084c29e8e370ca60c5c0b581f3038238c20a4c0e31bce001412d85ff235a38743a280191c261d543a981491b82071c06e90c30cce1854699849f1c6218dc3228a311bed05260028da90c3e192c33a88b1115e200436487b9029235c46c380f300be14f40be890b1c0d17fe00c825b1bce00146d487550ea60e542bc874f073e160c2ff8dc1041225a433d8e370cb218543178eef0c6238d428e904a8cf70e6c1cf8707068a452a2ffc0dd23ca127a12dce1304b611b46fb425b9c2617fc2c28579115a119c703825b0c1b037425f45ff88e638722f9c0051b5217cc6f391ad0412084c6e08dd523ca037472480e3093e37dc2368e128be717cc6ea884700c6038c02e8e071c2613346a945f3800a36a410380eb1b8114e66fb8e2b000a36a41d08585072a15e46998267098208fc98c449f9c56384c0028da9074216141ca8579097e34cc133849f047e2f42211c0f721420e3c0ce4421825e19fa056c019014602b219cc0190152366a16bc019007a09be015809f0265030e99280c28403006431c91bc818732cc65c8551155100661008a1700320b5c50680c3067209ba20bc0cd23010ce620b8018866f23bc08742a3844a0aec15142518a7238da024c3ed172900be2e4864e8053170c3c240218c3a094200cc019040217cc50b40198cf600840178019057e0ef4100802907c6102c19c842308420cdc39d80d9091100a600c82bf0c1a17fc05790751d1a48b435688890092098a010c019057e0ef4014802100a2336470f81648cf70064303c3bd057e3a522f5c7ab1c51121e2e584868bd31eac32844cf815e097a243c7a10f1507863c8856a80330064061c95b0bd6080450b81b5127501fe3d5915c803341d4061820100fe13c41df8e1f099e17ac03f86070bfe00a40108019090e037c91681e1240e04e41bc836912f1133e03f85ab01be4332213c79907450da646c8369042608541038fa286d31a0410492a28187038c03fc07f00f2030c1008a1720ea24ec0da895a84af0efc26740c380fe108421184890c1a17fc358825708be0804211842111aa002421380c306d24164822873b0e6a1cbc3159021182e00340bd800a884f080450b825708462354004860d0bfe1ac421387ab25ea441c8ae933d0ae61cac4fe85410a9a19ea1b4c60d0bfe1ac450b80c320de17a41b442578402095c50b469b800a36442848da48d270014004823b1b9118861d086208d1b42bc2b546819f22082c7e5467b92e626840e789848cef3d14339cf81041e3cc20dfc61d007208540df464f819a1ef2319c7a121bd030e0618a208c43001413046198f5636522fac3bf081517a601480210bd6172c1f885f50f4a17a2308c0cd1efd17d62f585f3927606e44e545eb805e01e44ee45e98dae06b22edc44d09ad174e1f882a48a7f3e3c80182071f8914b600289e48a0f1bd43d5910e89b70fa40a98276898b1bec39144b78da63a342624417824a12da16bc423084e105a159cf7f0566113a14bc2d7052d13163589052896f108421391fa86d70eec1b5447b87e245c222bc5af2265114e1d68f2688970ecc8518f62882f172498b436b859e0dac1844415859e0dac1ef83428673105490e89070672255220ac415126a06cc90e89c4882b06dc0da921d123d0cf61f190ba867306e44a54337924625340da89d685f3238c7b142d18b722102159c0cd0d890a6627788f0840300bc4ee84ef00f224ec8c189cb036618944ad4145890e179208bc7050e8d030e4f68699131501fe4ee802f8042006422f807b00fe181c2ff91b3028a045c017846b08c601fc2ff8019084237b414c80e301b2037c51a8fdb1d4e39ac0c0818306ee3c4476d81e301863d6a08bc201022e0acc0a2807f08be108421380d907c646040d484f1244243b2159c2b3126a155c50342b38aa6157c4974201828a01fc06c805187c61f42017c339005d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22ea107c063000a367c6ee8dcb04260e541cd839f060a00f42f7807b1afe42ac8e68db7252e22ea0fbc0051b3e37746e58213032247340fb87291bda15e42c18e190a3a14245b841f79b6e37741cd839f1c360d140b441919b9600146cf806116a608ec11c819083eb00ac04281ae83e715fc1cd81df81ae06ba0c8cd2923823852022d01d0089039e0028215041e3622041d1cd1b8d011601b8083008a039c0ef8dcb1b9211cc0ef8dcb000a363430f8dad0416192c39b87310cea37446e988b1115e20043649113238a35642f78d7481cf01140c8833301ce372469f81f3099a371a0c8c04503ea47340c88df91c1a035c5bd4191808a07d48e680d7032208ba0facdc91b9e09540f9c57f0736495c0d641df8afe15e43a7875108120bf20e0cdcb1b9211a46e340eb842a081c6db404581d601120dfcdb71b6611a46da409da04a02720a4c5790b063da2075c0410afe0e6c0de81ac81cf1d543a8866305361b2a04ec6931c1501be002809d00de368204ec23b047234aa030c00507420e5412f91c10c41011602283a105520e5400280eb04bd011604180451bda38242368083008a37b40a487550af21d3c2c186af257a46c466b8e18808b052415480050eaa1d3c03080091bd600e410a809d1c1a19140738f21037e125c35a8635008a383a073c005001208546f58039046621e440088b11e42494a04ec2b5000a0e842c283950af21d3c0e0406182920aa401b8005074216141ca85790e9e018404e82b503810276237800501ce368c10a809d01d715fc1cd81f281cf001407381df041e362407591db1aaa08446d341df88de15e42c187370d3614745c840e78c8a11bc3aa857f07361d3c10a80e7037e1a0c24b88b11002452411986b50c6a077c0f9c0d1035d077e01c80451a5d070625d91ce813b00146d180e71a5901860028d91038208e469180611b6200146c8861f1e4221940688d4280c300146c881c10472348c01d8061013a01ea0e0c3a105520e5400281c104be077c6f881f31b6203444148d4283e7006401d839f0b06071c0758061037a03f405541df80320e841548395000a097c01d85832312077c331878901d601840508ccc83bf36c40028d910c3e0aa41d0839b04d60a743fc8de908ca219a0e0c0051b22068610a8b5e8293020c0a48ded1e4200146c88def04760e84154839504c22f520a4c5790b0a12e41548083006e00140a48623034219040e081f303be002434980390ce1077e0f9800508de05ac0ef8da483e700141d082a9072a09846cf8e090476126c5ed41c1803215e42c284b9000a0e84154839504c21d543a986430c2a07046cf8e090476126c4be41c1838e192c7908db50936274a0d0c737006d05ae3118039047628120a4c0051c16368470a821508de1cdc00c8e15000a1d543a986411c460524321864b0c2a071c6dc4149800a368401c804481071cec01b406f847a346a029cb6316aa09d4029406598421aec6854059a04e3042029c0051b4608ec7104037800a36a404180531c0e019470e80590be635c40b58df70c56118c01b885d229a05246e0806f05e5052604180531c0e019470e80590be635c40b58df708c6142c2c185790a3e11640a491db1b0e0944669416b80ca387431880590be6020c2bc85830082323491b405980ca38740298e07010615fc2c180590e6601bc2a0816b08c60d946fb416b9b0e38dc1cd839f02d637041a6832116f901660328e1d00a6381c041805900df1ccc2988e3680b3019470e80531c0e020c66d806f1c62193402c8873232a05246e0805b03ea1d4435d8b9a829315fc2c184590a85016617984511b82016422c8d8680df006466d80651c3a014c7038083000a36a43aa87530afe1d3c2c1865712d22e6439c86151c6a185c3188df700de21ac1798dc108b204bc2a5406f8072435440080070dc20762032c0531c0e15fc2c1846b00ca38dc2a08531172601940298e071c6e14c423585830afe15040028da9072a15e42f982151ae2375406e8d330342062c5994065810600146d4806504160522032c06f1c62014c703808308d619240028da90c3e1cb433a8e35116222bc400914d2226051c26a8d711b0e354c0bf80f300ca242c0a4d1db1b8101be0298e07010601bc6e091db00321d4c3aa80531c0e01bc6e091610cc6071c235866d0afe160c71b85410a621cf4374863b19a637dc2858d710be62e4a037c46b000a36a430f820b00b601bc71b91b523aa47ba037c05b000a36a4105846b0c92187c3fb81f7115e0c448a681c080a700146d4805300de387410581f280df014c2f98d71010600146d483950af20e7c2c1865b0e7238d418682e900de37dc292850f18b101be00c8d71000a36a471a82e9073e0e5418687550ea615e42c186310c2a1484286899c80a72cd471b857f07360e7c2c180531bee05246c385450a6a01bc6e0834d064231e423888a31c3905260298b351c6e05241978e1c829300146d48df70c5600e404187530e9e191c238804508ba450c71a8d7111620c04079817f21aa120c003804309fe4c0c29c4053966a014c334865b081a38dc70e8dc11b0e14d419091af02921cf2029cb351c6e00146d4857f0b06096c70e861f00a646d445786c9081a361c2a291c500de3702206c08306cb01040de4053966a38dc12d8e1d0c8e020c2bf858308e6) (ReplayFast.packedGroup 6 0x1be6ec82e31ac100de0fb8de48003006401c804500a6001c0e3866d0eaa1d4c000863701da1852000c0450072187c02980610cda00dc6ef8dfd1c4619248cb82e5116222bc400914d0e8607640a380011b0211442948f86806f0064002839f072a011418380390c3e014c0038061038e15fc1cd8037028608443249197009622c44578801229a075c0a3806f1a4235dc03580f303e901be00c81c705ca34bc6c1806b01e605f41374037800a0e7c1ca8045060e0184628400780c200e402280370102027430f80071bae37a410b8649232e22c44578801229a1ee40a38d5f0bde35e2003c61f000e3764324866f0c9222c445790d5229a216c0a38d5b0bde35da003c217113e187c0038e0100de22c48da87291c0501be66a81491ac1001e10b8cd5113e187c3a9874f0132465c16c88b121aa001c27f81491ad61ca40a7870501ba18d403741498afe0e6c0a481ac829f1d4c3a78d6b1a321c1421886351acd0526079817d007a120a04ec0050b0a15fc2bc85831b222314002857f073602740ef8d8c813b192430e80051b1e0e541cd82a90432465c22e88af1aaa45340a3840b1ae605ec1fa817d154102068e6805280df359c6ac8d6d0c8e05aa030c053007201bc022803900a6027404086db000a0e7c1ca83070c3611ac23991cd1b2e05a46fc8217096237f40308dff0c8a230c458880103ae0754692823b01ba371a030c0051b2e0ccc6e3806104762ef204ed1cd1ea502060e380811ea6378c2388fb30c76375a040c1c708d611cc238809d010205240a78fb311823be20a7c63b0c6a37ba0a4ce0f1d4637ca04ec47108d6071c04e8fb303b618ec7b58e2c813b00643aa87531df238046ff863b22c1020623580050c8a473477c8e011b2e146c10b8d61118644443dc406fa39a3be2029c039008a00dc0f981d303222e5c1cd839f01020d0c0e9857f0b0601bc3948053166a150a029c39f008201841cd834303a61d543a9874f0ea20d2c39385f90cbe111435780530966083a029c3a107360a7c7a9839f0686001433681d3037e07040298315029e35ca037c66d0e86160c2bf85450082018433680050eaa0e543a7839f0a364af4182814911ba3d4c0c9806f096602720c9c75116aa2d845ae8b530e1607da0c8c045006e00e40f98081000a074c3aa83a1072a1d3c0c8872903263c8406f825f257a083e0378b5e83271d445cd839b073e0d0c5bc857f0b0615146c28b92832301141cd839f006e00e40f98081068600140e983950af21d3c2c183070a3a06445bc904b1bc636f418a8d828323011401c866d1df2018c0c84081800a074c1ca8579073e160c2f783050326147c107821116da2dc477c853d0101083e00283a1072a1d3c3a9839f0bde0c142c185790326147c382863504c217e402f857f07361d4420587b10bc2037c87d806f1df22d620c9c5ef072a15fc1cd85790e9e1d44020814908163adc3d84191a38e1d0a0a7c57f0b06150c1cd839f068600141ca83071ea6085c0b4846b02f638046d98d7b029e0c542a78c3282d311ac0a14039808a00dc0c887350072456c10841439c020b946ec4039832200e401b85850af2050c456816901c618320b4c57f0af218c402087550e9e1d4435784810bc20afc3d84143873e064401b80390e5e011439a8143000a0e5418385790b06147462c8081873e0e6c1a28005072a0c1c34d81690a12378c6de80811c6505a61cf839b068a375c6d880811be9050e002839f072a0c1c1d085850afe0e6c2bc874f0b06197406e928923ca19fc13383470c6217bc28e84c1042243fc0418def1a56050c2848e2282872eec588809718a5020e6328bbd0d32315a040c20902d100e60c88045006e00141ca839f00721cd41834039806e01140c880810e6a0e542bc8583007218c402088ad246e14840be86d3234100e61cd839508161cbc02f874f0e6a064c3a887b10b0615e428e820f0072050c04183f51bc5050e1fa8dd681071424625846310120fd46ec40398b9a00146e18d8d1ba2374c6e2817b0d9a00e40a187e30412118c0418dac841f160c2bc851d07360e542058c3f07360e542058c3b0afe160c40485410a9e3102040c74f006e01140c9839b072a102c2bf85790ea2160c39785450f6217840408c5b0b061cd42bc851d000a0e841ca84ed041e098411780df00dd08be5dc854f1775083e3aa874f0c5a1ab2040c08100c212c40378bbc827300f402f80f302ca46ac09c419385b21cd4108803d072a15e42c1872f032605f407991a102721b4c456851c83271cd41cd857f073e160c1a385451146083c2c1857f0a8a0e7c1cd8347045e0e54205800504aa09446b98d8921a60fd40c98c6e84ab160c2bf8545073e0e6c1a38d771b5e484c6f242518b0615fc2a282e51b0636f471983f5062a14d4637422f800a370c6c682e51ba1084600282111b1e36941738d548423455417282e91ab501be002806f1b1a347c11f8dcc841f197494441f7800a369c1718d6c8323011401b81f3000a367c6ee8dcb042615fc1cd81911bda07dc1078b6d05c6449c6b2420f800a0e542bf839b073e449c1824191800a367c6ee8dcb04260e541cf820f266e0642107c0051b3e0b941718e190a3635920fbc1f708c637ea0fbc0051b3e37746e58213072a0e6c1cf820f03ee0b8c6b285ef1afe47342058db70686)) (q (ReplayFast.packedGroup 6 0x254c0d989c28903120421284b9002e007c03d44b989de460a241d2b7242a097a23ac1c7003e009c0e592af02c9109624184b9138e06944d2835f074e1694817818908ea109451187b7132a0ab424f44b98906255c0d989c68907120449b4205938e081450e445d8b4239da212c5c50f1e1174212448192ee1204241837d138d120e3048601038e071403c867f06d2038c8c189c6890306942408a1c884b10944ae44818902120a259c6090c02071c0e291e306d1120e6ce87b709061e8c4d289b5132a288c25982af12ed12ce1a883ad093f0c548a844839b3a17142128877134a255c4da89f9058a0d4496744818c1e18243c782b3040911d674b898688d3261c2b589e888bb1e3c10282e312ad09763d185d2840b1e4c51141f3840a131a0d2c5a30f520422082c7a91cf900de22c8037122a251c08281b31335041622c8037128e11740138017026607240e5810507c60e8a082c9150afe356c082899d036a333c4d1403792ae00dc49b845d004e005c22c81330c0207240e581031ab60e8c0da81b307c6270c2e2825d044211244de89bf1da210ac14f89b8806f24dc22e8027002e116409981c9039607cc1d1803703660f8c4e3403787e2257c3c782c5006e253c96f895d0f561ea48fa8948806f1e3c873895107a20b1430484f7034a4204291933b0ae6254c2dc8037042315042a18707027e3bca0d2c4f70c121ca40d280370a3e08441f18948834b151c0d285408423167c8fa41f38f1e180430985830ea215fc6ad82110002040c0f9872912be4a84873895108cb11e42a0445d88b211740bd891488bb0d5449b445b81ba099a22cc017004e072c0e28307060a1bec09a443189d21792206c74f079a42a21c2c2c525c90d1e2e6878115790cce26283ff13e5006e00d801107090bde3a58595102909762e2852e845b08b412e418f8666063c64a840d05ee2a6c41390c122b230dc64c8c871ec62384477843117f6043c64d83f122e20d1a218c18f192a103417b8a9b22b2321c017834685ef063c64a82f7037231ca199c40d031e325417b8c730f2e0cca206c18f192a0bdc63989b503722a6c05480af013e02c40b48bc519060e845fd82ad09c647ac64d82f718e6063c64a809f03722a6c4da80a902d20e845fd840d01aa034c36386bb1fe510360c78c9522f606a4647838f20f60fae2a68c8687430fb406681a8856b0ab48a8418f8b4a063c8178c9a831f063c54d82b5191e1894277855718f50ad62d281090f52326415a8e97178a46a42768c830ad62384477810f0f6e2fea0c7c18f056b16943c78108831f3a5c5e285a5056a321c83d9159024a15bc1e68091190632642cc856b0d3212344748853095212ac26f8429031d0bf63d182e2856b169417e8c99056a323c2e0839f8f52178a15ac2fd19321ea415a43858b8a05a406481aa85fb44fc61b8e97178a16947b188e910a6171417e4365810215aa1a5c0811ec50bde4da834b077e16944f382f703390d2e64a834b15360f8c1df89b506ca321c1b385c90aaa323a1b3c1af252a05221b2c34b0ab62a6a1a5c3bf20f648d464383478a9a323a1a1c4fb02ba151217bc72504b60bda199d0c119310806112829d214e080412f432f86f6061218cc521237e147218ac33710a90bf62ca85e109be13b42778c8318f6123434c82fb8856128a179c5a30b82177c96b86f32676298c748804b08e90b962e0842480ab170c2d1877300aa1dba171c5a521e50ad62a6854f192a31ec14fc4ef0bc90a3618c83151f3d09be78283171df509864b88981039e267a12dc0850086006212ac1af04a30e3c0cf422f974e2e2c3cb8baa841f0eec83640558cbe435c342805483ef1c7c1f541f58da2145c38241f3873e1d3c1ca8005060a1c120efc5c10519076e1e091e683b31a1c04484948033006442241d780324caa0eac01924a1074e00c86ee8383006493a41bf803249620c9c01924c1064600c8f2e82d70064374415f8032057a0b4c01906cd00b600c802c829f006435e4149803248aa0a3c0190709050e00c91bc827b006438c412780324662076c019024d033e00c90ee81570064055409d80323d7a04cc01905f501be00c8eb880c300648b74055803204f2029c0190c2900ae00c802a808b43ec30184948073171c38e8784806f018c37540078082110a000c0190002001c0308053038e00e433680450eaa1d4c02a87430cce43ac9a6861500de18dc3248099006e35dc6f08ddf028e475490040998ea242ca02ac019038e1d543a9863b1f66458402a806f800a376410b8d9680ab001401b8d8f1bc208546e180d709aa350201bc005042e08646d18d8d01ae135469d400180a6473400c800700c2014c0e38039008a00143aa85850ea615fc2bc858300022314324803700de026433386151132185c1089197009622bc8a6814708a235cc02a918501e6033c69d40998b061614002857f0af2231401b8541172501be02980010b061614002857f0af2231401b80450072001c030866d072a0e7c03787070a82313493d874280df014c0008005008a001c03081c70eaa0e541cf8da70cce22641838b6c806f001429485310a66369c7c38d72800301140038061000a0e541cf80010a360c145b68019008a014c03087530eaa071c00380010c76185428d85830afe199c2a0803724e201ba040c33711c1) (ReplayFast.packedGroup 6 0x4434212807b037a059c78380e90221109622f848522a63f8a206c71d2489101e1ee9084854f04c415344018262100429e8474880304c44e783dd0a7a263a153c5f108190a364e68699137908fe1e286d2826304c415f86010c1e0a9c3578987057a265430486c5051a071407180d701ba109422c8401080e134483b823f1f19101e757823f1d3510060988977057a265430786090d8a071c2048407080218748548a230d7619d222cc0dd01ae04c4146845b1c7a345c22c445b8c1e182409882bd0d8a265415f89870c020a9c35780e301ae0374212828d09a239e4696845987c6101c8544425838e07140048425047e38ec73982811ca110968348fb705023aaa153c45b026304c44e382a70be6103425b83ed08b10a9e2348131938e183c3048601002e072400f8613004a0a9c3a8842524b604c474b82c107de1a1a212c2a7138e17342f984250a1d0a9e4e386930be64b8421282a68d27271c97081311d2e0a9e15382c08d0b250c4a381cf1289143e30882c088fb11a40984425884a1a12171c469090244fc09842a7838e072406682a6851b0b8c3c782b3051a143a22ec47d08d20812171c2b30f1e183c30482e3057a1b1422742e38f1e1b2c171845c88fb183c30486010c2611f492d450f8d26143a365c60f0c121804309830724b512de1e684b68d0b07240e280af0d091166200845905811b264bd8949012e26f2360c3b70ad61a646cc4307860e271a35ec35706c6245a34dc3c9215115fe2bf8a188d2728743c88a228d0f06fc24046758cea37841048dba8d0b0f24133457f8afe273c3c889cc82d705ac341c5ab019e4202340c7ab078200b207bc03d0bde00ac07b8544894f1a64253467d879a45aa128c1ab035215cc128467b802a00440b2403f807e424233bc7791d250cf61dd833c86870d5487341bb8b920d0a002c005037512be0c78b2083ef1e8c0fb41d9895e076233ac0051b4519c60028d8c8cdf0f64849427b875e4bb20f7c28104f5070e0e181ee8cd34a5492f4387870e48420f8c74d03e108de2de823683af0f140eb466387724452321c3dd1ef519062e593208c5f0dec97e462b8f3a0e32152c3e50f4a0a92311d1e901323dfa30fc4f90a3d13164f9875b098901563cf8054899f261c0e481c50552187c26789c7055217cc09886218392072c2f8860c8c3f0ef4154845b090518760e481cb0ea20f941d1460d8e9e4ba2267c3c9099d120e30786010392071424145ff89de45da2f9ca13036e255a2f8c977006f0e3c22d8037096e11a426186090c020acc8f18525838e14942598fa104163fe2259c207042a3ef201bc38f0c1e180401b84b30b623a3436986b10e6e1c22259c0370f3a12cc2f8845b138e06041a783d1056614f42f98957066f0eac0db83fd066e21522f9c5a322ee03647bc45f188b611a4261c5f30986246a259c45b0a7a271c1578994806f1d3c0e381c506d21cd42f8838f096600da2f8c5b11d1a17c2159c2b30b07116c4e342b38c1e18243008613056611a492d42b387e61e3c23e860f0c120aca25bc60f0c0212da2a3c351058a4bca28bc6f5040511f62c189c688eb0f5c1ea899888d31f54240445b8e9e145a22cc38f0392071422c845a88bb04c44e3415986ea056222cc2bb08021e3c154842512ae271c1f8897714460eac1f483d1132a26d4087835710b1109630786011d1a02e435643078f2e2872098c5ff07e610941bd81310b8218240e2917102aa45ec99483070e52151c2a2857508fa45da183c0d90bc90a3607185e482630a3430487a3089e183c098428d9446255c146834f143a1e4c1f9842507561edc18388f3021e2652183c59d039607143f688e30ec647dc36d869106160c1c07f83c3032a024423484ed08b90a3650e84591b3a255c1f9842508b20dec51183d70f260a342ce83ab0392072c0e283c3060e0c1436d80ff0ec6114c47582a90f8e23f412f428d8f260f5c1d583f308ea0ff43db828c88eb215447789b505e2282222cc3f3084a255c304861308ea1c9c1b783f3084a11641e1860f0c12005c01281b30c1a24fc30b87b70d96249405d89110d76025c731447587e610944ab83ab003e009c23a81650366186c49f8917127a24ac484879307da0bc448888fb055e1f248a8461b8b8a06b223ac1c706de11d41a446178b8a3caa30ac4250f61183648681b3128917fe49b81b312ad17ce2618903036e24c22f8c60f0c020f3438486d30d61177e16292de866f264c19b8a1a8a7b071c0e483ed0a7916162dc877c8b071e54511457f8f2e1e5451440378392072c1d183e9006e26d2146c995130e0ab44e3426f8afe0a341378efe851b0c841468f908aff3f4c1468f048a5f071c0e28f450be23f52075c3e301d51016479810e81d710141ca84110a5e101439d897701cf071c0e280e71b9636341058dac81cf071c0e280e701d6367a2a5c54b130d14e6277919e880b42a41dd83bf080a120429c44058a5e42a42028e288a7f071c0e2853e8a5f102c1df8977082607140e383690c1e182430086130cfe1ebc03c852e8a97287434c89e88a7b033414e45398c1e182430086130a5f496c49b81b512ad14960e381c50ced14860e381c51efa3eec1038ff48a373d3c7e682391cc1145e1f183c12151143e30786090c02184c92d44c78c12180433f44c3898606e40da89488987))) (q (q (ReplayFast.packedGroup 6 0xa9e02b801f087e147a0e3c1c7054e16844f542a7854e45da159d23f11e50a9e0e384ed13d50a7e379831883e700042c341c7838e1e8c0f9859f21e6071a0f9c1f313b627ec14f854f14150a7e12e81c6851b111499f41c78b8a071c2cf919f0bc61e3c26f841b083a1edc4cb8a25021e1aec2df8d4a83a71d3420f841d03a509be2d1839e838f071c4fd4261988e150c390830e838f07cc51289db0aba24e41eb874d0a9e1edc2c9841b083a265c505917b017a16fc27086bb09b22e0c440878f038e10b40c3895884b747ac33480230fad082635c82058f46113a0f9c4ef11e213bc20f841d0b8a193c2f291770c4a28944cb878f0b1225643a685bf021e061c25641d7830e20520eac2cf2509074e08785bf0959074620f841b0e1614ea0e5c5a121e107262e48e90838f107420f8814838b04f477a808e837b045409e41a78b8a03a40d641938846161a0c8c6910f1e414a0bfc0dd0456023a0b6c2c51f8105ae06682a082d31e8c0144017802e05aa0b1c0170d05057e00b868081ef005c07b414f802e188a0a4c01704b5006e00b801a80ab005c02a4147802e0d9a09ec017067104c600b82d6815b005c0564019802e0062093c01703ad044600b81d281db005c0c940eb802e0642074c01702bd039e00b8168805b005c01640cf802e053a055c0170291027600b81468133005c09e406f802e049a02bc01701d9014e00b80ce806f005c0554035802e0272015c0170131009e00b806e804b005c029401f8056005e00b80350e7603aa00bc017004e03ac1b78480802f05b4098897701ce03ac0748057006a183c30484c3002e0a9c30a86c52531005e01380e900ae005c0e4801f004a130c1f481be804f04c44bb803501d6015c074873b01ce0dfc30486010c26072c01383c3090600dc0ea4027930e25dc01a80eb0262058c3988233004e04449228037003e015c00b803501d61cec0bf807b01d2183c30086af0f62069c2e284ef0bc216842a541a792ee04c40e381c50a423cf41058f988223015c4bb803501d603a439d813102c6039c398837f248a42a41e3918f0f61009e02b8017003e25dc01a80eb01d21cec098817f01ce0dfc0e48025004e06fc85484c3078e185c23e8110804f00d4075805701d20714098801701b2058c398873706fe009c0e5838f0be20c3492281a70f62467c312813482c7058c0b6c1310a79058e00f805712ee005c098803501d603a439d80e706fe183c30481c9004a1b0c3d18783037e130a075c1bd00ae04c40e381cb03a20d140bf816d01d6058a0e8c05702fe05b407483e902c505b609881c712ee07141b480350e6a06f402b8017003e3ccc7c88fd300f6121423f81d108be3f1c0b6922300b628020dec131038e25dc0e283690e5e00d20bfc13101d606f202bc131038e25dc0e2805706d2182430091e280af0dec07481bd006a1cec02b899b006a1cdc0c18131038e0714102818102fe0ba439883751e463bb47a18321135905fe4bb8131038e07147a08f9d04163fda074c13101d5015e0c08057090203a2099c19903360e3c2b981ac81d30fcc01a91eb0f61015e0c19135026218840c083f3069e00d43c789770c12007c0e284690f3a1cc4200803722e201e429e90fb066e254434281f2806b25dc0988261006a09bc0bf8208806b098402b89770262005c013826f0a4a05fc29780350e7203a4887813284df0acc02b42618b06015a104c52f030600d2102c9770262071c0e28eb31d86082c7654057826203ac02b417f82fe25da02bc057037b25dc4e3817f8562133a0b1c9770d7a05fc4d6405792ee04c40b1852f00ae1b2a0b6c9770262071c0e28f371f2608247e4405780ae005c01385c502da0884216813482ff0d6c48d416d8b8a04c424081c50c1e18040e482e3227e178c2d081110d5a41f20b1c05702c605b40bf91eb040905fe074818306fd05b64bb8131038e072c1b7928707d212041a6857f0e6614920b1c05712ee04c400b801f004e07140bf86d702da0dbc19a833b02c604cc240857f1baa3d1429290050d36228c13085311fdd05b6013801f00ae05fc36b837f08ba03a618082d9069e25dc09881c7003e07147a28fa10a4a04ec29f8629108e121423f900508be3f8c7f78509056d015e01a86cb00ae00d400f8027090203a41bd86d708b90446098860f0c02005c01286b501761b244bd828d1cb103a6240803512ee04c40e381cb038a0da4182830b071e1cac3fd845c80af015c4bb81c5038e04c41b48017003e03a4240837b053e01ea074c6cb0069015e01a89770262071c0e280571d663b0c1048ec50e721ccc1834057806a04c40e281bd1dda044402b87391e81015e0b680e90e66071409881c71e46015c8988f430ca61b349054111838a04c4776816d1e6609bc1858f4105ce04420dec035026206f41a4826f02da05e477f4349838a0c2c21282e902231204088426f8262071c395834904de245c4d689b705c61e5c4d9442592ee04c40e38f9d04123f42183c1cb038a1b2c10284810b8648a418641bd806a072c0e284c7090a06f436d82e90a1a148c4ce89ff137e0c341e2879708fa284a0dec4c7090a117c09887391e063f84183816d11ad04464cd89a90f2e268a01ac9770262005c00f81c51d9e3d14292852f006a1ce4399853f200a0ba428686290d9a1b9446688cb0fc2) (ReplayFast.packedGroup 6 0x18ce020803d0a3d08a611486c4898f1c5c26346299f423fe41058f44898f1c8439684c68c4b2eb43c88baa8c471e4467a44c7898e1daa310d1f70eca0ecc58a426d8bf209b230ec58f0b1a2afa08bc6cf022d029611380a48c2b0ecc1d88b2c8c27423c3b3460f995a1e4465746018c021e543cb8d128c132cac0da8aaa8c0333243c88cc68bef32d42ad8aaa8be731b4635842b18d117c62848cb48a974b0c8a044958e06152a036c4f70a8201b48e5426182aa1724130422984520992046c68b011a12520eac36f03a9177e35486a30049124e39487310611065e24981968b9f0f5c2e1c3dd17f116860b0806f0b27018404745838b062a7c1a88a8e8b070d641af8c388aff24cc078851c8adb01142c3454b887a4d3a2a1ccc71ec632d229fc577011d14f61a884ae8a7707a4191452f87ba0c12292cadb0f222b62290c6b9081904b61e485ab0fe604b40ce40a5814a023c2bb87f28a230d542ef450da1821ec226ecacf0ab633e2268c3cb0719133e04e93388987130c65d44c98f3a4c1422792270e2a033a263c6a70d420092261c7951a1512ee94588f488ab0f5c22a4437886e111a251c241058a1322241c483094512de5838b1d03d22b9a252c10f1691070e0878d0a808f011c0e144a3808e17da241c0470f7d120602388d084f7238c3a592f1229e15b413d445587aa30921c2c3d9070910ee3cb8cba886b0b147454425836a2d1220fc7911a1510761f287a52175106e3c88d08883304fc66c4307859e0e22042c7a5060d01ae87a81fd00d63362021c5a513ce067402183e9034e02148c6439587ca18ca1c1c7a51c510cde57086fe865702f41c043058d76138c69b405587960152126c7a9085907d632f91fd22b9074e41b882107a60abc0f4928083a3169c056843f21c9048e05e917a808f011c18281b7049a16440c381f5024627440e881d31321074620f841d060a011c7c5888d0b7206d40db891d074200bc20b813f138207444d7412383ea011c18281b5049a16440c38123143e1eac7208d931282074c489412383ea011c18281b5049a16440c48187083e10743a5832b128216e47c581d31092223448988eb057a193c1d0802f0ac615ec2b9813f125a1b6c0e8812312322a4c18c432b86fa0cac1268047060a16440c38a2503a6265a195c3e3057a0e8483680cd082e05441c991d283eb0c142db8047036e09342c88187083e106c20e8f7f017a0cac22792270d721c6c26e87c5109a174c0fa8e0486571e944e4424d8bae0c120fad0e9220601a419541978e421c5c012414986ce06ba096c197025a0e6c0a480ab00d207220e3c0e9035106c62e4806f0361011e0e38a15008e2562091c1230ab60932091c9290aaa27c2023c047143e048c0fa82e7a18244d403881bc8247011c50f81231ffa24e2091d2f5079a16ac2aa81b9233a45e422d89c0823b10d42758fad0975011e08e8047024509362a6892c8247048c0fac1f51271048e2eb875705ce21f409189410f4a0932091c55f0aaa0cdc09142e78eae1754173855f0aaa06e44dd808913810b9e4a092c70642243c1738926865f0b8c2a0412393be02245074047823a048c27f80470ade1202091c047061627bc4f0847b0a9a278a023c1230b9e175c2ea843b0b1e109434882e7092e10041c1832f08aa011c052834c870725fc4c6854d08f6260a091c5cf0bae175421d858f05ce1d2c20c841f083a120c04884a510ea214c42583830ec61b6c86e8122865f280c2a68f63141e0cbc4d5412388320e540918d5d0a1a1de44bf4395872a27ea241c5d70baa10ec413839522b227ea0a7c3f1029d10ee2c782e7083210744748853094a02448ac882713f6163c4d3843b01fe06641e4898888ab456433c84550a9a0fc48b88a0a88ab45644bf83c904ce47ac0cc82270242039a21dc419083e1b847b1888b0a21047608e8a0b087615342ea845489032784200d07b22b20e441c780a9013e100222ac79113d60b9c4c492c713f510ee50585530a9a1554369838f01620c2c494892105ae13ac92186fc8617115c05885af016e045418544258832107c20e84a310a623a41c18764823b04cc08e43959ec6269a099c13322f6048408a8366823b24e42af855b023a27ea0fac55b13f504762128757011206e44dd40898b9221f427b85ab023a42040ce851f03361bdc1c78395087607d40d6808900dd04762e484f7023a04b41cd8ab300de007c22a81c88737172427b85ab035606bc12a806f0736495223ec0bd08eb087c20342e78d320b9a234c3c91d1104ce0aa917122f604cc1cb838f01920674989813c88b717241b381ab08b6095222ec5c900a20f8c8609135029206b222dc09f00dd0cbe0aa8123065d11662b582ad213110962e48146884713ec0ae811b118d055e0a6815702791006937836701ce06a2128c36704a10f1e79687648617067c1c78367035209540a8830b01cd0d9e0648366873f46041258367818a007a1a6c0e723d50d2612583e90b5606a40d7815b0afa04f40e2830e84970324125433981a6387a19bc5cb028d0c8616b8f7e861f014c919430b8afa071216bc0c905ad051e1df83e3028d0c1e19e824c860b071c50a4301a3d6430489a81491efd0ba6247802485cf106420e85991dee15aa0e3c1c7268a2722171cf7f0ff2190216bc0c500a6115a15bc5c12395)) (q (ReplayFast.packedGroup 6 0xfc494a8f7f0b1a17345e48cbd018a1a642b588e9091a138c42984a9018602441874487836a155459443298aaa00042148427036a05ec042861123d604fc2e58b4715f215ac95587c311c22c7425b87070651109e2e583f1252a47ac7bf87510782121c870808b084d17de3498683258e17da349c31f08511a168f58f7f0cf600ac0cc453b87b214ea306c2bf0be910a60dc842886df16c43a783c506dd15e6066864f04960e842b9857d02b607140934277815e0f2405a87f30332092c2bc811b00c248f2113c2cf07d2183411383c324e609da1b7c6f5265a48f41b786892112499229dc35b0a7518661e086188b530dcc15c4429885200042aa8d0a8a3b154465a44298852000426ec555197510a621280010d2610a2253c5a9184510a62aa818f07b60f8c1df84e309ba0af432783a10cea08d483681db0af615cc33d8be706f21cdc6848ebb219a461c28e80910852129a26ec5b900ca13743be92c725ea1a144794693884a000412583370aaa1372343cbb50ad630b2342cd0911c615ac5f3427786de1bd437c92c3013203a413b44258aaa00042124675857a0f8c112860e8b534bd460e41af87d206bc0d485730b51183e06685d9a5660e822e9c2f1021e2c022d4c24b0692056c09e9095007a066a29fcadb0f2a2aaa292c78f0ba644da100c2bb054600dc1e590b504010ca641b83288003172432780008a2303fc83f445d95b24bc4555441d883a1e5c5a840cb818e032c00f441d965a1e44597441195e215ac5914337877e3f0c8bc813c828f15ac57d400180020a940a342898d320cda0d8c3d90361051e0a38abd036a000402883e30b9206b40ae8367252a051c59e813d007a48b20d8c1e9261d051e0d88c2f0362000453d81b51616172422e918b028e04b43078c2d17f6307c2888bf68363000414481b10b92051c29f41b1a31611741f183bf0cea1e3c2ec8791083a326436381b117561aec0f48fb8851300041448adb000201441f1852507820a24342878f0bb20cf42d4841114762a2c09b8ac7057e034c06d810b09ca38fa342c67500011496144852515b619d6028866f817a14ba144c1b505122d3c0da8051017a0f8c1e0861d0f56442420e92f70a5e17640048afb15d6073c58a461d87c60afc0ed428980a202f40da861d169e16e429785d90511187690e878f0a5e2d3a144c3dd0f222bb457e821f0556123435d82888c2b15ac34c8097066d183e3c88c2c8b870f743a6930a8adb0ef415f8e1e8a471c0c291455f94ca15ac56c4545872e421a29fcadb0ab6340a263cb0b0d762d3a22cc7a11da5107620880db00a10c161e584c683a70d5c0e9411d8b4e0472179c4e30ce9069e1f481a685db1ea417942b5874e1852108c3bb083907be1f8866e83271d340f7413982fa04e2005c4630015022605e84068003022400081b9068d02961ac8c82811300042718caa808b0ab4532400188b202940dc85c92316064c30e853f008a2ff415a8a7d14e629fc53685b7025a29ac1a882c505da29d427b85ab0736022410880c9018a00042b642ed875a112c3708f6305522f4c47388e90a1620c44298eeb10e20bb43488699012207341318a54856b011405281b908b2064c29f918b056a2b0454a8abf025a043c54288f311f60d4447187c91ec6076455b92c714b90ad6052918b008a2ff40dc8459032614fc30e918b0b9204b415a83050736032406280ab061e0e3c054843380de06b2182c12d2316172418280bd035e06ac1c7815d02c204f42198684860b151418285828a8b058c1828a9f151e2b2c53486e1058a0f24057908317a50ad654e8a8d15ba0d441d382c5060a043c05e88f511f606ac41d87c9027e0ad2022c0a5037211640c9853f0ba610347bf80450d7202f40968abd15b22a2c563867521f23d8a29fc78f0f2a1e5c2e98adc832717243a7819288b30294211c1b905ff06dc51d42b59c4a45420ecc3a9056903562e484f707362acc06480d5061d058e1d68458814b18240ec85cd014a108c3d840458f1e172427b85ab011200042c3839b018a032402282ff02c50e6e2d585c9073602a412a44238b920fc47bf91eb252a03140ae813d061e17da052d18b0c1207642e980a5084631ac3078cad025a30f42888ca70abe022464e442383b218242e980a50a8a462c2e984230b861a1c044853f0abe2ffa343d18b0b8614fc2ad8c028a7f12342e486bb17061a1c05e80a9013e14fa343c5c9091a1aec5c180bd035e06ac219838f0d0b4a4c037454583b21802211d18b18ee332c09686011892144465b80890abe3292096c5c9084604b4054809f06ce14fe03781aa825b1724211868104a201bc1b38432814b462c2e48aa314de2a445568aaf07b216dc3c886bb0efa0c1447980bd11c606bc0d5856b071e05740b08a59027a04b40528199154a03ac7b18a8088b700dc13241d98e9e172430481938b6243048ce853f013e116c037819309f6076433e87290a891a0e0da8b2a8b5317241c684f70b521c04379838f063206b2340c3c50256066229fc5c90e9e414c2d890c1233a07640c9845a886706bc1cc853f04a906c687a81b082b30564219420b84160022224c041089106c6952929b036119ae390866a8ceb16dc73d420b9f6a3e541058ff08ca71da43508acc8c5b18b49684229a3fa08a20d8d2a5223606c2320c227011d) (q (ReplayFast.packedGroup 6 0x644613447d88ba32541808d1107e6125c0b9847d1a0e0d0c62f887d0aa233fa23ed0c1013e46745f6802f0b9201bc61381ab0b7e1aec1b6847c88bb0fcc24b81730156462c67f85511a0d0db61568bec83ff0db40ff4307a56a0c16442843a84c309848bd42b3891a1aec12242478d7608da0c8c21f055a20cc417881d10ae091c0c881d884f71aec7a841d383a61322129c6c720ed089615d82250ced08061d6835104f64cba0b9c17319e5064e47b8407104a064c1424089a11a46042d9808882e7330422e877502e644dc02a82011a1e16641fb8417044e341c64a92eb05660bc2113c2bb044a12a2100c45d0eea05cc89b80551a1e309c1d68ba7055e0c1c24f41d787ea40ca0cdc121033505ce660845d00aa05cc5d3820103ae0d5c1ae8c95044e317a100c1730eea08020ebce8d16960eac2cd8187174e1dd43a68c27055e127c3c784d119fe075c64a81e90d8e12342df86bb048a341c8bd8159017a3e94143830510461e6c62342458e9a13d425692b483af134467f8e8d1696166c0c383cb06ea089c84683e92316317c2b983891a0e042c3b682c3091a075c36d882d25e505ce3a68ba717da0ea4158817305ce2d2c04b83f70c9e0e8420b8d070b7e15cc09f8c950e160d5c120878f0fde317c807825310d233fc41c92d710360912120c3d7260105ce5d382c104822d2c0b98307869e0d5c1ae8c9518be07fe1f4830682e72fb404b8187184e087c5d382b107520f5c3a6855b192a07a4282878f09460dec8ae8f9102e607fa251cbed18be403c2514505875214122adc09706ea46040688e5484832fb4613821f05822e9c15883a907ae1d34860913b0122469462f900f06ba362c1208f3310320dd43ef85268a0b087c156818707ae1d3435d810f03e223cc47b88550f76209418981d8865742348c085b30655055e4418326824b456409281570309132642a91508953105c1f6860e88bb1174688438187f60e02137c26f1ffd117602a845b9efe47ac062807501cd0e061fc8fcc84df0fd4818420980e2007a100c3a107da03340a58151040107de03c833283eb1e741e581f480ab01549a28ad4838314140ca41bf8f1e17b20b2c21f055a0e0207cd2910ad5015655e8aab15aa05942e287b71d2e29ec51d83d5030e166c1d5848d00aa2b6c3a686bb0b7e03e454d826f03822b6408788f311ee23ec3f688e3102a1f143e4845d0ac61a440fb8acf0412058405e8b8309be4a0c8cf81bf032905868c6918f1ef20e640b0815d08b508261548e4d07f907de27a843b158e14e455a40f995b616fc3db8a7b0d761d3474b8a3b030e17148c583e9159e46340d680bd018a08240e08b83021e137c479919f102a13d456340559d2e28ec0c385c50ea23dfc8f583f10f4607dc12e80c900aa113c91382210dae2a6c5678ad90e362b1c07c874b0d3a075c545882d058a0d4433142098e9e168c1e58f1f0f521344452915f21ad075e2dd914482cb2b5425487570f6e2af45558a7b008a059456d81c10102157a0b2c7b714f60f5455e859914ca1d5c3a585c51efe0fc405e848d0412157c3c787fb0ede1c7c38e86b9044205945679191158e28ec2dd882309ea075a104cf7f017a0f5453288e1104208248c844a995b2168c5328abd0b8a3af456d874d049a1ea43ea8a3b0bda08845458acf09522b1a261c1f702c912a62de8252808b0114555443b8b76123427085da886717242194253830e33b427a8252883f29b43858a76883704f40cf43c58576429a19fc67904cd096e52b81e9148105963d1844f04ba16940b241c195b62aac3c98ad8837f141456341658b960fc43a8825a81f7389c0d840eb878a1d441f885cb090e47ac94a8f7f004619ec0e081bf01d6022c22784932489023619f83290ea2003c00083f10b9610948f58f7f252a19ec0b2814f01f606e404283a30b5619a4046844f232649121d1cca90aa2329a198d1eb04963dfc0ad813d0d020d9a194c00f19ee003c19481b919550ca6198800f07c60ca489a90c1233a4bd428381db230e034c0d443498f560cf2198c00f0c46000419f832919de320c1a18c5710fa0cc219fc001001e0ca467780ab066315446734329836a2cf212cc78f067903d6115801e801f06e4194878f000203d400789f70985003e194800f0002155421d41f589920fc4227922723d607d4902833f24e503d6341800f86521e3c1f183490e9e0f0420d800f253e0964829910f226a430431a80d30d6206a434483a3066203d220dc00106520d2420d878f243a109a20dc34907820f8c194878f000206d42078b45069e0de41b98235169e2c5425784a916150d261948001083e1744042878f253e106c19e8373243a156c312818f02820d246898c65185a1c2c16281e90d76433a1a4c791185e319c1a48bf4883f0ca40da878f083e2d348f58611243a0cf4943813f16162bec58a8aeb095e0d2634c83488ab70efc11a443b887632f2261c5550ab6130c97a8cf88b1b0eec6ca441f969e1e445a6441b8836107c6864545858a14ea25bc2ab25590d2610f82c5075e073c29d82ab262220e2055c24b06920314055830f00a60e44054813d01d23ab2254c2c522f901fe2a2807e865306e41944487879202bc3424429817a0a1a1c2c14107090ca621485f7036a0ca424383011655121e2fb83290852000424385550b96) (ReplayFast.packedGroup 6 0x28b4096887d14c2153452f42c983720b1c00082c910fa043c47988e30ad62ae42a68ab6859306dc0dc836514650b1e11f8422854f06e451d4233947a04b443e8ac881db425c41380a9013e03b2117c07501dd08b61578357048102661e1837b07d20b3c26d86f924e6026210dc37b0df618bc71c87470e820b4c96441fb865216b43f741e5862a076205bc73f2179029e05b84570da604541c881fb014d0536385832c813b16743a583af012e02742b588e111d6149c3e382dc819f0b141ec92ef097902fe1f18417017e3a52060c5a7054d02fe1c9860e813b1a6404b919b0ad5022e62f80cf078a0af496d808b013a41d415f82a9005a28445f68d0f201e309c5d38b4b1a220ebc3a5821f030e0f742df810f0fd2101c47988f511ee086c05f80c1103605349778817104a0d8425b86950d2e0b2416381e5012a120a045cc5f019e0af4045809d20ea0afc154802d0f1e4b6c36383e317da343c8078c27174e2d2c1d7821f0e96061c3f48c9506e636541c882eb16d62b547a8810303df29e476a408b98be027406782bf057a1e3c1f1808b081e0e9483a844f0d720aa40168bed1a1e309c5d38b4b043e1d2c0c387e9250e32520b9d1fd0bf242f2067c0cf198105361d9874b0ec1044e0a6880a819f317c0168d0f019e0d741af8b7f149e035c8c040cf813a044c0f782bb01660e9c1548c2702e60f545a5844b0b3a33fc0d98f250b4e2b54348849f1a220fc42e591eb08064a540a580ce83df044c15482c103de0d7c1168b7e83df00bc30883a71a22341c1eb82410896325467f8417015607ba10dcbed184e2b5464a821f24d20cac6884173874e309c1ea91510896215467f88ef0642043c68840a7803e031c053411398be00b489b878f013a0aa4117835d043647ac1c68403089e489c943813f0d721c1c38d871502e62fbc64b82bb10d230a4089883d104a10a47bf417397da32542ef82c510d205cc41c8cff105e02e43318b4a843700b489b82330a1d07ae16b839a83cb07ac1428645043505ce2239125087a0ba204ecba708fa027415f8bec813b317c0b981e508fa10241e282a9005a027415d92eb17de2f645f88bcb0766117204ec2c108120f14154817303ca33041d3809d10ae238c251802d1a1d128e7b18cff03664b1c5a5447d88120f14154847d18be0af401682a9039e343c67986c1043e309a23ec02d04664bac35981730f62079444b8f89039e318462a8c4318c62edc22ec599266110261e2802d226e0afc15e86b325d61b1c96d8897201e3e0a201c0db1efd022e8f583f10ea210242018f7f244e113c0458c34878b035c7bf41e5878a07945c444598c1648c438243cd80ee01cc00f43c586c20d8c621439d81e6458a1c6c0d31efd099e6608c27055e2e9a016c02d0c3a099a1b6c67b2341099e1338cc0867f4c7c19f426784ce0db41e64267805a116428b80b30d56080c3788ad504ce078e0f1826284cf0e3422c8ad5005a3a341e580b30d560f1410186510f561bc428b874d05520e740f18267043a2d2c6138c951982317c5d3818707561aec3f4439d805a080c37883cb01661aac1e2851703c6099c1ce839905d5078e03a81e288b300b402a845d02e50e3622c838d005a2b5c662845d857e17aa22cc38d005a1d5c661865108b205ca077d17b01de0d9a076c0e70aea15cc0d681ab072e03241b380ed01f90e36016838d0ca21e74688438d87e605ca1b6ce8d0059091e1d7821f048d0bae1ba838882330b5408c8eac84f7087414e41e586be2dca03fc3e9049606a40f280e4805b09ec016807f198109ee1b68d11005a33041e08c5f0f560bac1be88db1b262e9c80792f7192a309c363835304f50bae0168cc10f564bd467f8bed18be0ebc1b68d1115aa041c5d3900f16d6186464a82c505d620b44108d93184e1aec0d8436d805a33041f28ac5005a0db4660407f86f20f0488486f500fd0db61528426863313dc18c41c787d2071a0f2c15b0159064e275923a805b0e346798bed0b5a0ea40c9802d1a220db464a9139169606cc017864f07422b54683857d027e05440a5870b015a01e45d38cdd21fa0ac41ab844d048249f462f900f03ca0b144348e471072062c97d436d83260e34679841708f907be1e68ad4805b0e34679802d03272fb41d4838d19e6309c1b6821f08ba32540f791391696128c89c8b4b030e344461383d50b5a1aec2df84a918be49f424f8193021d12a63a682c5046e1ff40918d0683df0e346799139169607bc251c1b315a907be1c68cf317da309c1b6845d192a172c2d684a307aa0ea423d91eb029607bc42a83fd0f1e0096913844f0e2a481401284fc83df3254613836d104220dc3ce81ee89470d4488b8c5e88bb2fb4613821f06da0ea41c68cf325aa344422e847d95aa44e41e6445d8d761d341f483d5227246040a98b4b017a061c1ba87fd0c860b0c52141e583ca4294260422d819a4604544835d149d02761fe915107ae30aa012c79d0d4a18ac37992d707220e3c36c869f013a00943c386570e79033e22384bf087e124400f402d87de1e74352845d005a0e4423e80cf045a009223ec79d0dce1b6222ec6030d7e133a1c6c3f3092e05cc1c683cd83662d2a1c6cbed07520fcc24b817302ce16c41e691352182467407f809108ba32541ac847d0f1e443c3f7838d0db6317c8c385470742))))) (q (q (q (ReplayFast.packedGroup 6 0x16dc0078cc907ba1aec3be88f311c6150a0fdcb2b01d607ec8c09269046507ee01280eb00460f3c00782b507d61d447bf91eb07e204fc0a58b0b07aa0b7425782c506a20ff442a8837064e1c1c922860b052d00960758409036e00940fd918b029907ee2db800f030e30240fd917107a2332435d84150ef907ee6648c09030e07ec20ac8f3179a170c63941fb83f6070a204c0eb081200968f5847b02960092204c0eb081210468c08233817a2cac5a783d7076a23dc4128b0b05ba1aec119440981d60fae595800f17fa2d3c1da88fb0f920fac203c2dd16150fae1d3853d07f90ed60878b0a81d7008c1fb86110742105c047813f01ce01dc07581b7076a30fc5c38cb7196231b4162835313a90ed62ac8c9e824f023445c4023876a0fac04682d9001e0a2401185791171008e1da83eb011a0a2455582d9076a003c1d083eb0002008c32785730846017c09343eb876a0a2411f83c5884618221dac2d9074b031c007439b8a9a32ea144c2d9041e003a115c4bb05e105fe14481e081eb01d400f40c7874205440a5864f0afa105c06683ed00ea039c0bf80f48147104458c408f8456031c24880a3011d0e2e3148673096618a2107c379041d0b4685782d086ef0fb42ec436f807a450207ac0f523a50dae2fe85f90e4d0d2603c80ea841301d4104424991c223a4293881d058649b412442e7811a2ae2143c187091a043c10dc8f311c60bdc281856283ab087c155909c81d72d042ac8b368133138c59e40858a9a1564607400f813202140078bf7045e30241f190ab057e1314610854d183d003e04c808517ee03ac0078211074903ae53d823f036a2c2a007ca6f001e3002042c1d508b60212012c5cb004902160ea80eb04360a1c042842515150a1e10d907501d60a1a0eac0eb18ce086c17380eb03aa0d24303810f11e6238c720835f977a315c2b58c64869303ac10d82e703aa181c1a441d59c8207521a4c0eb043641d458a818705ce086c1be810f11ee209447d86bb07ba1d341f180eb177a087c1da917f05860e245ba81b1186d0b9e10d80eb050e41d41af4287951606d458a41d191e623dc7c587c503a10966337917a843703ac04c8c4483ab319c3c88c64823f225c1b440eb823e116c08f809904222aac10881d501d61a0a0eac211025a1a0a08fc099023e075410d83e321560afc91a84c51a161534681421b87ba16e41f190ab03fe0afc15483770776103c3c79235098a086c3bd825911ee20942a68c8717c21aec0d88ba084b316e41ee877b11ee20940328c8f174a07a41428287071602f420c90ce84370f8c85582bf098a07fc10d870b07d5086e1ee85b907c642ac0ff82bf06ee0eec207878f246a01943be88f7104a323c5d281b117cd075611781d503ee05320eac5cd03aa1ec41178517098a05320fdc2f118e50756117821b029b32ec2a68cb4823f026408f81fb04b2053451d814d169e07ec0a685b703a908ce8c88afa83ab0f8c1dd837908160afc35d810f11ea23dc41d882503aa15545a241d587760f8c1bc840b05520f742e481d500a206b405e813f080e46441c58adf0a762bc20a6c1fb029a41d41ae414da0ea0ca4283823320ea0f8c1bc860d021e23cc471814c83f72aac194823f1655047e08f878f05ce09640fd42e78f1e0cf4300411f8132047c0da83491555096e2468f8b03a314ac26b411f813206d455583e307760de420582bf15b6043c47988e3023e2b640a6ca6503c22af208fcad9021e23dc41288f311c61aec1ee83bb07c60de420582bf0b2206240c383b90ec61b6c08f83bb14a229940d8930f1536079c167836b0a96105208fc10f11e6238c3b186db0eca1a441ee874d07760f8c1bc840b057e16dc0e8811f26a221b421e836724ba06a416182cf027e1eec10f8a5704b6053453041d186f20eec1f1840b057e047c37d805110da0d9a076c54d158d026604c8bf701da116c0e840258f3a16b401241d181da02640e886c718ce06dc35d836f05ce2c521b7cf47036e0fcc2e687b1162a00d4359808320ed0746076830b01320dba02bc0c9018a49bc02b81d106cd0dbe0db8b1485c71304171922e86bf0ca454540ed813206e4545409981320d7c1b7839b01da07dc0db8b070a9a2c121cdc36f07360e940758425145d0e961948a7a873706242128a7a86df08bc0004361985e0bc45fd421b898a0f0c10d435f813206dc11f8b0a858f0abc57540998132116c163800101d6023417f40eb866203aa16ec2ad15f50b261568bf2854f13ac0648367015a10da04cc099054e0b240db8e8d0a2e08bc0fb82d285933a340db8517011a28ea153c2a7227606dc11782dc854f0fcc153878f03f707ec29f42a7854e0b241aec08d15b50b260db9139169d0a9e0db86f5054e02340008a3b06de19f48608691012229948ab8acf095e4a3c40c42a7a2720a9a04cc3f30c020b240db835d01da2d3c1f985cd0f620d7c363837b013208bc1d680ed0d7640cc1b084af045a2baa1b0cb1d06ae2b9a1afc0ed16990d760db81b905920d740008a3b04ee11a405780b502360946946825086bb02e451d432b8ba61292164c3f3037206dc16487950f2e10740768adc85d706dc5a742e9894a1a3459d42c9859208bc07681b705bb1314169cb450a9a2d02164c1b703720b2451f812d10fa2b4c2a68aca859306dc0dc82330592) (ReplayFast.packedGroup 6 0xb1402b80250802051c0a9856b03362ed20a9c01f0e96003c1d980250802015c4718147030e1eec60c821f17b5051e0a38b3c81d7007c02b802508022d3c67b861517e9007e00f80eb004a03d40db8c9925ea31ca07ac41701e903ae06080f5095d030620b84ae803f009402b801f0182054c075829725ea04645e440eb836e00942008af9005e03ac0e24153803e03042dc815307b600940e88187036e07540f085c311e61dec38392cd1a124bd465d41e189fe04642538c0483ab00bc05f8cba83a3007c012840103a20a1c97a81191651074600f80c102a600941a881d103ca07120e8c401031d07162008119160d063e0178b4482a700942008023001e00bc5898c5d25ea06dc62040c1804a007c06084011692046603c8150803f015c0128401003e09ac007811905e223cc47b87c502a6063c0db81c503362f1a0e2c3e3158a2f740cdc6bb09c6064e2da825a831f2bf497a818f15e5054e0128401003e0f64135800f058a046417888f30e9a4bbc0c383af04822cac1f18ac5169904660128119018306dc66483e3018104662008b4e803f031c585801f05e206dc06388f311c6015c60483e3158a1a1c0fd40f586ea074200fc025003e30c497a8ffd181606dc586401f803e2d3c05f81b7199102fe15e80be81832b146894057804a03d40608057191e046418580250102003c06080571a160f74032858511e62f9c2e1818716890466012805701820204610405782a213ac02b40c18182009407a855300f231ea060c0250616020407a80c1001e0ecc08c8153038a061c2c782f111e6238c2e185630eca1b6c348819303350716294858f03aa23cc47187650ec61a4436d81930aa62cda0a9c0250616020407a80c1001e0ecc08c815306c2163c47988e30ac61d9436d86910326154c60841538a52163c0ea88f311c61d943b186910db6064c2a98b028233009407a8c9b004a03d406081190102003c0a98bf507b20b140c383b30b1e1d2c10f852711c2158c3b286db0d22064c2a98ce082a70c2c5a74119804a020461740f5a302092c0a980c5023203d20c7c3a7046606dc16e4057a2e245ec1cb805681830094060818f0102003c18581c503c2096408788f3050e061c14b85c3192248d463a429797d248d45e74287965a48d45a342599a1648d466441e180462efc1648d13021e23ec3e4915106a206dc59141c5804a0204060818f001e0c2c0e28c9905e223cc5a681870b862fca0e2c0c11a25063e0408c2c81830094040800f06164bd403c80c102a201946108c8f19760f641d383511a16161447d81b70f920b748a8415189ee0982060c0250102003c18580c102a2154c63d415182a22f342a98b27194a061c123415182a2063a0cdc55317a9063e0db8afa82a30e9c156823305d5052e1d3823281830094040830b181206dc58540818c9e0e84047857b02a2052c060402588b6066c5f080250336071400f800f06160ebc0c78d03010209640f08d0084b34c541e38ce8831f063c0cd8e411969071600f8c1e8337063c012801f001e04cc2a681c50336342c1a58d08833704cc7208cba831f00940cd801f001e0c2c09983a717fa09640c78be517622f7c5eb8bc1021e1c2c29782c506a208cc47a82730649063e0cd801f001e0c2c0998287190a30746718351031e058c67d42878336007c007830b183e063c1438c8b18fa0d946444287855a0e9c1a882331a0a058c6754259804a04cc12c854d17cd0966012819b003e003c099854d038a063c12c8c930696324212cc2ad06a24bfc0ec83151a19071600f81331841063e00f800f033644d486080ff0122063c0c8c21f055a0e9c1a8819103b2151c42b86db1036427c33e419b803e423412583e906ea15cc1c4839105aa106a00fc64f074203342b9857d02a2052c09e81c50336007a0eac32b0ba62c1a0e8c3e903a9022603a8366804b116c0124085843e0f6404e4025804a021404481b703a20964143923519f10a1e6538cb122f60fdc05e852f1805096665b923519f907460448085004a340c67385d5018e16d42468c1f021e1aec0e84241855a08ce1a88240810b00942c58089036e021491a85b70a9a0e941198259018e390468488ed050e2eca12cd23519dd08ce91a8beb19e223b47208d0c83f72b1460d40858a9a33243a685b9046602148c0918b017a32a42978c04810b008c0fd8187010a0a5c5e48259175d0a5e2e785b9030e33b43f587f511de1dec2c287070b721d3465f857109e6311a042cc6b178e02146004233804607ec0c383f719522f2404b8ced091a1fac3f8884b10a6140443841fb801e0fdc6204089811248d416940898112104404483ea81d72bd412c8af881130fdc16940858b861012012c45b004a03ac7208085030e031c0fd808883ab0e2403a82d5073d022668181d517c2087c35d808905562e820eacd03246a075400741fb810a031c007923507c607ec8c08371071201d416a836683f716dc0c381fb07ba1534032877d11e6238c7b18c910b862fa20fdc54d1a1507565f08c87048e33e2042c0c7183e031c91a8079010903ae01280c7001e03ac0fd8f7f24d2390405e8b4115f62d347b188e1104212bc1ec81d515d507ee0638e4116822d3c08788f311c6003c7b18b4c81d7031c585402583f606dc012847b196a06dc1cd402581d600940fd81b71812)) (q (ReplayFast.packedGroup 6 0x5c00f83c5003e175c02e40178bae005c0448001016206e422b809d0172172c32791eb004a3dfc0a780f300962b3c38e840d02e60a9c93b832e802f0b642eb8089000202c42d780c30b8e1c7400b83010c9e47ac7bf840d0172115c0ae8173223e0a9c17140178e3a171c3a884f704621504247849100da005c02986610f1a1ada061c5d70002022400f85cd0642030a04ec5d7013902362eb80250002078453b8457231603fc2a38a6c803f1e94074800f003e023483a817f03220a945a24191836a007a0bfc01f011a41d40b383e50ea214a40da85510b961e9494387c3089e487492387070d721a2c33485a716162b9458d80fb15ed007e18f85d7003e00941528ace82af175c00f8ad882ab175c83a8000829b0b1454b40fb81f60d4c21a414787c6201a093c0510376093c98340ed8556087c1d881cf0486206441081b1036a2a62074c2bd07c208d4209839306e6183a064c2ab039e087c3a583d9058a0d4c86287590ee101a687e8f7700d206a205dc67b230d02160428afe808b1554012c089004a008c5454025800202240128045064203b2022c0250c2202ec01283f10b961d44294800101122aac2a68ac70b4e4aac334848f0f4a491a012c0c90002153483a85290112009402283a0804b0324000854d0da60e3c05c90750b6a14a404480250352011609f8189158e02ac02240c98176049c1d987570e9616d40008089028e061c2a6814d074204fc06683ed15562b6c56382bd015a2a6c16283db05e21c2c19688f303ce09ec3dd40ad81920af4327857d0ae60e84047824b1c3e056c0748393015a10fc02490bf0981053609380bb028e1b1c0c383b30b1e1d2c16c800101122aac56d8a7b0d760f7408788f311c618843b18691029a299412392ef15360b7c17082db06e607bc7a8414d877a0afc2b680b304ca2a6c10e8236828f022451d412780020224093913915b1049e09380890a9a051c0448ad8828f4bd45634127811222e205dc08905fd027689c8000804b02f416b8a5f154a29d40b28aca8003009405d812701120234000809d01ba3f0a093c02501760afc0448001011a049c0aa838d08062af404681470d662b6453284e51ce1049e044808d00020af409340bb829a1844012814d004607d40448001011a173405d82bb01560e841bf867b028e04fc0ee8a8b0552055c0bf91a3039e3d5400480e10a1905fe5268a53148e052c522414d829a07d401292c705810096012814d811202ee000808d013b2b3c04680ec804b009405d809d25ea0224046861101922af456c8adb09ca05fc53240c98ada19d205dc025011a022430883a1027e07d40c4887d01562a2c000808d008b2b3c5558adb00ae12ba012c00f008a009404ec1d5066d0096022814d019247ac09f8f7f018a02f42e58395011203dc000808d25561e943e1889b0cf60db490e8413089e1c1c39980bb03ba0d3c35c838b004a0274525414d81120234000812781920d745678089011a051c51d819315790326044808d14f5011604480451efe0314064812701a20c3a022c08903ea4b1c0558191029a07fc0468adb011a011404681d314e5064604492c703fe02ac000808d218244d404880ff03f629dc5308191153107ee04492c703fe02ac04681fb15b507fe0468aaa83f729ec022c04502962a6a0fac089024d079655381b7146d055e5348a6114b2015c52b409d83ca061c0ab821f012e027472982711cb5055e52b82f3058a0f640ab41e583ca28b2012ca67153a28f40c38025019d079617990f90ad5078651781b714dd0756064805f19b1074e000808d14de29f452a841f05a215aa0a6c001011a29dc5538a6115a2053422a8a99043e1a64156820083271aec0c9810e81130174303801e80bb01e402e80891946154c65d419391e623dc3e28192811309848bd84fb011101760db805c83a31aec60441c5830247aa060c3a7055e3dca02ec01f0c0e017204cc2bf21c60e6433b405d803e00d4595801f006a089c06083a700ba3dfc8f59269017a04fc58584af06a22bac16381d280bb017400f80350132089c06085b7169e2c2c59e848d076a1aec29788f511ee02f441d87c5230245ec26b84af168a14cc298886880bb125c00f80b908b601720cdc70b0455063e347833e82db16540b641559c82109a0a9c035090d053600082e6828f0d1c02a4125877e41b208ec41703fd03de16c800e81d7059c194408d82ce0232063c74f0ca502fe0ae85a080bb2cac00f80c1044e02cc02e858f16162d3c08788f311c63d8c93f8b410db6046408e80be80bb031c0db8cab036e331c0db801f03ea007c32882030b9a0a4439b872900f205340aa917b0b9201740c280c501ed031e59e8b4d003e1aac1e5913d06910306113800e817f2cdc2a98b4481470dd40924085962e073c5774057858a0d444ea40259ade062c698401f88b6028c042801f00ae009408c840101ea31fc5e186151639028e051801f010a015c07a8c830c2a2f12051c01f017e021402b80250eae100407a8b250146238447785d2817f030420b8085017e06dc63940c181820216012811900ae007c06380eb001e10040a3808517ce0f6c2dc8cef0ad6238447780650ef902160c38beb19e20214612414795f20ba458340eb818e0094200818f036e0752063c01f018e003c07582f111e6238c47b87c507b6) (ReplayFast.packedGroup 6 0x3fc0b640f587c603d42e481ad02ba01441b3803d007648b207ac0f5020e03dc66c410781ee4aa42b992211d7503de06883e3077e06640cf8573255206b40628019024219ea07ac3e3077e03d40cc819f0ae64aa40d6803d005503d61df80a9013e0ce40e340ed858a040c96e4083826e07a40af4045808a020c0d28c64810701142e2808318b603b42cf87b722ee185c5fb8221205e13bc62b878f18ce1aec6288305021d03b60418c5b18b203b42a88a8a810703d4622804501063a1207ac0f5162a03b40d98a8a81eb041c041c04501ea2c542d291a90106035462c408381ea2c543ab878f008a16942e28abb010503d60768a8b008a06cc07a40ed81ee03b462c40f7838203dc58a41c18b2a070c62283ad008a367461b87b717ee0f643a581870312015c23d917b18ce02f430b85bf0f261aec62b810f091a23cc5c187ed11c6205494181c10ac5070e9a280448003000496d41bb8002099a045c001011500b6000802c80ab000402a41b980022daa0dbc001201d06d600092ea8363000450841a98002159a0c9c00109cd0646000856082ff00042b4417380022c7a0afc00118e1055e0008d0682ab000456a4151800228e20a6c0011711052e0008ae8828b000458441378002301a093c00119e5045e0008c948213000466e410780020b9462f40f78002317c2d280ed18b217fc099856518a103b620080ec81eb1ebc62240ed8002317c2cf85ff22ee054408080571889020e0008c5f18ca165479585e118ae0d7c04184df09de12344748c5110a60bea075ccdf19461e4c67040c38b82072a05cc7a3028902ce1f787fa81630e3c43d40ad8552146c11d823d1c8902362d2923880db0004660805788b60004036802d1a1e00041d6806d005a03d46838c5f226e34445d38c9500ae08b409f83a1184d02260008b4a80db01b43d185e509de40bc2cf8ebd0f6e489c92385fb0932071408b406d80da069468480890f6e3082044cd0b0f26316c0e188fb0f9203045d2406d8c2e0694036808919ee344c633848d011a1e3c2f2887709de340c2a78ce0811b16ec3db86c701ea326c16283510e9630bc2e2801b0756061c9678d030b3e467c2ff84df19c243f42268bad03fa03040f488551f6221fc3d3827d09b102263db80f5030e16f4044808d0f1e1e4c084887719ea30b464c858905663402046c7b701ea0eac056808d185a32641168baa815b1edc07a8c19190602761168b9e811b16742de874d0f6e03d42e28187011a2fec1b08351058a015c47988f7091a4b3c09f88150f8a307c7bc8537233e02f426f84d8811b171435d810f11e623dc47d88e30f8a1f247b1843b01822e5c29c8ba0811316f43db85c5030e319462b8c3717ee167435d848d060e0914628853918b101b65a287b701ea06945a78b15169a12bc5858793058e052a032c59d012e15ac34c848d11d223ac42987c7095623e40ca405d80022fb2029c0011a1d01160008c5e804b00045d340238002309a00fc00119fd005e0008d10801f3304000c01f036e00040dc80891475000602285d70002022400f81b9047e005c083800e802f0114044801f0372030c01285d700020114044801f0372014c00b81eb159d005e2eb80010b5e02e405880170b720114044801f037229d45618a5f0b92008a029c0170112007c0dc83f30bae3d8c37088e111ce23bc418810f011900962eb80010b5e02e4058809d002e16e40228089003e06e45688a67005e172453e802384aa02f40b24017808a175c0008089003e06e40db8017147e2b4c04e823f08ae07ac8c58add151e03fc5658a9f0b0605b200fc0230112175c00f81b5004a030a011c01f036a022453d8089003e06d42eb802500462b3c8c5805d001e061c08788f31536170c5324023803e06d40448a7b0046487415f83e3077a102c39b856d0bae0004059805d0112007c0da800f01ee014c1dc874b030e0f7408788f311c647dc7b1869126960994499821d24ee1eec9a7814c80bb005c044801f036a2b6a029c01f011206d40c485d700a600bc01281e520e62b42029c01f011206d4011805302ae0f8c2eb81b5004a003c07b8001002e1d3c1e085ad0f5618640af81db220e1db420786050d221cb40938a7700ca29840768a4c80a7175c00085e915b1008e00f808903120f1200fc05d0112007c011805305122c52029c06d01d600bc5a285d70aa2014c1a184af002e175c0008757015a2d02075c06d0bae00bc0128a3680db003c5858a3b00a601141d9801701d603dc2c785d7021e23cc4718f630ec61b6c5a281471682169c18c40239656007e0aa806d005e32ec0118c45026e007c2eb8551068632d40558c7280db0554036801f00ba30242ea800f0bae0f7435d858511e6238c7b180170d8e17343ab87b120e232d406a84dc80db007c2eb8001001e022402e802500da29ba09bcaab0113175c0444085871e06b202ec085169a021409b90730bae022402e8619001e01142578a3b16162d14087814711ea04fc41d854515d504de595808582aa0274663405d802e05cc00b809d165e008c00b809d0bae022451f83c1000216b458b85e925ea1eac09b805d20f202147604173999605545a84107805e2a1a061c02f159d01b6553810f03d623cc17c8aa480bb041c0818b42808b175c0224053802e2d3a00fccc9002f005c308800e802f))) (q (q (ReplayFast.packedGroup 6 0xe8405f8f77021211340128357203d01fe2de800b022e1c2c7ba88f311c6014c112805d00fe03e4022823f0139013e02783f7004501fe029856b1ec602742b7801e809f048c135804f0552023c000807e811f00b43c78e29226d01fe027802d04d61b1c91a800f0f62075a027d235009e09ac00b800f005a1ec489b86c70b7e0594800801300b9013e13580008017028c0aa807f0146014c02780450766022c3a58155011e0f7c209856d0f4a002c2fa878f00ba005c011808907ba061c081859d0d8e000408788f30fda238c977819523ee158c11e82db1f9d013e0518155005a013c00781b301120cc411f80b504ee44dc06b404f80a61d2c01682cf0146023c1ef804f07761634549856d0f4a008c3c782a900ba005c1ee821f076e03d400085bf0112043c23a8187012e23cc47b80bd11c61eec41292a919b2158c1c3857b02b61b6c24992c324ba125409a40a3811e029c3c7802d00a60474022808b0826003c89b80dd07f20fec38f912d0146469c00f8abb0dc202dc7e881c1015a1162053c11d008a022c070803500a6028c00f8f6311c223bc9348257001e00b404780170f62043c01180a7036a1acc0e040e1808a014c1d9874b0116023c04481870b3a03742b683830016017400b80230d8e00041ee810f11e61fb447192ef23ee158c17082db032a08f47e740dd801e462c02b40b5882e02d2056c0a70369023e1ba815506e601fe00781b3011202ac8c5801f0aa2055a027c2bd14b6002e2d4802500161e3c074400b80160a4c1b982bd009e04ec08f83410741013e20b8293037101262d1802c80170dcc15e800b20da0e4c024400b857a002c209403b815a4ae2005c2bd07ce41b41c883450536002c04787af009e184403f84eb0075013e089820880171ebc005400d824e2d7c34c8baa8017009415e804f01ba41b41e083bd0d6606d4006829307ce0e441a2829b112e002c07080e31e7a08647be40e3842e084c7fa400b8e6a002c0db8f4e801722b40db8f5d1f0a189c0bd850900aa002c8ec8f672242000a070cfcd205208547a740dd87ce3a62027c295009d036e24e8f392162064a025c28d267e012c99d40d7836a1acc3d8800104a5033604581771d9a00f40a740bf811e0e8403b80e6816b03340d74027a15a004e0098027016a02fc0aa40b58026022c01380b5015e11a408d812d04ee094205fc013057e003c05cc1b30111004e15d82bf1d2e075400986b9040a031c0d984c68027071400940a181724b2c0b440138b8a0aec3638013014202fc0719046817f137c05082bb0d8e004c0ea8e97057e035c06980bf08ce40f206bc0d701ba028415d86c7002607540e3864102ee05c41e68edd01e63c4a05fc84308e6413a050c2bb0d8e075474b8027057e038c05f80db0142034c237846101c240ac421901a81c305d40b780e10bde3ba44218ee281c33c744218f188143009c74b81d505761b1c05f853900ee05dc0709141014103860bd8ed481b7408c0ba816f01b502fe07182bb0d8e075474b8027017e05dc0b880dba33e3b9c1b78f1a817f075474b82bf017e11b406940bf81ae037407182bb0d8e004c0ea8e97057e14e403b85e5038e3cac3d4873b1ef202fc88e826d01b60e8c0d9814c81b7126c24e8e7481a72cdc0d98ca2818f074466440a182f605c4784404d8aea0632009c0270b8a013407080db09da13bc8c681ab231e0ffc1cc81d307d2063c650859f002619ec27b908b018e493a026c5c51d2e009c026919f0bc20284025839d096a3de406981ac814302842f28737009a07741e1830d072e076a0eec0a1004e0afc1bf83e903b7035c8c640a18c2e01342e2919f089218dc0ed80a1018a074c8c641db83b601040d341db808218ec3188637009a23c43a1836b00de10cc7bc80d381a6074a026c63f009a179c8bb41d5804e185c02a41d3871e207a0a6cb3b0aa22ce20a5c14d0366052a0e7d3491945072e7bf80c5069903be1b38f78804f037406b80e301de071c3208209004e03cc7bc41c78aee436a0a1c1431945009e06b80dd00ea01c401380d701ba01d40e385770c82039a0e3c0ef01c645da0e2c0e311e103be06b82bf005a03bc7bf913681df022c06b807505760afc08e80ef1efe045c029800f004600940ab8017075a08b204bc3b9024e16643a581b500ba47dc10f809711d6144412441c380e201d406f80d90b2608220e0c38104dd06f60f480011f4904de43e8551003d049e04e81c2814b1f542d184f7026d027604e8055024e06f467b85bf0f6e30640e08b3d085a3a5c3c78bdb021e0ea4156816511f602f43e4918f22a2010c05241c1813a06cc02a41bd813a0154093815f03662cf204ec09d08b633da04ec127038a011489f81bd038e33d40e08cab0f262cf43db8c1919060eac117809d19dd071e09381c50faa01120e2c1c3038a049c6ce8c8306a20b1408c813300f2339c59e8261034a15d467a81bf259d07160938cef1b3a320c0e183a707e60b6402b87b71d2e10b417e8c1917b61e3c1208cf68387049c9a28caa83834d1409341bd9b3a049a0a1ccbb0a9e32d2029c02d00a500ee125864f0afa15cc06683e31c3e0e4c03d81ed053a00ec02090b3216a050c07284c109e1067e06c8f7e8243006c2e285a5037a04841b3825482db171429c415f9d6a130a09bc29f05d9041e7968be281ef) (ReplayFast.packedGroup 6 0x38413c82731df9038673f82751d05037677d8f0105023a02036c5c10b3e178c27b933b0a3e18ec394846500d900be020802e81b7036c05380a52091036e81f808f20b5035e2cf92e281ab3d940528f5a81a73f6c0528fe6819f02b47eb404d800206040c185c5035a0e5c7bc807501b20d9c02680fc819b082c051808f1f563f6c1038f5a8193117c0d440c188be064a05fc45f085d02ee22f81908173117c0bf40b788be114200dc471003502d6270801a815f155c00d40ad88d6006a053c46700350296231801a814711cc00d409d88de036a04cd1690149025e08a812080af0fcc02b409580920442009c01302c1024e2d288e5007a4252047c46d0035022e12e80008113004c160405d80ba2e82040c55d003501fe2f2800080f70ffc3da92790a261c0c036c633088901ae27b922f0b0d01761578c1e805b06940164059961e4a32029c7a90059013e00a801d00f5011e226801a806300c40238e47047639ba023c239047a3d9a01cc42b0037006c9a281088037006c6514035a68a000200dc00107e6006c55a80d30b4a45dc00083f300362ad4069824d02be03ac6708cdf006a17143278c1109da0d9404e401b8002006c670819f11e1006e00085c51e5602740d28cdf0c9e30443ba8039021e23cc471856b003500e61f980ea806f03548d5401b9b3a31ec00d85c50c9e2f546088013172e07f402c86c7055e3e6a01ace9717a900be22288630885009e0268000804b178400040238b82000200fc8f10001005e901800f8f6e0002005c17303d20512000c001001e002c90e805c801f003c3d280008017003c00080f50112061c0058117003e055401a8355244e1c1c02980270c221d2c0678022801f00d400080f501120ec40c3800b022e003c3c78053243a017407480250192008a007c00b022e005c1ed874d006a000407a80890762061c1f182c505b2007c0aa834302ae17240078023021e23cc41787bb0b8603b410e805d039a0ef40d6929502ba00dc045825e801f005c01a801f02aa002c0178116800300d400f81550016045c0008023001e005c027802f868600bc0ab400f80fe000600780010072013c0058117003e055401a8355008d00e6000800b022e003c00f8155006a0d5401c802d0a4a011e0d980948073002c00f815502a602e2000c00b001e00d416c801f02aa017401c8001008e00b429281b3011247ac22b83210175011e007800b022e00d400f815500ba0ab400083f10b960f4c1aa81d910aa208441b806b02ae0e1438392450d72011a035c8551042003c005811700ba0ab400083f10b960f4c2908047a4824642000c00f0016045c01a801f02aa0ab410f826b074e0d5400b804f03b2215400081f0807301740938039008e013e0169136808f003c0058117006a007c0aa835502c6014a01cc00f00ba0ab401a82d9003e055401681b50d66033201ac045003e055401a800f03660224096813702ad00d600f81550016045c022802506b60de4108820f0d8e008c03581bc804f007c0aa800b022e04fc0a0814702ad007e04080470116007c3c7808f0072011c01a802706fa01b200fc027069e014c0058117008e0114162803501124b3c00f837d023201b2023c37b004d00d6013803506f6011201ac0350802007a01ac027069e00d404980990f1e013a01ac047004600d4007800b022e014c040802d00ba0ab497f878f089e44da023c04701020b64045816a8127014c37085950766002c08b82c505b200b4013834f20ea06dc0da861281030204016802706fa024c30891368127002c08b802706f6011416280810c22009c1a7800b022e005c1fb815701262752040c0810d8d025602780888103020432f870700461ae4013800b022e0df41bd871d008a022c012806d01f601741e480af045102063ba800b022e008c1ec86b9008e014c3a58027069e06c4913878f06fa0dec39d8737001e0114045802503760eb416281e901823e746d58f9f1f2e215436e86df0fd2191c41b8223064614d424040478102002c44d804681031844023c1e7005a009c1a7800b022e005c0408157008e024c0cd837d226d024e09f83a0808f005c04081570016045c029802d0046011c0079137075a08b4012408187ee0562023c37d004f011c0118611004d011e0408047002609ac1604081808e022c1088026808f0204023800f004e002c08b83f10c22172c8f5924d0046499c0124081808e009c30881ba80ff1844011404f80a6002c08b80af258e0f240cc80f7003d011e1c1802780fe009c3c7808f067a022a013c07f00a600b402781570016045c00b82f111e6238c013802320ca049415c804501123d8c8fb801f010206d2013c07f008e01741f18026808f002c08b8017009e055c17888f7104a23cc47187ed00fe014c2de83db0e9a087c1db80f9024e41d404481870b3a47dc2b187bb0b861a5c34a86db05860b34165804507760c2407f8129032a007c049823d012a13d402382f70506134c142407f80a600b400b804f02ae16f400581170e160f6c3a6800f226e0eb47ba88f311ee23ec41287c900fe008c04b805d0482087c15680f903b2011404e86ed0112061c3dd80010625025e03f802d226e1ec400780130d8e00040eb900080ff089c0169137002e013c0ab85bd0016045c385800f1eea23cc471805300fe02248fb87b1036a)) (q (ReplayFast.packedGroup 6 0x1b40308a3516ad003644b88d30bf217ec31e8095001a086481c8e6d20c208f42848106806f00bc058809a805702a406f800500060fd4004807900ea00bc04b802b04c601ec07880371f5a13e40e1407b80e601e409483030c3e16040e1402b80c2225c01588d280c30084018806d16ae0184006406d8426086406a400980f200bc1ff826300622d7c1098e8e8007037c026807900ea00bc0058fe7000e12c41ff8445001201cc13180030c7601ec10b91d11fd9000603680008167035c000405980b20002025c04b0001026604c8000815703bc00040a99e560002014c0290001028625c8000813f077c000409d93ce000204dd18d0001025e110800081273db4000409182020002046ce970001022e7bc800081132ac40004087a31e0002042d1770001020e8cf800080e7167c00040678b8a0002030c7ad000101463d180008083169400040058002037c03a80791e5600bc8828051000a019c72b80731fad0016000807900a200bc0268ab101be01d406c83f5000a0ccc145826300622f32002c00100f20144017804d156201d48828cb5000a04340188bc716ae00e41098f56800b000403c8051008200bc0268ab100ea4414038862d04c602c40f1867f0142001415180610cb2031c81e8fb120ce0c5c2f94065800200ec795804d00f200bc2f2919f000e0194047801b1fca415c1fa8ab10e6a17c406d4065800e40dc05a812680770004795804d00f2019401d919f202a001c0479006807700bc7e480df1cba020c80384b1115a0ffc80b8f490076098c0d040838036405c0288073203101960008f2b009a01e401780a7015a029402980d901be01948058ea100823efa032c001015a001c25888ad07fe456401d826315f6397c0be8f7880a700040268079233e001c8044051805a09fa022c04d030900b6016826c80130004276802f00120ffc06f8030806f00042cf857e8027020c000803702da0114009908b00a6331a022c051006f00dc00c8079028600042e28037003242346398cb5026608bc1308b2b034a01142ba8b8b0b2e331c16286e102160d4c0df8bd2806f000465a8cc9001e30242df851d197600dc27780c32352179409385a30b4a1e3c2468cc71656043c0c3821a806f000428e8cbb02ce00dc0828cc680a3000465d816d00a202bc00c4051800205b466485bd001e30241ee85c5211a3cac8cf8c73024e137c38580c7008e12344434037802600640408cb4802700040078c0919920f743ab85c50b3e46ac84584f7006e06fc26f84ed00a22cac0638127249e122c1dc8b8300ca02f40098bcc8107022c0008205010a01d404140858002006465d8299015d020e00781cb0d8d00d6157803480c30f0c13280b12636018203ecec9014a3b1a037c06f011e006c7f8406f9fb2028c7ed4043808600042e285a5012e23940ce80a9013e039c04240438002010c046811b025604b41b3805901dd010e00085a500de010c4f3819d01be034409c8f7880df00041c7918f0c3601bc8c780c5071e186c05581a702b602a404940738942049a037c0d901a204e447240418cae0102035c6570002010633f8e4b1e5204bc020403389da0002010c021006602b481d40679fba02947f440639fd602947ef405b9d3a029474f40518f1e17740f94041805202cc9184035875a1e4c24f403380424132017c00f006a0222015c1290a45008600d80a520bd006602a80178c2e0002005c0d30013006c06740038066002c1888019005e000c23c8f37090a3cec324802101f2002400b833b1e463d0c02d80b701c621bc4398851232a1c3c8db81f88017002c07d800b02ce000c020802f08f219c40158033244246848c385c900de16ac21c8515032e01aa019c063001500ae00580630032002c0b3802f000611e479b84851e7619240108017244203cc791805b016e21bc88080bb09fe04b48b14019801605ec799400b805e000c23c8f37090a3cec324802101f20024064888f229a133405b8e870996016c0744003804203e4004802f0ce20064721807300f20344001802b02f605c40bb8f331dda3acc00b80f31e460f3409e8131010e0c7407091ab06ee01440a580830366002a015c0550192125c449884f018100660178f35006603e4004849d01723acc048802101ca00ac79b848901d600647768a7102e203d200cc02f01d601e401e80f900121274019802101e60064065807d00ce3c8c02d80b710d643543e680bf013613fc0c4831c805703e40178f35001211fc04e8f3a804303e4004802f0a52000c03b80d11c8603dc79a8033093a02e4759802b1dda14cc79b847f0a323cec791864b004102e628581770172432405f40f781f214a400180d11c8600bc03c8077090a11e479d8f370a6214cc7a18eed005643ac7598f2302ee062c02a8457145603dc0a840fb82ee3aca07cc0ed005d018e0b88eec805f00040178f37015a3cec0528f35115a029c2768008805f000403188dd10122cd48958f3b0bf2006c0178f35056e1522017c00101f2002427685ef01f63cec00d8f35005e3dda07dc0f90012017c88540f9811e028c79a84771e7503de3368e4309d200240f3864b06d203dc3988f430a623cdc23c80211e6903de026843100a903d618d80c881db13bc00040eb8c9a1954074cf3f051e3c8a071c4cb1e7d038619a82f480f701e403d40dd81ba) (q (ReplayFast.packedGroup 5 0x1200ac00d001200440528003003205dc00088431dbd0046004800d000600640008177002100260068003000200f400a82ef001100560008843003617bc78780a51e29003604780a7002a0034421801b0bde3c3200dc00302e20062006c015007a028c04780030002002400c800d02e2010403991411e210056051808f0006006400a81771db50056001801902f6023c002c003003200140bb8ed0800b000400240119db2006c772400d8002009401188dc8003003c000819f0d8d0006000800d000609a2006c011003a017c05540018002003404880df01da00bc001801901b2003c009819f0116021c04d81b300be02741cc802116ca097a006c0ed225500060768001239a00cc00180190cce00b42fc809101be00bc00792450026003422080d9007e06cc0438263013a0082006c0ed239a000c04f807300ce00cc07680d90356003402c8015088a187a000c033005a024409380df01da00bc000826b0006006406c8081010e3dfc04d8013013a02c40d98407098e2d0457d8ffb227a20d2000c00301b20064000802f0542009c610866b005e0a84019812700322da40138c21012230241b185f901da19940408c1f248a02640258c2f185a1b6c1eb87930b32114c15881b3176a0234585402781da02ba000c033004e197432c865b012203b401780d9115a0a840018019000202040578c1f013e3082000c04f054205dc040817101ba01642f7800100fa017465a402781da009c02884210051009e076867f005e037c3168631001e02444218013008603b40178003004206cc00c4021898e101c031400da44200f4005c3e902b60522004c00b01460022005c00b014e023c81c400ba086029482b4009815a006c81b40058e7601fa001c06700f201c4001800901b20012004c0a900f200bc0418007001601bc00580a900f2020c003800d009a049c0048b8b17420fd401c80530146402a004c0a900160134015874300f2000c0138009239a00bc0728083000e03343e58021008900ae03c8b350005008613081a300d1002e42180028013034403c800300e200168bd90fc800702a40268079005e00ec00180a7015a02940028083000e410c7ec808907ea009c03f872f196a15040e74005805e024c01d80790152000c06c8005000e00241fa8012801300bc005805b00d61354031400581be01d403c800301524564002800d03ee015c0238cba800b072427b817d0165000e038807500f200ec03280050152000c004802d096200841fa800d1715008610c820d00da3ebc31c852c801b00bc0494009807602a4032800500060fd406f807901b201340178009004200ac01b800d0062) (ReplayFast.packedGroup 2 0x5c02180010016012400f80070006015400280a1001a004c00481b3169a12bc1ac803515d500360078b0b0366004a003c00500ee001a005c0010109001e033800680132d3c0d98cc8800f0fa400581ac800b00040028017000e01cc0424005801a002400880030032000400a8ed902f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32833 : (runProg 6 (evenMask 217) (s32833,get4 s32833 0) p32833).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [12] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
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
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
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
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h16 h39 h44 h56 h68 h72 h79 h80 h84 h103 h108 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s32833 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,Z7684,(R u1 Z3 1)⟩,⟨(R Z985 u84 84),Z4668,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1641,Z5533,Z1641,Z1641⟩,⟨(R u113 Z2510 113),Z6592,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3682,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1167,Z4980,Z1167,Z1167⟩,⟨Z1856,Z5675,Z1856,Z1856⟩,⟨(R u49 Z2682 49),Z7056,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z465,Z3902,Z465,Z465⟩,⟨Z1349,Z5103,Z1349,Z1349⟩,⟨(R u44 Z2138 44),(R (R Z5848 u56 56) u120 120),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2991,Z7339,Z2991,Z2991⟩⟩,⟨⟨(R u68 Z599 68),Z4346,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u29 Z1470 29),(R (R (R Z5359 u56 56) u84 84) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2322 109),Z6276,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3242,Z7556,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3536,Z7707,(R u65 Z27 65)⟩,⟨(R u29 Z1050 29),(R (R Z4716 u56 56) u120 120),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5573 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2527 49),Z6676,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3739,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1197,Z5002,Z1197,Z1197⟩,⟨Z1943,Z5712,Z1943,Z1943⟩,⟨Z2769,Z7118,Z2769,Z2769⟩⟩,⟨⟨Z496,Z4083,Z496,Z496⟩,⟨Z1380,(R (R Z5134 u56 56) u120 120),Z1380,Z1380⟩,⟨(R Z2185 u108 108),Z6060,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3033 124),Z7396,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z722 u77 77),Z4448,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1497 93),(R (R (R Z5399 u56 56) u84 84) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2357 109),Z6384,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3294,Z7577,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3582,Z7740,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1116,(R Z4937 u84 84),Z1116,Z1116⟩,⟨Z1759,Z5602,Z1759,Z1759⟩,⟨Z2574,Z6946,Z2574,Z2574⟩⟩,⟨⟨(R u39 Z319 39),Z3816,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨(R (R Z1249 u84 84) u120 120),Z5028,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z1975,(R (R Z5743 u56 56) u120 120),Z1975,Z1975⟩,⟨(R (R Z2834 u103 103) u120 120),Z7214,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z522,Z4119,Z522,Z522⟩,⟨Z1406,(R (R Z5174 u56 56) u120 120),Z1406,Z1406⟩,⟨(R Z2236 u108 108),Z6128,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7509,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4531,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1530 93),Z5447,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2409 109),Z6448,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3326,Z7625,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3635,Z7784,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1143,Z4960,Z1143,Z1143⟩,⟨Z1819,Z5645,Z1819,Z1819⟩,⟨(R u113 Z2613 113),Z6987,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 Z395 72),Z3873,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1317,(R Z5078 u84 84),Z1317,Z1317⟩,⟨(R u39 Z2031 39),(R (R Z5785 u56 56) u120 120),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2965,Z7259,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z556 79),(R Z4256 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1427,(R Z5326 u84 84),Z1427,Z1427⟩,⟨(R (R u44 Z2263 44) u60 60),Z6200,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨Z3180,Z7530,Z3180,Z3180⟩⟩,⟨⟨(R Z932 u84 84),Z4595,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1581 93),(R (R Z5490 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6520,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3420,Z7649,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3496,Z7689,(R u1 Z9 1)⟩,⟨Z991,(R (R Z4678 u56 56) u120 120),Z991,Z991⟩,⟨Z1650,(R (R Z5538 u56 56) u120 120),Z1650,Z1650⟩,⟨(R u113 Z2514 113),Z6608,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3691,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1172,Z4986,Z1172,Z1172⟩,⟨(R Z1865 u108 108),Z5691,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2714 113),Z7084,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z476,(R Z4058 u84 84),Z476,Z476⟩,⟨Z1356,Z5110,Z1356,Z1356⟩,⟨(R u44 Z2150 44),(R (R Z5858 u56 56) u120 120),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3012,Z7349,Z3012,Z3012⟩⟩,⟨⟨Z671,(R (R Z4355 u56 56) u120 120),Z671,Z671⟩,⟨(R u29 Z1474 29),(R Z5368 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2329,Z6352,Z2329,Z2329⟩,⟨Z3260,Z7560,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3545,Z7718,(R u65 Z32 65)⟩,⟨(R u93 Z1077 93),Z4730,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1712,Z5579,Z1712,Z1712⟩,⟨(R u49 Z2531 49),Z6684,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u72 Z284 72),Z3765,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1201,Z5007,Z1201,Z1201⟩,⟨Z1948,Z5719,Z1948,Z1948⟩,⟨Z2779,Z7139,Z2779,Z2779⟩⟩,⟨⟨Z501,Z4095,Z501,Z501⟩,⟨Z1384,Z5142,Z1384,Z1384⟩,⟨Z2189,Z6080,Z2189,Z2189⟩,⟨(R u124 Z3079 124),Z7493,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4462,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u29 Z1502 29),(R Z5410 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2361 109),Z6400,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u124 Z3302 124),Z7588,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3591,Z7745,(R u65 Z69 65)⟩,⟨Z1120,(R Z4942 u84 84),Z1120,Z1120⟩,⟨Z1763,Z5607,Z1763,Z1763⟩,⟨(R u49 Z2578 49),Z6951,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z3847,(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨(R u29 Z1261 29),Z5040,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u39 Z1982 39),(R (R Z5749 u56 56) u120 120),(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R (R Z2838 u103 103) u120 120),Z7229,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R Z537 u15 15),Z4146,(R Z537 u15 15),(R Z537 u15 15)⟩,⟨Z1410,Z5182,Z1410,Z1410⟩,⟨(R Z2240 u108 108),Z6148,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3105,Z7513,Z3105,Z3105⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4539 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1534 93),Z5458,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6464,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3339,Z7634,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3642,Z7808,(R u65 Z127 65)⟩,⟨Z1147,Z4965,Z1147,Z1147⟩,⟨Z1824,Z5653,Z1824,Z1824⟩,⟨(R u113 Z2617 113),Z6992,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3877,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1327,(R Z5083 u84 84),Z1327,Z1327⟩,⟨Z2067,Z5800,Z2067,Z2067⟩,⟨(R u124 Z2975 124),Z7279,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4274 u84 84),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R Z1439 u60 60),(R (R (R Z5336 u56 56) u84 84) u120 120),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R (R u44 Z2268 44) u60 60),Z6220,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3198,Z7535,Z3198,Z3198⟩⟩,⟨⟨Z941,(R (R Z4606 u56 56) u120 120),Z941,Z941⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5497,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u49 Z2490 49),Z6536,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3430,Z7655,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3503,Z7694,(R u65 Z19 65)⟩,⟨Z998,(R (R Z4693 u56 56) u120 120),Z998,Z998⟩,⟨(R Z1656 u80 80),(R (R Z5547 u56 56) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2518 113),Z6624,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z247,Z3726,Z247,Z247⟩,⟨Z1180,Z4991,Z1180,Z1180⟩,⟨(R u109 Z1906 109),Z5696,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,Z7089,Z2734,Z2734⟩⟩,⟨⟨Z483,Z4066,Z483,Z483⟩,⟨Z1360,Z5120,Z1360,Z1360⟩,⟨Z2161,(R (R Z5865 u56 56) u120 120),Z2161,Z2161⟩,⟨(R Z3023 u60 60),Z7356,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z688,Z4379,Z688,Z688⟩,⟨(R u93 Z1485 93),(R Z5375 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2333 45),Z6364,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3267,Z7567,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3566,Z7726,(R u1 Z41 1)⟩,⟨Z1091,Z4911,Z1091,Z1091⟩,⟨Z1735,Z5586,Z1735,Z1735⟩,⟨(R u113 Z2551 113),Z6700,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u72 Z288 72),Z3794,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1212,Z5014,Z1212,Z1212⟩,⟨Z1962,Z5732,Z1962,Z1962⟩,⟨(R Z2783 u120 120),Z7202,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z505,Z4102,Z505,Z505⟩,⟨Z1389,Z5148,Z1389,Z1389⟩,⟨(R u44 Z2197 44),Z6099,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 Z3085 124),Z7500,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4474,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u29 Z1506 29),Z5424,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2365 109),Z6412,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3314 u120 120),Z7601,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3596,Z7758,(R u1 Z99 1)⟩,⟨Z1128,(R (R (R Z4948 u56 56) u84 84) u120 120),Z1128,Z1128⟩,⟨Z1789,(R (R Z5613 u56 56) u120 120),Z1789,Z1789⟩,⟨(R u49 Z2589 49),Z6963,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u72 (R u68 Z380 68) 72),Z3852,(R u72 (R u68 Z380 68) 72),(R u72 (R u68 Z380 68) 72)⟩,⟨(R u93 Z1286 93),Z5045,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1987 39),(R (R Z5757 u56 56) u120 120),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2927 113),Z7238,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u79 Z543 79),Z4166,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1414,Z5192,Z1414,Z1414⟩,⟨(R u44 Z2246 44),Z6164,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7518,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z897,Z4551,Z897,Z897⟩,⟨Z1553,Z5464,Z1553,Z1553⟩,⟨(R u16 Z2445 16),Z6484,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3376,Z7640,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z172 68) 72),Z3649,Z7814,(R u72 (R u68 Z172 68) 72)⟩,⟨Z1153,Z4969,Z1153,Z1153⟩,⟨(R u44 Z1832 44),Z5658,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R Z2650 u56 56) u60 60),Z7011,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z421 1),Z3881,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1332,Z5090,Z1332,Z1332⟩,⟨(R (R Z2077 u103 103) u120 120),Z5806,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u124 Z2983 124),Z7312,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),(R Z4290 u84 84),(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨Z1445,(R Z5345 u84 84),Z1445,Z1445⟩,⟨(R u45 Z2312 45),Z6232,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3208,Z7540,Z3208,Z3208⟩⟩,⟨⟨Z954,Z4651,Z954,Z954⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5502,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u49 Z2495 49),Z6556,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3455,Z7661,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3527,Z7700,(R u65 Z23 65)⟩,⟨Z1007,Z4702,Z1007,Z1007⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5555 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2523 49),Z6664,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3732,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1192,Z4996,Z1192,Z1192⟩,⟨Z1930,(R (R Z5703 u56 56) u120 120),Z1930,Z1930⟩,⟨Z2754,Z7093,Z2754,Z2754⟩⟩,⟨⟨Z489,Z4075,Z489,Z489⟩,⟨Z1370,Z5129,Z1370,Z1370⟩,⟨Z2180,Z6036,Z2180,Z2180⟩,⟨(R u124 Z3029 124),Z7366,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4418,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1490 93),(R Z5380 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2337 45),Z6369,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3285 u56 56) u60 60),Z7573,(R (R Z3285 u56 56) u60 60),(R (R Z3285 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3574,Z7735,(R u1 Z45 1)⟩,⟨Z1107,Z4916,Z1107,Z1107⟩,⟨Z1752,Z5597,Z1752,Z1752⟩,⟨(R u113 Z2555 113),Z6887,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z293,Z3800,Z293,Z293⟩,⟨Z1229,Z5023,Z1229,Z1229⟩,⟨Z1971,Z5738,Z1971,Z1971⟩,⟨Z2787,Z7207,Z2787,Z2787⟩⟩,⟨⟨Z509,(R (R Z4107 u56 56) u120 120),Z509,Z509⟩,⟨Z1395,Z5158,Z1395,Z1395⟩,⟨Z2209,Z6115,Z2209,Z2209⟩,⟨(R u124 Z3093 124),Z7504,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u16 Z796 16),Z4514,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1510 29),Z5433,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2385 45),Z6432,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3320,Z7608,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3619,Z7771,(R u1 Z103 1)⟩,⟨Z1137,Z4955,Z1137,Z1137⟩,⟨(R Z1814 u103 103),(R (R Z5634 u56 56) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2603 113),Z6977,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u72 (R u68 Z386 68) 72),Z3857,(R u72 (R u68 Z386 68) 72),(R u72 (R u68 Z386 68) 72)⟩,⟨Z1307,(R (R Z5052 u56 56) u120 120),Z1307,Z1307⟩,⟨(R u39 Z1999 39),Z5774,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2942,Z7249,Z2942,Z2942⟩⟩,⟨⟨Z548,(R (R Z4175 u56 56) u120 120),Z548,Z548⟩,⟨Z1419,(R Z5317 u84 84),Z1419,Z1419⟩,⟨(R u44 Z2253 44),Z6188,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3169,Z7523,Z3169,Z3169⟩⟩,⟨⟨Z907,(R (R Z4573 u56 56) u120 120),Z907,Z907⟩,⟨(R u29 Z1564 29),Z5476,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u16 Z2455 16),Z6500,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3385,Z7644,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z185 68) 72),Z3675,Z7846,(R u72 (R u68 Z185 68) 72)⟩,⟨Z1158,Z4974,Z1158,Z1158⟩,⟨(R u68 Z1848 68),Z5666,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R Z2654 u56 56) u60 60),Z7033,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z446 65),Z3885,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1344,Z5096,Z1344,Z1344⟩,⟨(R u109 Z2116 109),(R (R Z5839 u56 56) u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2987 124),Z7319,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u44 Z581 44),(R (R (R Z4300 u56 56) u84 84) u120 120),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u124 Z1452 124),(R Z5353 u84 84),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2316 109),Z6256,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3233,Z7544,Z3233,Z3233⟩⟩,⟨⟨Z962,(R (R Z4658 u56 56) u120 120),Z962,Z962⟩,⟨(R u16 Z1625 16),Z5521,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2506 113),Z6572,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3470,Z7677,Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3491,Z7686,(R u1 Z4 1)⟩,⟨(R Z986 u84 84),Z4671,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1643,Z5535,Z1643,Z1643⟩,⟨(R u113 Z2511 113),Z6596,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3683,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1169,Z4981,Z1169,Z1169⟩,⟨(R u68 Z1857 68),(R (R Z5676 u56 56) u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2705,Z7064,Z2705,Z2705⟩⟩,⟨⟨Z471,Z4050,Z471,Z471⟩,⟨Z1353,Z5105,Z1353,Z1353⟩,⟨(R u44 Z2139 44),(R (R Z5849 u56 56) u120 120),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2992,Z7340,Z2992,Z2992⟩⟩,⟨⟨(R u68 Z605 68),Z4347,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u29 Z1471 29),(R Z5363 u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2323 109),Z6284,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3246,Z7557,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3538,Z7708,(R u65 Z28 65)⟩,⟨(R u29 Z1057 29),(R (R Z4718 u56 56) u120 120),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5575,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2528 49),Z6680,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z277 72),Z3741,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1198,Z5003,Z1198,Z1198⟩,⟨Z1945,(R (R Z5713 u56 56) u120 120),Z1945,Z1945⟩,⟨Z2770,Z7127,Z2770,Z2770⟩⟩,⟨⟨Z497,Z4084,Z497,Z497⟩,⟨Z1381,Z5136,Z1381,Z1381⟩,⟨(R Z2186 u108 108),Z6064,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3034 124),Z7489,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u79 Z767 79),Z4450,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5401 u84 84),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2358 109),Z6388,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3296 124),Z7582,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3585,Z7742,(R u65 Z66 65)⟩,⟨Z1117,(R Z4939 u84 84),Z1117,Z1117⟩,⟨Z1760,Z5603,Z1760,Z1760⟩,⟨Z2575,Z6947,Z2575,Z2575⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z3823,(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨Z1254,Z5036,Z1254,Z1254⟩,⟨Z1976,Z5745,Z1976,Z1976⟩,⟨(R Z2835 u120 120),Z7215,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z533 u15 15),(R Z4126 u84 84),(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1407,Z5177,Z1407,Z1407⟩,⟨(R Z2237 u108 108),Z6132,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7510,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4534,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1531 93),Z5448,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2411 109),Z6452,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3328,Z7626,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3637,Z7786,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1144,Z4961,Z1144,Z1144⟩,⟨(R u44 Z1820 44),Z5646,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2614 113),Z6988,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 (R u68 Z398 68) 72),Z3874,(R u72 (R u68 Z398 68) 72),(R u72 (R u68 Z398 68) 72)⟩,⟨Z1321,(R Z5079 u84 84),Z1321,Z1321⟩,⟨(R u39 Z2032 39),Z5796,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R Z2967 u60 60),Z7261,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4260 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1430,(R Z5328 u84 84),Z1430,Z1430⟩,⟨(R (R u44 Z2265 44) u60 60),Z6204,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3181,Z7531,Z3181,Z3181⟩⟩,⟨⟨(R Z933 u84 84),Z4599,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5492,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6524,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3422,Z7651,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3498,Z7691,(R u1 Z11 1)⟩,⟨Z993,(R (R Z4679 u56 56) u120 120),Z993,Z993⟩,⟨(R Z1653 u80 80),Z5541,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2515 113),Z6612,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3710,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1173,(R (R Z4987 u56 56) u120 120),Z1173,Z1173⟩,⟨Z1871,Z5692,Z1871,Z1871⟩,⟨(R u113 Z2719 113),Z7085,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z478,(R Z4060 u84 84),Z478,Z478⟩,⟨Z1357,(R (R Z5111 u56 56) u120 120),Z1357,Z1357⟩,⟨(R u44 Z2151 44),(R (R Z5859 u56 56) u120 120),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3018,Z7352,Z3018,Z3018⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4356 u56 56) u120 120),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1477 29),(R (R (R Z5369 u56 56) u84 84) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2330 45),Z6353,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3261,Z7562,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3547,Z7719,(R u65 Z34 65)⟩,⟨(R u93 Z1082 93),(R Z4905 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1723,Z5580,Z1723,Z1723⟩,⟨(R u49 Z2532 49),Z6688,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3767,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1202,(R (R Z5008 u56 56) u120 120),Z1202,Z1202⟩,⟨Z1949,(R (R Z5721 u56 56) u120 120),Z1949,Z1949⟩,⟨Z2780,Z7147,Z2780,Z2780⟩⟩,⟨⟨Z502,Z4098,Z502,Z502⟩,⟨Z1385,(R (R Z5144 u56 56) u120 120),Z1385,Z1385⟩,⟨(R u44 Z2191 44),Z6084,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u124 Z3080 124),Z7495,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4467,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u29 Z1503 29),(R (R (R Z5413 u56 56) u84 84) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2362 109),Z6401,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u124 Z3303 124),Z7591,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3593,Z7747,(R u65 Z70 65)⟩,⟨Z1121,(R Z4943 u84 84),Z1121,Z1121⟩,⟨Z1765,Z5610,Z1765,Z1765⟩,⟨(R u49 Z2579 49),Z6953,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u72 Z332 72),Z3848,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1266 29),Z5041,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u39 Z1983 39),Z5752,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z2839 u103 103),Z7232,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u79 Z539 79),Z4148,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1411,(R (R Z5183 u56 56) u120 120),Z1411,Z1411⟩,⟨Z2241,Z6149,Z2241,Z2241⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7514,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4540 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1535 93),Z5459,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 (R u79 Z2424 79) 109),Z6472,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3372,Z7637,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3644,Z7809,(R u65 Z128 65)⟩,⟨Z1148,Z4966,Z1148,Z1148⟩,⟨(R u44 Z1826 44),Z5654,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2626,Z6995,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z414 1),Z3878,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1328,(R (R (R Z5084 u56 56) u84 84) u120 120),Z1328,Z1328⟩,⟨(R u72 Z2069 72),Z5801,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u124 Z2976 124),Z7285,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z568,(R Z4276 u84 84),Z568,Z568⟩,⟨Z1440,(R Z5340 u84 84),Z1440,Z1440⟩,⟨(R u45 Z2299 45),Z6224,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3205,Z7536,Z3205,Z3205⟩⟩,⟨⟨Z943,(R (R Z4607 u56 56) u120 120),Z943,Z943⟩,⟨(R u93 Z1592 93),Z5498,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2492 49),Z6540,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3451,Z7656,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,Z7696,(R u65 Z20 65)⟩,⟨Z1000,(R (R Z4694 u56 56) u120 120),Z1000,Z1000⟩,⟨(R Z1657 u80 80),Z5552,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2519 113),Z6628,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z255,Z3727,Z255,Z255⟩,⟨Z1181,Z4992,Z1181,Z1181⟩,⟨(R u109 Z1917 109),Z5697,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2742,Z7090,Z2742,Z2742⟩⟩,⟨⟨Z485,Z4067,Z485,Z485⟩,⟨Z1362,Z5121,Z1362,Z1362⟩,⟨Z2170,(R (R Z5871 u56 56) u120 120),Z2170,Z2170⟩,⟨(R Z3024 u60 60),Z7358,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z689,Z4402,Z689,Z689⟩,⟨(R u93 Z1486 93),(R Z5376 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2334 45),Z6365,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3268,Z7569,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3568,Z7729,(R u1 Z42 1)⟩,⟨Z1095,Z4912,Z1095,Z1095⟩,⟨Z1736,Z5592,Z1736,Z1736⟩,⟨(R u113 Z2552 113),Z6704,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3795,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R Z1222 u8 8),Z5015,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z1963,Z5733,Z1963,Z1963⟩,⟨(R Z2784 u120 120),Z7203,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z506,Z4103,Z506,Z506⟩,⟨Z1391,Z5151,Z1391,Z1391⟩,⟨(R u44 Z2198 44),Z6100,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 Z3087 124),Z7501,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u16 Z789 16),Z4494,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1507 29),Z5425,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2382,Z6416,Z2382,Z2382⟩,⟨Z3317,Z7602,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3613,Z7761,(R u1 Z100 1)⟩,⟨Z1133,(R Z4951 u84 84),Z1133,Z1133⟩,⟨Z1799,Z5618,Z1799,Z1799⟩,⟨(R u49 Z2590 49),Z6970,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u72 Z382 72),Z3854,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u93 Z1287 93),Z5046,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1993 39),Z5768,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u113 Z2928 113),Z7242,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u79 Z544 79),Z4170,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1415,(R Z5314 u84 84),Z1415,Z1415⟩,⟨(R u44 Z2247 44),Z6168,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7519,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z904,Z4554,Z904,Z904⟩,⟨(R u29 Z1554 29),Z5467,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u44 Z2452 44),Z6488,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3378,Z7641,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z174 68) 72),Z3651,Z7835,(R u72 (R u68 Z174 68) 72)⟩,⟨Z1154,Z4970,Z1154,Z1154⟩,⟨(R u44 Z1835 44),(R (R Z5659 u56 56) u120 120),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R Z2651 u56 56),Z7012,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u65 Z434 65),Z3882,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1335,Z5091,Z1335,Z1335⟩,⟨Z2083,(R (R Z5807 u56 56) u120 120),Z2083,Z2083⟩,⟨(R u124 Z2984 124),Z7314,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u44 Z575 44),(R Z4292 u84 84),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u124 Z1446 124),(R Z5347 u84 84),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2313 109),Z6240,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3209,Z7541,Z3209,Z3209⟩⟩,⟨⟨Z958,Z4652,Z958,Z958⟩,⟨Z1606,(R (R Z5504 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u49 Z2496 49),Z6560,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3456,Z7663,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3528,Z7701,(R u65 Z24 65)⟩,⟨Z1011,Z4706,Z1011,Z1011⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5557,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),Z6668,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3733,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1193,(R (R Z4998 u56 56) u120 120),Z1193,Z1193⟩,⟨Z1936,(R (R Z5704 u56 56) u120 120),Z1936,Z1936⟩,⟨(R Z2756 u56 56),Z7094,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z491,Z4078,Z491,Z491⟩,⟨Z1374,Z5131,Z1374,Z1374⟩,⟨Z2182,Z6048,Z2182,Z2182⟩,⟨(R u124 Z3030 124),Z7373,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4426,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1492 93),(R Z5381 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2338 45),Z6371,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R Z3289 u56 56) u60 60),Z7574,(R (R Z3289 u56 56) u60 60),(R (R Z3289 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3575,Z7736,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1108,(R (R Z4917 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1753,Z5598,Z1753,Z1753⟩,⟨(R u113 Z2556 113),Z6893,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z298,Z3808,Z298,Z298⟩,⟨(R u72 Z1230 72),Z5024,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z1972,(R (R Z5739 u56 56) u120 120),Z1972,Z1972⟩,⟨(R u39 Z2807 39),Z7209,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z510,(R (R Z4108 u56 56) u120 120),Z510,Z510⟩,⟨Z1396,Z5159,Z1396,Z1396⟩,⟨Z2215,Z6116,Z2215,Z2215⟩,⟨(R u124 Z3096 124),Z7506,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u15 15) 16),Z4515,(R u16 (R (R Z798 u8 8) u15 15) 16),(R u16 (R (R Z798 u8 8) u15 15) 16)⟩,⟨(R u93 Z1527 93),Z5436,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6436,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3323,Z7618,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3620,Z7773,(R u1 Z104 1)⟩,⟨Z1138,Z4956,Z1138,Z1138⟩,⟨Z1815,(R (R Z5639 u56 56) u120 120),Z1815,Z1815⟩,⟨(R u113 Z2604 113),Z6981,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z389 72),Z3861,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1311,(R (R Z5053 u56 56) u120 120),Z1311,Z1311⟩,⟨(R u39 Z2001 39),(R (R Z5775 u56 56) u120 120),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2946,Z7251,Z2946,Z2946⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4176 u56 56) u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1421,(R Z5320 u84 84),Z1421,Z1421⟩,⟨(R u44 Z2255 44),Z6192,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3170,Z7525,Z3170,Z3170⟩⟩,⟨⟨Z927,(R (R Z4575 u56 56) u120 120),Z927,Z927⟩,⟨(R u29 Z1566 29),(R (R Z5477 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2469,Z6504,Z2469,Z2469⟩,⟨Z3412,Z7646,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u84 84),Z3677,(R (R u68 Z191 68) u84 84),(R (R u68 Z191 68) u84 84)⟩,⟨Z1160,(R (R Z4975 u56 56) u120 120),Z1160,Z1160⟩,⟨Z1850,(R (R Z5668 u56 56) u120 120),Z1850,Z1850⟩,⟨(R u124 Z2662 124),Z7039,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z447 65),Z3886,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1345,(R (R Z5098 u56 56) u120 120),Z1345,Z1345⟩,⟨(R u109 Z2122 109),Z5841,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2988 124),Z7320,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z4326,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u124 Z1455 124),(R Z5354 u84 84),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2318 109),Z6260,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3234,Z7545,Z3234,Z3234⟩⟩,⟨⟨Z979,(R (R Z4659 u56 56) u120 120),Z979,Z979⟩,⟨(R u16 Z1626 16),(R (R Z5528 u56 56) u120 120),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2507 113),Z6580,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3471,Z7678,Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3493,Z7687,(R u1 Z5 1)⟩,⟨Z988,Z4674,Z988,Z988⟩,⟨Z1645,Z5536,Z1645,Z1645⟩,⟨(R u113 Z2512 113),Z6599,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3684,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1170,Z4982,Z1170,Z1170⟩,⟨(R u68 Z1860 68),Z5687,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u113 Z2708 113),Z7082,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z472,Z4051,Z472,Z472⟩,⟨Z1354,Z5108,Z1354,Z1354⟩,⟨Z2146,Z5852,Z2146,Z2146⟩,⟨Z2997,Z7341,Z2997,Z2997⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4348,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1472 29),(R Z5364 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2325 109),Z6288,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3258,Z7558,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3540,Z7709,(R u65 Z29 65)⟩,⟨(R u93 Z1070 93),(R (R Z4719 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5576,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2529 49),Z6681,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z281,Z3756,Z281,Z281⟩,⟨Z1199,Z5005,Z1199,Z1199⟩,⟨Z1946,Z5716,Z1946,Z1946⟩,⟨Z2777,Z7128,Z2777,Z2777⟩⟩,⟨⟨Z498,Z4086,Z498,Z498⟩,⟨Z1382,Z5137,Z1382,Z1382⟩,⟨Z2187,Z6068,Z2187,Z2187⟩,⟨(R u124 Z3035 124),Z7490,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u79 Z769 79),(R (R Z4454 u56 56) u120 120),(R u79 Z769 79),(R u79 Z769 79)⟩,⟨Z1500,(R (R (R Z5404 u56 56) u84 84) u120 120),Z1500,Z1500⟩,⟨(R u109 Z2359 109),Z6392,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u124 Z3297 124),Z7584,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3586,Z7743,(R u65 Z67 65)⟩,⟨Z1118,(R Z4940 u84 84),Z1118,Z1118⟩,⟨Z1761,(R (R Z5604 u56 56) u120 120),Z1761,Z1761⟩,⟨(R u49 Z2576 49),Z6948,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z3830,(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨(R u29 Z1255 29),Z5037,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z1978 39),Z5746,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7227,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z534 u15 15),Z4130,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨Z1408,(R (R Z5179 u56 56) u120 120),Z1408,Z1408⟩,⟨(R Z2238 u108 108),Z6136,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7511,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4536,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1532 93),(R (R Z5450 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z6456,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3335,Z7631,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3639,Z7789,(R u65 Z125 65)⟩,⟨Z1145,(R (R Z4962 u56 56) u120 120),Z1145,Z1145⟩,⟨Z1821,(R (R Z5648 u56 56) u120 120),Z1821,Z1821⟩,⟨(R u113 Z2615 113),Z6989,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z3875,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨Z1322,(R Z5081 u84 84),Z1322,Z1322⟩,⟨Z2041,Z5797,Z2041,Z2041⟩,⟨(R Z2970 u60 60),Z7266,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z562,(R Z4266 u84 84),Z562,Z562⟩,⟨(R Z1437 u60 60),(R Z5330 u84 84),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R (R u44 Z2266 44) u60 60),Z6212,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3182,Z7533,Z3182,Z3182⟩⟩,⟨⟨Z934,Z4602,Z934,Z934⟩,⟨(R u93 Z1583 93),Z5493,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6528,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3424,Z7652,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3500,Z7692,(R u1 Z12 1)⟩,⟨Z994,(R (R Z4680 u56 56) u120 120),Z994,Z994⟩,⟨Z1654,Z5542,Z1654,Z1654⟩,⟨(R u113 Z2516 113),Z6616,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3718,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1177,Z4989,Z1177,Z1177⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5693,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2720 113),Z7086,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z481,Z4062,Z481,Z481⟩,⟨Z1358,Z5114,Z1358,Z1358⟩,⟨(R u44 Z2152 44),Z5862,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z3020 u60 60),Z7353,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u16 Z685 16),Z4367,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u29 Z1483 29),(R Z5371 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2331 45),Z6356,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3263,Z7563,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z35,Z3563,Z7724,Z35⟩,⟨(R u93 Z1083 93),Z4906,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1733,(R (R Z5582 u56 56) u120 120),Z1733,Z1733⟩,⟨(R u113 Z2549 113),Z6692,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3773,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1203,Z5010,Z1203,Z1203⟩,⟨Z1950,Z5723,Z1950,Z1950⟩,⟨(R Z2781 u120 120),Z7165,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z503,Z4099,Z503,Z503⟩,⟨Z1386,Z5146,Z1386,Z1386⟩,⟨(R u44 Z2193 44),Z6088,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u124 Z3082 124),Z7496,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4470,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u29 Z1504 29),(R (R (R Z5414 u56 56) u84 84) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2363 109),Z6404,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3306,Z7592,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3594,Z7754,(R u65 Z71 65)⟩,⟨Z1124,(R Z4946 u84 84),Z1124,Z1124⟩,⟨(R u39 Z1770 39),Z5611,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2587 49),Z6954,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z3849,(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨(R u29 Z1267 29),Z5042,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u39 Z1984 39),Z5755,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u49 Z2895 49),Z7233,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z541,Z4152,Z541,Z541⟩,⟨Z1412,(R (R Z5188 u56 56) u120 120),Z1412,Z1412⟩,⟨(R u44 Z2243 44),Z6152,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7516,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z883,Z4546,Z883,Z883⟩,⟨(R u93 Z1536 93),(R (R Z5460 u56 56) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2435,Z6476,Z2435,Z2435⟩,⟨Z3373,Z7638,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3645,Z7810,(R u65 Z129 65)⟩,⟨Z1149,Z4967,Z1149,Z1149⟩,⟨(R u44 Z1829 44),Z5656,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2628,Z7003,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z415 1),Z3879,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1329,(R Z5086 u84 84),Z1329,Z1329⟩,⟨(R u72 Z2071 72),Z5802,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2978,Z7308,Z2978,Z2978⟩⟩,⟨⟨(R u44 Z569 44),(R Z4280 u84 84),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1442,(R Z5342 u84 84),Z1442,Z1442⟩,⟨(R u45 Z2301 45),Z6228,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3206,Z7537,Z3206,Z3206⟩⟩,⟨⟨Z944,(R (R Z4608 u56 56) u120 120),Z944,Z944⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R Z5499 u56 56) u120 120),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u49 Z2493 49),Z6548,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3452,Z7657,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3506,Z7697,(R u65 Z21 65)⟩,⟨Z1002,(R (R Z4695 u56 56) u120 120),Z1002,Z1002⟩,⟨(R Z1658 u80 80),Z5553,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2521 113),Z6656,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z264,Z3729,Z264,Z264⟩,⟨Z1187,Z4993,Z1187,Z1187⟩,⟨(R Z1920 u103 103),(R (R Z5698 u56 56) u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2743,Z7091,Z2743,Z2743⟩⟩,⟨⟨Z486,Z4070,Z486,Z486⟩,⟨Z1368,(R (R Z5123 u56 56) u120 120),Z1368,Z1368⟩,⟨Z2171,Z5938,Z2171,Z2171⟩,⟨(R u124 Z3026 124),Z7362,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z696,(R (R Z4406 u56 56) u120 120),Z696,Z696⟩,⟨(R u93 Z1488 93),(R Z5377 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2335 45),Z6367,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3274,Z7570,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3569,Z7731,(R u1 Z43 1)⟩,⟨Z1102,Z4914,Z1102,Z1102⟩,⟨Z1749,Z5593,Z1749,Z1749⟩,⟨(R u113 Z2553 113),Z6708,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z290,Z3797,Z290,Z290⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z5017 u56 56) u120 120),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z1967,(R (R Z5734 u56 56) u120 120),Z1967,Z1967⟩,⟨Z2785,Z7204,Z2785,Z2785⟩⟩,⟨⟨Z507,Z4104,Z507,Z507⟩,⟨Z1392,Z5152,Z1392,Z1392⟩,⟨(R u44 Z2199 44),Z6108,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 Z3089 124),Z7502,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u16 Z790 16),(R (R Z4498 u56 56) u120 120),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1508 29),(R (R Z5427 u56 56) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2383 45),Z6420,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3318,Z7606,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3614,Z7762,(R u1 Z101 1)⟩,⟨Z1134,Z4952,Z1134,Z1134⟩,⟨Z1800,Z5620,Z1800,Z1800⟩,⟨(R u49 Z2591 49),Z6971,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 Z383 72),Z3855,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u93 Z1292 93),(R (R Z5047 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1996 39),Z5769,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2933 113),Z7244,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u79 Z545 79),Z4172,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1416,(R Z5315 u84 84),Z1416,Z1416⟩,⟨(R u44 Z2249 44),Z6180,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7521,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z905,Z4568,Z905,Z905⟩,⟨(R u29 Z1555 29),(R (R Z5469 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6492,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,⟨Z3382,Z7642,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z178 68) 72),Z3671,Z7844,(R u72 (R u68 Z178 68) 72)⟩,⟨Z1155,Z4972,Z1155,Z1155⟩,⟨Z1845,Z5661,Z1845,Z1845⟩,⟨(R Z2652 u60 60),Z7027,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u65 Z440 65),Z3883,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1336,Z5093,Z1336,Z1336⟩,⟨(R u45 Z2084 45),(R (R Z5812 u56 56) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2985 124),Z7316,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u16 Z577 16),(R (R (R Z4297 u56 56) u84 84) u120 120),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u124 Z1449 124),(R (R (R Z5348 u56 56) u84 84) u120 120),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2314 109),Z6248,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3211,Z7542,Z3211,Z3211⟩⟩,⟨⟨Z959,Z4656,Z959,Z959⟩,⟨(R u16 Z1623 16),(R (R Z5505 u56 56) u120 120),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2499 49),Z6564,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3458,Z7673,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3531,Z7702,(R u65 Z25 65)⟩,⟨Z1042,(R (R Z4714 u56 56) u120 120),Z1042,Z1042⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5566,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2525 49),Z6672,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3735,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1195,Z5000,Z1195,Z1195⟩,⟨Z1937,Z5708,Z1937,Z1937⟩,⟨(R Z2757 u56 56),Z7108,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z492,Z4079,Z492,Z492⟩,⟨Z1375,Z5132,Z1375,Z1375⟩,⟨(R Z2183 u108 108),Z6052,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3031 124),Z7384,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4442,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 Z1493 93),(R Z5383 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2339 45),Z6372,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u124 Z3291 124),Z7575,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3577,Z7737,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1111,Z4919,Z1111,Z1111⟩,⟨Z1755,Z5599,Z1755,Z1755⟩,⟨(R u113 Z2557 113),Z6900,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z300,Z3811,Z300,Z300⟩,⟨(R u72 Z1235 72),(R (R Z5025 u56 56) u120 120),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z1973,Z5741,Z1973,Z1973⟩,⟨Z2828,Z7210,Z2828,Z2828⟩⟩,⟨⟨Z511,Z4114,Z511,Z511⟩,⟨Z1400,(R (R Z5161 u56 56) u120 120),Z1400,Z1400⟩,⟨Z2233,Z6120,Z2233,Z2233⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7507,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u15 15) 16),Z4518,(R u16 (R (R Z799 u8 8) u15 15) 16),(R u16 (R (R Z799 u8 8) u15 15) 16)⟩,⟨(R u93 Z1528 93),(R (R Z5439 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2394 45),Z6440,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3324,Z7622,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3632,Z7775,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1140,Z4957,Z1140,Z1140⟩,⟨(R Z1817 u103 103),Z5641,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2605 113),Z6983,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 (R u68 Z391 68) 72),Z3866,(R u72 (R u68 Z391 68) 72),(R u72 (R u68 Z391 68) 72)⟩,⟨Z1315,Z5056,Z1315,Z1315⟩,⟨(R u39 Z2003 39),(R (R Z5779 u56 56) u120 120),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2953,Z7253,Z2953,Z2953⟩⟩,⟨⟨(R u79 Z551 79),Z4182,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1424,(R Z5321 u84 84),Z1424,Z1424⟩,⟨(R u44 Z2257 44),Z6193,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3171,Z7526,Z3171,Z3171⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4576 u56 56) u120 120),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1568 29),Z5479,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2475,Z6512,Z2475,Z2475⟩,⟨Z3413,Z7647,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z194,Z3679,Z194,Z194⟩,⟨Z1164,Z4977,Z1164,Z1164⟩,⟨(R u68 Z1851 68),Z5673,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u124 Z2668 124),Z7054,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z455 u77 77),Z3888,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1347,Z5100,Z1347,Z1347⟩,⟨Z2133,Z5842,Z2133,Z2133⟩,⟨Z2989,Z7328,Z2989,Z2989⟩⟩,⟨⟨(R u68 Z593 68),Z4334,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u124 Z1458 124),(R Z5357 u84 84),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2319 109),Z6264,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3235,Z7552,Z3235,Z3235⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4660 u56 56) u120 120),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1628,Z5531,Z1628,Z1628⟩,⟨(R u113 Z2508 113),Z6584,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3472,Z7680,Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3495,Z7688,(R u1 Z6 1)⟩,⟨Z990,Z4676,Z990,Z990⟩,⟨Z1647,Z5537,Z1647,Z1647⟩,⟨(R u113 Z2513 113),Z6600,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3688,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1171,Z4985,Z1171,Z1171⟩,⟨(R u68 Z1863 68),(R (R Z5689 u56 56) u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u113 Z2713 113),Z7083,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z475,Z4052,Z475,Z475⟩,⟨Z1355,Z5109,Z1355,Z1355⟩,⟨(R u44 Z2149 44),(R (R Z5853 u56 56) u120 120),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2999,Z7342,Z2999,Z2999⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4354 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1473 29),(R Z5366 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6292,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3259,Z7559,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3543,Z7711,(R u65 Z31 65)⟩,⟨(R u93 Z1076 93),(R (R Z4720 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5577 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2530 49),Z6683,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z282,Z3763,Z282,Z282⟩,⟨Z1200,Z5006,Z1200,Z1200⟩,⟨Z1947,Z5718,Z1947,Z1947⟩,⟨Z2778,Z7131,Z2778,Z2778⟩⟩,⟨⟨Z500,Z4087,Z500,Z500⟩,⟨Z1383,Z5138,Z1383,Z1383⟩,⟨(R Z2188 u108 108),Z6072,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3051,Z7492,Z3051,Z3051⟩⟩,⟨⟨(R u79 Z770 79),(R (R Z4455 u56 56) u120 120),(R u79 Z770 79),(R u79 Z770 79)⟩,⟨(R u29 Z1501 29),(R (R (R Z5408 u56 56) u84 84) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2360 109),Z6396,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3300,Z7587,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3589,Z7744,(R u65 Z68 65)⟩,⟨Z1119,(R Z4941 u84 84),Z1119,Z1119⟩,⟨Z1762,Z5606,Z1762,Z1762⟩,⟨(R u49 Z2577 49),Z6950,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u72 Z329 72),Z3843,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1260 29),(R (R Z5038 u56 56) u120 120),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u39 Z1981 39),(R (R Z5748 u56 56) u120 120),(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R (R Z2837 u103 103) u120 120),Z7228,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z536,Z4138,Z536,Z536⟩,⟨Z1409,Z5181,Z1409,Z1409⟩,⟨(R Z2239 u108 108),Z6140,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7512,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4538 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1533 93),Z5455,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2420 109),Z6460,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3337,Z7633,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3641,Z7792,(R u65 Z126 65)⟩,⟨Z1146,Z4964,Z1146,Z1146⟩,⟨(R u44 Z1823 44),(R (R Z5649 u56 56) u120 120),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2616 113),Z6991,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z406,Z3876,Z406,Z406⟩,⟨Z1323,(R Z5082 u84 84),Z1323,Z1323⟩,⟨(R (R Z2056 u8 8) u56 56),(R (R Z5798 u56 56) u120 120),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u124 Z2973 124),Z7268,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z565,(R Z4272 u84 84),Z565,Z565⟩,⟨(R Z1438 u60 60),(R Z5331 u84 84),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R (R u44 Z2267 44) u60 60),Z6216,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3183,Z7534,Z3183,Z3183⟩⟩,⟨⟨Z936,Z4604,Z936,Z936⟩,⟨(R u93 Z1590 93),(R (R Z5495 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6532,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3427,Z7654,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3501,Z7693,(R u1 Z18 1)⟩,⟨Z996,Z4691,Z996,Z996⟩,⟨(R Z1655 u80 80),Z5545,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2517 113),Z6620,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3725,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1178,Z4990,Z1178,Z1178⟩,⟨(R u109 Z1905 109),(R (R Z5694 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2731,Z7087,Z2731,Z2731⟩⟩,⟨⟨Z482,Z4063,Z482,Z482⟩,⟨Z1359,Z5117,Z1359,Z1359⟩,⟨Z2156,(R (R Z5864 u56 56) u120 120),Z2156,Z2156⟩,⟨(R Z3022 u60 60),Z7354,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u16 Z686 16),Z4378,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u93 Z1484 93),(R Z5373 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2332 45),Z6360,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3264,Z7565,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3564,Z7725,(R u1 Z40 1)⟩,⟨(R u93 Z1088 93),Z4907,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1734,(R (R Z5583 u56 56) u120 120),Z1734,Z1734⟩,⟨(R u113 Z2550 113),Z6696,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u72 Z287 72),Z3793,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1206,Z5011,Z1206,Z1206⟩,⟨Z1960,Z5724,Z1960,Z1960⟩,⟨(R Z2782 u120 120),Z7166,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z504,Z4100,Z504,Z504⟩,⟨Z1388,Z5147,Z1388,Z1388⟩,⟨(R u44 Z2196 44),Z6092,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u124 Z3083 124),Z7497,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4471,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u29 Z1505 29),Z5420,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2364 109),Z6408,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u124 Z3309 124),Z7599,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨Z88,Z3595,Z7755,Z88⟩,⟨Z1125,(R Z4947 u84 84),Z1125,Z1125⟩,⟨(R u39 Z1783 39),Z5612,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2588 49),Z6955,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3850,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u93 Z1281 93),(R (R Z5043 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1986 39),Z5756,(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨(R u113 Z2921 113),Z7237,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z542,Z4162,Z542,Z542⟩,⟨Z1413,(R (R Z5189 u56 56) u120 120),Z1413,Z1413⟩,⟨(R u44 Z2244 44),Z6156,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7517,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z894,Z4550,Z894,Z894⟩,⟨Z1552,Z5462,Z1552,Z1552⟩,⟨(R u44 (R u16 Z2442 16) 44),Z6480,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,⟨Z3375,Z7639,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3647,Z7811,(R u65 Z130 65)⟩,⟨Z1151,Z4968,Z1151,Z1151⟩,⟨Z1830,Z5657,Z1830,Z1830⟩,⟨(R (R Z2649 u56 56) u60 60),Z7004,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z420 1),Z3880,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1330,(R Z5087 u84 84),Z1330,Z1330⟩,⟨(R u72 Z2074 72),(R (R Z5803 u56 56) u120 120),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2979,Z7311,Z2979,Z2979⟩⟩,⟨⟨(R u16 Z571 16),(R Z4288 u84 84),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u124 Z1443 124),(R Z5343 u84 84),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2305 45),Z6231,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3207,Z7538,Z3207,Z3207⟩⟩,⟨⟨Z953,Z4619,Z953,Z953⟩,⟨(R u93 Z1594 93),Z5501,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2494 49),Z6552,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3454,Z7659,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3510,Z7699,(R u65 Z22 65)⟩,⟨Z1004,(R (R Z4696 u56 56) u120 120),Z1004,Z1004⟩,⟨Z1659,Z5554,Z1659,Z1659⟩,⟨Z2522,Z6660,Z2522,Z2522⟩⟩,⟨⟨Z267,Z3730,Z267,Z267⟩,⟨Z1190,Z4995,Z1190,Z1190⟩,⟨Z1924,Z5700,Z1924,Z1924⟩,⟨Z2752,Z7092,Z2752,Z2752⟩⟩,⟨⟨Z488,Z4074,Z488,Z488⟩,⟨Z1369,Z5126,Z1369,Z1369⟩,⟨Z2179,Z6032,Z2179,Z2179⟩,⟨(R u124 Z3028 124),Z7364,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z714,(R (R Z4407 u56 56) u120 120),Z714,Z714⟩,⟨(R u93 Z1489 93),(R (R (R Z5378 u56 56) u84 84) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2336 45),Z6368,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3280,Z7572,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,Z7733,(R u1 Z44 1)⟩,⟨Z1105,Z4915,Z1105,Z1105⟩,⟨Z1751,(R (R Z5594 u56 56) u120 120),Z1751,Z1751⟩,⟨(R u113 Z2554 113),Z6712,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z291,Z3799,Z291,Z291⟩,⟨(R (R Z1227 u8 8) u56 56),Z5022,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z1969,Z5737,Z1969,Z1969⟩,⟨(R Z2786 u120 120),Z7206,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z508,(R (R Z4106 u56 56) u120 120),Z508,Z508⟩,⟨Z1394,(R (R Z5153 u56 56) u120 120),Z1394,Z1394⟩,⟨Z2204,Z6113,Z2204,Z2204⟩,⟨(R u124 Z3091 124),Z7503,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u16 Z793 16),Z4506,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1509 29),Z5432,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6428,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3319,Z7607,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3615,Z7770,(R u1 Z102 1)⟩,⟨Z1135,Z4954,Z1135,Z1135⟩,⟨(R Z1813 u103 103),(R (R Z5621 u56 56) u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2602 113),Z6973,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 (R u68 Z385 68) 72),Z3856,(R u72 (R u68 Z385 68) 72),(R u72 (R u68 Z385 68) 72)⟩,⟨Z1304,Z5050,Z1304,Z1304⟩,⟨(R u39 Z1998 39),(R (R Z5770 u56 56) u120 120),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u113 Z2934 113),Z7248,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z546,(R (R Z4174 u56 56) u120 120),Z546,Z546⟩,⟨Z1418,(R Z5316 u84 84),Z1418,Z1418⟩,⟨(R u44 Z2251 44),Z6184,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3158,Z7522,Z3158,Z3158⟩⟩,⟨⟨Z906,Z4572,Z906,Z906⟩,⟨(R u29 Z1557 29),Z5474,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u44 (R u16 Z2454 16) 44),Z6496,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,⟨Z3384,Z7643,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z180 68) 72),Z3674,Z7845,(R u72 (R u68 Z180 68) 72)⟩,⟨Z1156,Z4973,Z1156,Z1156⟩,⟨Z1847,Z5662,Z1847,Z1847⟩,⟨(R (R Z2653 u56 56) u60 60),Z7029,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z441 65),Z3884,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1343,Z5095,Z1343,Z1343⟩,⟨(R u109 Z2110 109),(R (R Z5813 u56 56) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2986 124),Z7318,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),(R (R (R Z4298 u56 56) u84 84) u120 120),(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨Z1451,(R Z5352 u84 84),Z1451,Z1451⟩,⟨(R u109 Z2315 109),Z6252,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3216,Z7543,Z3216,Z3216⟩⟩,⟨⟨Z960,(R (R Z4657 u56 56) u120 120),Z960,Z960⟩,⟨Z1624,(R (R Z5517 u56 56) u120 120),Z1624,Z1624⟩,⟨(R u49 Z2505 49),Z6568,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3469,Z7675,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3534,Z7704,(R u65 Z26 65)⟩,⟨(R u29 Z1044 29),(R (R Z4715 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5568 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2526 49),Z6673,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u72 Z275 72),Z3738,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1196,Z5001,Z1196,Z1196⟩,⟨Z1940,Z5711,Z1940,Z1940⟩,⟨Z2768,Z7109,Z2768,Z2768⟩⟩,⟨⟨Z495,Z4080,Z495,Z495⟩,⟨Z1377,Z5133,Z1377,Z1377⟩,⟨(R Z2184 u108 108),Z6056,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3032 124),Z7390,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4446,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1495 93),(R (R (R Z5386 u56 56) u84 84) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2356 109),Z6380,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3293,Z7576,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3581,Z7738,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1114,Z4920,Z1114,Z1114⟩,⟨Z1756,Z5601,Z1756,Z1756⟩,⟨(R u113 Z2558 113),Z6909,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u39 Z316 39),Z3813,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R u72 Z1241 72),Z5027,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z1974,Z5742,Z1974,Z1974⟩,⟨Z2831,Z7211,Z2831,Z2831⟩⟩,⟨⟨Z512,Z4118,Z512,Z512⟩,⟨Z1402,Z5172,Z1402,Z1402⟩,⟨Z2235,Z6124,Z2235,Z2235⟩,⟨(R u124 Z3100 124),Z7508,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u16 (R (R Z802 u8 8) u15 15) 16),Z4526,(R u16 (R (R Z802 u8 8) u15 15) 16),(R u16 (R (R Z802 u8 8) u15 15) 16)⟩,⟨(R u93 Z1529 93),Z5441,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6444,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3325,Z7624,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3633,Z7782,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1142,Z4959,Z1142,Z1142⟩,⟨Z1818,(R (R Z5643 u56 56) u120 120),Z1818,Z1818⟩,⟨(R u113 Z2612 113),Z6986,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 (R u68 Z392 68) 72),Z3868,(R u72 (R u68 Z392 68) 72),(R u72 (R u68 Z392 68) 72)⟩,⟨Z1316,(R Z5073 u84 84),Z1316,Z1316⟩,⟨Z2030,(R (R Z5784 u56 56) u120 120),Z2030,Z2030⟩,⟨Z2964,Z7257,Z2964,Z2964⟩⟩,⟨⟨(R u79 Z555 79),Z4186,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1425,(R (R (R Z5323 u56 56) u84 84) u120 120),Z1425,Z1425⟩,⟨(R u44 Z2260 44),Z6196,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3179,Z7527,Z3179,Z3179⟩⟩,⟨⟨(R Z931 u84 84),Z4587,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1580 93),Z5488,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2482 u108 108),Z6516,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3417,Z7648,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3680,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1165,Z4978,Z1165,Z1165⟩,⟨(R u68 Z1854 68),Z5674,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R Z2677 u84 84) u120 120),Z7055,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z459,Z3889,Z459,Z459⟩,⟨Z1348,Z5101,Z1348,Z1348⟩,⟨Z2136,(R (R Z5843 u56 56) u120 120),Z2136,Z2136⟩,⟨Z2990,Z7332,Z2990,Z2990⟩⟩,⟨⟨Z594,Z4343,Z594,Z594⟩,⟨(R Z1460 u84 84),(R Z5358 u84 84),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2320 109),Z6272,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3237,Z7553,Z3237,Z3237⟩⟩,⟨⟨(R Z984 u84 84),Z4666,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1637,Z5532,Z1637,Z1637⟩,⟨(R u113 Z2509 113),Z6588,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3488,Z7681,Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32833 ok32833)
