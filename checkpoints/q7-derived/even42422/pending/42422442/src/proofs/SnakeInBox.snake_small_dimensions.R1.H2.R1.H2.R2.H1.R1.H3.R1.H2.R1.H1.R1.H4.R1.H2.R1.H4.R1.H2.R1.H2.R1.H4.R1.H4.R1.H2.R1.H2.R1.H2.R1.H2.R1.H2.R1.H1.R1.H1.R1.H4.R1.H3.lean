import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s26541 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1134996726899245086) (lf 57349) (lf 57349)) (node (lf 8412526037914533249156) (lf 1134992876326420508) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1441187619047702584) (lf 891797947900542990) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2105583) (lf 127554489745446) (lf 2105583) (lf 2105583))) (node (node (lf 40134926082057) (lf 105558217089088) (lf 40134926082057) (lf 40134926082057)) (node (lf 11745452171) (lf 783718699239850024) (lf 11745452171) (lf 11745452171)) (node (lf 14430134419) (lf 16846323828) (lf 14430134419) (lf 14430134419)) (node (lf 3260675) (lf 9076897053841562697766) (lf 3260675) (lf 3260675))) (node (node (lf 29139004465171) (lf 92363808899088) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702591025317) (lf 105564793733166) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810587) (lf 1130533262130511942) (lf 1810587) (lf 1810587)) (lf 3440961)) (node (node (lf 101715094462613) (lf 7084360455804573614104) (lf 101715094462613) (lf 101715094462613)) (node (lf 864792845495992488) (lf 138552827412566) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 15906676901) (lf 7969633027961332547596) (lf 15906676901) (lf 15906676901)) (lf 107212852920336))) (node (node (node (lf 7158066364012550996100) (lf 878297596391964716) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005338427527) (lf 756691605259616286) (lf 127005338427527) (lf 127005338427527)) (node (lf 1728707) (lf 1130511268542185492) (lf 1728707) (lf 1728707)) (node (lf 16980549875) (lf 118760409858116) (lf 16980549875) (lf 16980549875))) (node (node (lf 9597722763) (lf 6443073603) (lf 9597722763) (lf 9597722763)) (node (lf 3154468903) (lf 11274911784) (lf 3154468903) (lf 3154468903)) (node (lf 1098999269451923604) (lf 1107975678689460260) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 3211535) (lf 9076897071433748742214) (lf 3211535) (lf 3211535))) (node (node (lf 99516339626117) (lf 1135002771930857488) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407855638) (lf 864790089333997620) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241755165) (lf 1130538761970434152) (lf 6241755165) (lf 6241755165)) (lf 3457357)) (node (node (lf 1302683) (lf 6198817663272125448220) (lf 1302683) (lf 1302683)) (node (lf 1548443) (lf 1130511267736879112) (lf 1548443) (lf 1548443)) (node (lf 16577798375) (lf 1153022669072302092) (lf 16577798375) (lf 16577798375)) (lf 138546787147792))) (node (node (node (lf 10000375941) (lf 11544059948) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241161) (lf 9297969747952281223198) (lf 57727112241161) (lf 57727112241161)) (node (lf 40136939708425) (lf 891797948437413910) (lf 40136939708425) (lf 40136939708425)) (node (lf 1112522164304265398) (lf 17181638744) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 95118293049477) (lf 702645106632753168) (lf 95118293049477) (lf 95118293049477)) (node (lf 3154485265) (lf 819749695282135084) (lf 3154485265) (lf 3154485265)) (node (lf 119311441649815) (lf 882806692436803640) (lf 119311441649815) (lf 119311441649815)) (lf 3359007)) (node (node (lf 118207768879251) (lf 589840) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076626847213796245654) (lf 105565330604086) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 193520556818520) (lf 8559928836122088685576) (lf 193520556818520) (lf 193520556818520)) (lf 3309923)) (node (node (lf 10551960965571011592206) (lf 9297915703657241051164) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575901) (lf 10403020812) (lf 4362575901) (lf 4362575901)) (node (lf 128108541542568) (lf 1153022669206519822) (lf 128108541542568) (lf 128108541542568)) (lf 107212585041944))) (node (node (node (lf 4765048839) (lf 11677491246) (lf 4765048839) (lf 4765048839)) (node (lf 128104447402121) (lf 117658348077086) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663175) (lf 13154345028) (lf 1663175) (lf 1663175)) (node (lf 2072701) (lf 8781397866791225835556) (lf 2072701) (lf 2072701))) (node (node (lf 96217938911367) (lf 1134992876326060048) (lf 96217938911367) (lf 96217938911367)) (node (lf 12282388627) (lf 117659287601196) (lf 12282388627) (lf 12282388627)) (node (lf 6510288921) (lf 1130522266879852612) (lf 6510288921) (lf 6510288921)) (lf 3178801)) (node (node (lf 7896026202252887867526) (lf 9297870665461944008728) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3825639449) (lf 1135012667535917120) (lf 3825639449) (lf 3825639449)) (node (lf 1990819) (lf 1153011673687425032) (lf 1990819) (lf 1990819)) (lf 3482023)) (node (node (lf 1351717) (lf 95667980976156) (lf 1351717) (lf 1351717)) (node (lf 16980091053) (lf 1130533258238197772) (lf 16980091053) (lf 16980091053)) (node (lf 1135037413930598572) (lf 118757322850326) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 878300893853155356)))) (node (node (node (node (lf 1204357) (lf 774711505823563816) (lf 1204357) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 10469605404) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1153027620231151800) (lf 1130531059349127182) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 2105577) (lf 135251071254566) (lf 2105577) (lf 2105577))) (node (node (lf 79791760605869320014209030) (lf 105564055797824) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 7315234853) (lf 95668786282536) (lf 7315234853) (lf 7315234853)) (node (lf 16443400341) (lf 747687708499165220) (lf 16443400341) (lf 16443400341)) (node (lf 3416479) (lf 1153052358839484472) (lf 3416479) (lf 3416479))) (node (node (lf 10182836929063844724740) (lf 11274616848) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857885867424759972) (lf 95663954690094) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1826971) (lf 1130538759688732742) (lf 1826971) (lf 1826971)) (lf 3178821)) (node (node (lf 101715094446217) (lf 864774697781821464) (lf 101715094446217) (lf 101715094446217)) (node (lf 864792845361676440) (lf 1130481580922486792) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1892455) (lf 91268860657676) (lf 1892455) (lf 1892455)) (lf 107213926793232))) (node (node (node (lf 2483101701) (lf 864785697394393132) (lf 2483101701) (lf 2483101701)) (node (lf 8486322021408760414342) (lf 774706002426953758) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 11953940561512599404548) (lf 1044920335634071572) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16443547829) (lf 135253084520516) (lf 16443547829) (lf 16443547829))) (node (node (lf 7453250302387237781643) (lf 1335372) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7449468967) (lf 11275075624) (lf 7449468967) (lf 7449468967)) (node (lf 48934106488855) (lf 891803996086911014) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195157) (lf 9076897093423981297774) (lf 3195157) (lf 3195157))) (node (node (lf 6641530511650192507012) (lf 98961147199504) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107957911) (lf 105565196386356) (lf 101717107957911) (lf 101717107957911)) (node (lf 16980353181) (lf 1130537662727225452) (lf 16980353181) (lf 16980353181)) (lf 3359067)) (node (node (lf 10478020865789331144716) (lf 711654508132024348) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564827) (lf 1044920334828765192) (lf 1564827) (lf 1564827)) (node (lf 16040911047) (lf 90169483231246) (lf 16040911047) (lf 16040911047)) (lf 1597456))) (node (node (node (lf 13221666949) (lf 864786790262095907) (lf 13221666949) (lf 13221666949)) (node (lf 31338833158153) (lf 100066161770526) (lf 31338833158153) (lf 31338833158153)) (node (lf 57730333745221) (lf 1130531059885998102) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986815033) (lf 135255500439656) (lf 7986815033) (lf 7986815033))) (node (node (lf 94568470126730) (lf 963853888912556048) (lf 94568470126730) (lf 94568470126730)) (node (lf 4362444841) (lf 864785691287486508) (lf 4362444841) (lf 4362444841)) (node (lf 8191327264458147414166) (lf 1130522266074546232) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3178789)) (node (node (lf 100615582834823) (lf 786448) (lf 100615582834823) (lf 100615582834823)) (node (lf 31339772813337) (lf 963870382258569270) (lf 31339772813337) (lf 31339772813337)) (node (lf 843811) (lf 1153003977105915912) (lf 843811) (lf 843811)) (lf 3309929)) (node (node (lf 999886538786652302) (lf 6715389547731715719196) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8389107765) (lf 1130493675819008012) (lf 8389107765) (lf 8389107765)) (node (lf 1941613) (lf 101165002326036) (lf 1941613) (lf 1941613)) (lf 10939990040))) (node (node (node (lf 13355786375) (lf 107214463926324) (lf 13355786375) (lf 13355786375)) (node (lf 128105521160329) (lf 6715389554328785485864) (lf 128105521160329) (lf 128105521160329)) (node (lf 1630351) (lf 16845946950) (lf 1630351) (lf 1630351)) (node (lf 114852565098911132447113276) (lf 1153040262869221412) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 783713206178758790) (lf 783713199668314128) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339638579221) (lf 810743595539005486) (lf 31339638579221) (lf 31339638579221)) (node (lf 14564376728) (lf 1130533261996294212) (lf 14564376728) (lf 14564376728)) (lf 3391797)) (node (node (lf 48929945346069) (lf 756688305114120216) (lf 48929945346069) (lf 48929945346069)) (node (lf 3825541145) (lf 622664) (lf 3825541145) (lf 3825541145)) (node (lf 7047258181) (lf 1153022668803866632) (lf 7047258181) (lf 7047258181)) (lf 3539321)) (node (node (lf 88255274378863047984037892) (lf 98966515908636) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592303) (lf 140747891376140) (lf 4362592303) (lf 4362592303)) (node (lf 201218077835310) (lf 1153022669743390742) (lf 201218077835310) (lf 201218077835310)) (lf 1134996726765027356)))) (node (node (node (node (lf 1204359) (lf 878300894658461736) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 10469769244) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 140750441906360) (lf 1130537656418992142) (lf 140750441906360) (lf 140750441906360)) (node (lf 16577896691) (lf 118759604551736) (lf 16577896691) (lf 16577896691))) (node (node (lf 756688309476966532) (lf 1135012670153392192) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130303739076749) (lf 98967321215016) (lf 130303739076749) (lf 130303739076749)) (node (lf 16443449541) (lf 891802896575283236) (lf 16443449541) (lf 16443449541)) (node (lf 3178761) (lf 8560181070686570725444) (lf 3178761) (lf 3178761))) (node (node (lf 99516339626131) (lf 94562832187408) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424645268) (lf 117659421818926) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056395) (lf 1130533263338471512) (lf 2056395) (lf 2056395)) (lf 3293509)) (node (node (lf 828746454143238280) (lf 963853888912982040) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1007677) (lf 16845438984) (lf 1007677) (lf 1007677)) (node (lf 7047274535) (lf 118756651761676) (lf 7047274535) (lf 7047274535)) (lf 107214463729680))) (node (node (node (lf 4630618117) (lf 94568939356204) (lf 4630618117) (lf 4630618117)) (node (lf 31338833174565) (lf 6641611579735509680158) (lf 31338833174565) (lf 31338833174565)) (node (lf 98531217821732469624815622) (lf 1130537656821645332) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986667575) (lf 134153707094086) (lf 7986667575) (lf 7986667575))) (node (node (lf 42333143965709) (lf 14362001475) (lf 42333143965709) (lf 42333143965709)) (node (lf 855780147877691534) (lf 783720898263105580) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 103366625961301253300994070) (lf 1130531060959739942) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3408153)) (node (node (lf 47832447000599) (lf 1135007169977434128) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107859607) (lf 12080218164) (lf 101717107859607) (lf 101717107859607)) (node (lf 6376054815) (lf 1130538762775740532) (lf 6376054815) (lf 6376054815)) (lf 3375457)) (node (node (lf 103914386137229) (lf 86871887822876) (lf 103914386137229) (lf 103914386137229)) (node (lf 2056371) (lf 1071941932593037320) (lf 2056371) (lf 2056371)) (node (lf 15503777959) (lf 108861181181966) (lf 15503777959) (lf 15503777959)) (lf 878294296514854936))) (node (node (node (lf 1543577607) (lf 95668450983982) (lf 1543577607) (lf 1543577607)) (node (lf 7046897705) (lf 864777996316704798) (lf 7046897705) (lf 7046897705)) (node (lf 1663051) (lf 11007123492) (lf 1663051) (lf 1663051)) (node (lf 7047159865) (lf 17181802604) (lf 7047159865) (lf 7047159865))) (node (node (lf 25840603766799) (lf 756690501989793808) (lf 25840603766799) (lf 25840603766799)) (node (lf 1369129474180087848) (lf 9298023798844391161900) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 9076798001593970114710) (lf 1071957876786708536) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3309861)) (node (node (lf 118208171532435) (lf 6346382606463792283672) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772715033) (lf 105559559307328) (lf 31339772715033) (lf 31339772715033)) (node (lf 1876163) (lf 107761266884616) (lf 1876163) (lf 1876163)) (lf 3244397)) (node (node (lf 303139) (lf 9297933718055750565916) (lf 303139) (lf 303139)) (node (lf 12953559221) (lf 882790748511567884) (lf 12953559221) (lf 12953559221)) (node (lf 13429788191944845590572) (lf 129752305074196) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 878288799225069596))) (node (node (node (lf 11208417415) (lf 12080144436) (lf 11208417415) (lf 11208417415)) (node (lf 8560118005452542083208) (lf 7895981175048344272936) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14966907023) (lf 16846094424) (lf 14966907023) (lf 14966907023)) (node (lf 9445872513899808129212) (lf 7969822193439333613606) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1140957193) (lf 86866250678288) (lf 1140957193) (lf 1140957193)) (node (lf 64324987297813) (lf 7084369475098456277038) (lf 64324987297813) (lf 64324987297813)) (node (lf 778315) (lf 1107993270875504708) (lf 778315) (lf 778315)) (lf 3424567)) (node (node (lf 48929945329673) (lf 774702703892070424) (lf 48929945329673) (lf 48929945329673)) (node (lf 101717107974297) (lf 786504) (lf 101717107974297) (lf 101717107974297)) (node (lf 7852564549) (lf 1153029265873731592) (lf 7852564549) (lf 7852564549)) (lf 3391869)) (node (node (lf 125905692598437) (lf 100066027552796) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228243487) (lf 10403037198) (lf 4228243487) (lf 4228243487)) (node (lf 1958119) (lf 118758262374436) (lf 1958119) (lf 1958119)) (lf 774708756708950046)))) (node (node (node (node (lf 1335435) (lf 1135014319756378152) (lf 1335435) (lf 1335435)) (node (lf 100616656707719) (lf 6641584558137745408030) (lf 100616656707719) (lf 100616656707719)) (node (lf 680003) (lf 738675560972320788) (lf 680003) (lf 680003)) (node (lf 9224480056519836713138) (lf 134152767569976) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 92369178402950) (lf 13087801408) (lf 92369178402950) (lf 92369178402950)) (node (lf 1062952877763674252) (lf 864783493874843688) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1098999269854691524) (lf 1062939682415673380) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 3326217) (lf 1153049061109858372) (lf 3326217) (lf 3326217))) (node (node (lf 10537345173) (lf 864786790262095888) (lf 10537345173) (lf 10537345173)) (node (lf 65424767508503) (lf 7084369478396991160372) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510321741) (lf 1130533264412213352) (lf 6510321741) (lf 6510321741)) (lf 3227975)) (node (node (lf 972878684850651272) (lf 9298122867041077215256) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 94905178124558540946620442) (lf 1130494775062216712) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 7986798663) (lf 135249326424076) (lf 7986798663) (lf 7986798663)) (lf 13086851088))) (node (node (node (lf 9463472261) (lf 1135001675037114412) (lf 9463472261) (lf 9463472261)) (node (lf 2751782921) (lf 9297942726354516951070) (lf 2751782921) (lf 2751782921)) (node (lf 15503777927) (lf 738675561106538518) (lf 15503777927) (lf 15503777927)) (node (lf 135805928259766) (lf 129756868477016) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 42334217805837) (lf 1597536) (lf 42334217805837) (lf 42334217805837)) (node (lf 1071961176664227982) (lf 7084360466799689891884) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 122610110881991) (lf 1130534359494672422) (lf 122610110881991) (lf 122610110881991)) (lf 3440925)) (node (node (lf 84023517438318590189256710) (lf 105559559241744) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135801968320663) (lf 138550545711156) (lf 135801968320663) (lf 135801968320663)) (node (lf 1585320401457348696) (lf 7969624018563054534664) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3490145)) (node (node (lf 990895282651873420) (lf 6715371533333206204444) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9224227824150015983770) (lf 140754333794312) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7047028777) (lf 134149948997646) (lf 7047028777) (lf 7047028777)) (lf 864780748853870616))) (node (node (node (lf 2617368583) (lf 1135002774548742190) (lf 2617368583) (lf 2617368583)) (node (lf 92919941079177) (lf 10603790366) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551661581) (lf 12349300792) (lf 59928551661581) (lf 59928551661581)) (node (lf 1024123) (lf 17181868148) (lf 1024123) (lf 1024123))) (node (node (lf 9961448974183116652550) (lf 819740897712504848) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3691421747) (lf 963864884029259820) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348761) (lf 140754334187576) (lf 53332287348761) (lf 53332287348761)) (lf 3227943)) (node (node (lf 118209782210711) (lf 9297861658262689251352) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953542169) (lf 1135012667535753280) (lf 35737953542169) (lf 35737953542169)) (node (lf 1892515) (lf 134149546344456) (lf 1892515) (lf 1892515)) (lf 3244399)) (node (node (lf 1351843) (lf 783712101901647900) (lf 1351843) (lf 1351843)) (node (lf 12685058221) (lf 972862741059141644) (lf 12685058221) (lf 12685058221)) (node (lf 16980484325) (lf 1153022669609173012) (lf 16980484325) (lf 16980484325)) (lf 878296495806578716))) (node (node (node (lf 13745036271623) (lf 963870381587324982) (lf 13745036271623) (lf 13745036271623)) (node (lf 3154485291) (lf 6641611585233067819048) (lf 3154485291) (lf 3154485291)) (node (lf 1761491) (lf 16846258284) (lf 1761491) (lf 1761491)) (node (lf 3162371) (lf 8560262118987189125158) (lf 3162371) (lf 3162371))) (node (node (lf 12013723795) (lf 774711497837576208) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740197) (lf 864786790799114286) (lf 101716973740197) (lf 101716973740197)) (node (lf 1827037) (lf 1130522267014070342) (lf 1827037) (lf 1827037)) (lf 3440955)) (node (node (lf 10330573028832560988180) (lf 783709904489005080) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115288703145) (lf 786508) (lf 106115288703145) (lf 106115288703145)) (node (lf 15638241477) (lf 8560262102494514708488) (lf 15638241477) (lf 15638241477)) (lf 3506557)) (node (node (lf 125906229502117) (lf 864776896805077020) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292335) (lf 1130494775464869902) (lf 12819292335) (lf 12819292335)) (node (lf 16040960233) (lf 135250937036836) (lf 16040960233) (lf 16040960233)) (lf 89620801454110))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135014319085289502) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 963856087936237596) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197744825) (lf 1130512367651176462) (lf 141300197744825) (lf 141300197744825)) (node (lf 17248919785) (lf 129753513033766) (lf 17248919785) (lf 17248919785))) (node (node (lf 79790579942186610048679940) (lf 107215269232704) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15772016811) (lf 7895990182247599030312) (lf 15772016811) (lf 15772016811)) (node (lf 16309182611) (lf 16846340214) (lf 16309182611) (lf 16309182611)) (node (lf 3293443) (lf 1153055656166457382) (lf 3293443) (lf 3293443))) (node (node (lf 29139004497941) (lf 92364077334544) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702859460757) (lf 95663954657326) (lf 134702859460757) (lf 134702859460757)) (node (lf 1827027) (lf 1071965573368102982) (lf 1827027) (lf 1827027)) (lf 3506497)) (node (node (lf 101715094462601) (lf 98966247473176) (lf 101715094462601) (lf 101715094462601)) (node (lf 864792845495992472) (lf 16912449632) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 16443547845) (lf 81373255860236) (lf 16443547845) (lf 16443547845)) (lf 92369915805712))) (node (node (node (lf 1089541) (lf 810742501865848876) (lf 1089541) (lf 1089541)) (node (lf 6715398561535624495238) (lf 9297915704756752678942) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1613893) (lf 891797948303196180) (lf 1613893) (lf 1613893)) (node (lf 16443662517) (lf 127556503011396) (lf 16443662517) (lf 16443662517))) (node (node (lf 11476770955) (lf 13087014988) (lf 11476770955) (lf 11476770955)) (node (lf 3154468879) (lf 963862685677174824) (lf 3154468879) (lf 3154468879)) (node (lf 1098999269854576788) (lf 1130504672680280102) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 3244303) (lf 1153049062452035672) (lf 3244303) (lf 3244303))) (node (node (lf 10537312389) (lf 11677319184) (lf 10537312389) (lf 10537312389)) (node (lf 93696104703966975552176150) (lf 864790089602433076) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8389369885) (lf 140754334580840) (lf 8389369885) (lf 8389369885)) (lf 3359063)) (node (node (lf 1269907) (lf 6346391615862070296604) (lf 1269907) (lf 1269907)) (node (lf 2056381) (lf 891797947497889800) (lf 2056381) (lf 2056381)) (node (lf 15638257863) (lf 1153056753933271052) (lf 15638257863) (lf 15638257863)) (lf 138551552344080))) (node (node (node (lf 11074117765) (lf 11543273516) (lf 11074117765) (lf 11074117765)) (node (lf 3825541157) (lf 98966650126366) (lf 3825541157) (lf 3825541157)) (node (lf 57730333745223) (lf 1130512368188047382) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986913385) (lf 129757942218856) (lf 7986913385) (lf 7986913385))) (node (node (lf 774704907278172292) (lf 756688302966505488) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4362461225) (lf 819749696624312364) (lf 4362461225) (lf 4362461225)) (node (lf 135804250415255) (lf 1130511270958104632) (lf 135804250415255) (lf 135804250415255)) (lf 3408159)) (node (node (lf 87421443301511) (lf 138546787221520) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653869361651826838) (lf 12214403126) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 193520556802136) (lf 81372987424776) (lf 193520556802136) (lf 193520556802136)) (lf 3342691)) (node (node (lf 10551960982613777399830) (lf 92369446043676) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389140541) (lf 9396248588) (lf 8389140541) (lf 8389140541)) (node (lf 7449976939) (lf 1153040261392826382) (lf 7449976939) (lf 7449976939)) (lf 1134996726496591896))) (node (node (node (lf 9597689991) (lf 13087653934) (lf 9597689991) (lf 9597689991)) (node (lf 101716168319113) (lf 10603986974) (lf 101716168319113) (lf 101716168319113)) (node (lf 1958091) (lf 16845930564) (lf 1958091) (lf 1958091)) (node (lf 14020088513050675347548) (lf 9002758795676143108132) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10671480967) (lf 10469212176) (lf 10671480967) (lf 10671480967)) (node (lf 16308953267) (lf 1135001672419639340) (lf 16308953267) (lf 16308953267)) (node (lf 5973286937) (lf 1044942876092203076) (lf 5973286937) (lf 5973286937)) (lf 3211569)) (node (node (lf 1253401) (lf 86871619387416) (lf 1253401) (lf 1253401)) (node (lf 35737953443865) (lf 12885688384) (lf 35737953443865) (lf 35737953443865)) (node (lf 8929278100447367282850) (lf 7969741112153366380552) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3252619)) (node (node (lf 29140078370853) (lf 810733699665920028) (lf 29140078370853) (lf 29140078370853)) (node (lf 16980091037) (lf 1071941932861472780) (lf 16980091037) (lf 16980091037)) (node (lf 1957999) (lf 127553416003606) (lf 1957999) (lf 1957999)) (lf 819740898585133084)))) (node (node (node (node (lf 1335429) (lf 878296496611885096) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952419553314) (lf 963856088607408156) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1153027620231151800) (lf 1062934733740933134) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140753462198504) (lf 17181229094) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 79791760605869320014209028) (lf 105559559266368) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 7315234829) (lf 7084360464600666636328) (lf 7315234829) (lf 7315234829)) (node (lf 14832836805) (lf 828752501791981604) (lf 14832836805) (lf 14832836805)) (node (lf 3449251) (lf 1153055657374416952) (lf 3449251) (lf 3449251))) (node (node (lf 86321931657363) (lf 783720896249823248) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857885867424759956) (lf 1135002771931103278) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728715) (lf 140754334302278) (lf 1728715) (lf 1728715)) (lf 3195205)) (node (node (lf 119307280490633) (lf 105563317338136) (lf 119307280490633) (lf 119307280490633)) (node (lf 516157) (lf 1130484879457419272) (lf 516157) (lf 516157)) (node (lf 7449944167) (lf 101164465455116) (lf 7449944167) (lf 7449944167)) (lf 95668450738192))) (node (node (node (lf 4630585349) (lf 864785690951942188) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 7895981169550786134046) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125357547602052) (lf 1130531059751780372) (lf 125357547602052) (lf 125357547602052)) (node (lf 1135041812513980596) (lf 17181474884) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1155085) (lf 622659) (lf 1155085) (lf 1155085)) (node (lf 7449468943) (lf 138549740404776) (lf 7449468943) (lf 7449468943)) (node (lf 65426915254295) (lf 1130512369261789222) (lf 65426915254295) (lf 65426915254295)) (lf 3277077)) (node (node (lf 1237015) (lf 1135006070465789968) (lf 1237015) (lf 1237015)) (node (lf 135802102669491) (lf 98962489540660) (lf 135802102669491) (lf 135802102669491)) (node (lf 1826911) (lf 1130537662861443182) (lf 1826911) (lf 1826911)) (lf 3391835)) (node (node (lf 10478164980977407000588) (lf 7895918118056491204636) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2056383) (lf 1130531058946473992) (lf 2056383) (lf 2056383)) (node (lf 16040911015) (lf 91268994875406) (lf 16040911015) (lf 16040911015)) (lf 734172511369134104))) (node (node (node (lf 13221798021) (lf 864786796906020910) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999397) (lf 864777994706092062) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933166948361) (lf 1130534358420930582) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852597337) (lf 17181769832) (lf 7852597337) (lf 7852597337))) (node (node (lf 774704907278172292) (lf 1134990677302771728) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3020234769) (lf 864785691555921964) (lf 3020234769) (lf 3020234769)) (node (lf 9076798002144061571222) (lf 1044936279022436408) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3195173)) (node (node (lf 118207768879239) (lf 16912449552) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825655861) (lf 117659958689846) (lf 3825655861) (lf 3825655861)) (node (lf 106994141370981130044981282) (lf 90169080578056) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3342697)) (node (node (lf 999903581552459926) (lf 7084324429206577840156) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4094009373) (lf 747682759690207244) (lf 4094009373) (lf 4094009373)) (node (lf 68726792478797) (lf 107762072190996) (lf 68726792478797) (lf 68726792478797)) (lf 10201096216))) (node (node (node (lf 10134610055) (lf 963869282075697204) (lf 10134610055) (lf 10134610055)) (node (lf 828755251310133384) (lf 7084324435803647606824) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1826959) (lf 14496235547) (lf 1826959) (lf 1826959)) (node (lf 141304224719085) (lf 1153049058962374692) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 9346855575561) (lf 810734797835190288) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339638464533) (lf 7896017207143898185774) (lf 31339638464533) (lf 31339638464533)) (node (lf 778333) (lf 1071964473856475204) (lf 778333) (lf 778333)) (lf 3424565)) (node (node (lf 31337759301641) (lf 756688306724732952) (lf 31337759301641) (lf 31337759301641)) (node (lf 94298575369917379513745432) (lf 117654187327560) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 7047258149) (lf 7305793433487435923464) (lf 7047258149) (lf 7047258149)) (lf 3187075)) (node (node (lf 88255274414891845003001860) (lf 7084369465202851627036) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362592287) (lf 698139315632504846) (lf 4362592287) (lf 4362592287)) (node (lf 201218077802542) (lf 91270471270436) (lf 201218077802542) (lf 201218077802542)) (lf 10940022812)))) (node (node (node (node (lf 1335431) (lf 92363808899107) (lf 1335431) (lf 1335431)) (node (lf 100617059377319) (lf 138548935098396) (lf 100617059377319) (lf 100617059377319)) (node (lf 565315) (lf 1130538755930636302) (lf 565315) (lf 565315)) (node (lf 16577880275) (lf 127555697705016) (lf 16577880275) (lf 16577880275))) (node (node (lf 83572078723204) (lf 1135014321366990912) (lf 83572078723204) (lf 83572078723204)) (node (lf 846771849111306380) (lf 819747497601056808) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14564237461) (lf 1130512369127571492) (lf 14564237461) (lf 14564237461)) (node (lf 3211529) (lf 1153030369411907652) (lf 3211529) (lf 3211529))) (node (node (lf 10537312403) (lf 94563100622864) (lf 10537312403) (lf 10537312403)) (node (lf 1499191) (lf 1135002771931267118) (lf 1499191) (lf 1499191)) (node (lf 1663131) (lf 1130537661385048152) (lf 1663131) (lf 1663131)) (lf 3342661)) (node (node (lf 972861642219094152) (lf 1134990677303197720) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 516147) (lf 738675560167014408) (lf 516147) (lf 516147)) (node (lf 7986864231) (lf 127552744914956) (lf 7986864231) (lf 7986864231)) (lf 100059182293008))) (node (node (node (lf 2483200005) (lf 107213927055404) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 7084333437505344225310) (lf 22542605918217) (lf 22542605918217)) (node (lf 12027736550504384708614) (lf 1130538756333289492) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 135805995245751) (lf 135253218738246) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 42334217707533) (lf 14362894422) (lf 42334217707533) (lf 42334217707533)) (node (lf 1071961176664260774) (lf 7895990184446622285868) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 103367511432038939215151126) (lf 1062940781927301158) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3424537)) (node (node (lf 30238650327059) (lf 12214255632) (lf 30238650327059) (lf 30238650327059)) (node (lf 135802102669479) (lf 963869282746941492) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827031) (lf 140754334679156) (lf 1827031) (lf 1827031)) (lf 3408225)) (node (node (lf 846763051944411276) (lf 6346436651858344083484) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1400987) (lf 1130534357481406472) (lf 1400987) (lf 1400987)) (node (lf 9076870068535266164902) (lf 118756785979406) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 774708756306296856))) (node (node (node (lf 2617319431) (lf 107214061273134) (lf 2617319431) (lf 2617319431)) (node (lf 7046766601) (lf 9298023791147809767454) (lf 7046766601) (lf 7046766601)) (node (lf 1925323) (lf 16845668388) (lf 1925323) (lf 1925323)) (node (lf 1693418338862694456) (lf 135255903092846) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 25840603750411) (lf 774704900767711248) (lf 25840603750411) (lf 25840603750411)) (node (lf 1369119578441187344) (lf 105564659515436) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 1777753) (lf 1130534360702631992) (lf 1777753) (lf 1777753)) (lf 3326245)) (node (node (lf 118209782145171) (lf 702645109854011416) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825655849) (lf 12885491776) (lf 3825655849) (lf 3825655849)) (node (lf 1876131) (lf 108860778528776) (lf 1876131) (lf 1876131)) (lf 3309933)) (node (node (lf 319523) (lf 94568469331996) (lf 319523) (lf 319523)) (node (lf 12953559213) (lf 1130511268005314572) (lf 12953559213) (lf 12953559213)) (node (lf 13429720636300764741676) (lf 134150351650836) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 756694358065217564))) (node (node (node (lf 13355901063) (lf 13087703092) (lf 13355901063) (lf 13355901063)) (node (lf 1044936279962468488) (lf 774711501327269928) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16040648847) (lf 15570526312) (lf 16040648847) (lf 16040648847)) (node (lf 9335178535360133824700) (lf 8560118003799113007142) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1224988445433233416) (lf 86866519113744) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 93089501971846011145191444) (lf 819750794525327406) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1007711) (lf 1130538759554515012) (lf 1007711) (lf 1007711)) (lf 3277113)) (node (node (lf 48932092846101) (lf 7895981166252251250712) (lf 48932092846101) (lf 48932092846101)) (node (lf 106115288719529) (lf 117654187327564) (lf 106115288719529) (lf 106115288719529)) (node (lf 7852564517) (lf 7969885227341442498568) (lf 7852564517) (lf 7852564517)) (lf 3416479)) (node (node (lf 99517145063557) (lf 864776895194464284) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575607) (lf 16845488142) (lf 12953575607) (lf 12953575607)) (node (lf 16040911023) (lf 127554355527716) (lf 16040911023) (lf 16040911023)) (lf 819744752982736926)))) (node (node (node (node (lf 1597579) (lf 11275624488) (lf 1597579) (lf 1597579)) (node (lf 127005875314855) (lf 6715371534432717832222) (lf 127005875314855) (lf 127005875314855)) (node (lf 1614019) (lf 1130494775867523092) (lf 1614019) (lf 1614019)) (node (lf 2007157) (lf 135252279214136) (lf 2007157) (lf 2007157))) (node (node (lf 92369178402948) (lf 589891) (lf 92369178402948) (lf 92369178402948)) (node (lf 8707709974640019669132) (lf 105564391079976) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 990910679371776148) (lf 1130533259848810532) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 3195149) (lf 8560262136579375169606) (lf 3195149) (lf 3195149))) (node (node (lf 99516071190661) (lf 95662343831568) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424633159703) (lf 819754093060210740) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389402717) (lf 1071984265065775208) (lf 8389402717) (lf 8389402717)) (lf 3293511)) (node (node (lf 237595) (lf 117657945423896) (lf 237595) (lf 237595)) (node (lf 1564861) (lf 828747552714588168) (lf 1564861) (lf 1564861)) (node (lf 7986798631) (lf 17181016076) (lf 7986798631) (lf 7986798631)) (lf 6442999824))) (node (node (node (lf 10000343173) (lf 1135001672419401772) (lf 10000343173) (lf 10000343173)) (node (lf 7046766631) (lf 95668115193886) (lf 7046766631) (lf 7046766631)) (node (lf 1035945575395639430) (lf 1130504671606538262) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 135805928128694) (lf 130856380121176) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 80999653353768227677749252) (lf 16912769148) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8781505959233624260750) (lf 810742496027377708) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804653084887) (lf 1130537658029604902) (lf 135804653084887) (lf 135804653084887)) (lf 3473693)) (node (node (lf 84023517546404981246148614) (lf 1135012667535654928) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 7010591510958326464662) (lf 864791188845625398) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585320401457348696) (lf 78074452492296) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3514795)) (node (node (lf 8117414155484147122316) (lf 7084306414808068325404) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548349) (lf 698136016963354636) (lf 1548349) (lf 1548349)) (node (lf 13282128667113555558440) (lf 135249460641806) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 878307490654584856))) (node (node (node (lf 4764852231) (lf 1135014320159031342) (lf 4764852231) (lf 4764852231)) (node (lf 128104447402149) (lf 86867861667870) (lf 128104447402149) (lf 128104447402149)) (node (lf 12249052438445024641036) (lf 16845832248) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 2072827) (lf 17181884534) (lf 2072827) (lf 2072827))) (node (node (lf 96217938911371) (lf 864776894657298448) (lf 96217938911371) (lf 96217938911371)) (node (lf 12282405043) (lf 94564443062316) (lf 12282405043) (lf 12282405043)) (node (lf 5973401625) (lf 891820488761327684) (lf 5973401625) (lf 5973401625)) (lf 3260711)) (node (node (lf 118209782145159) (lf 85772107743256) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362543157) (lf 12885524544) (lf 4362543157) (lf 4362543157)) (node (lf 1925315) (lf 135249057988616) (lf 1925315) (lf 1925315)) (lf 3285391)) (node (node (lf 1368227) (lf 783712102170083356) (lf 1368227) (lf 1368227)) (node (lf 12685058205) (lf 1044920335097200652) (lf 12685058205) (lf 12685058205)) (node (lf 15906676909) (lf 1153055654958497812) (lf 15906676909) (lf 15906676909)) (lf 783715955829489692))) (node (node (node (lf 22541666230281) (lf 12215148598) (lf 22541666230281) (lf 22541666230281)) (node (lf 11745468587) (lf 6715398561528040243240) (lf 11745468587) (lf 11745468587)) (node (lf 1990867) (lf 15973179502) (lf 1990867) (lf 1990867)) (node (lf 3187075) (lf 9076770953051996094502) (lf 3187075) (lf 3187075))) (node (node (lf 7748434236364146507923) (lf 783718697226534928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322573477) (lf 864786791067549742) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810643) (lf 1044943975603830854) (lf 1810643) (lf 1810643)) (lf 3350935)) (node (node (lf 10330573028832560988168) (lf 9297942723055982067736) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115288703129) (lf 16912449612) (lf 106115288703129) (lf 106115288703129)) (node (lf 15638241445) (lf 1153040260990173192) (lf 15638241445) (lf 15638241445)) (lf 3539325)) (node (node (lf 6641602578041397330052) (lf 9298023790048298139676) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819292319) (lf 1130504671069667342) (lf 12819292319) (lf 12819292319)) (node (lf 17248936173) (lf 17181212708) (lf 17248936173) (lf 17248936173)) (lf 89620801486878))))) (node (node (node (node (node (lf 1106053) (lf 10603749406) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 85768350040092) (lf 1368103) (lf 1368103)) (node (lf 141300197728441) (lf 972862741193359374) (lf 141300197728441) (lf 141300197728441)) (node (lf 1941737) (lf 130853024677926) (lf 1941737) (lf 1941737))) (node (node (lf 79791760605864921497911300) (lf 963875879145439267) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 783718700582027304) (lf 1417261) (lf 1417261)) (node (lf 16443449555) (lf 2097307) (lf 16443449555) (lf 16443449555)) (node (lf 3326211) (lf 1153029269094957112) (lf 3326211) (lf 3326211))) (node (node (lf 29139004465157) (lf 92365419511824) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702322458773) (lf 11677532206) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827019) (lf 1130534361642156102) (lf 1827019) (lf 1827019)) (lf 3522881)) (node (node (lf 119307280507017) (lf 7084369463003828371480) (lf 119307280507017) (lf 119307280507017)) (node (lf 833265998702641304) (lf 698134917183275016) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 16443547813) (lf 82472767504396) (lf 16443547813) (lf 16443547813)) (lf 107213658325008))) (node (node (node (lf 872488965) (lf 878300894926897196) (lf 872488965) (lf 872488965)) (node (lf 8486322024707362447522) (lf 92369580261406) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 97926681079912863791333380) (lf 1130512368053829652) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16980549861) (lf 129755526299716) (lf 16980549861) (lf 16980549861))) (node (node (lf 13624254603) (lf 138546787221571) (lf 13624254603) (lf 13624254603)) (node (lf 7449468971) (lf 117659019165736) (lf 7449468971) (lf 7449468971)) (node (lf 1761367) (lf 882796796832153638) (lf 1761367) (lf 1761367)) (node (lf 3457297) (lf 1153051261475323992) (lf 3457297) (lf 3457297))) (node (node (lf 12147990677) (lf 819754091852234768) (lf 12147990677) (lf 12147990677)) (node (lf 93696104730989123407757334) (lf 864790090944610356) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2072797) (lf 1071986464089030764) (lf 2072797) (lf 2072797)) (lf 3424599)) (node (node (lf 1269899) (lf 7084261378811794538524) (lf 1269899) (lf 1269899)) (node (lf 1564851) (lf 1130512367248523272) (lf 1564851) (lf 1564851)) (node (lf 15638257831) (lf 81373390077966) (lf 15638257831) (lf 15638257831)) (lf 1335312))) (node (node (node (lf 13221601413) (lf 13087637548) (lf 13221601413) (lf 13221601413)) (node (lf 2751766537) (lf 7084369466302363254814) (lf 2751766537) (lf 2751766537)) (node (lf 48933166964745) (lf 1130522263792844822) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986913337) (lf 130857453863016) (lf 7986913337) (lf 7986913337))) (node (node (lf 85771370446980) (lf 810731499300257808) (lf 85771370446980) (lf 85771370446980)) (node (lf 3154452497) (lf 9297978762848117375020) (lf 3154452497) (lf 3154452497)) (node (lf 135804116066455) (lf 891813891691561016) (lf 135804116066455) (lf 135804116066455)) (lf 3440927)) (node (node (lf 100615985504407) (lf 622608) (lf 100615985504407) (lf 100615985504407)) (node (lf 1515577) (lf 100062001201206) (lf 1515577) (lf 1515577)) (node (lf 876647) (lf 1153002877594271752) (lf 876647) (lf 876647)) (lf 3178857)) (node (node (lf 10551960982613777399822) (lf 6420241642551826022428) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4094074925) (lf 16845471756) (lf 4094074925) (lf 4094074925)) (node (lf 16040960235) (lf 1153003977911222292) (lf 16040960235) (lf 16040960235)) (lf 1135014318682636312))) (node (node (node (lf 10134560903) (lf 864790095440904244) (lf 10134560903) (lf 10134560903)) (node (lf 128105521160357) (lf 138549069316126) (lf 128105521160357) (lf 128105521160357)) (node (lf 1663119) (lf 13288824902) (lf 1663119) (lf 1663119)) (node (lf 14020088513050675216444) (lf 1153012775078117412) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 11745222791) (lf 756691601501437968) (lf 11745222791) (lf 11745222791)) (node (lf 8929043885775664726162) (lf 11543511084) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12691792317210438467608) (lf 1130531062973005892) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3244337)) (node (node (lf 13745439023113) (lf 6641584554839210524696) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543145) (lf 138551351017536) (lf 4362543145) (lf 4362543145)) (node (lf 7315726437) (lf 9002758780282980319240) (lf 7315726437) (lf 7315726437)) (lf 3424633)) (node (node (lf 88253503491431971867082756) (lf 7896017197248293535772) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564735) (lf 1098963530625744908) (lf 1564735) (lf 1564735)) (node (lf 1648378493627318318) (lf 135249997512726) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 864780749122306076)))) (node (node (node (node (lf 1597573) (lf 783718705078321192) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 9298122869240100470812) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140750441922748) (lf 1071941932995690510) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990771) (lf 107764488110136) (lf 1990771) (lf 1990771))) (node (node (lf 92919001325703) (lf 107215269396544) (lf 92919001325703) (lf 92919001325703)) (node (lf 59926403915789) (lf 810740296735686696) (lf 59926403915789) (lf 59926403915789)) (node (lf 16443482329) (lf 882795697320525860) (lf 16443482329) (lf 16443482329)) (node (lf 3514795) (lf 1153056756886061112) (lf 3514795) (lf 3514795))) (node (node (lf 99516071190675) (lf 819749693805658128) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002839869819446395028) (lf 11677564974) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056403) (lf 1044953871208480856) (lf 2056403) (lf 2056403)) (lf 3227973)) (node (node (lf 119309428007061) (lf 963853888912949272) (lf 119309428007061) (lf 119309428007061)) (node (lf 499763) (lf 1130485978969063432) (lf 499763) (lf 499763)) (node (lf 7986815079) (lf 107761535320076) (lf 7986815079) (lf 7986815079)) (lf 107214061027344))) (node (node (node (lf 1409392645) (lf 107213927022636) (lf 1409392645) (lf 1409392645)) (node (lf 1384489) (lf 774706003769131038) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 1071941933398343700) (lf 1630279) (lf 1630279)) (node (lf 2023543) (lf 118760544075846) (lf 2023543) (lf 2023543))) (node (node (lf 42333143932939) (lf 1597516) (lf 42333143932939) (lf 42333143932939)) (node (lf 61026049777679) (lf 7084333445201925619756) (lf 61026049777679) (lf 61026049777679)) (node (lf 65426780905495) (lf 1130522264866586662) (lf 65426780905495) (lf 65426780905495)) (lf 3162391)) (node (node (lf 30238650343447) (lf 12080021520) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015777091751) (lf 1135006070465953844) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510338135) (lf 1130538762373087342) (lf 6510338135) (lf 6510338135)) (lf 3539291)) (node (node (lf 10478164998020038606868) (lf 711654509474201628) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1466539) (lf 1062934733338279944) (lf 1466539) (lf 1466539)) (node (lf 16577781959) (lf 101164599672846) (lf 16577781959) (lf 16577781959)) (lf 878287699444989976))) (node (node (node (lf 1105927) (lf 95668450951214) (lf 1105927) (lf 1105927)) (node (lf 57727112224777) (lf 864777994974527518) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 1130537656955863062) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852597305) (lf 134156257230956) (lf 7852597305) (lf 7852597305))) (node (node (lf 94568470126724) (lf 10200743952) (lf 94568470126724) (lf 94568470126724)) (node (lf 4362444817) (lf 7896071249239915102252) (lf 4362444817) (lf 4362444817)) (node (lf 9076770979996205891734) (lf 1130531062167699512) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3227941)) (node (node (lf 118209782161559) (lf 5829873772398985314328) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953558553) (lf 12214599734) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892581) (lf 91268592222216) (lf 1892581) (lf 1892581)) (lf 3178861)) (node (node (lf 999903581552459918) (lf 774704902915325980) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8389107757) (lf 828747552983023628) (lf 8389107757) (lf 8389107757)) (node (lf 68726792429645) (lf 118757188632596) (lf 68726792429645) (lf 68726792429645)) (lf 13087473688))) (node (node (node (lf 11208351879) (lf 107214464090164) (lf 11208351879) (lf 11208351879)) (node (lf 1044936279962468516) (lf 774711499716657192) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1958031) (lf 14496784472) (lf 1958031) (lf 1958031)) (node (lf 9445872513900345131196) (lf 9076897052742051069988) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1140973581) (lf 819741997224149008) (lf 1140973581) (lf 1140973581)) (node (lf 64325255864357) (lf 810743596881182766) (lf 64325255864357) (lf 64325255864357)) (node (lf 761939) (lf 1130534361507938372) (lf 761939) (lf 761939)) (lf 3359031)) (node (node (lf 48932092846103) (lf 92369177608216) (lf 48932092846103) (lf 48932092846103)) (node (lf 106115288719541) (lf 14362001480) (lf 106115288719541) (lf 106115288719541)) (node (lf 7315693637) (lf 7969876220142187741192) (lf 7315693637) (lf 7315693637)) (lf 3219847)) (node (node (lf 99517413531813) (lf 819740900531290140) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228309039) (lf 698140415144149006) (lf 4228309039) (lf 4228309039)) (node (lf 1958123) (lf 101166076067876) (lf 1958123) (lf 1958123)) (lf 10469531676)))) (node (node (node (node (lf 1597575) (lf 107213658587176) (lf 1597575) (lf 1597575)) (node (lf 96218610196615) (lf 6346436652957855711262) (lf 96218610196615) (lf 96218610196615)) (node (lf 581699) (lf 1130485979774369812) (lf 581699) (lf 581699)) (node (lf 16577880243) (lf 129754720993336) (lf 16577880243) (lf 16577880243))) (node (node (lf 92368171745412) (lf 12886237248) (lf 92368171745412) (lf 92368171745412)) (node (lf 1062952877763674276) (lf 100066832859176) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16443449493) (lf 1130522264732368932) (lf 16443449493) (lf 16443449493)) (node (lf 3227913) (lf 8560262135479863541828) (lf 3227913) (lf 3227913))) (node (node (lf 86321931657349) (lf 963864884028997648) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772698647) (lf 11677728814) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956932425629850) (lf 1130538760896692312) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3162439)) (node (node (lf 972878684850667668) (lf 10201169944) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 516123) (lf 1130493675550572552) (lf 516123) (lf 516123)) (node (lf 7449927751) (lf 129751768203276) (lf 7449927751) (lf 7449927751)) (lf 107214597963792))) (node (node (node (lf 4630683653) (lf 94564442988588) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241189) (lf 7895990176750040891422) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503909063) (lf 10403102742) (lf 15503909063) (lf 15503909063)) (node (lf 135805189939383) (lf 17181491270) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 24740957888517) (lf 138546787385411) (lf 24740957888517) (lf 24740957888517)) (node (lf 1071952929991475342) (lf 783720899605282860) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119311441748167) (lf 1130533259983028262) (lf 119311441748167) (lf 119311441748167)) (lf 3375389)) (node (node (lf 47830836371475) (lf 105557948629008) (lf 47830836371475) (lf 47830836371475)) (node (lf 135802102669463) (lf 117659824472116) (lf 135802102669463) (lf 135802102669463)) (node (lf 14967038111) (lf 140754334695542) (lf 14967038111) (lf 14967038111)) (lf 3440993)) (node (node (lf 990878240020267148) (lf 6420223628153316507676) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 2056363) (lf 1130537656016338952) (lf 2056363) (lf 2056363)) (node (lf 1908841) (lf 127552879132686) (lf 1908841) (lf 1908841)) (lf 878296495538143256))) (node (node (node (lf 4764803079) (lf 963865988708352046) (lf 4764803079) (lf 4764803079)) (node (lf 57728185999369) (lf 105563719991326) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663115) (lf 11141341222) (lf 1663115) (lf 1663115)) (node (lf 1693418338057388088) (lf 17181818990) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 25840603750407) (lf 783712100156669968) (lf 25840603750407) (lf 25840603750407)) (node (lf 1369129474180055056) (lf 94563100852268) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 53332287348809) (lf 1130537659237564472) (lf 53332287348809) (lf 53332287348809)) (lf 3162407)) (node (node (lf 100615985488007) (lf 7895909108658213191704) (lf 100615985488007) (lf 100615985488007)) (node (lf 3825655833) (lf 963875879145537600) (lf 3825655833) (lf 3825655833)) (node (lf 1990887) (lf 118756383326216) (lf 1990887) (lf 1990887)) (lf 3162479)) (node (node (lf 352291) (lf 6641611578635998052380) (lf 352291) (lf 352291)) (node (lf 12953559197) (lf 891797947766325260) (lf 12953559197) (lf 12953559197)) (node (lf 16980484331) (lf 135249863294996) (lf 16980484331) (lf 16980484331)) (lf 878294296783290396))) (node (node (node (lf 13356032135) (lf 864791188308672547) (lf 13356032135) (lf 13356032135)) (node (lf 1044936279962452104) (lf 9297933724652820332584) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1071978770662473870) (lf 16846225512) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17249050817) (lf 9076626837863919976486) (lf 17249050817) (lf 17249050817))) (node (node (lf 1543675923) (lf 1134993975837704208) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 819750796135940142) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 778267) (lf 140750642962500) (lf 778267) (lf 778267)) (lf 3359035)) (node (node (lf 48932092846089) (lf 94568200896536) (lf 48932092846089) (lf 48932092846089)) (node (lf 106115288719513) (lf 14362001484) (lf 106115288719513) (lf 106115288719513)) (node (lf 6778560549) (lf 8560181037701221892104) (lf 6778560549) (lf 6778560549)) (lf 3441021)) (node (node (lf 125906229469349) (lf 864776895462899740) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575599) (lf 738675560569667598) (lf 12953575599) (lf 12953575599)) (node (lf 1958063) (lf 129753378816036) (lf 1958063) (lf 1958063)) (lf 864780749256523806)))) (node (node (node (node (lf 1335443) (lf 13087604776) (lf 1335443) (lf 1335443)) (node (lf 100617059360903) (lf 7084306415907579953182) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630403) (lf 1130504671472320532) (lf 1630403) (lf 1630403)) (node (lf 8389566579) (lf 17181376568) (lf 8389566579) (lf 8389566579))) (node (node (lf 1138699) (lf 1597512) (lf 1138699) (lf 1138699)) (node (lf 1062952877763625100) (lf 963862685005971496) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1098999269854691476) (lf 1071946881670430756) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 3244301) (lf 1153040265150922822) (lf 3244301) (lf 3244301))) (node (node (lf 10268876933) (lf 95662612267024) (lf 10268876933) (lf 10268876933)) (node (lf 93694038668630720082395158) (lf 819754094670823476) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510321693) (lf 1130534363923857512) (lf 6510321693) (lf 6510321693)) (lf 3342663)) (node (node (lf 253979) (lf 10201333784) (lf 253979) (lf 253979)) (node (lf 1548467) (lf 1130504670667014152) (lf 1548467) (lf 1548467)) (node (lf 6912794663) (lf 9002749775282748817420) (lf 6912794663) (lf 6912794663)) (lf 13087014928))) (node (node (node (lf 11074084997) (lf 1135014320024813612) (lf 11074084997) (lf 11074084997)) (node (lf 31338833174537) (lf 810734799445983262) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933166964805) (lf 882790749182656534) (lf 48933166964805) (lf 48933166964805)) (node (lf 1112522164304265398) (lf 134154915053656) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 81000834017446539126980612) (lf 16912449603) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154485289) (lf 98967589650476) (lf 3154485289) (lf 3154485289)) (node (lf 122610110881943) (lf 1130538757541249062) (lf 122610110881943) (lf 122610110881943)) (lf 3490077)) (node (node (lf 87421443301523) (lf 12885426192) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653869361651925158) (lf 864791190456238134) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585320401457348696) (lf 6124958618387998687240) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3539297)) (node (node (lf 1302559) (lf 756690504137375772) (lf 1302559) (lf 1302559)) (node (lf 4362575925) (lf 698139315498287116) (lf 4362575925) (lf 4362575925)) (node (lf 15638257833) (lf 17181032462) (lf 15638257833) (lf 15638257833)) (lf 83567716098072))) (node (node (node (lf 2617434119) (lf 11677319203) (lf 2617434119) (lf 2617434119)) (node (lf 101716168335497) (lf 10603823134) (lf 101716168335497) (lf 101716168335497)) (node (lf 12249124504285601153036) (lf 13153894427) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 2056435) (lf 6789149506826970382372) (lf 2056435) (lf 2056435))) (node (node (lf 10671480971) (lf 85766739034128) (lf 10671480971) (lf 10671480971)) (node (lf 12148170899) (lf 11543347244) (lf 12148170899) (lf 12148170899)) (node (lf 6510288969) (lf 1130512371275055172) (lf 6510288969) (lf 6510288969)) (lf 3309863)) (node (node (lf 6715326495144419672198) (lf 6346391613663047041048) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339638497305) (lf 963875879816708160) (lf 31339638497305) (lf 31339638497305)) (node (lf 1925283) (lf 17180983304) (lf 1925283) (lf 1925283)) (lf 3309935)) (node (node (lf 1400995) (lf 7895990175650529263644) (lf 1400995) (lf 1400995)) (node (lf 16980091061) (lf 1130531059214909452) (lf 16980091061) (lf 16980091061)) (node (lf 16980484269) (lf 101165136543766) (lf 16980484269) (lf 16980484269)) (lf 878297595318222876))) (node (node (node (lf 40133852274697) (lf 12214362166) (lf 40133852274697) (lf 40133852274697)) (node (lf 11611234443) (lf 7084333443002902364200) (lf 11611234443) (lf 11611234443)) (node (lf 1728659) (lf 16846274670) (lf 1728659) (lf 1728659)) (node (lf 3195139) (lf 1153040263003439142) (lf 3195139) (lf 3195139))) (node (node (lf 1220629) (lf 819747494782369808) (lf 1220629) (lf 1220629)) (node (lf 103916265447589) (lf 7896071250339426730030) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810635) (lf 1130531063107223622) (lf 1810635) (lf 1810635)) (lf 3375425)) (node (node (lf 10330573028832560971784) (lf 95667712540696) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 101716973658265) (lf 1135024762163822678) (lf 101716973658265) (lf 101716973658265)) (node (lf 16443613413) (lf 1153049057083326472) (lf 16443613413) (lf 16443613413)) (lf 3383707)) (node (node (lf 8412526040113757855906) (lf 105563585773596) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819226783) (lf 882790748645785614) (lf 12819226783) (lf 12819226783)) (node (lf 1958125) (lf 101166210285606) (lf 1958125) (lf 1958125)) (lf 963859941058854942))))) (node (node (node (node (node (lf 1138821) (lf 13087522846) (lf 1138821) (lf 1138821)) (node (lf 30239724216359) (lf 1134992876326453276) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115624304824) (lf 1044920335231418382) (lf 106115624304824) (lf 106115624304824)) (node (lf 2105581) (lf 134151559610406) (lf 2105581) (lf 2105581))) (node (node (lf 79791760605869319544422404) (lf 963875879145463872) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3020201997) (lf 9297942731852075089960) (lf 3020201997) (lf 3020201997)) (node (lf 14564352149) (lf 2097403) (lf 14564352149) (lf 14564352149)) (node (lf 3350935) (lf 1153030368606601272) (lf 3350935) (lf 3350935))) (node (node (lf 83417800140907063963435012) (lf 1134999473395925008) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 6936804533563976614036) (lf 963865983540887598) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056415) (lf 1130537660177088582) (lf 2056415) (lf 2056415)) (lf 3547567)) (node (node (lf 119309428007063) (lf 100065759117336) (lf 119309428007063) (lf 119309428007063)) (node (lf 864792845495894168) (lf 1130480481410842632) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 15369543845) (lf 90169349013516) (lf 15369543845) (lf 15369543845)) (lf 94568939094032))) (node (node (node (lf 1409359877) (lf 819749701120606252) (lf 1409359877) (lf 1409359877)) (node (lf 8486285992611741450374) (lf 7084324430306089467934) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953940559313576148996) (lf 1130522263658627092) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16980549813) (lf 134153572876356) (lf 16980549813) (lf 16980549813))) (node (node (lf 11476787339) (lf 138551552344140) (lf 11476787339) (lf 11476787339)) (node (lf 3154436111) (lf 1134999473396383784) (lf 3154436111) (lf 3154436111)) (node (lf 65426915254343) (lf 1130511269750145062) (lf 65426915254343) (lf 65426915254343)) (node (lf 3178773) (lf 1153052360986968152) (lf 3178773) (lf 3178773))) (node (node (lf 12147925125) (lf 98960878764048) (lf 12147925125) (lf 12147925125)) (node (lf 101717107957927) (lf 9298023803242437673012) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810589) (lf 1130534364192292972) (lf 1810589) (lf 1810589)) (lf 3211609)) (node (node (lf 1286173) (lf 711654507863588892) (lf 1286173) (lf 1286173)) (node (lf 1564843) (lf 1130522262853320712) (lf 1564843) (lf 1564843)) (node (lf 16577847527) (lf 82472901722126) (lf 16577847527) (lf 16577847527)) (lf 548880))) (node (node (node (lf 11074183301) (lf 810743601377476654) (lf 11074183301) (lf 11074183301)) (node (lf 7046766629) (lf 819742000042917918) (lf 7046766629) (lf 7046766629)) (node (lf 57729259986953) (lf 1044920335768289302) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986815065) (lf 134155988795496) (lf 7986815065) (lf 7986815065))) (node (node (lf 94567463469188) (lf 83567715745808) (lf 94567463469188) (lf 94567463469188)) (node (lf 4362461201) (lf 100067101294636) (lf 4362461201) (lf 4362461201)) (node (lf 9076798002144061571270) (lf 1130512370469748792) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3522847)) (node (node (lf 118208171548823) (lf 14362001424) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953558581) (lf 12214435894) (lf 35737953558581) (lf 35737953558581)) (node (lf 843843) (lf 82472499068936) (lf 843843) (lf 843843)) (lf 3211625)) (node (node (lf 855771350710796430) (lf 6641602571436743295004) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4094074909) (lf 738675560435449868) (lf 4094074909) (lf 4094074909)) (node (lf 9224444023324234301610) (lf 90169885884436) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 10200834072))) (node (node (node (lf 11208302727) (lf 878307492533633076) (lf 11208302727) (lf 11208302727)) (node (lf 128104447385737) (lf 6420241649148895789096) (lf 128104447385737) (lf 128104447385737)) (node (lf 1958087) (lf 13288562758) (lf 1958087) (lf 1958087)) (node (lf 14020088513050138345532) (lf 8560118002699601379364) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 11745353871) (lf 774706000279355408) (lf 11745353871) (lf 11745353871)) (node (lf 1482805) (lf 138550008840236) (lf 1482805) (lf 1482805)) (node (lf 14564384921) (lf 1062957274601717828) (lf 14564384921) (lf 14564384921)) (lf 3309873)) (node (node (lf 31337759301653) (lf 7084306412609045069848) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362543129) (lf 138546787221576) (lf 4362543129) (lf 4362543129)) (node (lf 7852597349) (lf 1153012773199069192) (lf 7852597349) (lf 7852597349)) (lf 3449251)) (node (node (lf 88255274414894044227608610) (lf 810733701276532764) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362592311) (lf 1107970729880502284) (lf 4362592311) (lf 4362592311)) (node (lf 1648378493627318318) (lf 17181098006) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 107212853313564)))) (node (node (node (node (lf 1138823) (lf 810740302842593320) (lf 1138823) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 117658213859356) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140750441922744) (lf 1130534357884059662) (lf 140750441922744) (lf 140750441922744)) (node (lf 7986913395) (lf 108863999754296) (lf 7986913395) (lf 7986913395))) (node (node (lf 92919001325701) (lf 1135012667535654947) (lf 92919001325701) (lf 92919001325701)) (node (lf 95119232770189) (lf 810740298346299432) (lf 95119232770189) (lf 95119232770189)) (node (lf 14832836757) (lf 1130511269615927332) (lf 14832836757) (lf 14832836757)) (node (lf 3547567) (lf 7969885260326791331908) (lf 3547567) (lf 3547567))) (node (node (lf 10268876947) (lf 864785690750451728) (lf 10268876947) (lf 10268876947)) (node (lf 9002857884217955877012) (lf 963865984212058158) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728667) (lf 1130531064315183192) (lf 1728667) (lf 1728667)) (lf 3260741)) (node (node (lf 119309428007049) (lf 10201137176) (lf 119309428007049) (lf 119309428007049)) (node (lf 499739) (lf 10402988040) (lf 499739) (lf 499739)) (node (lf 7047274567) (lf 108861046964236) (lf 7047274567) (lf 7047274567)) (lf 98966985670672))) (node (node (node (lf 2483134469) (lf 94563100622883) (lf 2483134469) (lf 2483134469)) (node (lf 2751782949) (lf 94568603549726) (lf 2751782949) (lf 2751782949)) (node (lf 12027736542807803314182) (lf 1130534358286712852) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986798679) (lf 127556637229126) (lf 7986798679) (lf 7986798679))) (node (node (lf 24740957921293) (lf 1135024766928781398) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403384938639) (lf 783720897994670124) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511432038939215151174) (lf 1044926383417786406) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3277079)) (node (node (lf 47830836387863) (lf 864791188308672528) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802505339063) (lf 1135006070465986612) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510338079) (lf 140754334629998) (lf 6510338079) (lf 6510338079)) (lf 3318163)) (node (node (lf 10478164998020038606860) (lf 9297870667660967264284) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1466523) (lf 1130533257969762312) (lf 1466523) (lf 1466523)) (node (lf 16577781927) (lf 107761669537806) (lf 16577781927) (lf 16577781927)) (lf 734173610880778264))) (node (node (node (lf 1006706695) (lf 107214061240366) (lf 1006706695) (lf 1006706695)) (node (lf 3825541129) (lf 7896071241543333707806) (lf 3825541129) (lf 3825541129)) (node (lf 57730333745161) (lf 1130538756467507222) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852466233) (lf 135255768875116) (lf 7852466233) (lf 7852466233))) (node (node (lf 1171471) (lf 711654505045000208) (lf 1171471) (lf 1171471)) (node (lf 4362412049) (lf 864785692898099244) (lf 4362412049) (lf 4362412049)) (node (lf 9076798002144061472918) (lf 1130533261190987832) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3260709)) (node (node (lf 100615985488019) (lf 6198808653873847435288) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362543159) (lf 138550679928886) (lf 4362543159) (lf 4362543159)) (node (lf 1990885) (lf 101164197019656) (lf 1990885) (lf 1990885)) (lf 3195245)) (node (node (lf 8191210140077751713934) (lf 7895981168451274506268) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389107741) (lf 1130504670935449612) (lf 8389107741) (lf 8389107741)) (node (lf 68726792233005) (lf 127553281785876) (lf 68726792233005) (lf 68726792233005)) (lf 711654507528044572))) (node (node (node (lf 13355835527) (lf 12080930868) (lf 13355835527) (lf 13355835527)) (node (lf 1044928033423917192) (lf 774711499985092648) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13624729743) (lf 14496522328) (lf 13624729743) (lf 13624729743)) (node (lf 9445872513900345000124) (lf 1153055656032239652) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1140973577) (lf 864777994168942608) (lf 1140973577) (lf 1140973577)) (node (lf 64325255864341) (lf 98967723868206) (lf 64325255864341) (lf 64325255864341)) (node (lf 1007709) (lf 1130537660042870852) (lf 1007709) (lf 1007709)) (lf 3408183)) (node (node (lf 31337759285257) (lf 6420241640352802766872) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107974313) (lf 138546787385416) (lf 101717107974313) (lf 101717107974313)) (node (lf 7315693605) (lf 8560172030501967134728) (lf 7315693605) (lf 7315693605)) (lf 3375485)) (node (node (lf 95119098552453) (lf 9297978754052024352796) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228309023) (lf 1130485979371716622) (lf 4228309023) (lf 4228309023)) (node (lf 16040943791) (lf 107763145932836) (lf 16040943791) (lf 16040943791)) (lf 13087506460)))) (node (node (node (node (lf 1204363) (lf 1134999476013858856) (lf 1204363) (lf 1204363)) (node (lf 127005338443943) (lf 6420223629252828135454) (lf 127005338443943) (lf 127005338443943)) (node (lf 614467) (lf 9932333076) (lf 614467) (lf 614467)) (node (lf 16309182643) (lf 130854232637496) (lf 16309182643) (lf 16309182643))) (node (node (lf 756688309476966532) (lf 12885450816) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1062944631225090188) (lf 864783492264230952) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16443285653) (lf 1044925283906158628) (lf 16443285653) (lf 16443285653)) (node (lf 3293449) (lf 1153040265016705092) (lf 3293449) (lf 3293449))) (node (node (lf 99516339658901) (lf 11543085072) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424767508519) (lf 138550143057966) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810525) (lf 1062977065811017832) (lf 1810525) (lf 1810525)) (lf 3211591)) (node (node (lf 972878684850667656) (lf 963853889584152600) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1007679) (lf 747682759421771784) (lf 1007679) (lf 1007679)) (node (lf 7449927719) (lf 134149814779916) (lf 7449927719) (lf 7449927719)) (lf 10939367440))) (node (node (node (lf 4630814725) (lf 1135001672419213347) (lf 4630814725) (lf 4630814725)) (node (lf 3825541159) (lf 783713203023888414) (lf 3825541159) (lf 3825541159)) (node (lf 14430036103) (lf 16845553686) (lf 14430036103) (lf 14430036103)) (node (lf 135805928259798) (lf 127557845188696) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 42333143932933) (lf 786499) (lf 42333143932933) (lf 42333143932933)) (node (lf 1071961176664260750) (lf 95669054717996) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311441748119) (lf 1071947981182058534) (lf 119311441748119) (lf 119311441748119)) (lf 3391773)) (node (node (lf 47832447049751) (lf 105558217064464) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968418967) (lf 12080382004) (lf 135801968418967) (lf 135801968418967)) (node (lf 1826975) (lf 76974940848136) (lf 1826975) (lf 1826975)) (lf 3473761)) (node (node (lf 990895282651873428) (lf 6641584557038233780252) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 2056347) (lf 1130538755527983112) (lf 2056347) (lf 2056347)) (node (lf 7047274537) (lf 130851414065166) (lf 7047274537) (lf 7047274537)) (lf 810737553325326360))) (node (node (node (lf 1543626759) (lf 95668451147822) (lf 1543626759) (lf 1543626759)) (node (lf 101716168335525) (lf 1134993975838048286) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928551710733) (lf 16845684774) (lf 59928551710733) (lf 59928551710733)) (node (lf 1693417238545760312) (lf 135256305746036) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 81604190059559036492267526) (lf 810733698323546128) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1466419) (lf 94564443029548) (lf 1466419) (lf 1466419)) (node (lf 6510288983) (lf 1130538758749208632) (lf 6510288983) (lf 6510288983)) (lf 3211559)) (node (node (lf 118208171532423) (lf 702645111196188696) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953542185) (lf 105559559340096) (lf 35737953542185) (lf 35737953542185)) (node (lf 1892547) (lf 127552476479496) (lf 1892547) (lf 1892547)) (lf 3211631)) (node (node (lf 417827) (lf 7084333436405832597532) (lf 417827) (lf 417827)) (node (lf 16980123837) (lf 1130512367516958732) (lf 16980123837) (lf 16980123837)) (node (lf 15906726061) (lf 17181081620) (lf 15906726061) (lf 15906726061)) (lf 774708756574732316))) (node (node (node (lf 1122313) (lf 864791188510081078) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 94569274638376) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 15838961772) (lf 1728595) (lf 1728595)) (node (lf 17249042624) (lf 1153022670817132582) (lf 17249042624) (lf 17249042624))) (node (node (lf 10134659219) (lf 10603446288) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593222676) (lf 100067235512366) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 104576584825608356753915930) (lf 140754334285892) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3391803)) (node (node (lf 10330428896601853558792) (lf 6641611576436974796824) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 101717107875993) (lf 138546787385420) (lf 101717107875993) (lf 101717107875993)) (node (lf 16443580645) (lf 1153030365385375752) (lf 16443580645) (lf 16443580645)) (lf 3473789)) (node (node (lf 99517413499013) (lf 7896071240443822080028) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575583) (lf 747682759824424974) (lf 12953575583) (lf 12953575583)) (node (lf 16040911023) (lf 134151425392676) (lf 16040911023) (lf 16040911023)) (lf 864777994370547742)))) (node (node (node (node (lf 1597587) (lf 783720904101576748) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 756691603649003550) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663171) (lf 882790749048438804) (lf 1663171) (lf 1663171)) (node (lf 8389566517) (lf 108864805060676) (lf 8389566517) (lf 8389566517))) (node (node (lf 1006739467) (lf 10939531340) (lf 1006739467) (lf 1006739467)) (node (lf 1433647) (lf 11274879016) (lf 1433647) (lf 1433647)) (node (lf 1098997070428668052) (lf 1130534359360454692) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 3162383) (lf 1153049061244076102) (lf 3162383) (lf 3162383))) (node (node (lf 12147957909) (lf 95663954444304) (lf 12147957909) (lf 12147957909)) (node (lf 93696104730989123407855654) (lf 100067638165556) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389369933) (lf 1130537662458789992) (lf 8389369933) (lf 8389369933)) (lf 3391821)) (node (node (lf 1286299) (lf 138548666662936) (lf 1286299) (lf 1286299)) (node (lf 1548459) (lf 882790748243132424) (lf 1548459) (lf 1548459)) (node (lf 16040927463) (lf 1153011673955860492) (lf 16040927463) (lf 16040927463)) (lf 138549404860432))) (node (node (node (lf 13221568645) (lf 11543085091) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999399) (lf 810734800788160542) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259987013) (lf 1130511268676403222) (lf 57729259987013) (lf 57729259987013)) (node (lf 135805122822326) (lf 135254426697816) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 95118293049483) (lf 16913031292) (lf 95118293049483) (lf 95118293049483)) (node (lf 4362461229) (lf 7084369473998944649260) (lf 4362461229) (lf 4362461229)) (node (lf 135804250415303) (lf 140754334040102) (lf 135804250415303) (lf 135804250415303)) (lf 3522845)) (node (node (lf 100615582834835) (lf 138546787188752) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925142) (lf 9298023804341949300790) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 193520556818524) (lf 7969633025762309292040) (lf 193520556818524) (lf 193520556818524)) (lf 3162467)) (node (node (lf 10551816850382935736334) (lf 756690505747988508) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362575917) (lf 698140415009931276) (lf 4362575917) (lf 4362575917)) (node (lf 15638241449) (lf 8560036925811680657422) (lf 15638241449) (lf 15638241449)) (lf 963853888912908312))) (node (node (node (lf 4764917767) (lf 11678277678) (lf 4764917767) (lf 4764917767)) (node (lf 128105521160359) (lf 963857188119035934) (lf 128105521160359) (lf 128105521160359)) (node (lf 100344827939107644646129676) (lf 13154607172) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2056427) (lf 8560036937906308562980) (lf 2056427) (lf 2056427))) (node (node (lf 11745222795) (lf 85767007469584) (lf 11745222795) (lf 11745222795)) (node (lf 16308936883) (lf 963864884700430380) (lf 16308936883) (lf 16308936883)) (node (lf 53332287234073) (lf 972885282054144068) (lf 53332287234073) (lf 53332287234073)) (lf 3326247)) (node (node (lf 7895918115861830975622) (lf 711652309108768792) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825639465) (lf 117660629778496) (lf 3825639465) (lf 3825639465)) (node (lf 1990851) (lf 9002749773083725561864) (lf 1990851) (lf 1990851)) (lf 3342703)) (node (node (lf 1466531) (lf 783712103512260636) (lf 1466531) (lf 1466531)) (node (lf 12684992669) (lf 1062934733606715404) (lf 12684992669) (lf 12684992669)) (node (lf 139104127590573) (lf 108861718052886) (lf 139104127590573) (lf 139104127590573)) (lf 810737553593761820))) (node (node (node (lf 40134926016521) (lf 13087719478) (lf 40134926016521) (lf 40134926016521)) (node (lf 15772000427) (lf 783718698971414568) (lf 15772000427) (lf 15772000427)) (node (lf 16309215443) (lf 16375832692) (lf 16309215443) (lf 16309215443)) (node (lf 3219847) (lf 1153049059096592422) (lf 3219847) (lf 3219847))) (node (node (lf 15944596496403) (lf 864783491727163408) (lf 15944596496403) (lf 15944596496403)) (node (lf 101716973625493) (lf 864786792409727022) (lf 101716973625493) (lf 101716973625493)) (node (lf 2056413) (lf 1062958374113345606) (lf 2056413) (lf 2056413)) (lf 3408193)) (node (node (lf 84122774184073) (lf 6715425574329711493144) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288604825) (lf 14362083414) (lf 106115288604825) (lf 106115288604825)) (node (lf 15906676933) (lf 78074720927756) (lf 15906676933) (lf 15906676933)) (lf 107212584452112)) (node (node (lf 8412490009117514285188) (lf 85767007830044) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1581121) (lf 1130511268139532302) (lf 1581121) (lf 1581121)) (node (lf 1958121) (lf 118758396592166) (lf 1958121) (lf 1958121)) (lf 89620801650718))))))
set_option maxRecDepth 524288 in
private def p26541 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3f560e982391fa93fe630886368e171c2c7f34ff7862a3f5a7fac18b1fa700ec0494f7780c23ddc7eb4f3b83b63c4a251c1db1e75127e24f84fb09453f460308fd09eef3f4c36f470b81b21a8c38c46e18e161db40308f7685ab083416a86d58dc21b527f9c5a504c23f8a356c76b0d593fc620d804508553f467e884bd0117074c0454fef8b86174a7f6c61507713fae07a813a86530ca41dc44bd897a1c6a79ec41d0b423cf27f4c5950bcd3f9e2ca842e9fcb0154217422983b608a27f1c5790b813dde38b8f728117166c7bb4089811200040454fe18552179a7efc33304513f6e2098fda9fbb1adc3614f619ec21c2a7edc02b084d3f660e9859b0636083a7ebc1d30b3a083a7a1c5a51e853f56153820c9fa71bec38e8f729fa310542cc84a708613f3e23c84d09f9b3c5438b44cf899e1b7a25ec72f0db912de25e84b70a293f2e7aa87449f930aa41064fc7882615c421344cf8df61c7421744cd899a140c2674fc589ce3cfa7e1c31b1f613f062cc84ad08613efe3a480870d2f1cbc34b4fbd830a019404b43438b5a01a421d434186820e941a14fbb80723e4a7dcc5770b813d3e0e88f4e9f63074c7d84fb782c200240494fb58db21a8e3b186a29f670024002815c9f63164402e820e9f5f074c07a8167062a083c3adc13b0db61abe3ad86ae862309a404c412783e6049c186c311073a0c32789c0751e253eb60a3853509953eae08c852709393e9601c8091001e031a1abc3571f493ea672c8dfb05e2375a7d3c1d9008607ea7d2c36906ca26027d1c0f702513e862c38202836b149c0da4f9f8c2218aa7cec6110b0618aa197c0dd00410cae197832b07711d2e1fc833a8373067c0dc467b8df61d2a146c67b0e8907a60e8802f051a07a20dcc52703713e6e3088ef49f3304941854f97814203a27cac5330a293e4e05080c68c7f196c33b463b8c76155431f411382263e227c8c1db045716bc1154f1d87ea3c727c7c39f074e1032378c7670de13e3631889869f17149c24b8eae9f13149c7574f87852a0a7413e80c4839b0ff40e64f858c7218dc19c84c89f070cd42644f81833e06e27bfc0a101893df60d2819f01893dee0ee827d00413d6e02a8f5a9ef33ad41bf81289eef0c5c107471587ea101a33dc67b0e2a10ba23dc47b0c313dd600985629ee71674217c415085d3dc620a806108613dbe16d83b89edb0e841d982929ed7076c2d585629ed33b143484f6784ba16ac03382269ecb018c0534f63810a1b2e3658f618eda1a4a372c7630dc93d7e2dd820d1ebb3b143a246e18ed61b827adc415085e021438a876b0d213d6664187718c863202309c5630cba184c28a46898ee21a24399853c8ecb1dd4329868b8d161d92212c41308493d5e3648f558ed61c526f9cf551c0208bc6f94f55848e08ec6f54f5383a207a27a8c0650125121624285148cc719643314f4f85d615ac01981ea814f09ec05380e8819b189c33740c98192001c0664ec987f63b227a6c19d07de04b40e14f4b8c4a18842b14f49879a173c3334f478e721cec38141cb8342072a7a2c4b308231c94362440f83b200f42c2830104c6080204dc4110736103a04cc09b000a026233fc469099119f6001867f0cf91ace3b386b29e87076c198825f04513d062b581e88da710743694f3f88f2132a79ec4bf08753cee2d282288c7b0ce431e4e7585c60ee2738ce710c8e39d273dc6510c9239ea79cc2db06791bce3ad86f29e6f106c0ec804b00411aa63b686a88eab1dac3aa4f35981e303428a4f339e1a1d1a798c587009610aa388c72f0e213c363b686ca8c7b184431e46d3898210ea343c6870da502a60d280a88d833c343604f2f83de0082796c46908ce0ada347c6c70a7e1a3c39e4f219e421b02795c5af04513ca60ed822a9e4f03dc0ae4f2581ce0ada791c3df036d3c863be87309e3f048c0898020823b043c08e80209e3b09ec15b41b78a4e06da78dcf0f0a7d073629b81a101ce073278cc1db0b6208aa386c70d0d3b1d8c34e4f1787ae1032387c1090e1e1aae3ad86aa8ea31d8c3a846718cb619c278ac76d0e153c4e2d882288e471df43914f118d6e1cca787cebd0e653c363be876e8e4b1a2c3924f05833e3c12785c7110e5e1b42784c3d31dcd1c9e385876d0e4d3c1e37587670d713c1629483e303713c0e30f83c90cc93c0613d82b29dff153431c4efd9dfa192c3268e109dfb384c3278e369df7386471e86511c8d3be634687789def02ac2e48ee69deb169c31c4ef39d7a3b92778c3d3080d3b961e38ee49ddf0dfc2034eed86f63aca775c3ad05753ba60ee81df07713b9e13d82989d9b19647664ee58cb2148c30f86649dc73b442004ee18dfe1ade3b986b69dbf07b41ec82929dbb1bfc374c7730dd13b6e20f84210a293b6616d8ed49daf0f0c1e08a009dab09ec1ec83b89da7066c29181ac9da33af437f4ecf87b6045c7574ecd8a461992765c11f03313b260d0814503953b1e3648ec58ed61b52382c68f0e091cfe33d873f0a95065e1bb808d0292065a761c0f700413b060d081cc9d7f11e424e4ebd8ee61dc275dc6fd1d731df43604eb781560a6275ac3791d670f4420346bd87b20a52346c68d0d793ac61f18529036f067c08c81b69d5f067c0db4ead833614741e081ac8a87067429783eb038515062a184eb0a813aae2e383b30a29) (q (ReplayFast.packedGroup 6 0xfd420650c582620c82861c2d90de91aee35d845a8d630dfc04d41778d6205da35dc7210d75430601e8096a17f16140fe50bd8eea1a2c32b445d8eee1c8422e46b18d6e1ac285dc3f306da3aca85cc12b0c5a0cfa85bc2130561102e1f98375081542d62ba802ea16700f40ff50b1809e03bc0414ec380d63b0a7b1c02901e23d8c84f50af81e20222856c5871fe1123e036848ea157010c0ff50a985d60792828c57520a1429e29a8ec0a14b096c10050a380e20cc411450a1808e16141828200a13f15ac017509d87e63bb284dc6ff080142662c78447005215ac25c50978056021a84ac56b0b1641940175019804a013c80c509389823aaa25cc67b010912d623084b9096a145282fd05f03d542462bc8ff0a0bb15cc0174fc984b64172238c46f08e11d062cb8fc88bd70bfc10045e98b2e1d022a2c5e90a8a17aa847c2eb1519423616d833ea11703dc0e5508982121aac36d50879ed20832842cfe7010d420e2bd85c09fcf3f9c34950818b4a170283fc5b1044d41f60c28f509e9301647a4402f805e0a1c7a9507b806a0bac0f5507980ba0c541074f49813e03b47a450778b0a080283ac2db07f20cfa839c3d91dcd3afe08f8ebea0e3050407d506f80ca060c04b46e18ae200d437050659e1a41927cac4791f291a1e01b8575084e0bac389868703d541b601b85751fcd41ae030859d1f9141a682086c8a0cf00dc2b59052a0cb1d1c2dd5063848e112478542d580b20a9c2c882d4a0c311f407d505f8d9e1aac0844f0b8aea3d4c7858426a0bb16942bd8229044e080476c81fea0b7161c100505987a6101c1d38298a0af161c0ff46e18dc2109a82ac5370395414e7fb8fc0a0a300dc2134f418b2209041064f038b3a01841548f40891f0abc7814487891e121a809c05f202518f62d7863ca09f0dd4203504d87e61022825c53d0dee1cca824c2db060d411e1418562a08b16bc7fc470d87ee103205ec56d013e00c414580bd0e1a1092821c6b71d59232627084d7119141067aa8f4ea07f15a43be503d854e083281dc03f207315e42154f49854e3d2281bc3d51d5d40d61fb81c6a06700d47e3503187f6071a7bbc3151eed399e05280c49cbf16847fc4e5d9cbe399c11d8e5c9f9b3f34218502b9922324c28a500f8a6e07227ffcfc10ad200d47fbc7471fcf3c54213498d89ae13844c64fd580b20a9c2c8820c9f8315a42dd4fb7897a3e827dac05b1eb93d067a08f4e9f0b15fc2154f5d9e9e16741538f409e9303647da820c9e831c7436f820c9cbf094411b8e5e9e0716ac1134efd806a109a77dc6ab00053aae2d8843a9cf716bc7c24e7180d63eda3bec5911eb91dce2b290228edb01847ff476b9cf639c23b3c65f1d551d8677e8efa8e87013c807474180a63f5239dc4151f811ce60308ff686af0ffc1ab472f83a23d02396c6591e91033632d80cc835b066c0d641bf833a06fa0e2c19d038919a632c866883cf07440f341e583a207920f5c1d103d506be0cd81ae8353066c0d441ab833606aa214c4130851070e0ce81c2838306740e0421183a60842104c1d3041110c620a8430841b074c106420b83a6082a395c6591e05199632c86648867105421946678cb2199a383c44920551b1e38386c68d7f1c1c35f46fb8e761ce2342c6fb0d091a6637d86988d071cbc341471b8e5e1c6a390c7610e411a963b086a48dd71d9c37546f78ee61bda340c7730d011c7e3b9871e8df31df437c46ed8efa1bb234dc76d0d3519e63b586788a971d0c2a547298e82152a27bc72d09ed1be639484f68def1cac27b43998df20e62340c6f70731000e34080028cf319e400146838d06000a342c685000506d60cf81b49faf016c7f34311831e0c427d0c0611fad0d0e20e83429ee707647d04f6783b63d9a23dc65d08f507a62b781e89e9f01847b9424b84963d3a778c3f51de11b4e03986d281f7068c07d46198cba1862113c1db044d08960ed82248367067c0d941bb833e06ea101c1d9040508060ec820083fb07640fe41ff83b207fa111c1db0445171e32f85c68cdf196c337466d8cb619b221dc41d08750b960ef82e483f707640fd41c9834207220e7c1a1039d071e0d081c68ce7196c3394ecd879e3b32215c41b08550ce603883389f5f16b47d74f4380e23d0a78cc0751e313cc620d8f30a05f00842ab8226853b04f40104297852e0e7c14e502d807e10742c1842aa05700d48084f5d84763d72814c41d097e0d0a813c57f1fe13b661fc8ed8a04b019c12e8fde8dbf1bec36f502384a216ea7afc32707713d760e982a91ebd3cae7ae85ba899f163c267433983b60ce479550219f9616ea80fc50b09a140760ed83330b5e08927efc1db1fbd404e20a9012a037074c156820c884f104c213420f83a6083a80cc0eb010908ae03881db067208aa80bc58f085d405606f8020a02712a42184fc983a63f22789c1db06663c4a808c4130ad2109a807c5911fa940360528514a01715a42c585ba9fbf16bc7ef467b8d3219ec2dd50098cf61a62803c0f502d204ea7fdc1891ff540167b48082890f121c28a447188e214527d7c41d00e6131421d476380ba3eba3a7c76d0e9d1a7e3b5869e8eb31d8c3ac5003851615b422c8feea0031b541694fff863612b43ad8fd685ab074c16a4ffd83163fee01d80968ebf179c36f86fb0ebd1bd63be86f50731) (ReplayFast.packedGroup 6 0x3a45fa4831807e20c4646845917bd20c6116803f048e08bc5ef845919c620c46524bdf97be2ac2536c459085120b64168c7a90631694113482d834a068c79b8821007a0e841d982990b8620c45368b85105a2f2c11385890b4a2f6c1299152905b08e44164a6d851629b422c8ab114de2f7e162891294db0a2c5cf8bdf194a089c2d885a519b6338c223825314d92f7e154823914cd20c6023803d034a068c79b8023045a20c41458bdf173e307c0788be9194a0aa42cb805305a6302e36a820c97d308b40d281a31e6e095c12d8cc119c605bc2c58be90ee640248574be987520ebc223844f19b6337c78c8eab0b621b4c25f833e97bf11642b69003175b1d4c427c711085120c611685c3007a2e144168bcb04b62f6c2c59152905b0aa42cb80530ebf1d7c106482187420ecc14c81a307520694605882d03b2078479b915f0042107441088310516414c5f18bd117aa2f2c8ab82b305522f6c1338b850882213a418c41d0766067c1d48bdf1a4a339c67f8831056632cc154885301721f72418c595006208b412c825b175a345c078844100aa02148048fc0904331dc1d083b3053206940d1882d03b200840f08c0b0752414c1598820905b302c1d083b30532068c1d481a5193220c48ae82b303b600848ac9163105a2f6c3048be8a2c7106c22c8c5ea2b332640cf87d922b22f7a8aecc99104320848ae8513034614240d28f5d03b600848b0c41d08e945760d281a101d1455615580e91775326664c915517bd3266143828b19313d767ae82ab054e32da7aec5130a1214042878bf719eb0aa479a4c0b87420ecc14c81a30752069467a8c0b08da0ac48ae916103b23cdc8af8021083a458c5e58bbb17a22f5402c8f5d087e11045ed82671709458e1459165104145861d483a107660a6467a846d0562302c0d181a522c60a2c8b088210042106c8b2c83108b232941538bfca2c72f2c5dd8bc7054e0a24410516187420ecc14c8c0b033e0a2c3eb883101621e1a8aeccf5045a457c2ff915ca2bf068c0d281ff03b21544010483387d61002418c1a3034a20c44198020972f457c1178245172d457e6448239172545768ae8247047632228aecc97045e32ba605c3a107660a6467a81a3034a45740108c0b19ce154c2154c0b9966076464c822f17be42d43648ec51816119c67f4c0b8b3a0184605515d87420ecc14c8cf519662f7c20d841d19ce33fc018859d00c2457464c82870aea08bc7a986c91d8a302e81e846d18154576659841d19fe167420d8ce7006215440ff822d22ba345c1338bad01e211047ad515d845a32cc20e8cff00c2167420d8ce7087e457438d842ea2bb01842ce81a503421b747ea820d18160a7c0744cf5834606940ed8021083610742a88cf517be339c67f803122ba32640ff822d04b2096c5d68d1701e211342c78f5aa2bb067c143915a99eb106c20e9053051215bc4198cf517a22f5401b85ff17b6163c21f824720cb41943974cf588b2106c3008cf4a0a7154420e841b033e414c145915b90661f648acc0b10f11414e5e88bd5178e15b40ff822d04b2096c5c28bdb005611342c79052905b0e841d9829917be068c0d28be322ae076c4168021045a091c2a881ff178d455e5f18bdf0aca0e841d9829903460ea40d28bcb05660aa44108289178e076479b802117a210745ea8061087e1df2410c1a3034a208440f8020905b162c2b281a3034a076c010841b083a2f445ea843f0b761d147aa8fe5105a45561448bc69fcb076c0d181a51fca08b41298b85007a00842a881fe9fcb06940d18f3717a2162c0ed9153004210742a88bd503fe10fc12c8fe51709454e0d281a31e6e2f4401e8047170a2ef42268ffea2a311a45ea482d883a2f5421f882ca29f04bc0e040cd8a4a0f7406641fd860207f28a6c0b9035d452e109837704e54526210841d0991451e28e90d2a28b3c14020911aa28705440ab80208bb30a0415b45d58bb217542b1514187f614d40ac81caa27f14b45af513d87f605140e3513b8a6a051c0e451398a6a051c0e551378a3a44a289ac51d22523c4429e51338a3a44a4898cf110a7d44be7908540a25b0714895cf210a79447e273911ea03f14cc80f8474a2530f2c05781aea24f14bc52a512584260ad288ec3e30cdd446e294911a857314a488e42b585720e9c15a51238156448608c81b4a2170f6c885472d8a321a243964b1b86b60d3c58d511f8232126a88ec11722370f8c75742258b5e089288cc0ab0365445e28d872aa22b0fd4777467187ae19c2889c3d5036d44460368222a21f3ebc755833ca21b1154054510b822e06ca86ec0fd21b944261fa8eeca20f0cc40388f26a20b16040fe46ef8d021bbc18e510384260aca880c675013543fe2c285810ce543f6292866ea1f7147c39650f9843a1d2a2ebc5db0bae158a827c3f3209d43de1b98406a1eb07b4183477587921dd2879c6f10d8943c62c1842aa1df16ac11250ed8bea0aca875c2e120c11da63828768a1d30a64149858104011dd617a86eb0eea1992873c3cf0a46172433350e5822e0c2a871c1ed061143861e990c6a1bf11e426449e38e56278a86ec61b06150c7e103831ea1b7047c18550d980da008286bc5dd0ce1430613190c0a1ab135c2a050d3820606b2868cebd0e55433e18790cd875a0a52865c3a7052943260928eaea18f))) (q (q (ReplayFast.packedGroup 6 0x32125dfc57f176300fc215460d8c1a317a5d6c03d22bd2ea65ed8287192d2e6e5cd8bd0974731441218c58973f301c1538cae97370a1c6464b9387660ea40d281a101d211cc1594425884a42a25c2c0851ed21d0256ac053200a1d02536c1a3033e011c17f818d025125c61278cca922b00940158bd09227144c2848474909f213c36848319d8e1d02417c047094120b60148025178d1d36233882d089a111c3a6482d974610fc5cf4821809e014460286d317d91b8e3718c3c8ecf015484c475380c21df23a8c247213d1d362338cda8dcf015421846e383460684260815e8d3b07dc149467b847a05d404345d38e3610ca2bcc579210110963658082817b02f463b41fd80a2059404140bd87420ecc14c882103fa02f45c78425007e317c01d828b08b2174c22c846715aa308c21f85ff1851174e2338ad50ba61836632843f18e5174e01f803b0ba6167c7dc819f139a00ec01e83a1075e023c1348971060e040c55d442580462e1401f803d17a232645e384250bfe2f6a2c9c5010a1e126a212c56d048e1cbc786874708ce2f5421f858f0b7502f65e081fd1042008c1d083b3053203c42c98425017a12e42368c06897301542b28253088e163c25c40bd80aa1054078828b0046027c30680bd19c6012c0248c971852074412281e90d921b3436886790d3a1a5c05d80ff010502f60788441017918362b28253088e163c33d9018884b008c23380f1051633ec12984250d261b5c37182d3053e18340248c2308da30047ea90b1195205940b785ab1e5231041988cc48c1b336c22c8912884b159428981a30a12140428781a51e2a3c340f4902b1e6e336c22c844d0849174e280850f0941164e2ff81fc817b116405e41fd9042002c00683a107660a642898509075214041d7850f0ece164c15986e7045a174c1228253049e1d343068c9d1a3607f4668474d875e143c5e38bdb179a07f62bd85a51fbe07f2306c5010a262084284850f0ece0ecc1d4859305661b9c11685d3048a094c1278751056e008c005800d07420a64078860d0e9a1164418474d8516244a306c60d19c615b4801845908821cfe3a98711084918362ca84150516170c2d2882d191633042bd856d200611642b1874d105e183439f482d8b4a0ebc2878f431fbe20b42bd81fd8ac607f430c482d8a1210b428784d1191a30e46508459095a2b623a8c00b001a0ebc287804b192e245464545d38dce08b41d983a90b260acc28085090a26143c3b38821001600341d785d30ea2108c416824704862ea45cd89158b4a15e47ef85631f7218623a8c5d3170a164c63d85c3053e2e7c801874d0eaa3fa453645d3904200f464c803f07420ecc14c83a90b260acc3738c7b033e142428785d3105a2f44123824319c633048128f43062233c461e8cdf099612ac4e78ad9016224522e9c3b30752164c410803d19321404289803b0b861b9c159829f0046142428785d3178e400c3a687550bce1654796902a8ba708b4280850f048e090c2e9845917b62f342d28fb9062212722e9c56d0b862eb42e946e78b26208401186e70ea220b4144856f1ea61b243aa8b93176200fc6754b93853e0ecc1d485c30bce1654536803f1e5a336a536c3b307523cb45d1475187660a7c1d482b70ea229b42e18b93170a400c3a68f2d0eaa3fa45d14b93807a3142536cbb1007a32723a8c56d00460a247a986c90d9a1b443aa87510e222e4c5368be29727170c2f390030b2a4542560cf0d0dc520b6416804b007e2e4a416cb9f007a3232373c3b30752164c15982b7053e208401186e7193220b42b78f530d921b343aa86e505a60ecc1d4829f01e22f8c79685c30bce16545ea46e787660ea42c982b3056e0a7c41083a10532068c0d28f370dce03c45f18bdf1e5a170c5ea859500aa179c217871b0eb91b9e02381a503463cdc14f802303422efc5608bd917be0a2c16986e30dce1d3c34b90030106307c0b1816502de30f46608be786623eca5efcbd1088245425ecc1a503463cdc04286930d221a5478a8f550dca0b4c1458bd11f8e2f947f28bdb04b616947dc4ac197c633ac145845914de07cc109825715762b041a58cd0977f06940d18f3700aa45445df84691a052efe14582d30dc61d3c801883188d2336a416c0230a261424280850f19322f1c64e80f105a61b8c373874f0d2e400c6468049183220b44188082905b068c0d0816302de05946458c39066205722c9c82d0b263142418c05508d240aa2c9c831105a164c1168b97048a091c11385a51751164e2c9882d18f632640f486cd0dca2fa40d281a101d22fc25ddc52f2259164e41883a107660a64410882d18f6326428085090a26143c3b38023178e2e142b782451ea61b247628bdf0b262f2c02987408b27170c5e3856f004609147a98f0d0e8e1b4434b86c90d5a0744005800d177e2f6c2d2825f179a32cc5e884130b261cfc30685bf0ac5164e2c9859517ce2f5479e846917b22eec0ba90b099672f345e383a1075e01245de830717eb0bac55e4bbf8b1616ec2268447089e2f445ea8bd90092424c7558f19177a2efc252831300a205947f54bdf87420ecc14c81a50342455453348319782208401f83a107660a644168c7b193206940d0883117be07a436687510dca400c5f480e917f92fa615580ed05a52f7e01f81a50342323422c8ab10556) (ReplayFast.packedGroup 6 0x18f6261863c981b15ec8524c0780e6424a600c23b1fa91cee02f873a8bcb165415585e4975314dc5d442918b020a425fec04b20ad2fde294911c97db01d47554beb80963dca5f3c3f722712f96290914c97c73cc4813829297b73e048a280c697ab3abc7c080a11e3d2f4609181ba97970f3c29186b71d7a06b486e8ecc977b0f7408f862706152eb6109874a8dc714843714ba987fa039c0e74ba385ba1d32259c52f09ae04dc259854309da44aa5cfc12d0a852e6e296851d0a792e4e0ac9030970b3d140e14b6b87360a5256ac3db036d29b604f802d17a125c6298812f0385245626c8540922719d478b48d587f242da416c14507f60cea410c3ad073a07b414a474d85660adc05090d88e87148c0d747198d1e0712371c0b1035d1b7628c853e8523010c1488202864b00ac2b490850b1e00ac2b484db1f9a109a191c32507260c8a2f2c5c30bc91a460298f408cfb019407b817f02c117a62f48253047236fa2f4cd3d047635022e2c4e309c2136c5b54171834606940b84547897e18ea289cf2b041914262b484490ef90ebe1bf826a81130ebc0448069198a3df405e4237825a30d209dc093012a063c136408981122e3c662813b18ee0ecc1d48bbf1efa08dc05e806700c60ac4284806317e11426033860d18aa0a9c48d43af81122e3a157c0370aea3d4a11bcf7d179907ae00a8f748113022409dc60518ed035e2ba907a811301dc11b8c770766067c1d480d70112409c6398447089a308c66d8f7d000a008c02080430e9a307c6468ceb08d20adc2b58bfd009e03bc15588d5055e020c56a86930d22329478686ad0b623aac78c81eb0da612941898101027630f2157c16302ca1b8a0b8c1d900860082044cc7301ae01dc63b82af083a0224011802b0052009c2a39027075d0226157846701ae0abc044841d046e05c42a380450082010c2e280ef08d22ff20b8c0d7055e02240b8823718ee409c6528b9300a62ff407780851eba1422044c0d7011205c60028f7c81130abc23380890ad2108c157823717263d740b8804f0a12143e07780848a131a4434b8ec50e923d0433e417197ee1424029877c81130abc20e80d70a8e010404480ef02e211a45f5417188ce08dc07785090b163ffa044c0d7055e10742a380410ad208dc7fb80892016119c6164089846e0abc2b48fe70ad23fdc2d880850112013c0b8882108e6402c284c5130a12140428784691e6917160d08c8d183e15ac675858b0b761d1c3a48f0d0d2e092c04481fd1982058c5f38c3c875f323460f85810ae60a4410182ff04e50abe06b83af055e008c015802918ee067c0d280cb05223e1464642af9efa17140218005046e0a141578f0d0e5e3142157c2af0e2e405c63242af834a068402a8053009e32a460082af01d117160cf80c88a933c5480843af81ae08dc0cf83af00aa163c2a48f7d0192008c0218285193a1cbc7ab842e8a93163c11b819f0a923df40648023008a010c1428c8d0ad641922a4c58f00aa08dc146900a875f08dc0cf8d031efa32cc06480230086336c1428c9120163ccc39740d7846e31dc05e8bcd000a013406b83af00da152461c85c51796009404286970e923e1433e45c5846e02f41d7806d0a9231dc06b8c390b8a17a448a8025004e2f545f18bbd0ea6159c24b8be48bd302f40268bcd046e02143488ec51e820aa411b8591179a3d6c68145c5817a01345e68bdb195e346c0128b848a9311b41d7c0d7122617f463b40d780ee02f403a80d704de0ea403783b305620134002823718ee119c7c283af195e32245e5854919490ebe05e804d075e346c64e8be319d615262268f62875f20b47b680bd009a2f343a086dd0d2e02142e282ad14ce2e6c2268ba881af02f4037807500e601345e68077075e09cc2338f31046e035c2a48c0d180e2fdc81f8bfc8a93152434886971d8a1d2433e87430bd2346a33eccaf196e402c65240d7846e3cc448a85c501ae11346118ca5187a29b43a18c1f0dba1a5c0fe40d78b8a24545ed8c47195e2e7c671809f0896035a2e2cc07089a2ff206bc0d71a1a1a4453681fd1851152680c8bc0875f02f40378075046e0ebc2338f5c875f0ea405e806f076601d41588bcd11f508de63b822d0c0a08dc5f68ba30ae602f403a822d0c0a08dc5d18573017a2fb403682370a26142423a85c50c0a08b41d7850f17da16ac4b890a304a6091467d8c07188e325c20a805501de16042b980bd17b600540028025013e3dac10082ff060230a430c80f5203a0a7c06c86a10d4619f438c854919163cc4671497184a625c22b9c0430ae508de11b8b8e974731441268c728b2705340ca45738b020a440ff4237846e31540338573045a02f45d68ba2846f15cc11b8c588ae715cc0c78189177e164a5d6c291175933160028039017915ce116809885e315cc178905e996701147be4ca187660e840cf81a5018a032464cc0430529322e220842e8d3f00e404a4547834606940ed80750041127617f849c81af074c34f8ec5041a082406b8547026619e262fc523079e199a620cebb080130e605e800518e611342238f8519b5308e226844f19bd306603a907e980b31cc11d8c5497db08e41298cae95831d44169cac105a52f7e15490010e812f6619d8237062a29ea5e8cefb02112f3605e8bc101da03c45f88063171d02f605e8bc78c0e)) (q (ReplayFast.packedGroup 6 0x2e446ab8ed5048e0be46a5469d87b22d4434e4ff7863217d4780469d8d3a02427f4cef106313f5616d833a9a4b01f4271817a86330c6484f4cfb879e3492334c77b0cd133ae062829297e3072c0358ec08b430f6409080c103650c6658a831906f216825a8c039012126265ce8251175513f627c84fd08e922362d08b14911301940ae40a7814e3e5c14c45a1858a2aa218cc95707b2101c446888915fe16847fb81ed06320b6c10c821b188e0c1c7ea82750aee26245288cfb01a234ec5f88bf301e23f9c1dc8d7f0ac601043088f7b01ee0cfa4c4c2db188e07b41ec830712ae101c446914119d62d7424a898909b6355403e8b509fab255c7fb81ed07b20c6416d83070b4208642038aff111a3fa47ea8a5119f603445f88bf307723dec08680929fab07b41ec82db060e311c4ab8407111a45045ae8ceb1312125426d8da78cee3902675c1a105b6043476485071fa90c667fb81ed0b420f642038aff1e320c6413a85a51e5201b403881c714a2034469d8db101e235fc8488daf08822d4218cc3d9080e2cf47fb81ed0b422bfc444888d00ce0c644c48ceb14a233ec068812d1b4e417c0ae4ceba0aa3fa40f683d920be428c29a8ceb1d813fa60f683d9007600e47f44ceba2863dec67543198b42019c83f8ff704c23c641ec8407167a2bfc0478b512012294467d80d11b6236ec6da8dad0632110c6d381851b653fde1ec84071acf359c57f45a187b2101c57f8889111a434c0f6826b04da3fdc59e82db067a0cec62383070b42417c03286110aee00ec0108563034a3f9a7fbc3d9080e2bfc86981ed04da09ac7fb898906aa37f415382a91b5a385c2fc80632056436601c80929fef0f642038aff21a607b4136826b111a023c046900914a233ec0688dab1b5a0aa418a8db71b4e17e482f8ff6a01322244469008a1a70f642038d67858a2a6211ac2351acd43262d7806d044d42de0318249012142a62d086389bd7018c04a8249800e03a2118c231049208f46f542319a9a08c46a550a5a14a08fc11e8d56a14b380412a8d4c82ef0f3c0bb8ed2a01314dc0e590091d81428e03281609fbf0f3c7ef509f92ae2d8a84cc03905253f561ec83b91faa046c7bd509580120582849c21f0565421615b82b10b56019c114508184ea09b483fc0671f213c9613d8f24a0f70ff476a4c978bb6325a792c3fd1e4941960608292a0c704ac0e54ff79ef60a527f4cedf075a0c1a7a2c07d09c605f2668c52719a133c680e90ef1e32088c8888ca980e2407a4bcc2251e32088c03884cc92af307c4ab42359ac208d46be4957859e255c4bc8aa9140b0fe413d83d903da0dbc10982951e0217e4136497985b60b1c1ec8a851626277c0f6836f07860c24183861b01fa3d6c769495797063fa4167897912ae32a41e185c9140a199c3bc877b0d1a1c147a28b0987ce0d342004957878609ec1ec895712d6148c0f68edf052a02ac2e48ff692f30b1c7f48cf112f22c4c57a834d0786100437f86b7161134967698ecd01fa349282fc2dd01ee0c1a82bc3c30cc9414e31f8c86a08f09ec1ee85dd0ce60c0414a4f258bea3c9281fc32f1d8140f62928672a05707b414b5009827a0cba7f4d009022e3fa488d8b82a0330dc416d8bbca02b07cc18350058a4a0f748025009a0120dc48048fe905b62ef45c15009969a0f9c50883c1069e100437f86b7201140461e086e2a0131b8c5bc50058c4e19ca5d1c3a5075a2e8a800c1df1b7d3fde3338feb9df21d0a7f4cc1f078628442918ca90b92199c5bc87790d1a1b8a7efcebd0d6e0f642918bcb0e86199c1d680ab1fbd3f9e32f827f07710a760a1829c9fcb018c04a4fdf8b920a627eac3d907720c1c0fb8f7a9f9b04f4830432f81c60cba7d5c1ed04d93e6627384791f553df629186669eeb0fc40e24f739d7a199a7b6c0e520293da60d182dd1da93d8e29183cf1eb606b2785c0e11e153d760fb811b0619331606883f119893d6e77c8ecc9eaf047c1834f4593da1b8c5a24b0993be1b8c5844f4383ee3dfa7a0cf97000a3e4a088c1110242008279ec30d17fa127a79bc3db1f313cd608f830c9e5704c40bc4f17875a0e7c1d98d1a9e17036c0104efb883e4582755c2df0c31281628f85231409171e22985c69b7f0b740104d41879a148c6578ef90ccd34f62b9830e9a4b186c1874a73859e0b345394d0d8566343415b4d039d5e340c7c04d1b9dd2411c1dc4ab5858e0b3455a4cf187d233c268bc06d1fbd343603682289a0701040634cff9f023abc0208f9299f7029c7cb8ede99e30f9c57a4ceb81423b7a673c2df0771338e00b8160950b0b3c1638a8499bf019c1114cdb85f20ee2668c12503752f562938bd499971c142004cc58a620712660c3fb077132de0f68821060d307e1ed8c1e996704dc29881c2995f148c8944ca9859e0b1c1668aa9162a2b940f6827b0d7932960fa85628be301ec0bd45ed8bda17c42b14c9d83da09d264bc3d903f2324613d8294991b17bc2f98562864b10fc192467b80a619ea645c03720c51c2e02d870a85ab08ec16a4c8980aa322a63bc479223d31ce298914e83fb009c0fe4c6587b6439262ac3c721a5311e1ec90e2987b00cc8544c39848e42523b3c24d0ecd30d601b8f0a931b13744c64c2d80b240f2614c3cb17c91d0e1e78742984701a434f41818302441a60fc5272191) (ReplayFast.packedGroup 6 0x1002522ca4506ca0d3c50d51fd8a5e3c6a8fdc0ef01da34da810ce2d1aaa38e471d8e371c4216542238c890aca094c81051f987820efc1e189d0a3ef01a48fac03d01293c8679081c2a3e714bc89581c2a3df47bc8f8c0b3015e26a28f7c8f30172233a66dc03d1fc90bf617e8cdaa3db2afc497913513d525a627084dd12d147ae1d6839f061d47a6035806d1fa928561668a14a3bf146c82b491189ba24428ecc2c115f9475623c8f9508c2132248cca331231474e7988301093d3eae28d851916b136fe1ed819f1dd236fc1dc4e0586fa3eaa53ec2ab054e381248cc91923a6477c5354919955a29f41658918946747648ea4a1d8b72195a474c8e9143a0b1c1678a1691d323a447782c311c9287651982c51439479e29783eb0e31479650e8a27059623ba525ce2d1aaa364471c8e37004a03c425c496f89ba292a26fcaaf09be25ba8f1c3f11775291650e8353148947861608a26863f0fb418f51df857a0b0447f512d8a5e0fac89651dd8a1611d23b0c6090ec1476e37d8540a3ab475448582c911f5476616682c7059e299a8ebc4e10ca912be29684ae99c7003c67151d5857e0b0c47c51d3858a0af448751d187e61032861c5251e9619ba7bec3cf0d6e3af43a18f7d0156430a193c3b9064e0ac28e7c5850c5531de2938c76a39346b48e485628493018c1248092a1bb472c86e51cd818204540d943378706387207cc33701f1472e00b801101d147260f5801b01d103e607c82e48c2b0df40f9808f04d50b9630a82e486430fbc19051c781ca0ad266fc22319be01c40c851c58a4a1262342c13f0d09418e29b906297a3149c1ef80c117a144166fd90bfa17e441433642f5877a0bd28e1c159175147061e18666a37f3c148a28bdb1f2617628dec5271f290c76150831c82870cbc0a180208c2716b430951bb86fe44028dcc279078a1a02386c3d50e1946de1a482f4a36b0f8c38651b387aa10228d8c3e1077146061e39180a2db02ac8b651af83e209b28d6c019002603a28b4c4691c1d430e2e482969e570fb486144ef89b63caa1ccc103078e066c8b482f309de0e628b4c3c7020645a462a4617808204a2240c61709020b927e2c12b1f8946ae1a39172a35317748b0866c8c33084c1fc8f008907120c30c51a781e2366a8d2c0ef1ab9002600b80090189468e00b80c4a3430d24179519f84f6039c46a509b8bba19d484d50f787e643da8cec65b0a4a11e427384710991466e1ac8ee118a946660f7808f04e9465e0ec81db04d9465601c80c49ddf0fdc777519387ee46461e9840ca31f148c8b1518d87ce2d328c5c12f02f146260218202a30f184431c5183a3060bd2783cf07035110261f983730811168e2d18562a30b0fdc48951838c3643f284dc5250ce10e6637583989de73bcc84d48a391461ae28c0cef30dfe45fe1ad84009da70f3c769468585c22eb2082c0cf11a9040608081050d0945f610e82b0a2f715ec1004177820605da8bcc6bf0ef61caa360c6c10e5545de35f877b1dc945d60a68fc58a663f128b1d1631dc93b4e35b8ebd1da60bbc766517387ce100277bc3cf0a461adc75e8ef699670fbc65951718c3e3d6a8b7c54d0c553bde3a18ef70ccd45b613b8298a2d71adc0d6505b8096416a8b4c6b90dd60bca879c03b002204a2190c1370a620c8487981c2a2cf15dc315516587ea10228b1c7790d1a3152334c523079e19a43a1516185320a5483bc04320ed457e00c800b01894576210841b093145660218041060d455e5a691558c622dfa8a8c3f51225425688f9095018d447e0078005018d3a3631d8e8ca157006c00680c2a0ff0f6c83f41ff83fe00f4183507f822e42ac8854221a2a241fc1bc8221223d3d467d98f50a0ff41fc8a8c22122a1454e7938eaea2a32b941668b62a29f19dc70e507fa0fe1c561e88714a29b15ec2bb830c94db0f3c7698a6d0e852e3e0738b8ea23f2aa41658ae49a83173c6a0511d85962a62883c1dd03b60aca862cf6d218943e6240815ca1a7114c7ca41ff860e434c0ff4155842e0ad20a7c155029e0082862c2b50bb208740104ce78cba339a2fbc5f7056d40fe31890c4a02b11e481384a082430f6c09090149db714dc76d903ea1cb189c79b48a38d6605e244fc89f11460082855d0d321560c1a869c3070b0a0c2a660c2db19812ad655a90d2a1c703f488d4ca5824a3cdc18682df19494376035815ca1a72bfc1608acea0ff2c54160907ea1930fdc7604eb387ee3aca852c5ad0c71428e29b8ec8a13f16bc31c4f5b9eb632ba83fc22115c941961fb8eec8cd31afc3344145828a0b6c7ea90c9067d417e28684ff093540268528d4f1bfa09047094221844217748044ee19dc2100281ec0411f0d2e162988b84a01f3e5c0028f7ea01308841ec86272079050e0a1900e9acf018c03382b08bef17dc11482b08293052487c42fb875a0bec14a4a85950a359a7fbc3d903ee41924abc3d903ee426234ec675019906ae05881aa8443255c110869d07ea2d8a282c5051fd302fc0544ed5879e1b8a5c7c5f505691a764ab869d16c52d46197900e911b0f3c769469d8d3a0de4446469d84420e9c1ec888d03da0a54303809a8b8f175c2e385628633081c7054221a13e3fa41bc837b1fee0c6413d8ed50442169434e8aa9133a01ec5c78b509dab0c647f4836d06f209ec2fa8d0c96a3)))) (q (q (ReplayFast.packedGroup 6 0x14bc2968a608c4711ec47b853d0e623ae44668f4d126517a6248830a8103180404044df81a2478a23dc52f11ed0ea677c90fa865f0fac4b842f98d6e1d0c05583d905320eb45e542d597961d0c1d68eb68103188c1d4837906da1dfc30482d509a602042748c1f0a821ccc35b89791e3a33c417c89090bd229f449142f987a2181c04082d509a60ea41b6877f183e0cbc33a92070a821ccc35b8979122213a42998efb0c12292c65084df08c2151c21a885305f20c040fc847b04fd137e1bc836d1e3a33c423c84fd20e237cc51284df20010ea6311877f07a2101c1d583a9074a0b5426980810c0e13a460f85330a821ccc35b897920b2231c22a8487090a0c2a3bfc77f11f525e60648a4b12f123ee47d862292f3245c4718c29128923ee30488fb04e6327416a832f01020f4433a840707ca485427e8ecf0192481c269811f032204ac52591f311ed23ee31183d1080e0e9438a90bb0cea182416a832f09a6307c08f920719be402447d890892d303447ba48fb944a2a2406883f11a811c2e5738ed513a5137e0688a8885ab180416a8ecb05aa137c6368609193a0f6420383a70e2a42ec0408607052a3cc43858969131a25e4804470b850a31c45ef88fb1e76408216ac60101020b543048c1f065e35e43038c6d06da0dec38587b1131a292c29984c908ea3ecc733470b9aaa36cc71d8e371c5a479407782ab088e02743854c05845609ba16ac4df05aa0dec9154bdf9aaa36cc71d8dff1ac62f7a16ac60909be020463683ff06da0de42018f3b05aa1ec44b48a4b1be63014180828f24490b566aa8db31c6e37fc07782d498db48ac26f48fb98da35546d98e3b1c6e3b64155825301de23ea461c5330991137e26f8ecb118535e628191dc9ae73c8429f45b18b62158a69fc52f226134e6399853e949747ec69d80f11afd230e0408c1f0c0e03244c78e391b22230c1458916931f138426e898e918734e469f80f11b01171e47f83671185137e300862306f6307c1bc836d0102181c30480c923a6137c79d8a4b131a14cc23c8339a1be0ce426344df856a37cc26f8d551b6603bc484427f8ac609fc2e34d6d9ada35cc6bc4d639cf235e411d8d62865f020429b832f219219da69cc0ed01de34e27a0c3cb03593ace1608ad299a30b1c5f2c2cd156d29be16482cf122d29ae1d2839b061126ee5359135137524460ec920490530f6414a8f43053111ae29486728103180423586070102307c7ae408188d60204303898914de19dc60f900f20b111ae537808108d6181c304846908ca401433b8715200a19dc1e880cf1e82246c85d8407074a0ea41d58be50616121476590dd105224425f2c11f090e43744148a4a9503146c28e8a009223150439986b71d7a244253ac3cf15a129be0408eb30c45246e1ed8cd0918f03140fb90cd22b102060678081183e188c33a837b06da0de4303860908d2481c46384d30a821ccc35b8ebd12223d74800891b11ee2334499812d2421246e1628b17161a3b544f04911a40e488c5f29129145e2eec1f78ac6918f307c8e99227131a25a487c8df28f63137427088c6810302043bfc37b0c4719dc197c6072009020660f80dd01ce14dc0d083450c0e18242348465200a19dc1e8840306da0de40e591110256244431184d309d2130c2d98853065e150439987350d6e1acc3d8877f0f0a2504040817a90a70a5c7c3829500820ed424290ce865f07e419747b190a60b143d8881500fa05ea429c8530fba3b5442d4911a00a307c31184d30a821ccc35b8ebd1236245c48888e29237246c5408a6f14ea3b544d94a819502484a48dc2cb058a2ada311cc1f23a63d848f2448385be188a197c3d901ba06840ec81f705f20c048a1832f1fce18ec2414911a442240c91082bd1239137e4b484df09ba244415e891a99830684660522b8cee26262ee9004849f26241278253199948a6210855f0aae18e42634f5d87b2037c13d9073052a010c06242fb87b207dc7ae82fb060d3a6e31c84d09d2b0f040d74e8f9d1e3a542208e9aa44f292c05091e4a40b077414a51e59496408402280c49ae710fc6b94e8f888e11347474a15a3ca28541679204942b285447245e18b021782912c2fd18ea192c6405223a426274a910cc29243f1adc3998540a43b13744ff5213941243ec5094d418a822eec3998a23179626825f2d21317760e2c4a2891717ca238a540c2c1150e35045404fd5829a3f525edc5291e0a02845ed50f98a6601b468b8cf1098e133407390f89cf308e41298e7889bf0b1416584dea4370de433b521993fa2d6c058893ca42f245c49182bf127948561f983f51e31400654491e314490bee1ec82fa8907120c2b1411187b64004185830903b20442905c22b098d41c617f920a88fb11f48385213a426239a901c1d92405484e4678c2911e5268e05889a291e3137447852118a5e1a3c0e04829a1be263240fc84b058220a23c3c81f0f160afc3c3481f859a0b1c40f520f944e30a44d2520b9e62482a2aec5530aba1782859c581216541c616e9070a41b14bc89581c0a4170c042504bdf809e03bc5ef51d385fe474a904c6290611481e28d851d0a32281a902c8e705924792311c62308f5250e28d851912851236003800501d1121624684849ec337cc4b4467b9ec219ea901c1db04d5480635b8c28a19f0f6486751ff868a) (q (ReplayFast.packedGroup 6 0x33e42208ce08417082c5d0844519b9082e21e844b1749082632e90a8811708b432e83ab07620964131808b04121b4c19d8af3214a082c1d883ab0676141c28684c90c75161e6648443198d082e01e83a3076240a45f785870922124c185820320522fbc249849121f20ec41d5833b076a0e8c31d84a50ec6333c2e4820a8ec7193465d8c310ec631325f7d0f907620eac19d8bef087e30fc6538cc30c9a18ec67784a50ec6304624a8c2097df43e41d883ab0676331c6558c430c7612943b18c250c9a12546834af38412098c62d864919051dae66c86491a691b4e01e907d04c61dac7d782090da61dac1318faf20e208223b5c08b04121dac262c4c518d11dae01e907c8e73318c21f8c688da7415c66446418c8210fc2218ce08c8333e42248cdc898b110c638420b9fe20a62104c26718e9022e131825904ce08b41d583b123a63b143208ccd19621ce4624820919fa022c8148d21067a2bcc36942098c82099c8e98259208232c2045c64104ce08b48e98ec504c6333412c8cb10e72312432e820b18120a9c02c8c2d0412022c2c48313098a3482105c26704b2098c3209067083a08b48e98ec5199a32c432f8511076e141c27f81d908e634742cb82a904161dac18b86131a411dae27f850d221d1ce602e8739062a1d0467e820921b63472320d1d31eaa3b141318259045a0eac1d8876b067630442c88c011826190402e90790e822fec6698cc9202611cc66346418cba141c2868c3b17de306c62784691886132403086410e82169c6254c1b988a0c5c7e88d2e982730042c88c1318762fbc60d8c4f062e3e84697c20b18860aa42398c4a983740a47a78c429827164483c8fc319ae40a47a78cc69823096462b476b845a09641318d2f0e8e3c543b585890b22304487c476b845a098c8e98ec50cba1dac60d8c01041e0c4c60990770b5a13162628640a0ef3d541168ec50e82083c18990770cba433432085a71e9e3412866c4a5098610c43288cf8a0ef197466985a70c8212942628431198d304e11691d31d8a1d041318c1317f6334c2399041198d304e11691d31d8a1d047aa808b182634b42398f4f1a11306e3b5825923a63d5460d842f1955306e12c826319463ebc83b4c1187620eac12c82631f5e0cf420e865f0cba13fc28681d9228e158c6538585197640cc60d867d098212623b5c22d04b2098c8e98d2f0e8e3c54762865f0a2219741db850709fe0764000876b219a10742d684c50c26451c3208585062630446538fc719753046600820b0552478c5ff8fc71821478e2368c7ca19b0964866476b84b2098c3b58e7120ee01843248d08a19b31a40308c569ce3331c0308ca28ed7096413190cd23c60eac1d8833d1ce21dac73891e523ba335a8f2ce71062e194468a51e3a19a096413191d31d8a315c6008c13062e2fea866c25904c6474c76291e3219a3004609864917f5478e12c822d23a63b148f1820b18ad478e12c91e3197a0aa42398d2ca3c70ec41d5825904c60cf473891dd8c92191c6644e718982061473851d38e8a098c12c8267045a34bc63a51478cbe19740ec841b0b0e158a887c5850931436e153847318112bce6588317076a0eac2d48af2a0cf10746588ccd0cbe0ed4288865d076e141c1d584ff076207642c386130ac6348419e85a9062e2bce1598d1d05522bca697c65f0a220edc28384ff03b234bc20e8d290b0e184c8334d299a52328c66185911f8134a620e865f0a2219741db850709fe076469486130ac616a486d864919e5436e80586491a59433e693900b19d134a62c085851a5216443268cba9a531dcc3268d289a5f34bc86790f921b6331c651846d1f6a2fea87cc58f0b2232aa86dc7731f8233a42fd8cf6a19f197c32e81d90836161c2b185a720cd433665190778c9232f2833d06720e319443238cd6a0cf419c6648cd70922190c66a50678c9a3c0e78190578c923452781c4910c9234c2697cd2f198e3414805864d0ca23374683849119f134be2c78f0319a61dcc69386071a5d3c0e2c7900b0b76159c82b8f03194d415e7819056999f2efc6674d11977e344282bcca3197619442488cac9faf3f5c6018bf90ea6303a7ebcf551d8a300465c8fd7195540be2b4856719dd3b1e2ce822f185a3b1c157502180ce097404a500985123d4a800c067007a096404a4fe78b3e16ac13745138b22144a7e6cf4722e53efe1a791729eeb00ac2b68426820f059c07a8035020d3dce18090769d3b00ac12a858f1f7e3f026bdcd7b1d3a35da753c46d1d4d3a76749844b1d3935ee7b98d7b08823a5a7b9c43d088a35c27b8c06105521d0436ac6d505a13d8603180929ebb014c11c80849e8716747b8473f88b200c439f90029e4337b46fe82331a9d3bee1cd839d1f5e2fb419d4ef989c2150275bc12d07de47ca73cc5230a723c3c7664e6785b60dc486d4d818eca415a6b1c3d3209d2e8e16f8c8d174535066a084009aab14744714d41a3b61c0a66fc3bd22fd327629684d70a7906ae29081aa864b01541924971878225c2342c3770d0931b60878fcc87670f1c8a343a1876602242e483a105312f7e2c890668e9b441c3a644b38c6212ca53ac073221d214e1e088528ccb0fa41f38af6879b0f34332498d879606ba4bcc52f144925c61e58a7491f70f0c7b948c783b640ba429cee1035d11f6086847c8eff) (ReplayFast.packedGroup 6 0x192461d847d19122e7224ec0a90522339223ec03d1f790ab631682ad18961daa217c0470bd50c5612d8d12855b348c3218d3284b70214850905e815302a415680850af617fc03a865f076a19741d581d90c12096c40a85630b4a0acc182c1cf197d096e304825b0b4a08e465f42ad8bfe31f20e7c2a914fd02a6627842d010a144428385ff19b611d203ac0a9039e3cc403a86090da5096e042908280eb01d425e81cf839e31d211fcaf3174a10fc5d041cf80ea02a46348447172102a603a8085007a02a411f917b20b6096c67e86410132019c0328c431956018c60185110a0e0eac1d8818f039e331a12dc085047e416c01e917b0152018c03280670132318c1d583b5056210fc21e8c091962343c153818f055908fe04280990152018c283801500ea197c288865d03b2096c11f8cfd0af60c142b1423f8152019403a8c4300ce32ac0318c03010a144428383ab0762073c663818f085d073e0e78345047e0c5419d88fd1436034453d85f508e9096e05483ab00ca019c04283b104b6110c21f847d068a0cec2c3849d07460ec4622854b187d161e1d183b1195a329c2a5c18b0bd1127618a823f152911f61d183b1085e063c0c585e9198510be03a84ff0a1a161c207849c84b702a4031850700ea144412d8c75060b167c23a42ad989232c41d583b117b2333212dc3ab076a02a4031806705620054042865f0cba07642b181f91dda2462054c08523e901d603a80a904b501d603a81f3055a3cc467242ad80ea113c156808516362ff2156c65d19c20a442d68cf2852319243218cc3189633ba146c6431a55096e03a8f31174107ee5d384910c862ed203ac1d90cba197c20e80750ac616a40458209089a02141da83ab01522e645d9846905762e24156823b151102a604291f680eb0824224844d0b0a16042b4841308d202a4026807300ea01a45c68b99174e2ebc5da8b890b22119c5d985c3055a07ec2a38bb683f7074c307831b0a961b7c10840a98b0a108c27f850d105e153421d84690b0a16040548ba7176a12fc3218bb68153107404283b50a220e8c0ec8c23012e02a414c802108fa07ea104cc7503e707642bd85a2810b0214104825704b60764045858518ea32043268c5a810b0214634408b8cbe197420e85b0810b082412b825b011602145d58b9d1836021404581f317420a34104825b1756163c12b8b9d045a197432d864d176a473c1828fff171507ce104825707460ec40f9428d8412096c04580851756095c1d183b1087e110c5d08ba703e71244249830b19910216042820904b631d2043c3a30756101c31f4085841202148a385af010e19343288f02810f082404291470b5e095c6098cd6810b111c2c780550412095c116828d010e330c66a829103e607b47e0802b0e921a5c04280f101de2f3c7c98bfa810f0a34104822d010e0c942178d130ee605ac62686491a62130c5904773888e015474e442f80aa08241168291060a10bc5f786930d333c54697442f864a05bc0b58c27182a18f43248c328523197432d91ce810f0a34677808702ea05bc6088ce0810f0a3467784470b1e0154116842f0e3a1c6c34c8749010e42bc3b9802717a633a4610830505210a361048257051a1934661428d845a111c2c78055051a2cea590c65d16412cee2c78fc0964316bc31b45478cba16b2267c643197508261048c56866b19748524301887e40ca104c4cf0e8a3b14045820906022c841168c4b176a190c3258bb7174e151c18983351f622e322a3c65d0a8e3bd45d2906b1765133e04582090602196c2678ba11772486c66444cf81160c045908591099e2ed43258ba70cba190c5db8b3b087e2e942d6c5ad097e18da59dc22d1f81133e625820886032c841808b3b088e014c2674b3b86021b5c78a8b2104122cec7988c4b205e333c677864b19c134be2b48cce96773cc459d4d219a0e190c6844b3b8412312c18086d71e2a2c848178b3b199f11347ed4b3b8cb63374677864319ee33cc2a383730ced0c060298b21041208b4180844d088e312c69081f5167633743a08cce9677106c02981d918021d046978467167534be32f8511076e141c27f8d2b1a0a184c3218d2c9a431d046648cdd199f119c6764cc997d62c6e02583b507462c6a180c2090cba196c1808c8116423cc40298ccf0e8e3c54817822d0e82164410783130c863f6c6644ccfa05e08b42c885ba999319746798ef519d9312e32e865b06012cee2368c0286030c048e74b218412099463a4b1ba15a3e1414c43178cba18dc31c84a506260c5a104cc4b18ea16f4104420b96362cec1a58b20841307642bd85a31992316c104808b0cbe19748a38563041612f63048d0a8417082c220889c862f3edc7a1420b845a1974653859d062e33cc31b8639094a130c189820b1f4212f43734317994e0eac1d8862d062e0cf443f4cc99896022c5d58c4f8c122ee22d1c65f0cba10742d14c4b811616d41394c318cbe14441db850709fe33cc66e841d0c2530962d38bb2983719445d34c138c8647742488cd497df113484b4af3888e113466e47639a1e111c5d34209811609cc2de82088da733dc2208bb8841307641d883ab0676022c139857b0412197c32e91470ac610741d883ab067622743698763176e34242208cf28ec721fc18b831b18751b4e5cc8cab0882329a105c20b174e))) (q (q (ReplayFast.packedGroup 6 0xa1c334442f8af611f4217854b04ce39a425d857d00c215ec23e8563045a106c74b8ea50ae615c43648dc31d8a1d04753457d8af610bc23e854b04c239f22bdc6090a9515ce14482ae8ae30a24763454b8a9638da25ec595097915b627c8eae8ac7152c30286071d45152e25d843f0836388225dc41d1c5911f620e8e2d0aae15442e0841b1c6e10fc710442f88361074217847d0c1235ea23ece8f088a113c2258e90885f12ec304842f08f912ee20d841d1af510be20e841b085e10f42218d6e88fb107420d8d6c88b3106c21091c4885f35ac2248d74885314bc1f78d7285df0d341e18fcd0a8102a67bb8e1a8063227420e841b011600c470f8e23088e110c6a88e21015215043998ebd1d9a0bbc0c7864d1c190bbe00a800d012502a621780310836107470f889d0116388c2218e21088e35440d3866105ce0bbc6e5810301521f040c78e0c85df007c006818b025102a617385510abe106c177862b1c4d00c644e808b002a02a4220843d087e38dc6ab847d1c2600c405587431fea1adc35f8dcf0e661dec2a08ecd05de10ba018c89d015210fc045843d1c6e11046ab847d1c26392c00f8015001a006c6c9803108b23fd483e80931b9e378c0b180f508521ccc2a0889e88533b4c3878ebd1d9a15c4214445988b2181c721447d802a003423e40a9913a022c20e8015001a38bc22684491aa638b40548e0f08fb063c04940a9913a10740458e2f089238b4634841b0c1a107c05484850c9238cc25d847c8153227420e808b015238ba045c41d0116182471a408b8a9611043048d5d0aa2155c2e08605045a09a413382610bfe394470e8dfb1c1639542b6803700c220c4045454b8836182471544bd80c20aa43af43a9875230a2255c3711fa912a624c8ed4894f07540eb8680876f0edc459449d819e31ca24cc0b10d7511f62ab855f0c6d10be3ce822110d90ede8a4841d2452056440343b18c3603f47b143339fd6317a196c32d1ebd0c160338ffa810703ac04142ff8ad616ea148c3d5218d093e1ea8bd4841315f43358f9e83e707cc6ef84ab1c6507ce25484a71bc902a63268e3081170a241218f5280033cc40004085879e3b8c62f4075831e025a000c001015201d425e8cfc80eb0824000c00100ea119c63e4075815231a2000c08503e647dc0f9858b0116159403a8085076a0eac0008ba104a616ec3a28ec5049e0c14653424f85521a42000c1f30116159403a80850e7e093c1488b871ee62ed40008f150e8e402c146864306022eda000c075010a3f1c3218001176e1df47898b98852301d4129900b0e8e3c547ba424f80ea16d4127900b0e8a1d540f9858b0116170c04282910bce0a7c1548c1917310a4604280750116402c0f9890101de1d143aa858b0b860ed41d585e708d23cb41548c1917f107ce04585e30aca02a403a8cdd0e7e2f5c0f9900b0e8e1d1478a82911eea2e92148c08b0aca01d4042869f00c6019c7eb41f38152094411d8253198e32ac1488ba4811702a404581f31a010a46812840f1a41096e3218d0683e7181c685408b80ea021432f865d03b210740f9825b19ca34642b9858117ba022c2b18031196216242d48d1d05520a448fb8baa852308e40788053210e3d7212dc467010a0ed41d5825b060a0a3611d8c5684b70a4414682ff04b6349a17fc075010a402c3a38f1504b60bfc0158031175e308c5f042ff8ad201d42134291815207646748581052230c2146c41d00ea197c28883b70a0e13fc0ec82ff219e402c2c0808b0c2634a46968c4b05190bfe3a28ec503b20bfc6938581011632e46008469181d0bfe3a28ec505fe021418ac3b507560c167968c1885ff02141da83a307560acc17f8607053232d461182a90d222eba17fc075010a0c1212dc65f0cb61782054c0a909a6096c05484d309fe143424c42ad8626129433e40a9893a02a417f82ad05fe021a156c64d19b102a60548c75055a15a42b28ce90c0e33da156c3330e8e1d1478a831519023d541568075010a07642c283b1085e33cc7aa865f0cba20542b185af1e9e329a217c075084e000480b4333862a163c17f8075066616ec1d8c0852142163c17f82ad00ea094466b8cc3183a00d421387091eaa0ec431e8b211876129402f84308763163c2168075010a0eac1d88e71194610c412084a5173a18ec23e833a866701d48118cd485ff0ab4054807518960bfc68f8d310b1e40bc1808cbb06661d142c34333860232ec030858f0cba3d5421884a50c6e169c3a98d2a85ff0ab4641854b015201d4042830105fe32c41998c2b085e06342a68099062e08e45d543338af6339217fc2ff18ae0c0632e85af066618e217fcc4b205e01d404282ff0c02166411d8753062e33b42a68301085e30ba2ccc58f1e2a1d1c2c3c23b0b750bfe62584ff0a1a0bfc250457ba0661c247aa857b0b5e3d3c658457b8cba18dc31c84a506663d0c65842ff815201d4042842f05fe06342a68385066602642bd8bab196208e418b457b977232fc12083168a970ab42168075010a1974283850d19c234546258d130a96309c217854d0c6e3e0c31c454b885a197428685071cf61b8465642ad855a02a463a8c4b0ee10ab605482ad23ba343a156c2ad093b02a463a42ad893a02a42a58649055a15a403a8601049e334c3a990011945152e2cc8075010a3f043a28f550e76) (ReplayFast.packedGroup 6 0x2e420fdc1fb174908fe643825b0c9219f4180823f062919261da83ab1e5a3c642c6c3730c7d0c561808315094a320c6348649095a30dc0c384e8862b19f435d83010002314c6418c690b1a0bfc7e586e684b719f435d8301062a2e4454f823f889e111c11f8cf91a12124412d41fb847e110c0fd46bb8002091c1298b948cfb0c0412e8099031e1926641864718e117ae2ad8c748b5b097403a41cf98ae073c63e45a9851231e2288c5110a0e13fc28682a719e916662c782fe8adf00045ca8289175d157e000856f0abe326a2b7c289050e2f822afc28b1791156e3048c86883703b420d455782fe024a2a8c54d0c6d14ae1e0851d1a7e06ba22cc3590f8910be0068299052a0284797441f801a0fe413d82db1db23da40d283a122b200848f4917c883b0eb41cf83068837091c1438ac082e305c44b3835b12c905c61b083671515022e0068171017900c60188d5704723802018c2530476353200ac4ad1c59003644e842f09a622e42a087330d6e22b428c800d0fde107400a401f87823efa006cc1f001a15442af81b70bd6106a00ac0151131003645c800d14361f32006c015113200343f787a900621f3400f88be80631ea41f185410e7a1c1404587cd06ce0b1c16782cd10c6207442286190c1e15bc0f683bd10e5007e04582c7059e0b34431881d108a1864177887e801b069c00680310a810036269800d09c21eb2006c01f001a166422c8627025100c63d4801500621ccc35b841f0f76224c1d988670b5a03f40d58882883f147439986b7083b0f040d781a7114d0ede821873286330ef41ac8400849b0fcc3c4409189c2216a00dc3f51e01005600d83d30aae154400a800d0abe024418c852b0b5218e479483b707ee2f9c7778eed10621924100841f049a3c8c20e82c50fc110763d1861f0f210ede04891130aae156c295855f0aa2472400a85a91e520c6400d828507fe022c20e87d10fc20edc1628db11b563dc46db45a98122358c00d452b8122006c1e9808b0aae00541fa8f010a56413c114452b803602441e99114883f006c14283ff011610747508ea91d0239b41178f70876f022c53e87e081230edc00d83d307e6101c1b9881d0f52005400683b700360f4c1f9840706e6024420f807b0f99107e006801b217615441e983f3080e0dcc10091911a96091c3048d56876f0c6441283b70cfa200a1dbc87f11720c64412870f117e069c1ff86bb10d2201c1fb854110da1ccc86888728633426c00dc01b0fde006c45c87950d7e0c642d483b70ed6107c29f87330d6e44a447e441f9172006c3ca83190d7e16a41db876b0a761ccc35b91290f6a1c2434e8754876f22e4295852f0a5a208420f83b68f2b006c412478d8d6e1ccc77c478986da42323c0c53309a1006e29383d50036340a126c8110c3e2062119c2350466093473f476b8f021e244178798848739741218247045e39ca18cd11306311b4e72c8df70c0e0a2472643198fde20943b590ab0da6007c00a800d00360f5c8a88675118e102c18c878522b6366a18cc78d06321e523c2c0af1b351dae85586d310161e143ea80af0062366c33a88188da7444c58d876b23760fdc36988b88ed72c6c1bf876b080d1f7628d87d98e56135c344476b87ae22e43e886d317ce1f643b580310a5a22ba369c7d10da614bc3b587d98fba0b043ec476b8a3a00c4898876a8fa31f443c04b1b86fe026c1fa837f0cea1f9c4124af38c3e39e253fc18f0306133253dc61b05b60db479b4a1b89c222e248cc4e10a7924061ea904e91fb13843da45a991fa16a444e48fd87460eac304840c8e730ed439c48b380020a4a453c8ad0fde02c43d4486d802a003475a8091010117861ba8ef08117180404545b187a21782210d0cb2321106e20d8421023216c2401c4d3100521a644c87ef0e1a201a42dd21f076520f66b88d77087e35f220fc1a1083d20c643f863111651ce600082948b53107420d873918e9107e20f841b0842121c24285a88117022c44e482fa26230a2412c8bf00621fba410c52f100d205600083b507460a52401c52722b91f9e1ea84068f8b0cbc75d88328f5b1f1401887ac8117106c0458e2a8fc31f74018885a8fa300c43d147c18e421cda3cec4d922560cba3bacbf722361dce24a8e408ee33d1c200476b8f4644dc41e475fa4021cca3aac869104a30a43f046d38da61f4239fd0d10e651cee8ed87788e1f146c28c88a68e1314ec78883b28dc339bc1178e828da700c440146bf8a3a14643f346bb9d6e1f3233ec5510abe19b660f862a8cd70f842ee866c8cd30f8486b439386b6187c1e1872b0eea1dec1c98cca8c9315442af909b0c5518f633a86138bba19c2307c5dd1921183676888328bd70f8c31545e986f2026a2f1c3e3037517861b6904c8b63149c250458187a216022d7c3dd061516b620d84210c4e16a629284a08b4b11046ab432185b20d2c31883208b47398c11c8d5e8b3f0dec04d459988361084292849a8b0f2084623458185b60db4185457d87862c222bdc2db06da0fcc19d408b883a38d4045843f1c9515ce0f6830c8ae338f470882ed1be108c61188f208adf45cc43f456383e637822a5c3f7214d10be217856f0886158c2a5841b0c12388a2b7c41b0ac6107470f4563885e10f4224841d011638ba2a5c42f083a106c71a843d1c5512ee2b7900888fb)) (q (ReplayFast.packedGroup 6 0xbb22b8c3d507a2002c00e84051ef215c43c7447d88fa37da2b8c5530ac218ac0ec8fa88aaf02242ab8ee8875f076c0ec83ae8aaf155c1ea83d10ec61576005801901861d543d642ed8136180c176455787aa002c00c80c307a215742ab919705db15840ec8d951c2a37d43ca916710460bb4726455787aa0f44005801d03b20dfc7bc8d951ba21e543da44d58c3e1fa2225c00b002600640cf80bd818602f21b5c1dd03be0f4c4888bc707710c0e3cf861f0f1d09c6122822f1ac906661e9800b03ba076400c8cea82230f1c8cd40d783b6002c00981df03b21ee406b861b022209c419d81990aae0c320ccc19910dd09c60cc80d70c361ee40ec8a6b10dd096e0cf865b07c63ba20d8cd8705da362a0ccc0130f72076c0ef81110016024c41680d7033241f40a681b107f21e620d8c1d90c3615c48d6825b036203443fc87fd09aa1ffa0d8c84d10aa135442b41998222002c009809303b21ee406b81db03be20b43a591ad04b60cec1f98789001600643dd81b101a206643fa425b9b5a0bb46d441b180160064425819986b63ac40618d8a82231ea43dc920281af1ee43d4878901ae0fcc1fd83f9235a0e6c2ac855303b60764088825b04e104460ed800b0026006404981b7018636243ea8d7e81af04443dc87a9045a1e240ed800b03be076400c8313067a0cec0d880c31b0e36246c58199092a12446c18d8d01ae1b247628fa11f5e363a0ccc7890016006408881b101862f040ee8bc506261ea43dc81df03b60cf419d83b91b1636240ec8d87045a36441818d8305d605cc225814d03320d0c6c78fa10dae1b6c78686f3187a0b341b5444b8f6e1eac3d986271eb61f0a181c303092e3e8c6c6817f006e15d469b844b0cf63f6a0d8c1db0f72077c19e85530ac206c432d866c8363067c2a9800b03ba004c0ef80190baa0ee41f18f9e82231ee43c4800b03ba004c0ef81d90032365c63f8e19190237dc061876b02221f5c1dc81b11ba60bac3e288228faf076c70383fb07f21f5a3c3c787103d1f5e8d68db90fab1e1c153884a8f73002c00c87890f520dbc1b98377018e1ee23e8c51b19391eee30f88ba8f73154c2b087b91e0a18ac6cb87bb0f9b208c30f88388f77154c2b0862b1b2e1f1430f82cd11211ee6005801d0252360c3da87c50f760b343dc47c5859a21923ddc103059a1f923dac8230f66040c3eb47a98f5221023b5c19f0ed51eb640788170aa61584315861f1b2d1ea6165881a8f47203c30f881681d703ac6ae4799867a15642b086368f131e24420479585160a1c6fa47898f121e4407881d9050e352a3c8c00b0026024a3c4d123015e1faa3b5c3f307aa3ba23b1c2cb10811d5640480af0fa51d363138ebe8e93084c79c4739816602c44e9400f801e0014062471b9882070a387c5210162214a384c12f09b247ca373c0931a9d1afe26c853c8d7714dc33ecec117e2133a324c4d91735190e29789688c8309ec05f80df221917b675c85428143187c1ad8d80801b0284020800c8bd73b041cd8f808bcb189c80a90048a1f09ec5b58f008107013c2874025809e0094041400d801a3b0a2ebc00d17450446006811084ff003413f45d5801a36fa2d4c00d2185053e006814e828700340a1429d801a0a722c6c00d16a115be00690c48abf0034652455b801a17b22a3c00d1ed914460068f0a8a0f003468d44ff801a3c5a267c00d17a91316006874c898700342eb449b801a32321d1c00d22850476006811c866b00342ea4317801a3c7a18ac00d1ef50c060068f6a851b00347a54021801a008212dc26b0b81093e006824e839f12541844087990e073c043423f9e66092a0fdc65d09fe196c286862b0b06126a0e7c5eb0ab6321c000823f03f601dc137825b0c020a341da83ab0566073a12dc447089a096c300860718d20ed41d582b3051a151c18a830119790c5618a84690a210c5600083b507460a5453385a918a5096e2278c7083f707ec643855b047e119c12d83b507560acc146800107462e641378bb30552181c14a856f14cd096e643823f0cba141c32d850d00d2096c18a8183031e132c21d863f0a9a0c5c1bd862a862f096c7ac431588ce11a403490d90002315c5e28c5317e6144420d425b990e0e8c19a863f209e0dcc04c41fb83f6320c643825b047e0a3463484430c0210fc2ad865d062e18e431d854d062a130c3b1864100ca060c01f8092862b0ed41d582b30a0e14340e584c90c0e18fc1ff8315031e31f462b80611ee21d042af86d91fe21d641248ce90bca2ffa18bcc87047e0a3463486010746181c31f83ff209e0dcc04c831597322ecc2b78f7083f7321c12d858d047e0ed41d581fb062a0c5c2628601056634141548ab6898b000464982890c0e340218bc62d190e141c2868443062e13140c784ce898b000464a8289098916361d186070e71133e30384e90abe134403290d8898b34443204317887e321c11f8315051a190c26286010c7e0ffc7b88d2b092233b218accab088610fc6568301994e1244267425b847e096c6348c5700c208fc87c828d190e000418086311e861c7438d86df0e921d0430082ff193d0c06643823f051a2d0c2c68a9e84b70a34000825b17322e545db8ba50ad60c5c3a98c2484b70a340008c8318ae096c2b585690aca323c5df8c9a84b731a418b87530b4e31f211fc67d047e) (ReplayFast.packedGroup 6 0x19ea216c741185a394c2368dba841f40ec30941e988da394a054c61300c208bc3438d5b015238a45df90911c9e36640f486c91d8a1d042ff8e528153184c3438d5b085a08bc054820f1c3609a40c180988d0f00a4309822f20821b2433dc4bb0c0a393a309ce490cf6184c83487508cf739242ce822f03c20814223843f0886356c7148e3f0c2600fc09d875100c61b246dd8ec51859184e72481e1040a36643098447087e110c6ad8e291c7e00e409d800f223e149c1ef84931d5d16ee2b585ba8c2715ac2ce822f208216ee3a285ba862330046dd420f841e184a156c6d10e224142107c59d00c241b436b8717041e0ab47a140a99c6608bc0548269062238fc336c4cd03e62a72054cde5045e02a2309c6871ba9183e3268e1a8c1b194470d45e58a36187c3b2872a88d70f8c23545e39522270c5548aa512da15de1d98f110c9115be1ad819882d30f0437e86ff1d721adc2a1816903590c261fc83088ab3139c3a645078a4a179222cc3bd08b113fe0d0907a89df00047e4430584ba0c1226ac5771f3d0a6e1d3829a864f0fe419344c583423b6a1dac23b17bd0dae299919c8613441c2b742fd99c6425217dc11b05f509fe2ad827e85d30d5481f42b386aa13ba152c00105f90a6e1da84fe84870fcc48941df8a322a820eec7030df643520edc51b155506663b8853c810b0f842f140139082066400983d31222217c0ed824307ee46b404285fb0ae1021670582a71b79004e0cc884103ba07640098911052e1af41f083df015621bc0ef8891010a1f920efc86f0156077c16383e90fd61e7c291835b10a5077e3f58859010b148c8bc8742802706644208895010a0e6c1f281d90b92076c00580130bba077c42c88510f160f0c28f8667059e1dec406870508020d14135835b0126131442341df83b6002c00981d9058e0b0c3cf87970f060f0c28f86670ef61c14200834504d6024c1ad84c50f1d02162e481df03ba0224150829b058e090c3cf83df01090a6e0ef81dd01120a84428808705360ee41ef87da8543196c8d8408587d21fac1e0819b0b92076c0ec865918be02143b78779068a1a34184888d10de0ba417586f505420a9473285fb1cc10a6e42c878b01620cca121c5c901123ba40ed8c57190e0aa42fd84d48333066444a8841010e0daa0ccc841053606641b387c8833306640d38242833315642a981db03ba15840ef87eb033e0f7c48881990566141c2fd8c86833306643f583df122217241fc83fd0c1e18341e188ba8c1f1ebc40087fb0fe615f428f88fb0dfd0a6e3078840803b002c009801d0032214c14d851d113d183e791824383b207748af82930736090a306c8330dfe22a445d8ebd0a3e47022b8ca7d0ae117e602e87411ca63f0c722429b8a42214a0ccc7a50536066444a42f5868e0b6417a429b859a0a6c1f188410bc7177448845d58a5e1a3c321429b8332076414d85a310820b3444a45a387c2183a14dd15f053606643c3429b83ba07641f085dd0535066600c85a3033202f22d1c67507ae14a43098d0286d70fd41b545719b5615761548db68aaf020411044db878e1b8a1c3c187070d13560ee81df18f631f41dc430987b20c221d8c36f0e910c260ef81d906120ec418344c583be07647ab447d8a360f0c1ad860d0e55112e28d91df080b3c3c64e43af85160a246c34303850e322a176c4db0c62194a15ec4010e061bec29f42718a5e138412dc51b0a79090e0ed81dd21d908de29485e2817b02f41fa884110be0b043d240bd810e02f2118c61f10dd06c629e8f11131902f60d8825b0016006400981dd03be0f5c05e83b8836308c43c882310362090c1ea83d104e208dc15e85590aa6076c2b081d9031e0dfc31582ed0f46127c7f18df285db154c2b0862b0016076400c8302848708dc15e81dd03be0ee40ec828918a108de0d881dd002600740ef824306f642ec1e887b3104e0ee40d087f102ba08da121c1b1046207740ef824308960ee2121c5530ac20f54202862b0f9a09c4121880906fe11f2138c00b003a0624094424383b6076437041b19082101c0d881d903b6090c11685590aa617020d8c2bd0aa615840ec83bb07a20f5445d81b10fa6203c291862b0f463b941768270836315848cb91670016076400c81b10fbe1354181c0c304e106c6437800b03b200640618271060602bc0d8427185160a246ce4231857a08c42ab809b07aa0f441d784c50aa6076c2b081d90c5609c440482891cdd13160ed81d90f9a1e8c1448d61047239921d7c553001600742b081d9075e3de431584c50f9a0a246fd44c583b239bc2628dda8aaf08c420644c585121ed2118c2bd03ba077c11883b90462101c0ec81db172e067c2a9800b003a1584628828910123ad41d78f790f9a18ac23ec7b51ba508c61e883d5080a480c118855d03b6076430482428463101423e81d903b608c223ec40524061e0a176c0ab0ef21a340d7427184e2168a15ec0891dd2155c1e882ed03b607740ec8df308fa208c2628df50bf20af41598846898b208c0ec81db1be6002c0ee801d045e0a1c15e8e031b12211c2fc84c488fb07640ed8df30aa607742b0862b08fa187c3e681e31bea17e415e82b310b111f60ed81d91c0e08bc6fb42ed87aa0f442a9856103b20bb43e9880f102e2024315861f08f90bb61ea83d10ae2002c00c91970186))))) (q (q (q (ReplayFast.packedGroup 6 0x471a017cb7b0dc6284a014c9a71eb6295a012c02f009639240128e29005211346ad843f1c6601a422480bb1c7d00be0258e49004a38a4014844d1ab610fc71984671ca600d4034802f1bf200dc36b86d90e9e1d6472d86071c9e170c8018d990d3e09647f08e08806f012c72480251c5200a42268d5b087e38cc0178df908ce112471f8037098237942fc90011c1100de0258e49004a38a4014843f1c662fb47048469062100be0278e1b00520094714804b1c9210fc71984491c7e11346ad841303a200dc02a8185031637946ea80f504960bac36486cf0d56041c0d384691b7600bc02b8d990cf200e404e80c480ab00a40128e290096392421f8e33089a356c03490d91b3200be0258e49004a38a4014843f1c66119c7298569005d013e0258e49004a38a4014844d1ab610fc71984671ca601a42248e3f0ad2063c86c8d99218237e4017c02f050e1b343728be90b3900ae2b681ca805300a46ad80251c52012c7248699005500d60258e490b16083a015c7470e2e1a4c0128e290052356c015804b1c92094c80580831ca636ec2398e33064a01542c78e3f08622fbc252816309d100a60128e29009639242b484130052382403380971c66163c03a8061009e204c7fe8dd5006a02a438b87472016394c34f85ab091e366411482271b76016c04f8431094a13a4890818f030a109c4de90750e26040454640a9804a38a403080291c12019c0278ffd1baa00d402585491c91013e03080291c12012c72482591bf2097470d864d1cae013c24a8dd480c3012c72480291c1238fc030825d0c19018671f806100ea012c72480970cda41bc30640758096392403a82471bf101d60148e0900ce012c7248025007a094403a8e1b081e0c1424f409780523824033804b1c92025c05480bb848e01d401e8df8815300a470480a9200237e2054c0970052382403380bb1ffa375460c8f3b17da13040548d99007216b470d9075211d02ee0148e0904b237e412e8e1b012e019c0258e49004a38a42338e531fea402c11f8dd48153012c7248c39041d025e71f80970052382412e8e1b0096194472440979c7e01840148e0917da019c79d9175012d01860258e49004a38a401c803d1b320c0c6fc40298096392411d80291c6601847da8dba80c3012c72480251c5215a40148e330ea607a2014c061005236ea030c0251c52012c724856900b219ea014c069005237e401e804b1c920094714856908e6394c3be900b00ba1d1c6f28f151dfa0184049404f809639240128e29055a092a025c6091cb500960128049009640e4724404b804a125c72b804b0c9638fa025c493004b036405d8df9009602a46dd80251c92013c2488e571fca098c3074075845a094403a413b805a0422027c0251c92036471f80bb1bf2013c207813a809f013c724413b8c96395a06ccd5b004a39246ea8027017637e406c8e4f027638cc25c80f1215a366209dc0a90b39036605d8df900963e1205dc0a91b7600947248dd50066091c05d80d90e8e3c343a8872f1b320a140228f9281b3356c72482470b76111c2cc40bb805238247248247007e02ec786874708d238cc09d8e1b04ba3f9205dc2470ea21cbc6cc82851f7502a67988df9005238240128e49048e375401980bb053e0aac72980d91c9e12ec78687470152356c0778174815300947248f671c3604ec719902d015104ee2c782ff088604ea0bac0251c923cc46fc82471baa00cc25d86d10d2e00a4704808303fa1d9c2278de51c66301c71f40d99e6237e40148e09004a39246ea803301760aac72985ab053e091c2bf90271b3203b43a886d10d2e10ac002803f044e3ca46ad827503fa0cc46f240bb8176356c07780d91c9e409c20d8d9881b3091c25d828905a502ee20d8d99007e00a47048ff12042160c0f3404f8c1a38fa012cdd5072636ec1178e33004a3824014842c804b40ec6ad80ef004e013c81c8425008a37e46cc8245050e027c01280d9053e306412f8e1b02ea30f436590b0804b027c01386a10d461a6c7868695017607940818024845f37548488d99088a3824798822f1bf111160148f311bf101d603a8e1a87270e4c216cdf9084b012c81c43939baa00a4704909108d23664719822f850e00cc7f98d5b048a03c402a857904be386c212817582ea05bc71f84931ba9079e0548e1a827738fc24880a98c9a395a030c17f1ba900a60148d5b00c238cc0548e29207639242b5822f08ce2efc7298e4f05520a242e186131b76300436b86d90e9e3c343728fef0ba212ec0f382d10a3e00cc1c940a98152184c6dd40a9806e018471980291ab601a411781e1040a01640548d990072119c72987410dae3c3425d8e4f0c0a392409d85091c7d02a602c80611c6608bc21690b4805302a4714802900c238cc222859c8cf71df410740a980a60184719822f0152392433d87411802394c2398dba8cf700a436b8f0d0ea212ec6cc90271c9d184e03085bb88d238ca2cec4691b75111615380611c6608bc22284bb1c9e16743028e488b3b08bc2c8844d0d223b142dd444580a610b63648ec50e82083a054c0611c6611a46dd822f21223664054820f88ce394a054c5971e91018611780610c2602a41078d5b088211147148e3f212236642ff8e530e821b5c786849120ba395a107c6130b3a0184117820f1c5200dc21686d71e1a) (q (ReplayFast.packedGroup 6 0xb2c541432585820b14538400da23600347824143817a093a009c5a11d9e442c08b84fb017e047400983a501f6050a181c0bf06050c761f983730fcd0c5e294863c85fb1b0c36286810de20c7217bc1ed1ef90b4e1fb8537044e3b020b0c367033103de892816105fa03dc11b42ad8dfa1cc43b7840104b6193c8ef42358ebe1b720d9c8ab036608d444b82ad0f4d0af627083671a8108d645582d3057a08d44028be71162106c0d081b3116e14740cd8419082a105c32d84d705ee412c764913d18ce140c27c847085a722f43d381b3116e147419242bd857a22dc0d987a7115615043e08332857b103c45b4235857a22dc29781b30a3a066c45e8659046a34e215ec8b70a5e06cc28e82bd062e0b4c29e839707221cc439991f31d721adc0d680fd084a139c3e58c551e9a059c438887d071e189c2c08896884b06cc45b851d062e31bc1694317916e137444d42bd836622dc28e82bd062e0b4c2748c6e862f22dc27084d70f7d0af645b852f036614742128317110e0f041f582bd069e0d6c43c901910d50c5e21288b70a5e135c18b81b30a3a0b4c1cb8391193a1cf4382889710fa45fc2134425916e14bc45884d7062e109443e4427a03221c2212c3d7209d107e30d8e66883722dc29688b088270db438a441188fe3aaa0d9c8b703661fb214ec437118506ce14e81b3081e3ac445e429d83660a74207c4e109ba1ef21ddc52f0a3614fa14ec1b32226225c0db83bb0232146c32c84d30832105c207819d0a5e0fac14e86f902561bf48ff8194881f06dc1cd840f22722012207c4d711610eae2938214874714d423c8527033e072476085eb01520eac80643958e7e14f21aec4e71b4d06ce0d988b685e708dc294901508d509de0928507046d06ce0d98519115506ce3f6835d117a06cc3f68419082e09dc1798805033a14bc8258413223631bc2498c6085e714d42a583f71e0a446c00681ca84ef225c3f682770f4e189c179427783661fb41ca838f09e613d4297887104ee2012179c46b0bba0b344214277877a0f8c88d9141039a03f443e88610cca45cc16c86fd0dfe1bd437491b904ee0bcc42181e10bba0a521cac35b10e106ce0d988b086bb22dc1ae8c1f10e10d7628d873b0e550b4e20c8417033a14bc82541b38fda0d7475881b30232444c169852d072a104c20b83a3110214e4396873310561c7c1ef911908b50e8e2968419082a096c1c787310e661c8c75e84af0c8a477a169d113023206cc1ca879b1142222c29383a305a6173c791883485a7104c20b82d323810e8e05580b303760f7c41a41b38f42229408c88b50a3214b42098417074614ec399871f08b602cc41d83df03650e8e45a85190a5a104c20b80ab081d0e5628d851f11410c5e20c8415062d0e4e1fe80cb038d0d763e5835d025e0e4c3e781310fc60fec831438f8832105c29e83950e620e441c786f887270d74098812f116e14b41d1841108362014098812b117a21f41c990308837104c20c84170cb2146c1e1904b072a317463581670926305a208c12b0fee21dc1fd905487270f8c88d83930185101628d84050e550e5620c841703320e541cb904a87470f547c4812f100a04ac1d19034881f14f43e0845a874707941c9c06f0826105470f84931c590d7645b852d082a106425887250e6a15020dac0830369083e1fd820e86af0f541fb820e83fb0f541fb81fc866b0fdc0099036840f081c19143338826105c058852108b50c96209841709510bde17b88b0862f04dc659841109610c460438514860b44ec0a384790cfd0c0e085814285ff0e3417442f790fa0bae31d809e85a71ddc390845e855b104c20b90110a42126214ec19d0832105c27b86c703850a361e18832851301ec1ae817c82f30d9c0bc90b90ca50a1e0f885bf04e909fe14782a484a340143138d3c849f09ec1ce82e1052a3b9c021801c8497092c74c84411d3d092e22684471d25091e2938083094105c61ab8170848b0b6c2d7423f9e22136a11dc1ed210108d620b84190ded08ce1de81031dc206a2118c3e30a5246fa117c34f06aa0d2c4c042299c1a384c21f8e0e844f0f8c5ed41b9803a04a405f81b8842b0f7c7c04037874a3baa005c00b006d083e00586ba801b002c00641fd801619f20f4c00b083d079e005842e83cb002c12741d98016175a0e8c00b04fd05d600585a8829f002c0a741438016050a08ec00b0539041e005858c8203002c2af40eb8016156a06cc00b0989035e00585468197002c28840c38016133a05ec00b098502ee005849a8153002c1d1409780160472042c00b0669020e00583168043002c146401d8016008200cc05d1fb1004e27c81ca80170074005801305922252005c08300160f8c29480850032340a041c00b183e158445d85530c56076411886d30025002e005801d810602f2005c097103622543f580a9010a210405d80c3010a007400540c383b2181c3ca400b8016076400c80c31b0d007605d8085001600641438289003a030c6ca401d8c0600741a291968177021400581d9003237ec00982870196366a054c1d90cee22ec6fd8013050e0a24199409f8c62009204bc083012e027c1f3887a813f02f444a409781ae1e92041c285002501d60f182f680c308cc11a8e65048239aa02aceb90c85013e0f88c90809736f40758d9a806f04747934035842a) (ReplayFast.packedGroup 6 0x1ec449e88cd12960bbc499406f818201bc1ef80c2875743c47cc40c1895e134c0678393128611e460f83ab014203043168780814324f44a580a1125913064a5847d125912be1ef84af00d6030a257c479118503061c9812b0182483447b41eb8c6a18cc0f540c1817e030224dcb29222e2d9222fc34d06b22c7a218ce851ad21104743424b849620f2060c0c1015110966bc88c287771de437d83ba88370ef48d5414b8e7a1c1466f414182960502199c0bf06650ff62ee8ee687270ff420d8f23183e109428c899506ce13841c982c707060e24586842d8bea1862212c3eb20a614bc1ef819f131e44b429e91f301a21cf4095870508f2149c0898bd11d5e06e466f898315de0d9c75b827b0a6610dc1c98b1f0656134220dd05307fa14bc1ef819f16b6146429f87311d72190c580827b1e46262c7a684e116823b64594836102262f441c9838901ae235220cc2e10541103e28d851916f50ff679180e314aa258c52e84e10a32150416382cf0e661cf451d8a251d7a1c141fe8c1f14850ff613d836707be067c1de83190e5645cc1f28a651492177430c84a1009e02ea1d1c1ed0b450e4e1ef85271d5e38747088677092a0d4e2ee846a868f0e9c5f88314819714d41fe8ec103960544065431f86a60c7a0a0c1410039038e1a383df01c6030a1a3cbd10745041e89c83a5028e31b408341d9864a105c0858947068e43840ec877f081d0d1e20b810b21c2042c4a38347064a105c02a80cd0725105e085867500a90e4e1c98a0e881f298429f87311d72190c5884393966a02444cd432580aa14a4085863d22a2251c57082c1162105960b28dd881b314dc84580d88217042c5bf411789de0ad2085c39316be251c2188055128e045c4a3840f064a01542ee83e1128e168c13d8ee70bea010c7bf82b7141e126c1fc810a864b076419282c7160e28d4058852a822f2dd428c83030efe298429f91e701a21cf40678b110e0a09ec2fa82b707f22d2c7df83bd059e2cd408b8aa487270e4c5af8431128d0e4e5af8393128d103e792845e8727266c270841b059e150479285f5154a1cc43bf8a610c323ae47a68b4a8667030400e4303a23604541818f04864b27744d580d123cd0bde3c6913683b3147428c8a0280ab01545c0413d87f2440a085cb7516960d3c38740558666251c085813d00aa0fd40ec8adf05962a8c1bf87e7081e282a0ecc9470666042c09e80552226133a02ac05515be0b0458740559622444c17b81d90efe146c02a42f7939e0b044ee41d9864a0fdc75a81d9098627720ecc2c115c104f65bf813d02160f4c19981d92212073420b41d9827a042c199894703b20d1c5308b11141e190c26082f70d850d1e27a81d9885a2c4209ec3332226042e4a3810b027a0d1c5af82cd139e28ac0ec8ade871f0f0c7698832868f042c09e838f128e2d7c167839314162a8c52f82210bea18641f58b3316920d1c3878b728727146c5308d3f084a1d0c507438f928e12bc16389dd161e28d40ecc523084d04f64a3813d08622d7a09ecb7f128e2d7c09e810b06660b3c552877f0936146c2fa867714c2045c29f851b07be1cc43998eb91d7a07148e080cf0b920ad45e88c91181a182a08bc3df04f6045c64b837d03da3fdc76f81d9060d04f64a38419027a042c19989470a0a0b1c1678b0f146a2a0c28d852f0a7e1ccc39e8ebd0e0a477c146861b068a0e4c1c745058216251c257cb5d15fa293c3218eb90e622d741dd8a4e8727045c2b9410b928e042c20d8f2508622b344fb83a916a904f655982c71599042e0e684ae80570ff413d83df09e600ac1c980cb023a1414760402b827a042c01544af8666251c20c84af058e3c8c55944af928e106425783328a070f1c0d744f98c863ae4398852f0db913de4a380c9096312c46cd44f587a63bba279c3df2399133e28d81cd0efe14fc39986b7141e32bc57044178efe146c20b84150a7d125e13d86010c0e343414a854d0401105e28d89ab23fa105a247c48f092d131628d853f1e1e43ea261cab322e22baa260c51b14c22cd4360864285ab1adc16a40558a7e44cc3988055145512e64b48fdd226d12c625880b30162273a258cad9015e280a257cf23159912a61f38b4a8943197473a449b87d629820d9c1b314d9000e0d98002893306cc33c449783661ca2247c1b30d050ca61fa83d304f60ca477844718a463152217c4551fd10cce21789470666073420d445f858e2c42227d155004910be199842f16fa0d5c4cb89471416148c1109163166510be21781cd066511166738636885f2e04199894713360d5c28d8b11141e13842a0918f166a0f3c39986b71d7a32bc3a1866715c202ac2e4902b085b0b14552433396fe266c5c08947066610b4530842f0efe10c413d851b0a7e479c1678731019e2a9475c88d5173e2d2a218c2cd15c110be1998b5e885b106c4a344278a56109607691e688372c441638b5e88330b348ec433386662dfa207c22122e22cca199c947066629844cd840f1701105e39589e4882b3bdc3994333928e266c5308b8116220ccc321440f8a5e103c552807b082a2d2c0968f4d06a21b1435984e102f5105628d82710e663af439584131669103e28d84e11d6e09c45a5873306e63af4395871516690cce75c83328723146c39f8270871f1cac57543338e6209c2192c3251566))) (q (q (ReplayFast.packedGroup 6 0x14e01282291a7636ac02980e2845303bc6a6805901c506e61148743035e0f1c59c4151862a079a039c26f1fce3ca200bc00b0806005c303860908f20dcc1bf83d300e6054423490dd1185054629a8bf1039605440f3834703de11a414b84c721b23012039c47907a60dcc1bf854b0372098c0398296837314cc40a8a4b1942003c0ae828d1186132c13784350c720a3c7f6415d9f66003c0ae40f98c8e3802071c59b01c6302c16840e394fa157200bc00b07a6067c201837906e60dfc04384790a4e2f4408980e31d5e3e040dc86090a660a7400b822b01f222241dc828f04dd12167848539052905768d1815c8903403c24690e888a701b40318272884f07bc136441184f6359c04a803d21310eae51285d515110a3678c8f910999089600790d88447146c28c899284173c6488890ef0446089465441cf8a1a12041dc41178a36146458540df8b7e46ba050c3c9078e27ea037c2d9020646da005c06f0142037c066800b16a613742a087330d6e27f45b292190e8503062928558801701bc05081cf01be32142fa81170bba002c6438ed90182139c0fc8e40822f09ec1ec9073052a20a4305800f03ee045a0e7c20b09ce002c050820b01be134c0378d5507b2033406082db228211ec29e873d0e0a0a340f6836f039e0c1a146c28d06ca171a146c8e910660a34267438f87b207b41b7902b207a017a105c0df1c82002c0fcc4dd1281037e91580a080e700e47c3405f87b232da00bc479098e01cc79f400b80de0e3c82980a11312129433b8c8508220a7c76c85f51caa002c27380171bce037c25f8e350a8a165402f85d30eb9037e299847901be134200bc3ab1f66057404980171aba03148d340df84f63cb41d281f8801717d472082cf1caa09ec29983d90416109c06f80e51052437c71a800b17c618142ca8dd71c56392c21e8ffe884f11a4105441180de0e3c05089890a1107e629983d9086a1184243848508220c3c0fc81d0871f028403781cd071e134c2a087330d6e141c8088393858e2c321c7c9890cee114c720433989c22652117c3e7149108a64d8864313c1086e26e8a008393147421341718a3614744fd40a182e224f40378171097a05c405084790a6601bc269896f0392177429283e10ce6189431081d1086a437c2638339025618d42148b4082e301bc0b88d55045e02841c785dd0a4a0f84339847b0c4a188429e81d10e7a1c1410d83930c6a45d427a421b9aaa11ec29e873d0e0a0f9c66f801f11ad05c603781710bba14941f086730c4a18840e880eb043609ec2d18ee722c2010c10b8f7f0569086e0b885250cd201bc050822f0a6617741f086730c4a188407581d1086a18242a087331d7a1adc3988eb90b1211e414284b709ce125424882290c6a13442d9812b0436150c47442298706030c7098dc91c1a0b3c1148ffe82e308bc03780a10cee3904273851f0a1217d430c81710712387225bce3b1c7238dc2e182c70b1615942f3852b0eae1d3c88b85d0845f028423c853300de134c11785dd0a4a0f8433986250c42074421a84c721be18d40958339096e130c47844b788f208bc2ee83e10a4a19cc312862103a210d42698533098e39ec075806f08a6168c773853905690ce628e8519243908be03780a1071e072626984790a660724229827b0bea0fe430c8f011e5a0ce20e4c06f0142134c22985f509ba0722105c27b050a0ad46de82b701da03bc1cd8d9b1aba003c34f900104c232446fd8e4b177e322c71541c98cee481c29984af041604ac70e90df070211a415a8dbd04ba4692050c08700de08bc25b81c908f219dc903852109ce3eb431680a1097b150439986b70a2112de1178f2508a6151a117c0871e4a11e403784bd039219dc90385050a420284273862d1f5907260d084790a661774292851508ca0724273814723a907265c98533045e12dc0e445058a821cf438285330cee1484273814721be11a45c985050cca337a25ec1a1010e11e429984d30a92177429283e10ce619a428a91d50c4218042308159028e131c73d87b10706030c70a8dfd1c2e383c2e182cf097915262698f250a6601bc33b8521028e437c2348b930cca114c26e893f1dae082c46e8ef3124d114e26e84528a8f137449a453980863dfa295cae920222752290d1410a3f0e0c0618e1c8a232d6c59484db13f90e3e23d920711ee238c496894b0a7e1ccc39e8705071d14269038507084e0b1c51d44f591ee0fac27a4507858e2782282c2c715dd13d646688e3022224b2277cb671402136c59644b7834214cc25b845508ca02a4760839b074e326414c44cf87822382261c52f0a7e10a439885ed125d130626084c3087e1692261ce2f089a354a260ce1f1c46111c6a844af94b210a45a1445396a60b1c58243ab801e01ac032804a872724bc49288ed04ef0fac66f411587be00741998115037508be1c180c31c21056e29787188187030c117827682a7056c0a9801c86a707b435e42ef81de353a13bc36706b625fa061c22f130a0d8458c406f872624f40378bd1128a0f7c1a980c309c206dc46640c384ee24b41ad83bd0a32030c23d88f707d60662061c277125a0d6c30d84790a52196c0cf85350a2a114c22a8021015210d45d484d1124618b41f486530ed2337a037cbd100de0eac63b406f80de0e4c0608b93183e24f426088f68183) (ReplayFast.packedGroup 6 0x56e15f898912e9000e3558002829b131487d85cf09e21172045c14d0116002c5f28922829b002c0458095857e025207dc3c10579022e045893c81d730a45694095858e245a045c00b0112002c66840899d662c02021c0f11a9d006e1018047008608da00bc19f2379002e005801700364382032c27b0115006e005801701d60fd413d83d3007a006c1ba814d1202128411580bd040217d478e401b8016005c075803d0bea006c78e403d811208a41d04017801603ec01e859f002d00f6299800b01f6139c0ad801706f60204032803d0129056e00580fb09ce11e41bf8d6301be005c702811f0c06017a06fc5331e32037c4614017802e002c07d8be708f6426c889894b125a238c0fc8af281f7002c0ad80fb01d616c484d80171296146c3d8862282b703ac8c9800a8287252c7be88e281d703ec0058081013207b41bc80eb0126019c304826c81c73af407140fb802e002c84d80fb119a23dc4a58391125903ee00b800b213614d40fe88cd129624b48c788e2807b00f4075c03b083a255a071d0e705a9037e78c920a80e7197c869403188ca03ca00bc00b002e4384018406d82ca37a2018c00b002e026c036837b0d6200c41e9840d07ee0e9c03981b7090101ce6de80ed01de366c6ae8c230306063c212406d802e002c1e9840d07e60fdc1f2809b006201b472a8cf11c160aa403980cf216e357411c81df02b6285a039cdbd01de02646ae406d8016005c1e9840d07ee0a141ff809b006239540398dbd045a39541248d5d01e2366c2348f971c6a01b47b88e0a80e708b415580ef1aba09a412e8e4b1c16162c36a8c2c80c3270c5558743154202c44e1403188da17fc00583d3002e01842058061002e002c039803108ce17f404d83d301be1082018c073001601841058be7006203ea039c061002e1ac400540618bfe01cc04c846700e6005c00583d30302026c11d8a4b0286082c1c285fd00c23dcc13f866b01c501867c380450496018454f40e387ee481c01883aa80e717fc00583d3002e10240c081cf001e02ac2f485330476119c23185fd21b2205403981f101d611fc28a85170a9605747e784c90c22134c33580e2839f002c00b809b14960f4c1318f8f0525060611d8463010e46f20a1c3d323a1022e10e814301160ee200bc017039e002c2f08180839f002c00b823b03020a3400dc3d3222a3bc4884827b07ea073c29985f500363cec68b84d1030e131a146c3d3222a442413d83f50bee001424b422b843e08aa100c27b07a612120c0c00b002e08ec29980870402060211dc089179a08a62e48ca084033bc413d83d306560ca4193832d1f9e11cc00d4181802e002c77883f507a617d400d81810822155c1c2418184ae181c648417f81ca07920a1c2e3043e050a0a8c2a5052503ce32d80f281f7077c1d540f38a4a3e52062c3ad01f60c52046c99514ba3adc5a3406b95562f2c4e14017801619d40058017018a01ac1e985570c0e182407980a7011a01b401840f387ee2f9c8a08385080d037e01e837b14fe08042a78efe818b005c00583d30a66031404c8be7209e082c33a86070c12180406f847509fa35e422a80f3011a37cc01e82010282153c2a68e9a81e70dec767919520b1037e61191f7052d0316299801700160f4c2a586750aae182404680311832082c1f98407066240747e7408d92f2076c29f87331d7a023488b8a870baa288a046ca790baa2862035cdeb17ce0262029c1130665005e00583d3002e101c1fb80530c0e182422980a680a7002c1e98017080e0e9c02981ed0c0e1af2029c0c509ce01ac062808d00160f4c00b84072202014c29983f3051a037c79f82290ec1031600583d3002e101c035910100a614cc1f983f70302031426980f2818b14cc032406b8016005c88080530a660f4c20383f307ee0e9c5258557051e181c285846108aa0a5446181ef09a603140db80f280a7002c1e98017080e0fdc029848d239601ac303815080a714cc00583d3002e101c1d2823b00a6050422a828f02fe43d4005801707a6101c1f9823b00a605041d3910d015610bc880812b07ee481c07184dd095d0a3e304860104e6485423a423b880e0fcc1fb8f5114961824300827302ba485403884fd22a5060604981ef00720a5c301842721020602115c6350681060678c8fce822f187c7b140f38a821cc43998eb91d7a03cc08b897d03023adc57b4229a30e3e7c2de823a80d32dec26d8b3880cb019403490de837314cc46184cb086a18cc0e841819472445c51840f38c86299488b8a4281c7150439887331d721adc0dc40538c12466200bc00b0806005c33a86070c12180426985410e66002c1bc837f00a611a423280e300c6098c86c829681c73af435b808701c632847ca85170a4e122c7bf84c103de13bc7be89e281c7021c5e682971f2a3cc428b8527098213bc5b48ed513c5014e26985410e6a1acc39b86a50e663af4005837906fe0d14029807704ba098c14b80ab21b203cc21b800f14fa13f481b811701fa05f44bd872b12ed014e005854b0a66021c1bc837306fe08b41e983ff050a292c65080e309fa11d422a805304ae060480f8f91213e00142a7842b098208a461a8d5101de36ba114cd4b01de36a20c0c15d030240da029ca4b045a0a1413781ef051e03141dc811305ca014a071c00b045a0ffc14284bf1e32)) (q (ReplayFast.packedGroup 6 0x274c20282cb1426178c1eb8675081227c431d86311b45018628c878d0839017e0a883f7122614640a181d909b214b429d87350d661ccc35b87310dda01a40d5820713e204c415980fd00be07f4030405f8bd20de4303805e840f1b8c76a838b071a0ba45a741ab8286076428c84d90a5a14ec39986b700d23af41e9836d08260b6c19882c500d60e3c0f68c470b920c1c30d80fd0cc606ac509406980d2284c20289e880d33b540344151828607641e9909b0a3214b4043815109b214b429d87350d661ccc75e83f32176101c178834506e604bc2f885e28287146404388e3128e192439986b71852245c47186490e661adc62a892d0e621bb484d83d311c6252c0a18ef701c607b4491834506da24241038932862b1364176c6750ee905f60be817b01fa04ac19a425384a63582172c4d9231505460a882e385d629220a8c51909b214f439986b70e1205d41a3842108160e2c1768151035d081e0988631040d0a4652a8b0102ea2d7a0c0c3a5179505d61f88708810f05b40438994811b0f9c5a34087830202340058087033e05b40ba8290810f0b8c0b6808711be002c16689cc810f05b4171808702d2073452e42e3811a002c0b68087126e2b2c4fa851d22521adc39981cd05ca29320b4c3c10a3a14bc1f581690a7a066417191f285cb14bc48c429196b629741f582e483fb01ec1a8817a829b1cc475c8f4d168e46cc1658aa0811b02340a6870d001605b456e894506720eac18a414d811a021c148816d132a021c04690c707a2002c0b68945065214bc56e9133141102360468535001605b456e8945029a0ce428d85410e661adc89481fd14110236005816d15ba25140a68a5d0672146c297808d0a8244cc3998a091d7a445c1e68a7b16610ca64d48091147906060e6808682db021c0e6816c80eb0d841e2807482db06040b68962830305b40c0800b131623341668974830305b40439151001614bc4cf84c512e905562f9815482db0ca4005816d030223dc51782cd14a90606043816d0e663af48a8800b07f905b60c0819f001605d40b6417387f23dba0b6c16d0302002c28c8c1f0e7a1c143998ebd02e6126a0b6c08722a20ccc0c087311d7214bc7a6800b02da0a265a784c5158d05b629384e10a321cd435987331d7a0c7485d903702da109407e828915550cce1999151010d0cce3998ebd001610320c0c18106531b7429783b08303002c39986b706521cf438287330d6e1cc475c800b0666150c0c0842f91c610ae16689d286670ccc39986b7001603aa213c2f31b350cce04391510a5e1ccc005842121760cca1d8c3b10a8108a6000806482e70fac18c852f04522af20b6c425167105a61e0817302d220cc35a816d0bd905ce75683c102d205cc41940eb81d627f2212d0fb0e562af2210c7310e663ae435b8f4d0655107662a8c291579102e39887331d721adc7a683b798aa2c7a0a8c0ab02a10b4e22880168553274c16088e281171d0c6148ae6810f021c586808b010e0aa41d5851b128a13ac00582d3067244bc4b443ab8a3a2822169ca5d05a62dea18ac5410e661adc8948a0885530aa404580870a66251419c84df03fa2972154c0870016251456e8a09067209ce90f9128836f0de4139414d8cea2dea06fc5190299021e043800b036e0eac39d83b6810f263c2058087011614cc00581b7062a0f548649141055233fc27d80de8817146420587b10baa0ec2205c00b036e14642a087331d7a102c2ea83fc881715043998ebd001606dc2064087811614cc0db84d3010e07f418ac5410e661adc005831505821c2a043c087081510364a590fb122d021e04583d50016067c29985271d5e340c0438455090d102e26985410e661adc0058519062a175419444038166268a18ac00b06290ff653290fb145d0aa67208dff0c020aa21dbcb1721f62ada1dac0e313c10ec62708962875713844be439187222992178c2f107231cac521434793e23adc4ad43339d7a1adc1998a1321f6274a199cc2901222af2198c5410e6625f44f0832d10b60f44577432d9d7a2c5c4f090fb222e2adc0718aee864f0a9c6d942f192c2290442d89ae85530aa471d41b7931e022c33a82f1036e022c33a800b064e0c520dbc08b0cea06dc178c52917ee1dcc81b41b7811619d428c918505e1008632d801708aa14940cf8073086a10dc01081b6865727c46148ac6865328bc61489b085e30bc44be432781360b04162897513a629dc048837915790c5647189170f624882179c73911c602e448b42f185da27842d8885b15dd0bb657b8eb714750b965bd8a5d0a5e080a171c167076d08ce1ac823284a30f7412841698a3a05a2029c3df00a501be1e3806e81430ef4050422f87d608ba16ac3e107f9076600581d885a309ec46a42bd87f20ec20a8cef104f60fd41d083d302a10aae1f5871a852711241da428f86aa0bb2146c03305e107a61ec81e884ff14c43ce426d87c21774339424b87820582124c3e907d628ea11cc3e91245080e28d82028457146c1e1819884530efc0b0420b87860f04503420387860586270816084030fa458641f18a3a0f040cc41cf92b630a44ba40b78a3a14644ed40ad8e86317c05b80ad0b96173424741b781060bca0c0c3c11d5a059c4194179883a186c07e817882eb14a41f18f051a06059605280f282bb05d401085fb08d5) (ReplayFast.packedGroup 6 0x82c0b48b750a5a01ec399873d0d6e3af43828e9518aa2dec52e8b3123822c245a382db01560584100828b015a2b7203bc04d0756013407f8111024a04445ad8a0900f61cd434586b30e663af435b87310dda13645bd888d1d9a03f430d8581168e04c4318835502f60c8c32a8077040a09042da81b71541049634e8b5a822301ec39986b71412315459840ff810e01345ba40f78206228a070c5f50611036e10b8b8e81170fec1ef81a104f6038203dc52d0d7d01ae1f382ff1f7d017e16d805e80c30b6c092891b21ca0dbc128405f9d7a1adc67d404d810e017c1ff806102162454398873d0dda1c14035804d06ce0b3456383e705fe45ca026c06b00be018404383ff0216245416787331d7a146413f804d00f6022c07b83db07f2067c1668a7702fa0af406d82810bb2169c22240f787b6067c1fe865b0a52340c062c28102e5022e02f8061010e0ffc0858519122a01ac03d82cf0e663af402682cd14ee109407b8ae680f701ac02f8cd100c101ae02f8061010e0ffc085804d00d601ec60f89150e7a1c1428c827f1e4a08bc18c8a4280f70ffc08589150e621bb428c83670cca13642968199058e0e341748af680d7017c030808707fe042c48a82cf0e663af428c827f009a01ac28c807b233e022c06285c923822aaa03dc42d144901ae0268c1f00be021c1ff810b0a3209fc48a873d0e0a01ac03d804c80d7290c124831880c3017c04380610a3203fc1ff810b126614b426c834d0a7a0664398838d0dda0ba2030c04d00be1464043806100d60f6c08889470a5a136429e87310e663ae475e832f11ee245c206865b19820a040be82c91211044603080fb922e0afc491406b810e017c02680610a32251c29684d90a7a1ccc39e8ebd0e0a01ac4918917081a0b2448480f7844e03ae10983e311aa0ad40aa828302b901ae1f482bf06322af2030cc1f128e146429684d90a7a1cc475c832f0e663af403588f7125a0ef4030894b018b1774045406180c2199a035c9470a3214b426c853d0e7a1c1449682390631013602f83ff0a32021c026810b122a1ccc39e86b70e0a404416789c3085601ac06289f101f615f44f083a3142501ae1ff810b122a1ccc35b90110a3209fc4d884d90a5a07344f0806b01ed0136471805f010e01344a385190a5a136429e87330d6e30a448b404d8a320134075852d11c6092c07fc3e7126503ee29684d90a7a1cc437683e901f60e341e082e913e103ee1f4816081d7283c25480fa818b117c062852d09b214f439986b701d60f9c1db89f081d714f439e8705063206641e089e8818b12a4075404d8222251c4c485190a5a136429e87311d720cbc03587331d7a0b6c02689b113c2284c27f83c30cce172440a404d8a3214b426c853d0e623ae4197806b0e660b6c1ec83ff009a06ac062905309fd031616d8b1702a22a22026c3c10a3214b426c853d0e661adc0d780ab0e623ae4197806b05b60f640bc804d015b0f6413d88b309fd01361ec85190a5a136429e87330e623ae4197806b0e7a1c141b1817907821adc0d780ab074210041cb83e51d5a03fc07e819b0e6a1a2c75e8b1710ba0cb48ef86671efa187422b81f7054a412c13e8477029e031402680ad0c5e16dc8eb417994ca3bdc51d406b8a7a1cd434586b305b60f641f482c300d6196c12589b113860fec66081ed06de05e4623406b85860fa40358203142501ae29e87330d6e0f641e08ead033203f41a2830703da01aa0d5c2db13622994512815186de2f2a088c519128e14b426c853d0e661adc49683b311c503de28c83e901d614b426c853d0e7a1c1418c824b13d103ae59a8111141d039e1d6839f061501e632d8ed903d2140482340659d7a0f0c8ef86670332186c2e483450b0e0be44dc40618b92022a02fc519010e017c08584d9227e24f429d87350d161acc39986b70e621bb4030806515a603ac1658a9b01ce03dc14f8151168204c43188355051e34940bd832323ae159c03c851282a30b6c1b790e481ef017c49e80650111039e02f806515a62ca449e8519010e042c26c913f0a760b2c54d87330d6e03ac03087350d660d8404481510bea039c5d4803501ed05460a88a5480cb0184043805f021624f44c485dd0a32136489f853b0e6a1a2c39986b70e623ae4288846b0c360a3c5a0806500f60a42030c08700be0184085406587be3b9c05f881504f60a541fc808b00ca295424e82b082fb0b6c1b78121029e2eb2030c4d90cee01820a1c90f1852236a070c08b0942176c05e80bb2125022e13d83fb07be067c7738295102a02fc03283b905620384127407b87be083a030c4e91c81017e0308c1f00bd018602f8087064a01840458315010e050c28c807a828714b431d809f0511022e030805f0a32307c4968361122e021c19284d90a5a0f5429e808b080a1cd44a5868b0cea3c145fb84091f4a3e9c30d89090cae078c12940d98cb614a48a280d922350186043805f064a050c0304151a1c60b920a1c519183e0c5c03d863b013e2d3c2028b1e80f71364296853d0e663af439a86b300f60c745488405155501ee03d836902fa05ec097839080c3021c02f80610649022e192806985d624ca030c3171296101460f892c80bf021c0a1805f01920bcc0308069141e274c29684c50596284c4e186750bd101a63c6869d011501860308a0f13d2)))) (q (q (ReplayFast.packedGroup 6 0x256a105c9b111ee44a451741f793d607dc55f420592be258487d895c82c301ac10180870efe14f403587310e663ae435b820b02c22654659832a82c3021c102816112a9082e4af894d18522572101c51d0a32254a0aacbfd09260c32098d16b0e6502de035897500d6265426280b680db01b4098407180e2128a080c4a50c763e3401240e382aa0f6c07182b1056e17bc18086290201038e1d680e3053507de1e5851d035907b617381cd02b7056c85d81ec83e3146c28e895883db01ac02681670026307c4b1895b0a3a135c1f891f3026e261a0eeccb31d721cc486a415b82ce013403582030026258c0ee815b133d07761e1851b0cb206741f4852d09ae112c64e822b225a47cc30d8733068a0d9415f82a301aa04d435b84a70d0206cc16b8f3712a2311c4a7416d8a3a3272026c1d902da01340ee817900a90776026816d0d3a07b4102806b03ba25ca0f6c16d183e283a0eec3a9133105b602681dd0026059c0f6869d02da002c28c85d5122e002c28c85d505520ea44a541ed8d3a002c0fb816da22605b20eec08702ce0774026800b222628244a2852f12d21b0c35b913715b907760098a5c809b07c40b380130416083c0268a61042e2b545c081ed03b9085e4c482bf15c10136026899a841f07c45af420b83e22dd2102c06b132107de5328a2f075226c20f8c08703e207f406081d9019219dc21341f183e207640b382bf15b907c604380c11f5607c40b381fd03ee1754102420789ba27ca102c00b11b624ec1d4890e83ef07dc4fa4201879e14bc5dd91f30a7a3c4407f41f78a5e002c49b84b9159507c6009816703ee076415f8a2e80bf07c41a2805e83fb2b5404341f78026059c00591e111dd07b626e8b6c83bb0fc4297822b057e0d14507805f15c105be28d851d135d059e0168aee80bf0f640ee825a805b017c016816702de444c0ec851b193a1ccc1bd83d1076905be009805f005a059c51d911302de27140f684dd155d07b61e7890b0a5e146c29e87330d6e1b8c558416f947614bc0b783a9226624720b7d113147614bc26289da82cf004c0168a3b02ce05bc26984d700be14bc1e183eb055a3ae42a1811f025607640ca837d146505be01683c30a5e0fac1568eb90a86071428d819d0cb2017c0b1853d0e661adc25380ff15aa27820b3c16709ba2be20b3c8490026017c0168a3b0a5e146c0b1853d0e661adc75e8ad513ae0f3c766861b02ce0f647338af107de47cc07f8bba82cf2ab41d48afa81ff015c07f81ac805b017c58b80c1203207da001c02d000502b609b80ac811304dc21440138112004c0b38b0117ce05ae85181f682cf022402f409f8aaa45ba044c16b0016059c04481d9214618ec04f8b1e82d705ac044892c82d705ac04481fd03da19d4064816f13d107b60fe816702d62f9c044805503da14b48998abc83fb05ac889816683db0b044e3416f9b3602c40578aba82d702240098b2882cf02240fe4145925a260c55e82f713d101b6036816f02d63712098cd491ad2059c6a240e383ea4822044c1310026419449e80890402076428e8c9d0e621ccc35b80e3153607b40a28b4083db18c410240e387b2069c1be81ed01c62d942ee82fb1f0d081637681a7063e0e3490c81ae828b0fec89e8371028908068328ad513f904c61008130840701ac4c5413180d604c2100c01300d6021c28e88cd132a262c4cd852d0a7e1ccc35b8ed50d3a02da0fec06b130507de31d802515ee18c45884161985225ca07dcb750c622d1a05bc06b133d0196035899480270194577801300ca248a009c06500262f940ec805f057202dc64e87330d6e27848088b0c803f44c4808401380ca2f940ec801f13c2004c02fc06b12f9007e26b83d917361ccc39e8705059e007c58b8a8915ee07b402f4065858e24b41638065131203ea032cc1f00c9025633b8e8c80cb0b1c4a58d5507d2025407d81d907b214b41618c9d09ae1ccc1158ebd069e477c20f8064812b0b1c4a583c31aaa0fa404a81d900160f6429688c904b608ac399834501c6058446041e994262b9c89b894a83bb038c39941d7833a04b417e81bf054e0a8c37741d589ce164a0dbc0251b9a191c6e741ab800a04a20bec5df0c4a11aa0bdc5250c4209b2092c525024905e633a859e821f0b84087906082bb2fac13a41518c76113c5a6401b87c614a487f801a82370b6c83f410d821a046c00e4003800604220a7c1d503ae1bd20a6c1f7003904c660f895a825f0e7c1408d02824b0f84339900522c1013e1f085df009d044613d83f9083103fe07a81b281ef2f4404190eb003902361a480f718a901ee31885e480ef146c8e0406b809a01dc035851b16f601ec07f8b5b010e2dd460f8b3103ba023203dc04d00ee01ac28d8b7b010e2dd426c84ed14ba04bc056807b168d02b61f78631170901ee5ba8061166211641768b5a80d7021c0268b7500ee01ec398873d1d721bb438280ad16b60cbc52e808d166201ac5a38945059e0b341638aa115ba2814586408d86320804046808b15ba0b344a240ad815a01dc33a804d062e2b740438b7500f614b407f8945029a297207fc675236902b603b804d010e2dd45bd8405183e2cc203bc04d075601345048087009a01dc05683c116ea01ec399873d0d6e1c147568c55161203f45988b471312189c56e824506de0b2455040ad9412) (q (ReplayFast.packedGroup 6 0x444c48b893d057e0142067c52d0fba2d9205ac51d0002245c56e8abd00f708fc29f40718a5a1f645734057880a252a028c1cd1245012e4a28235122d00b61798944804f009c29690a3019d009e18984a505d5000e26b8002803b18c44f84003869601ea000c01d00960b9c0008013004e000c0b7804d005a327439986b7057e01449078a4c80a30b9c0008013000626c4173806106f60f44000804d0026009c001816f193a1ccc776818114c9012e17380010026000c517402785ce0004009800300c2406402684a505c5000e1738001009a135c001401d95aa0182001c06115aa000c28e851b004e284a001c06115aa0b9c000804d0a5a14f439986b7005a0fc48f981350e622eec06a80d30096009c030816300a20afc4fe8971003a3d044c6888f000501461f882e700c2058c4e98971003a06b40d788370005012e1738001009a135c17380612226009c000804d094a012c28d851d213a0142025c2e70002013401683f123e604ac03083d12226009c25281630096399c12690450af5012e1f891f3026e137c49880710f260802013c2e70002013402584d7004d012e173806115aa1a7480c8001005a0134252851d00960afc0ee89c8804f0b9c0308ad50d3a4064000802d07e2013429684a502c62eec29e91f301a61cc439981371d721adc02b82bf13d607dc4c680b5004d015e0308ad52032015c4e440cf81ae2b1a038c3f123e6137c09b88d880af0b9c000804d005a0fc428e91f3026e2b1a014c4d7005100060388001039a015c056c2cd11ed01c60008061039a442452a405780020302028c9ef03ba2832025c9eb03ba27da013c1c50386015c07a81090d4e126443a81371109007675c8659033a07140a780fe80030074025832521aa01441f5801d00960c94030811f004e00041be80710a5e1cc43998eb91d7a32cc0e280cf0c76120c07183a518ca186c8ef8ac5059a24c2028c01d00960c94030811f004e0004889807100a2039c276851b167e050c05640e7993a0c92028c01d00960c94030811f004e000488987311d7232cc5a0404b83fa00760389207003a14bc29f401d803a1ccc75e86b700e207a487d8945226e282200ec07102aa14bc29f802700c20df4038852f0e623ae4025805500a20b6c1fc82130d0a052419d8615003a04ac1408105038101466598ac6809701c401382e700c2058c0258ae7158e1ccc35b87311d7214bc1f781c3038a20fc4e98057026606ca000c3db06fa0144000904880e3189c030811f004e0df40938bbd1e6a039c1d282df05ba07d403840d7926644cc4f840718176035c15b405186fa0f6c16d8685018a0524090801c80970fe410984aa805314bc29e8733033a19641e784a70401009e03080270052196c1ee804b023e401431390b3061a47ac187818f074a0b7424f9085007e035a025c2db06e201c2014cc1f0052014402584dd127d012e030811f00960144014854706f6134c79e861b039a043408d852f1aaa058208dc8f50236233a014cc1f0051050e26b83248053018408f805109a6012c08680290a5e050c1bd8f3d0c3605c4899821a82e3146c0b0cf1b0799050e33b80c90f0a081a014c10d00c2047c02884d3009607340a1837b1e7a186c26e80288287269452983a914990436028804b021a050a0aac51b0a3a27420a1c4dd1591014660f8051009607340aa810d1aaa14bc29e87330d6e050a0aac8f5119e239c08dc3a911e5014660f804b039a0144086d10900c103060e68a2e80a305c4060852f00a20434262913513e90436297853d0e661adc4e58ed51595030651389a5224e44d2038c08103fd01464fd913515a1012e60f804b00a2234416488d280a329bc48388f90752240a025c05107fe0734064804b0cee366a028c1c9059e0b344d9404b880647c4514402780c2009c0608c1f021a134c030807106f60d14028852f023e064c095811b0a8e05c4030811f032604ac33b80c90096033c908411ba3f20aaa028c061039a0144038410d804e0184038837b06b9009e030807106f60734085802709ae018415c837b021614b41b8834500a2043408d815523d9046e08d8cb30d8a1c94259410d8a5a04344dd88fe80a30dec50a402785ce0184038837b02160dc414f86770c76357401284d702c639041c3818d1bce375c07a8051095a009c71a8f3b1c160c6c2cd9089042105561f78137015a13b48f9411b859e0b24486410d8a5a077c1f591f3033204dc1df8a68819b19d48b2408185b60524062810c80e3018476584d3039a1c5408d807101020332038c0610cee357470e8a4502aa06440958161047a095470580711c9505860ed91f307de2a520aac11f00c1046e38a80612032046a062c1a50189046e030811b05b60fe426981cd0cee357470e811f09ce05540c8877f14ea38ac0958e3508822a0429e87311d72058411e82551c16392c10f914d0b810556248815482c3287c2a18a968287050c49b41018cde181c339406185ce056c03081010826414c01e8ed8820301840ec806b020101864c7808703da1dfc03582e702c20184111853d0e663af4102820f183e01ac0f8406182c201840e7416183da307c0b041cf810e07b43bf806b040614f439986b7039e26520f8c1f1133e262c3e3895b07d60802107c22306da0b6c1e8852f0a7a1ccc75e899f12ea0f345e5861b1e6e) (ReplayFast.packedGroup 6 0x87c11480bd052901a60448b40806f1904294827b07be067c1fc80b509420a8408a80bb043a039401b4065802624b447b817303ba24ca025c087119900a62ee826d04f618648b0402786c23d12009c06b004e1294009802902d625f2013c01300520764013897c802701ac009401d8222006a009c0290026012c00e804d80e2002c4ad8995119a041c03d401d80360764038800b0052013485180290036076400580130c7632740128733003a1adc1e386e301f5013685180688097012c014801300161014192404b8052021c46682c70a6e012c1fb90c901b2072c06e899f023a13cc00d404b96ca262c181801a8053012c0148a3a809700a4025804d015a26c402fc9630122290a026c05f009600a44d880290036076428d866109ae101464e804d1486034c399405f803600a447b8a65058e426c52a404b8052012c03589628097012c0149113058e2952025c8f700530484025801b03b2047c014801b03b2012c3218eb90e6213e43e88b7a8053006c0ec804b0052059c20289208053017c02583f1003607640b1894b0052238a02fc04b00be047c06a405f81aa017c00d8001009601943218eb90e62006c00080c5130609c459c40c58036039c0ba851b05822b9a032c04b00ae031202fc05f2226033427c8064819b02b4025806b0211017e02580cd00be0482066c4f9058e2d6a02fc3df129624f4086844b03ba186c73389328097033402f804b03b2049c098404b8262426c00d804a8263248c4f081c91601049e33a800b09ed017e02f801b0241017e06681d9213626241f8805f0c863ae439882c702da27f202fc8e3127a017c49640d580160c92066c0d50242006c88981d9019a059c5868b010a32037a06ac0d50c863ae437e84f90242006c8898989166209dc5ad40d58242006c88981d91312251449e892d0a320352090c06b132a25f427c88cc823f2c5c20281668237005c19241199df2256a086c4051259031608688c481030f641b880c501020b6c82481490299021e791801a8017021c005801a822310140ec410f83b2006a084c109118900a6202851b00510436475892b0a3605d2084c4051195025e8c886b1074e025a083c52d133504168a0805481ff09e479540eb89420212073c405133d012e035899509ae256c025897481c70fac06fc3bd01fd03561de83e901fd017e1e3851d01fd0136521805f0a5a0132069c37b1fbd017e52a8a651486092402f40cf8bba0492040c3710101023e29a808e819b0fac07140b987ae033205ac1a3022102ce0b38aec815b0b9c0ad404d85ce0132035c16300d5025e1f091a8811f139c182401b811e006c8898027145e14bc059408f816a14bc04b808f22662502047c0b5012e0004047852f2266147449684dd0d123b92047c0b50a5e025c899808f01a6252a047c0b50a5e025c899894b016a14bc04b91330a3a006c013800107ae19d4292866f0c361374025808f0a7a240c0678734812f025c28d80b50a5e006c88980010a7e1ccc75e872b13d1025e00d9113004e02b446e8a0113fe146404b40ad8036444c05680d3142502b600d9113015a238416589c0815b006c8898001017202b416589b6815b02e4292801b07ae19d4337861b222602d426e854122a21cc439a8eb90d16190c05689b48173006c000911311ae23440f183d70cea441205ac02714b20004013801b2226290c05c80d302de02d453240d3a376006a05cc4dd0002009c00d91131486034c0b780b8816b1cac05a877881a7006c889802700020f5c33a90bf019247bc6cf81e3134223944bc9132816b006c889802702de1a3437d80b50a7d033e34580ac8173290c5328a250c3e1cac2dc835f217902d6275820a816702d44e940ad86be287204bc9a722a217544ec408f91d6012c49440518a5e04c429e404b8a5e146405c81b08037006c0288ad28037012c00081190036134c047852f019e146404b80b30a7e1ccc38f84d7015a042a067c05116b5023e00d8051004e25ba00dc04b023200040478519012e02cc2a087330e3e006c27380ad9f3231dc0fd842305a6116a00dc08f0a32025c05685d50166037c028804b0002042c0ee801b019e2c9a00dc01b16822c0406982cb1535034e08c823706ee084c0758fbb04d502b60138051011e025c02580b301be3ac4529409780a224f2047c04b0002009c0288eb11f5629345918b590a5e0e52028c0d3011e14bc28c8051015a025a069c0ad15b9023e04780ad815a14bc06a8519059a000407383bf07d6034a073c2cd1259035606a804b004e00040738a5d0a5e3e6463b8f9d020a0b3423e8928820b0efc597835b1f8a0aaa07fc52d0209035616680010216035407f89450a323272082c4d70add03fe39e870507d6337c49640e79d62012a071c3f1160102b601380ac81af04fc087404b804e000402580d70a3a038c513890f15962ae4297807a81c7009c02580d714aa14bc899893c81af27f4025c42f0096072401382cd145d0146028853e80970354217852f0095035601388f681a707e42b7409780022af2047c027145d01c628e8519141101461f5814a804f009c028911317ce03244a3841709610146013810b09ce11e40a3829d000244ec06e80972282064c0ca8107011e0e02013c0271d620004207805100e22af2028c0271d62014488981cd00260b340674051804e))) (q (q (ReplayFast.packedGroup 6 0x1f46b48099045a406c73b806704c2091c5df860a810f021c30f809681c701bc1ab80f9011e05641c1809d229d020629a81a1062101be8a08069011e041c0718147010211c435c86eb0c3e01ba0a3c08f020e0204071918f02610206040808c826f02cc163810882430e4c086408181f2020401740e381f200ba040c13700d2051c8a08089039a038a03bc07705820202071c01d01920f1c37186b50162066c8c281210142038c5e180fe828f04dc009909b011104de0478107003a07348a0866500d20d6438740b5829204dc0a382c3016905361f591808273040c783813882970bcc0578a0882730b6408191a0813b02740834135802603e41ad802e81f3007c00e409d86ce004a019c033013a37bc0a5864b1bed03a62218060813b1124074403381ea00cc146809c81d31c1c3938134813b0a4c04e80f91c4d02762c8805d03a605343648ec50d5a12641068139013a0a7c0de80e91f3615c20a6c2930976052c71282091c55052e2c18bb081f303e436484bb0ea239348138d9681f3164402e81d31d8a1ab424c820d180204e404e829f1b7206f40744019804a052c07c802500ba0c6c00c86db0d5e401c0db414b9b9a37fc07a805d06361d6c00c4001800246320a4c0011509051e000891e828b000451b414380022c4a09fc00116ed04de0008938826b0004272413380022bd2098c00113d904ae0008b1c824f00045a2412180022cf208fc001135904760008a5a823300045234115800228fa088c00114a1043e0008b60821b00045ab410980022c92083c001133904160008ac281f7000457140e7800228b2072c00115b5038e0008ace81bf00044b540dd80022a3a06cc001144103560008a9281a7000454c40cd80022a9a062c00113f102f600089e68177000455440b7800226fa05ac001120902b600089de8143000457f409780022dba046c00116f102260008b82810f0004595408180022c0a03bc00115ad010e0218d8a80e300040a8406b8002298a00ac1f3002a0092034c00114210196134838080c300045b8405f800229ca02bd21700ab000455a405180022b3c88e8938809b444c026404f80022d32025c01300960072026c01d00263c8c025c2cd007b0004572403780022cf41908a50805f000459b401f8002088200ec0011291006e0009156802700045b1400b80022c52001c67502f2025a000c013039a000c030810f002600041ec801b00163bdc399801d1735002e00d800300c2004c000827b2212002c47189b113fa0eec03b85c906a60b3c4e1401b803614740018061021e14b40099109005e297447b801f14a900be0018001007a006c28e8003000201840099109021e09ec1ec82e720a6019476c81c900d1006e0018061021e00040058013142626c400d81dd13e1006e32d80b50101000e017801b0006002c0a2402f805e00dc00991510036000c4c1804b1671006e026801300364544017800316720074028404d805e004c00d8003125a2ca40e48f251485012e0ec84d900a100de0058003002624b44f48b2903920734521402f801627a4001c02f131e000a017c01d000500ae31280ba803b135c0874003806e0074001802b009e1474009899f169e023475b812b17522992015c02b0007000c0878b9b0e661adc1e3801b0016012c028802f1295012e001810f17361cf4382840516ca106c5a74003821e002c4f880031425007601b801d009a012a028c01303b20f4c20a8b9a809b0134027c05703b2463c466917112e9013600983c70a3a267c2bb810300aa01448e18a648097007401b802b8016284c00591170ef21bec08c401d803a00dc025804d009e015c0ec8055005645040e4805e80af15dc073404f919a24f402785770209013601b804d0096043c5cd87330d6e043c00580a1080a00ba026c057021d012e0058a1313fa04442174037806e012c026885b0a3a23341398974809f23340b488f6809b002c0ec85770099012e01b8013003614740878b9b0e661adc28180ab05a900de005803700d6256a01bc00b0036012c39e80370e0a27c420d909b13f9012e087852d001601c429e4037806e006c00588e30016004c16789c3009e18640bd80ba806f004c00d800b0bc227f2015c00b13fa24f4569913500260734893401d8026178400d400b80d600740058963039a004a005c52f003a004c0058995064a146429f87311d7232cc4c3802b012202da015c01d0096002c19289950a3214bc29f87311d7232cc4c3801307c600ac4ba82cd131619d420482cb12d900ae1f18529033e085405f817d00f5007601b8013003600ac52e8037021e14b4009801b005609ec02585190a7e1ccc75e911314aa021c53280770b9200745218353059e2892043c0370026006c015810f0a3214b4025853f2226295439e870507be067c29485a304da0b542c280bf059e01ec5128a490746106c52140378096021c28c801b021e004c207817d006e07745a34037806e006a043c013003609ec0878087017a02440568089169e2c7c1e183bb0cce17241678353152902b6056808681230f7c0cf8090817b021c08780e303ba004c0cf801b07be0b5405f85a30a5209b42c2807b163e0e8c1678a9480f709ec1fc84a1017601ea056c3eb01be043a043c01b07be067c0098087012319042fa807a810f043c889806880f709ec1fc84a11e02) (ReplayFast.packedGroup 6 0x9402f402781f20134037805104f6033c0448027059e02dc06c814d01b9009e028827b019e013404e402584f60b441f085dd03cd003e273800e803303ec160814301720222007c00f00320dd40384019804e003c04d80f9006201c482783f3073a0cf419f8bed030a0064304815d0049009e038800f209e3bec1eb809b01f200c404b808f0c12181c0138e19010639342498ff117d60ebc6e98bf51bed009e017861f0111009606d80cc801f032403780d501f20134116807902c604d40218377030e0634000800f1a8e350c07a80251aa602b46ab80451a9a01742c884e70216009c2918037058e08bc10686d70d52460409d8852806f00dc084404589ce2fb2012c1871a8e06346a180f506ee000433080f9045a058c0128d570156354403082571a96124402240619aae02ac6a88f3104dd009607a822d04be09946a68d4b0eda009426a8045851a3562007c0d500f201bc02680c9026a010c07880ef001e011412f82650c0a17fc14b850f201e15c400540458196018406d80451efd01866d880bd1b69003e077804d00f202b42348a4b1b6a01846d78ff10a9a139c007843a815b035403c80c9026a010c12f84690bfe15c415a800a80870a1c6a7804301de36b47f88e0d015a45a2066cd511aae02ac6a940c981aa01e402b84e7026a03e403883770426452c021826b0b7e462205ac0c9005a292c69b8469019618246cd40839c4e38c40558e4680f3037c0c7806f016a014413d804d09ce042c06780f900a202d403c82cf01b2033406e814d016d01e609a80f90212034c01b810f0c3e01e41fc8e191c2610440418fb881bf139c09a818f031637240c28ddd01ea058c08580e5004a12b406f8bed068201c2072c22d0686383c0728e1304ce37b41468e5f1c3103960558e0d092238641468f311bd9037e0c781351c1d01be06f80311e460394037810a81cb1294851807081bf073401e82c1001502760628089013a043206dc0db1c4602b471740db817a018470f40cb9b1e02f46c9407f80fe01f406f406b86ae01aa04fc0cb1c5e38dc04f8e228197036c07480cb1c3d036e71680ab1c41035600982cf01750186226806081971124030407f80fe0182060c4e300c102f62238060815b110403040ab887e018204fc43d00c101e62dc8060805301e40144095a022027a043c27b025d016602c8086810b0fb40eb4081802206aa00ac0150ac501f603e806080ef0fcc0398913231e0222039c01f005d01968798fd28037006c04a4055843e03aa010c17d17a2149c0cf8325023611e401080730a6611540a984d103d603da004c0090c2d00ce31f8cd88063444c6b18002804f02f40988321023d000e034801d003e00bc0008ee50ef21a3476a808c8003009c0838089003a000400c8003003a022400080190bba02d413d8124803300f416580ba8003022400e802700023ac403880190062003c00480330bba0f842fa85a304f6095c0f382b480670dfc75883450242020400982c70e1e02b2018c5dd07c208ec14c829704fa07bc131814106d6292a00cc23b00e212941bf837d1d6208b40648055005a17d401a8031031e060c0c4806504c609746c88d851b06364c6c48033003100c60388031149500060008089003a440409a8eb100be0f842ee80771b16010c14c80ed1eca36b203bc071026a3ac402f807718b2003c7cb8dad01de353c0b2919480ef17d42d182d503de3dfc15a8dad04b20bba02fc0c9005a362a000c01d0112013403b806900be000409a870f011901de044801300bf0f5c7774027803a0224013810100be01dc00982cf058e03040428119026602ac06a40c1803e045409b80dd015703042d1408587ce17741f080ab03c2021408f80b7015a03060f780cb00e102ae1f385dd0b460a5c05680ab0465021616c8349078e0e648b6813880ef015400982cd0181017e02f8075807a0b34009405f8a5209b430d805f02220464117911b003e03f408a82f51dba0c6202fc06d00e1014602f8050805b1ce401680e4804f03cc044869d2136009c080807506ae01a203ac01d22a2048a013c101003a0f5c0cd81a70192009c0738115023204748f883cb09b6431c5e186b501fe0512013c01d028e04ac09384db0d721bac3598103020a052c30d807501aa14943108671010a009c06d807682970f5c87e4147807a00bc1e581a7005a0f5c16c8349020606a435c86eb2305048e07382c102890406091808922a20074080812d009d040602783ef0202051c0df410186aa04043624123824603e409a8163066d051e00e80d10015048e079804f026a004c00e801f005e0ef409683ef0802007438081018d66349403040f38cea0222071c0b1109d02a610983f921ee0e7c876409f803e136c084409d879e007c37191770211025e2a78550811f027c7fc402d850a052c01640878b2e406a041c3d907c2027a040c01307d2002a036c06f034211e4293806d07c603cc22a80810246020c054829d092a0402040c06f223601b6037852708f2023c083835701f2020422a8087086e11bc0418b9301c60e0c0e3867700da0e6c86c81ba810f01bc1ab867700de0d5c07c808f08f2149c00e808108ca2e4c1c1846308aa041c04e8535094a3a1c7448dc10b2a016c219871d0dbe021c04f9187098e1344248815700c210c486c80ed1b41021e7448e8b010e)) (q (ReplayFast.packedGroup 5 0x7c09a800d071200f2006c00f003e041c09a801300fa353c1c1800d0cee3572006c0090002003400a40138036004c525401b801e00aa009c04b001e007c09a8d4f07060c4c69d800900a60b4410c80131a9a0a9c0214009801e007c0838031004600a4016801b0012292a00dc02d001e007c0118107000200c400d8389005204a41c191cb0bea186405a402d801e041c018801f00460194014c07d1a863d846d280ed044a360a011c00f020e01a400f801b071200a40118005045a00c403e8d4304c609a486c803f1b8e373c6c18dcb0ad6038c85a4029804608b4020803b0092011c03e8d371aa2352c05880af0aea213c157401b801e041c01881351b92006c01d807d1a9d006e007801f026a041c0188dc9010201f43734001801e007c09a802900020e0c330806d003500ae03e8106804f0f8c0898f050a52340c88f80a50cc2000432d804d002a005c0af4015802a3c1429483e3033e089c681805701460a7c2fa83f9004e015415d40159e0a446c29483e30cb609b47c58625092a18842448053004207440dc8439002a397c04f4025803a0064012800b003a00ac16280ba8057004c015831d006d00ae07c802f004a002c00083c90cb2041c02782d906920212009c025003a002c1638012804b007408380f900fa17d4012806900e600c40168035008a00ac6a180b50012186469b8001018602c40bb812d024d00ae00e8107006201a47e990d90056360a022c01d020e01cc034918f01520002016c01d020e009401880f900e601a403e80991a86002469b802d01620b548c7813e804b0144012805d043a17d4022405d8bea05fc15a4051804a0fd42fa80f90fce0e1401a804587ea149c0f28087056d009607c80450002030c3308024808b149c04385f5003a024409e80508087051409980298052428c1ab803780d2007403b8106805702c40464029803a01d400e8013006e010c07c802f011601a48c780890a4a09b40bd83e1005600a2021c01d0032041a01ec01d013201fc6a7403180d2040c0394027804e002c330800107f217d4118402788d60f8c29480f90cb619840cf8f230c7a000478280bf020e009c05981450142116401040278b46161403d40258706453a00cc00f2226000c012800f07e63bb4480824306ea00c400c806922e200ba012c00f006200f2007c06f004a01340a4800f01fa009c00180a1009a0314088837703aa042c66286c30d6e02540864027804a00da007c06f001e009402b80f9026e05240138037858e002a013c04d0222031405080d1022e043c00083e10bba065c1bb8135014e36b2012c04d000604d4026800f01ae009c0cb8377229e) (ReplayFast.packedGroup 3 0x3a0064002810700d2000403b8003000b00940358001801a00240008005000e00e40da40058002003400780928003000406a800d00260974007801f0706041c008800500c603842e284e91bfe0c9c005400181aa0034009825d001e007c1c18009094a000433b90531c16005c22a80150022001403180e11b7a0a9c0054015836a00e402980c68003003c00f801307060024000865b0042009a009c13500660354116800d0012003c08380c11c2213a42528527033e046c25a845508c611947078e171b5a165402d84330e3a1b7c02c8dfd00ce43640da400d801e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26541 : (runProg 6 (evenMask 217) (s26541,get4 s26541 0) p26541).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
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
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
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
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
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
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h16 h24 h60 h63 h64 h80 h88 h103 h104 h106 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u120 (R u104 (R u103 Z2059 103) 104) 120)
  have u100 := (R u120 (R u104 (R u103 Z2062 103) 104) 120)
  have u112 := (R u120 (R u104 (R u103 Z2064 103) 104) 120)
  have u72 := (R u120 (R u104 (R u103 Z2066 103) 104) 120)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s26541 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4246,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z933,(R Z5155 u100 100),Z933,Z933⟩,⟨(R (R Z1629 u16 16) u64 64),Z6134,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u120 (R u104 Z2874 104) 120),(R (R Z7417 u16 16) u80 80),(R u120 (R u104 Z2874 104) 120),(R u120 (R u104 Z2874 104) 120)⟩⟩,⟨⟨Z161,(R Z4519 u102 102),Z161,Z161⟩,⟨(R u93 Z1082 93),(R Z5331 u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2122 109),(R (R Z6340 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3323,Z7630,Z3323,Z3323⟩⟩,⟨⟨Z465,(R (R Z4789 u72 72) u100 100),Z465,Z465⟩,⟨Z1348,(R (R Z5541 u63 63) u127 127),Z1348,Z1348⟩,⟨(R u109 Z2317 109),Z6584,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3616⟩,⟨⟨Z594,Z4980,Z594,Z594⟩,⟨(R Z1461 u124 124),(R (R Z5862 u63 63) u127 127),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u113 Z2555 113),Z6894,(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R Z3980 u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4316,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z981,(R Z5203 u112 112),Z981,Z981⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6196,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u106 Z2978 106),(R (R Z7446 u16 16) u80 80),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4603 u102 102) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1149 24),(R (R (R Z5389 u63 63) u102 102) u127 127),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u106 Z2187 106),Z6394,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3384,Z7794,Z3384,Z3384⟩⟩,⟨⟨Z502,(R Z4824 u72 72),Z502,Z502⟩,⟨Z1383,(R Z5598 u100 100),Z1383,Z1383⟩,⟨(R u45 Z2338 45),Z6668,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3675⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5057,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1487 93),Z5992,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2603 113),(R Z6991 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R Z4043 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4366 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z999,Z5245,Z999,Z999⟩,⟨Z1822,Z6258,Z1822,Z1822⟩,⟨(R Z3051 u127 127),(R (R (R Z7473 u16 16) u64 64) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z290,(R Z4733 u72 72),Z290,Z290⟩,⟨(R u24 Z1204 24),(R Z5445 u102 102),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2224,Z6494,Z2224,Z2224⟩,Z3460⟩,⟨⟨Z542,(R (R (R (R Z4867 u63 63) u72 72) u100 100) u127 127),Z542,Z542⟩,⟨Z1410,(R (R Z5662 u63 63) u127 127),Z1410,Z1410⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6742,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3773⟩,⟨⟨(R Z746 u16 16),Z5086,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1503 29),(R (R Z6042 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2678 u100 100) u124 124),(R Z7127 u64 64),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩,(R Z4104 u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4419 u63 63) u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1025,(R (R Z5302 u63 63) u127 127),Z1025,Z1025⟩,⟨(R u104 (R u103 Z2004 103) 104),(R (R Z6311 u16 16) u80 80),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z3158,Z7497,Z3158,Z3158⟩⟩,⟨⟨Z343,(R Z4766 u72 72),Z343,Z343⟩,⟨(R u93 Z1292 93),(R (R Z5498 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u60 Z2261 60),Z6544,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3545⟩,⟨⟨Z562,Z4935,Z562,Z562⟩,⟨(R u60 Z1429 60),(R Z5745 u112 112),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u113 Z2519 113),(R Z6805 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3830⟩,⟨⟨Z883,(R (R Z5114 u63 63) u127 127),Z883,Z883⟩,⟨(R u93 Z1535 93),Z6084,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2785 u102 102),(R (R Z7300 u16 16) u80 80),(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4254,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z957,(R (R (R Z5164 u63 63) u102 102) u127 127),Z957,Z957⟩,⟨(R Z1654 u88 88),Z6148,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u120 (R u104 Z2883 104) 120),(R (R Z7421 u16 16) u80 80),(R u120 (R u104 Z2883 104) 120),(R u120 (R u104 Z2883 104) 120)⟩⟩,⟨⟨Z166,(R Z4534 u112 112),Z166,Z166⟩,⟨(R u24 Z1108 24),(R (R Z5339 u63 63) u127 127),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u106 Z2172 106),Z6350,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3331,(R Z7729 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R Z483 u42 42),(R (R (R Z4798 u63 63) u72 72) u127 127),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1355,(R (R Z5554 u102 102) u112 112),Z1355,Z1355⟩,⟨(R u109 Z2321 109),Z6596,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3632⟩,⟨⟨Z605,(R Z5007 u112 112),Z605,Z605⟩,⟨(R Z1465 u124 124),Z5960,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2575,(R (R Z6933 u16 16) u80 80),Z2575,Z2575⟩,(R Z3992 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4326,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z986,(R Z5213 u102 102),Z986,Z986⟩,⟨(R Z1737 u42 42),Z6210,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u106 Z2992 106),(R (R Z7451 u16 16) u80 80),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z244,(R (R (R Z4618 u63 63) u102 102) u127 127),Z244,Z244⟩,⟨(R u24 Z1155 24),(R (R (R Z5411 u63 63) u112 112) u127 127),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2198,Z6414,Z2198,Z2198⟩,⟨Z3413,Z7849,Z3413,Z3413⟩⟩,⟨⟨Z506,(R (R Z4829 u72 72) u102 102),Z506,Z506⟩,⟨Z1389,(R (R Z5607 u63 63) u127 127),Z1389,Z1389⟩,⟨(R u109 Z2365 109),Z6680,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3733⟩,⟨⟨(R Z692 u16 16),(R Z5064 u102 102),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1491 93),Z6006,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2613 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R (R (R Z4048 u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4377,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1003,(R (R Z5257 u63 63) u127 127),Z1003,Z1003⟩,⟨Z1832,Z6272,Z1832,Z1832⟩,⟨(R u60 Z3061 60),(R (R Z7477 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4745 u72 72),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u24 Z1212 24),(R Z5454 u100 100),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2237,Z6508,Z2237,Z2237⟩,Z3488⟩,⟨⟨Z546,(R (R (R (R Z4897 u63 63) u72 72) u112 112) u127 127),Z546,Z546⟩,⟨Z1416,(R Z5693 u112 112),Z1416,Z1416⟩,⟨(R u49 Z2498 49),(R Z6778 u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3799⟩,⟨⟨(R Z772 u80 80),Z5090,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1507 29),Z6048,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2734,(R (R Z7191 u16 16) u80 80),Z2734,Z2734⟩,(R (R Z4118 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4436 u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1035,Z5315,Z1035,Z1035⟩,⟨(R u104 (R u103 Z2010 103) 104),(R (R Z6316 u16 16) u80 80),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z3183,(R Z7551 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R Z347 u72 72),(R Z4770 u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1310,(R Z5512 u102 102),Z1310,Z1310⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),Z6552,(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,Z3564⟩,⟨⟨Z569,(R Z4942 u100 100),Z569,Z569⟩,⟨(R u60 Z1433 60),(R (R (R (R Z5760 u63 63) u100 100) u102 102) u127 127),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u49 Z2525 49),(R Z6838 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3864⟩,⟨⟨Z906,(R (R Z5126 u63 63) u127 127),Z906,Z906⟩,⟨(R u29 Z1555 29),(R Z6098 u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R (R Z2811 u39 39) u56 56) u63 63),(R Z7352 u64 64),(R (R (R Z2811 u39 39) u56 56) u63 63),(R (R (R Z2811 u39 39) u56 56) u63 63)⟩,Z4182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4264,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z962,(R (R (R Z5186 u63 63) u112 112) u127 127),Z962,Z962⟩,⟨(R (R Z1658 u80 80) u88 88),Z6160,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2921 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z188 u72 72),Z4546,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1140,(R (R Z5351 u63 63) u127 127),Z1140,Z1140⟩,⟨(R u106 Z2176 106),Z6366,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3351,Z7735,Z3351,Z3351⟩⟩,⟨⟨Z491,(R (R Z4803 u72 72) u100 100),Z491,Z491⟩,⟨Z1359,(R (R Z5576 u63 63) u127 127),Z1359,Z1359⟩,⟨(R u109 Z2325 109),Z6636,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3639⟩,⟨⟨(R Z612 u80 80),(R Z5023 u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1472 29),(R (R Z5972 u16 16) u80 80),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2579 49),(R (R Z6939 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R Z4000 u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4334 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z991,Z5222,Z991,Z991⟩,⟨Z1789,Z6224,Z1789,Z1789⟩,⟨(R u60 Z3009 60),(R (R Z7458 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z262,(R (R Z4691 u63 63) u127 127),Z262,Z262⟩,⟨(R Z1195 u88 88),(R Z5422 u102 102),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2211,Z6428,Z2211,Z2211⟩,Z3433⟩,⟨⟨Z522,(R Z4847 u72 72),Z522,Z522⟩,⟨Z1394,(R (R (R Z5624 u63 63) u102 102) u127 127),Z1394,Z1394⟩,⟨(R u45 Z2395 45),Z6704,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3758⟩,⟨⟨Z714,(R (R Z5072 u63 63) u127 127),Z714,Z714⟩,⟨(R u93 Z1495 93),Z6014,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2617 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4060⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4386 u102 102),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1007 24),(R Z5263 u112 112),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1871,(R (R Z6294 u16 16) u80 80),Z1871,Z1871⟩,⟨(R u60 Z3072 60),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z308,(R Z4752 u72 72),Z308,Z308⟩,⟨(R (R u24 Z1223 24) u56 56),Z5462,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨Z2241,Z6518,Z2241,Z2241⟩,Z3495⟩,⟨⟨Z551,Z4906,Z551,Z551⟩,⟨Z1421,(R (R Z5712 u100 100) u112 112),Z1421,Z1421⟩,⟨(R u113 Z2509 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3813⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5100,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1527 93),Z6062,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2756 u56 56),(R (R Z7197 u16 16) u80 80),(R Z2756 u56 56),(R Z2756 u56 56)⟩,Z4124⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4467 u63 63) u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1039,Z5321,Z1039,Z1039⟩,⟨(R u103 Z2021 103),(R (R Z6324 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z3208,Z7581,Z3208,Z3208⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4774 u72 72) u100 100),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1327,Z5521,Z1327,Z1327⟩,⟨(R u45 Z2303 45),Z6562,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3575⟩,⟨⟨Z580,(R Z4957 u102 102),Z580,Z580⟩,⟨Z1442,(R (R (R (R Z5782 u63 63) u100 100) u112 112) u127 127),Z1442,Z1442⟩,⟨(R u49 Z2530 49),(R Z6847 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3874⟩,⟨⟨Z922,(R (R Z5137 u63 63) u127 127),Z922,Z922⟩,⟨(R u29 Z1567 29),(R (R Z6110 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u120 (R u103 Z2819 103) 120),(R (R Z7404 u16 16) u80 80),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩,Z4194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4308,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z970,Z5195,Z970,Z970⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6178,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2942,(R (R Z7441 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),(R (R Z4552 u63 63) u127 127),(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨(R Z1145 u88 88),(R Z5368 u112 112),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u106 Z2183 106),Z6382,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3359,(R Z7758 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u106 Z498 106),(R Z4815 u72 72),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1370,Z5587,Z1370,Z1370⟩,⟨(R u45 Z2331 45),Z6656,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3645⟩,⟨⟨(R Z617 u80 80),Z5045,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1483 29),Z5980,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2589 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,(R (R Z4016 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4362,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z995 24),Z5233,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u103 Z1810 103),Z6238,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7469 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z267,(R (R (R Z4708 u63 63) u112 112) u127 127),Z267,Z267⟩,⟨(R Z1199 u88 88),Z5432,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2220,Z6436,Z2220,Z2220⟩,Z3454⟩,⟨⟨Z534,(R (R Z4854 u72 72) u112 112),Z534,Z534⟩,⟨Z1406,(R (R Z5652 u63 63) u127 127),Z1406,Z1406⟩,⟨(R (R Z2456 u40 40) u64 64),Z6724,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3762⟩,⟨⟨(R Z721 u80 80),Z5076,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1499 93),(R Z6028 u64 64),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u60 Z2648 60),(R (R Z7079 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z4078⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4414,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1018,(R (R (R Z5276 u63 63) u100 100) u127 127),Z1018,Z1018⟩,⟨Z1943,(R (R Z6306 u16 16) u80 80),Z1943,Z1943⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4756 u72 72),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1255 29),(R Z5475 u102 102),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2249,(R Z6532 u64 64),Z2249,Z2249⟩,Z3501⟩,⟨⟨Z557,Z4919,Z557,Z557⟩,⟨Z1425,(R Z5723 u102 102),Z1425,Z1425⟩,⟨(R u113 Z2514 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3821⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5105 u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1531 93),Z6074,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u120 Z2771 120),(R Z7247 u64 64),(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z4132⟩⟩,⟨⟨⟨Z146,Z4491,Z146,Z146⟩,⟨(R u29 Z1044 29),Z5327,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z6332 u16 16) u80 80),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z3317,Z7612,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z446 65),(R Z4784 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1335,(R Z5532 u100 100),Z1335,Z1335⟩,⟨(R u109 Z2313 109),Z6576,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3593⟩,⟨⟨(R Z588 u16 16),(R Z4974 u112 112),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1450,(R (R (R (R Z5810 u63 63) u102 102) u112 112) u127 127),Z1450,Z1450⟩,⟨(R u113 Z2551 113),Z6863,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3878⟩,⟨⟨Z927,(R Z5143 u112 112),Z927,Z927⟩,⟨(R u93 Z1590 93),Z6120,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u120 Z2867 120),(R (R Z7409 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩,(R Z4214 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4248,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z934,(R Z5159 u102 102),Z934,Z934⟩,⟨Z1639,Z6136,Z1639,Z1639⟩,⟨(R u120 Z2877 120),(R (R Z7418 u16 16) u80 80),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z162,(R Z4520 u102 102),Z162,Z162⟩,⟨(R u93 Z1083 93),Z5334,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2128 109),(R (R Z6344 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3325,(R Z7631 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z471,(R (R Z4790 u72 72) u102 102),Z471,Z471⟩,⟨Z1352,(R (R Z5546 u100 100) u112 112),Z1352,Z1352⟩,⟨(R u109 Z2318 109),Z6586,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3618⟩,⟨⟨Z599,(R (R Z4990 u63 63) u127 127),Z599,Z599⟩,⟨(R Z1462 u124 124),(R (R (R Z5868 u63 63) u112 112) u127 127),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u113 Z2556 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R Z3986 u72 72)⟩⟩,⟨⟨⟨Z35,Z4318,Z35,Z35⟩,⟨Z983,Z5206,Z983,Z983⟩,⟨Z1712,Z6198,Z1712,Z1712⟩,⟨(R u106 Z2982 106),(R (R Z7447 u16 16) u80 80),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4604 u102 102) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1151 24),(R Z5403 u112 112),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u106 Z2188 106),Z6408,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3385,(R Z7822 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u106 Z503 106),(R (R (R Z4825 u63 63) u72 72) u127 127),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1384,(R Z5599 u102 102),Z1384,Z1384⟩,⟨(R u45 Z2339 45),(R Z6672 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3716⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5058,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1488 93),Z5994,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2604 113),(R Z7036 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R Z4044 u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4367 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1000 24),(R (R Z5246 u63 63) u127 127),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1826,Z6260,Z1826,Z1826⟩,⟨(R u60 Z3054 60),(R (R Z7474 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4735 u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u24 Z1206 24),(R Z5449 u112 112),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2225,Z6496,Z2225,Z2225⟩,Z3462⟩,⟨⟨Z543,(R (R Z4874 u72 72) u102 102),Z543,Z543⟩,⟨Z1411,(R (R (R Z5671 u63 63) u100 100) u127 127),Z1411,Z1411⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R Z6749 u16 16) u80 80),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,Z3774⟩,⟨⟨(R Z747 u16 16),(R (R Z5087 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1504 29),(R (R Z6043 u16 16) u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2682 49),(R Z7157 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4114⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4420 u63 63) u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1029,(R (R (R Z5306 u63 63) u112 112) u127 127),Z1029,Z1029⟩,⟨(R u104 (R u103 Z2006 103) 104),(R (R Z6312 u16 16) u80 80),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R Z3179 u64 64),Z7498,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u103 Z344 103),(R (R (R Z4767 u63 63) u72 72) u127 127),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1293 93),(R Z5501 u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u60 Z2262 60),Z6546,(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3546⟩,⟨⟨Z565,(R (R Z4936 u63 63) u127 127),Z565,Z565⟩,⟨Z1430,(R (R (R Z5746 u63 63) u112 112) u127 127),Z1430,Z1430⟩,⟨(R u113 Z2521 113),Z6811,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3854⟩,⟨⟨Z894,(R Z5117 u100 100),Z894,Z894⟩,⟨(R u93 Z1536 93),Z6086,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2787,(R (R Z7301 u16 16) u80 80),Z2787,Z2787⟩,Z4143⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4256,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z958,(R Z5178 u112 112),Z958,Z958⟩,⟨(R Z1655 u80 80),Z6150,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z167,(R Z4535 u112 112),Z167,Z167⟩,⟨(R u24 Z1111 24),Z5341,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u106 Z2173 106),Z6358,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3333,(R Z7731 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z486,(R Z4799 u72 72),Z486,Z486⟩,⟨Z1356,(R Z5557 u102 102),Z1356,Z1356⟩,⟨(R u109 Z2322 109),(R Z6600 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3633⟩,⟨⟨Z606,(R (R Z5011 u63 63) u127 127),Z606,Z606⟩,⟨(R u29 Z1468 29),Z5964,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2576 49),(R (R Z6935 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R Z3994 u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4327,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z988,Z5216,Z988,Z988⟩,⟨(R (R Z1761 u100 100) u102 102),Z6212,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2994 u124 124),(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z247,(R (R (R Z4619 u63 63) u102 102) u127 127),Z247,Z247⟩,⟨(R u24 Z1158 24),(R (R Z5417 u63 63) u127 127),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2199,Z6416,Z2199,Z2199⟩,Z3417⟩,⟨⟨Z512,(R Z4836 u72 72),Z512,Z512⟩,⟨Z1390,(R (R Z5612 u100 100) u112 112),Z1390,Z1390⟩,⟨Z2382,Z6692,Z2382,Z2382⟩,Z3735⟩,⟨⟨(R Z693 u16 16),Z5067,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1492 93),Z6008,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2614 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4050⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4378,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1004,(R Z5258 u100 100),Z1004,Z1004⟩,⟨Z1833,Z6280,Z1833,Z1833⟩,⟨(R u60 Z3066 60),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4749 u72 72),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u24 Z1213 24),(R Z5455 u102 102),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2238,Z6510,Z2238,Z2238⟩,Z3489⟩,⟨⟨Z547,(R (R (R Z4903 u63 63) u72 72) u127 127),Z547,Z547⟩,⟨(R u60 Z1417 60),(R (R Z5697 u63 63) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u49 Z2505 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3800⟩,⟨⟨(R Z773 u80 80),Z5091,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1508 29),Z6050,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2742,(R (R Z7192 u16 16) u80 80),Z2742,Z2742⟩,(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4447,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1036 u88 88),Z5316,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u104 (R u103 Z2012 103) 104),(R (R Z6321 u16 16) u80 80),(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨Z3195,(R Z7556 u64 64),Z3195,Z3195⟩⟩,⟨⟨Z354,(R Z4771 u72 72),Z354,Z354⟩,⟨Z1321,Z5515,Z1321,Z1321⟩,⟨(R u45 Z2297 45),Z6554,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3566⟩,⟨⟨Z573,(R Z4947 u112 112),Z573,Z573⟩,⟨Z1434,(R (R Z5774 u100 100) u112 112),Z1434,Z1434⟩,⟨(R u49 Z2526 49),Z6839,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3866⟩,⟨⟨Z907,Z5127,Z907,Z907⟩,⟨(R u29 Z1556 29),Z6102,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R (R Z2812 u39 39) u56 56) u63 63),(R (R Z7398 u16 16) u80 80),(R (R (R Z2812 u39 39) u56 56) u63 63),(R (R (R Z2812 u39 39) u56 56) u63 63)⟩,(R (R Z4186 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4273 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z967,(R (R Z5192 u63 63) u127 127),Z967,Z967⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6164,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2933 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z4548,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R Z1142 u88 88),(R Z5358 u112 112),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u106 Z2177 106),Z6368,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3352,(R Z7740 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4804 u72 72) u102 102),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1360,(R Z5579 u112 112),Z1360,Z1360⟩,⟨(R u109 Z2326 109),Z6644,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3641⟩,⟨⟨(R Z613 u80 80),(R Z5027 u102 102),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1473 29),Z5974,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2586 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,(R Z4001 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4336 u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z992,Z5224,Z992,Z992⟩,⟨(R Z1791 u39 39),Z6228,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z3041,(R (R Z7459 u16 16) u80 80),Z3041,Z3041⟩⟩,⟨⟨Z263,(R (R Z4692 u63 63) u127 127),Z263,Z263⟩,⟨(R Z1196 u88 88),Z5425,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2212,Z6430,Z2212,Z2212⟩,Z3434⟩,⟨⟨Z524,(R (R (R Z4848 u63 63) u72 72) u127 127),Z524,Z524⟩,⟨Z1395,(R Z5638 u112 112),Z1395,Z1395⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6708 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3759⟩,⟨⟨(R Z718 u80 80),Z5073,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1496 93),Z6016,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2626,(R (R Z7075 u16 16) u80 80),Z2626,Z2626⟩,Z4062⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4388 u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1008 24),Z5266,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6296 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7484 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z314,(R Z4753 u72 72),Z314,Z314⟩,⟨(R (R u24 Z1224 24) u56 56),(R (R Z5463 u63 63) u127 127),(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨Z2242,Z6520,Z2242,Z2242⟩,Z3496⟩,⟨⟨Z554,(R Z4912 u102 102),Z554,Z554⟩,⟨(R u60 Z1422 60),(R (R (R Z5716 u63 63) u100 100) u127 127),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u113 Z2510 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3816⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5101 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1528 93),Z6064,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2757 u56 56),(R (R Z7199 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z4126⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4468 u63 63) u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1040 u88 88),(R Z5322 u112 112),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u103 Z2022 103),(R (R Z6326 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z3209,Z7582,Z3209,Z3209⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z4775 u72 72) u102 102),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1328,(R Z5522 u100 100),Z1328,Z1328⟩,⟨(R u45 Z2304 45),Z6564,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3585⟩,⟨⟨Z581,Z4960,Z581,Z581⟩,⟨Z1444,(R (R Z5802 u102 102) u112 112),Z1444,Z1444⟩,⟨(R u49 Z2531 49),Z6849,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3875⟩,⟨⟨Z923,(R Z5138 u100 100),Z923,Z923⟩,⟨(R u93 Z1580 93),(R (R Z6112 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u120 Z2820 120),(R (R Z7405 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4310 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z971,Z5196,Z971,Z971⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6184,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2946,(R (R Z7442 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),(R (R (R Z4587 u63 63) u100 100) u127 127),(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨Z1146,(R (R Z5372 u63 63) u127 127),Z1146,Z1146⟩,⟨(R u106 Z2184 106),Z6384,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3373,Z7776,Z3373,Z3373⟩⟩,⟨⟨Z499,(R (R Z4816 u72 72) u100 100),Z499,Z499⟩,⟨Z1380,(R Z5588 u100 100),Z1380,Z1380⟩,⟨(R u45 Z2332 45),Z6658,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3649⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5046 u63 63) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1484 93),Z5986,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2590 49),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R (R Z4031 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4363,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z996 24),(R (R Z5234 u63 63) u127 127),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1815 u100 100),Z6252,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7470 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z268,(R (R Z4730 u63 63) u127 127),Z268,Z268⟩,⟨Z1200,(R Z5434 u102 102),Z1200,Z1200⟩,⟨Z2221,Z6440,Z2221,Z2221⟩,Z3455⟩,⟨⟨Z536,(R Z4857 u72 72),Z536,Z536⟩,⟨Z1407,(R Z5653 u100 100),Z1407,Z1407⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z6733 u16 16) u80 80),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3763⟩,⟨⟨Z722,Z5077,Z722,Z722⟩,⟨Z1500,Z6030,Z1500,Z1500⟩,⟨(R Z2651 u56 56),(R (R Z7080 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z4080⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4416,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1019,(R (R Z5280 u102 102) u112 112),Z1019,Z1019⟩,⟨(R Z1946 u40 40),(R (R Z6308 u16 16) u80 80),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z340,(R Z4757 u72 72),Z340,Z340⟩,⟨(R u93 Z1281 93),(R (R Z5476 u102 102) u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u60 Z2252 60),Z6534,(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3503⟩,⟨⟨Z558,(R (R Z4920 u63 63) u127 127),Z558,Z558⟩,⟨(R u60 Z1426 60),(R (R (R Z5724 u63 63) u102 102) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u113 Z2516 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3823⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5106 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1532 93),Z6078,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u120 Z2773 120),(R Z7291 u64 64),(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z4134⟩⟩,⟨⟨⟨Z158,(R (R Z4510 u63 63) u127 127),Z158,Z158⟩,⟨(R u93 Z1070 93),Z5328,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z6334 u16 16) u80 80),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z3318,Z7616,Z3318,Z3318⟩⟩,⟨⟨Z455,(R Z4785 u72 72),Z455,Z455⟩,⟨Z1342,(R Z5533 u102 102),Z1342,Z1342⟩,⟨(R u109 Z2314 109),Z6578,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3613⟩,⟨⟨(R Z590 u16 16),Z4977,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1451,(R (R (R Z5816 u63 63) u102 102) u127 127),Z1451,Z1451⟩,⟨(R u113 Z2552 113),(R Z6868 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3879⟩,⟨⟨Z930,Z5146,Z930,Z930⟩,⟨(R u93 Z1591 93),Z6128,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u120 Z2868 120),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩,(R Z4218 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4251 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z936,(R (R Z5160 u102 102) u112 112),Z936,Z936⟩,⟨Z1645,Z6142,Z1645,Z1645⟩,⟨(R u120 (R u104 Z2878 104) 120),(R (R Z7419 u16 16) u80 80),(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨Z164,Z4529,Z164,Z164⟩,⟨Z1095,(R Z5335 u112 112),Z1095,Z1095⟩,⟨(R u106 Z2165 106),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z3327,(R Z7696 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z476,(R (R Z4794 u72 72) u112 112),Z476,Z476⟩,⟨Z1353,(R (R (R Z5550 u63 63) u100 100) u127 127),Z1353,Z1353⟩,⟨(R u109 Z2319 109),Z6588,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3619⟩,⟨⟨Z600,Z4991,Z600,Z600⟩,⟨(R Z1463 u124 124),Z5954,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u113 Z2557 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z3988 u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4320,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z984,(R (R Z5207 u63 63) u127 127),Z984,Z984⟩,⟨Z1735,Z6200,Z1735,Z1735⟩,⟨(R u106 Z2989 106),(R (R Z7448 u16 16) u80 80),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4615 u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1152 24),(R (R Z5407 u63 63) u127 127),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2189,Z6410,Z2189,Z2189⟩,⟨Z3395,(R Z7826 u64 64),Z3395,Z3395⟩⟩,⟨⟨(R u106 Z504 106),(R Z4826 u72 72),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1385,(R Z5603 u112 112),Z1385,Z1385⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6674,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3719⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5062,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1489 93),Z5996,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2605 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R (R (R Z4046 u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4368 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1001 24),Z5247,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1827,Z6268,Z1827,Z1827⟩,⟨(R u60 Z3056 60),(R (R Z7475 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4738 u72 72),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u24 Z1207 24),Z5452,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2235,Z6498,Z2235,Z2235⟩,Z3463⟩,⟨⟨Z544,(R (R (R (R Z4875 u63 63) u72 72) u102 102) u127 127),Z544,Z544⟩,⟨Z1413,(R (R Z5675 u102 102) u112 112),Z1413,Z1413⟩,⟨(R u49 Z2495 49),(R Z6763 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3793⟩,⟨⟨(R Z748 u16 16),Z5088,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1505 29),(R (R Z6044 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2708 113),(R Z7187 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4426,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1030,(R (R Z5312 u63 63) u127 127),Z1030,Z1030⟩,⟨(R u104 (R u103 Z2007 103) 104),(R (R Z6314 u16 16) u80 80),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R Z3181 u64 64),(R Z7500 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4768 u72 72),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1304,(R (R (R Z5502 u63 63) u112 112) u127 127),Z1304,Z1304⟩,⟨(R Z2264 u42 42),Z6548,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3547⟩,⟨⟨Z567,Z4939,Z567,Z567⟩,⟨(R u60 Z1431 60),(R (R Z5752 u63 63) u127 127),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u49 Z2523 49),Z6815,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3860⟩,⟨⟨Z904,Z5121,Z904,Z904⟩,⟨Z1553,Z6090,Z1553,Z1553⟩,⟨(R (R Z2809 u56 56) u63 63),(R (R Z7305 u16 16) u80 80),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4258,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z959,Z5181,Z959,Z959⟩,⟨(R (R Z1656 u80 80) u88 88),Z6154,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2893,(R (R Z7434 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z175,(R Z4536 u112 112),Z175,Z175⟩,⟨Z1114,(R Z5342 u100 100),Z1114,Z1114⟩,⟨(R u106 Z2174 106),Z6362,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3337,(R Z7732 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z488,(R Z4801 u72 72),Z488,Z488⟩,⟨Z1357,(R (R (R Z5558 u63 63) u102 102) u127 127),Z1357,Z1357⟩,⟨(R u109 Z2323 109),Z6630,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3635⟩,⟨⟨Z607,(R Z5015 u100 100),Z607,Z607⟩,⟨(R u29 Z1469 29),Z5968,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2577 49),(R (R Z6936 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,(R Z3996 u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4332 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z989,(R Z5217 u112 112),Z989,Z989⟩,⟨Z1765,Z6218,Z1765,Z1765⟩,⟨Z2999,(R (R Z7454 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z256,(R (R (R Z4620 u63 63) u102 102) u127 127),Z256,Z256⟩,⟨Z1167,Z5420,Z1167,Z1167⟩,⟨Z2209,Z6424,Z2209,Z2209⟩,Z3422⟩,⟨⟨Z518,(R (R (R Z4837 u63 63) u72 72) u127 127),Z518,Z518⟩,⟨Z1391,(R Z5615 u100 100),Z1391,Z1391⟩,⟨(R u45 Z2383 45),Z6696,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3741⟩,⟨⟨(R Z694 u16 16),(R Z5068 u112 112),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1493 93),Z6010,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2615 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4052⟩⟩,⟨⟨⟨Z88,(R Z4382 u100 100),Z88,Z88⟩,⟨Z1005,(R Z5259 u102 102),Z1005,Z1005⟩,⟨Z1834,Z6284,Z1834,Z1834⟩,⟨(R u60 Z3067 60),(R (R Z7480 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R (R (R Z4750 u63 63) u72 72) u127 127),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨(R u24 Z1215 24),Z5458,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2239,Z6512,Z2239,Z2239⟩,Z3491⟩,⟨⟨Z548,Z4904,Z548,Z548⟩,⟨Z1419,(R (R (R Z5701 u63 63) u112 112) u127 127),Z1419,Z1419⟩,⟨(R u113 Z2506 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3810⟩,⟨⟨(R Z774 u80 80),(R Z5093 u102 102),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1509 29),Z6058,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2751,(R (R Z7195 u16 16) u80 80),Z2751,Z2751⟩,(R (R Z4120 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4452 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1037 u88 88),(R Z5317 u100 100),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u104 (R u103 Z2013 103) 104),(R (R Z6322 u16 16) u80 80),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z3206,Z7564,Z3206,Z3206⟩⟩,⟨⟨(R u24 Z356 24),(R Z4772 u72 72),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1322,(R Z5516 u112 112),Z1322,Z1322⟩,⟨(R u45 Z2298 45),Z6556,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3572⟩,⟨⟨Z575,(R (R Z4951 u63 63) u127 127),Z575,Z575⟩,⟨Z1440,(R (R (R Z5778 u63 63) u100 100) u127 127),Z1440,Z1440⟩,⟨(R u49 Z2528 49),Z6841,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3868⟩,⟨⟨Z920,(R Z5133 u112 112),Z920,Z920⟩,⟨(R u29 Z1564 29),Z6106,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u120 (R u103 Z2816 103) 120),(R (R Z7400 u16 16) u80 80),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩,(R (R Z4187 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4276 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z968,Z5193,Z968,Z968⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6172,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2934 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),(R (R Z4550 u63 63) u127 127),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R Z1143 u88 88),(R (R Z5362 u63 63) u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u106 Z2178 106),Z6376,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3353,Z7748,Z3353,Z3353⟩⟩,⟨⟨Z496,(R Z4807 u72 72),Z496,Z496⟩,⟨Z1368,(R (R (R Z5580 u63 63) u112 112) u127 127),Z1368,Z1368⟩,⟨(R u109 Z2328 109),Z6648,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3642⟩,⟨⟨(R Z614 u80 80),(R (R (R Z5028 u63 63) u102 102) u127 127),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1475 29),Z5976,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2587 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,(R Z4004 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4351 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z993,Z5229,Z993,Z993⟩,⟨(R u103 Z1808 103),(R (R Z6234 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z3045,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3045,Z3045⟩⟩,⟨⟨Z264,(R Z4703 u112 112),Z264,Z264⟩,⟨(R Z1197 u88 88),(R Z5426 u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2217,Z6432,Z2217,Z2217⟩,Z3451⟩,⟨⟨Z525,(R (R Z4849 u72 72) u100 100),Z525,Z525⟩,⟨Z1396,(R (R Z5642 u63 63) u127 127),Z1396,Z1396⟩,⟨(R u109 Z2421 109),(R Z6712 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3760⟩,⟨⟨(R Z719 u80 80),Z5074,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1497 93),Z6020,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2628,(R (R Z7076 u16 16) u80 80),Z2628,Z2628⟩,Z4064⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4398,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1009,(R (R Z5267 u63 63) u127 127),Z1009,Z1009⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6298 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z317,(R Z4754 u72 72),Z317,Z317⟩,⟨(R (R u24 Z1226 24) u56 56),(R (R Z5464 u100 100) u102 102),(R (R u24 Z1226 24) u56 56),(R (R u24 Z1226 24) u56 56)⟩,⟨Z2247,Z6524,Z2247,Z2247⟩,Z3498⟩,⟨⟨Z555,Z4915,Z555,Z555⟩,⟨(R u60 Z1423 60),(R Z5719 u102 102),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u113 Z2512 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3818⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5102,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1529 93),Z6066,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u120 Z2762 120),(R (R Z7200 u16 16) u80 80),(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z4128⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4469,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1041 u88 88),Z5325,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u103 Z2029 103),(R (R Z6328 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u120 Z3305 120),Z7586,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4782 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1330,(R Z5527 u112 112),Z1330,Z1330⟩,⟨(R u45 Z2305 45),(R Z6566 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3589⟩,⟨⟨Z585,(R (R Z4965 u63 63) u127 127),Z585,Z585⟩,⟨Z1445,(R (R (R Z5806 u63 63) u102 102) u127 127),Z1445,Z1445⟩,⟨(R u49 Z2532 49),Z6850,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3876⟩,⟨⟨Z924,(R Z5139 u102 102),Z924,Z924⟩,⟨(R u93 Z1581 93),Z6114,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u120 (R u103 Z2823 103) 120),(R (R Z7406 u16 16) u80 80),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩,Z4210⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4312 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z979,Z5197,Z979,Z979⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6192,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u60 Z2947 60),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z194,(R (R (R Z4588 u63 63) u100 100) u127 127),Z194,Z194⟩,⟨(R Z1147 u88 88),(R Z5376 u100 100),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u106 Z2185 106),Z6386,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3375,(R Z7781 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4817 u72 72) u102 102),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1381,(R Z5593 u112 112),Z1381,Z1381⟩,⟨(R u45 Z2333 45),Z6660,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3651⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z5050 u63 63) u112 112) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1485 93),Z5988,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2591 49),Z6956,(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R (R Z4032 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4364,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z997,(R Z5238 u102 102),Z997,Z997⟩,⟨Z1820,Z6254,Z1820,Z1820⟩,⟨(R Z3049 u124 124),(R (R Z7471 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z270,(R (R Z4731 u63 63) u127 127),Z270,Z270⟩,⟨(R u24 Z1202 24),(R (R Z5442 u63 63) u127 127),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2222,Z6444,Z2222,Z2222⟩,Z3456⟩,⟨⟨Z539,(R (R (R Z4858 u63 63) u72 72) u127 127),Z539,Z539⟩,⟨Z1408,(R Z5658 u112 112),Z1408,Z1408⟩,⟨(R (R Z2458 u16 16) u64 64),Z6735,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3764⟩,⟨⟨Z724,(R Z5078 u100 100),Z724,Z724⟩,⟨(R u29 Z1501 29),Z6034,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u120 Z2661 120),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u120 Z2661 120),(R u120 Z2661 120)⟩,(R Z4083 u100 100)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4417 u63 63) u127 127),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1023,(R (R (R Z5284 u63 63) u102 102) u127 127),Z1023,Z1023⟩,⟨(R Z1948 u40 40),(R (R Z6309 u16 16) u80 80),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7490,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4758 u72 72) u100 100),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1286 93),(R (R (R Z5480 u63 63) u102 102) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u60 Z2259 60),Z6536,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3505⟩,⟨⟨Z559,Z4922,Z559,Z559⟩,⟨Z1427,(R Z5738 u112 112),Z1427,Z1427⟩,⟨(R u113 Z2517 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3824⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5109,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1533 93),Z6080,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u120 Z2775 120),(R (R Z7296 u16 16) u80 80),(R u120 Z2775 120),(R u120 Z2775 120)⟩,Z4136⟩⟩,⟨⟨⟨Z159,(R (R Z4511 u63 63) u127 127),Z159,Z159⟩,⟨(R u93 Z1076 93),Z5329,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z6336 u16 16) u80 80),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z3319,(R Z7617 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z459,(R Z4787 u72 72),Z459,Z459⟩,⟨Z1344,Z5536,Z1344,Z1344⟩,⟨(R u109 Z2315 109),Z6580,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3614⟩,⟨⟨(R Z591 u16 16),(R (R Z4978 u63 63) u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1453,(R Z5855 u112 112),Z1453,Z1453⟩,⟨(R u113 Z2553 113),(R Z6873 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3881⟩,⟨⟨Z931,(R (R Z5147 u63 63) u127 127),Z931,Z931⟩,⟨(R u93 Z1593 93),Z6130,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u120 (R u104 Z2869 104) 120),(R (R Z7412 u16 16) u80 80),(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩,Z4230⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4252 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z941,(R Z5163 u102 102),Z941,Z941⟩,⟨(R (R Z1653 u80 80) u88 88),Z6146,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u120 (R u104 Z2880 104) 120),(R (R Z7420 u16 16) u80 80),(R u120 (R u104 Z2880 104) 120),(R u120 (R u104 Z2880 104) 120)⟩⟩,⟨⟨Z165,Z4531,Z165,Z165⟩,⟨(R u24 Z1107 24),Z5338,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u106 Z2166 106),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3328,(R Z7704 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z480,(R Z4797 u72 72),Z480,Z480⟩,⟨Z1354,(R Z5553 u102 102),Z1354,Z1354⟩,⟨(R u109 Z2320 109),Z6592,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3620⟩,⟨⟨Z601,(R (R Z5001 u63 63) u127 127),Z601,Z601⟩,⟨(R Z1464 u124 124),Z5956,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u113 Z2558 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R Z3990 u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4322,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z985,Z5211,Z985,Z985⟩,⟨(R Z1736 u42 42),Z6208,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u106 Z2991 106),(R (R Z7450 u16 16) u80 80),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4616 u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1154 24),(R Z5410 u112 112),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2197,Z6412,Z2197,Z2197⟩,⟨Z3412,(R Z7829 u64 64),Z3412,Z3412⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4828 u72 72) u100 100),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1388,Z5606,Z1388,Z1388⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6676,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3726⟩,⟨⟨Z671,(R Z5063 u100 100),Z671,Z671⟩,⟨(R u93 Z1490 93),Z6004,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2612 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R (R (R Z4047 u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4370,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1002 24),(R Z5253 u112 112),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1828,Z6270,Z1828,Z1828⟩,⟨(R u60 Z3060 60),(R (R Z7476 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z4741 u72 72) u100 100),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u24 Z1209 24),(R (R Z5453 u63 63) u127 127),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2236,Z6500,Z2236,Z2236⟩,Z3467⟩,⟨⟨Z545,(R (R (R Z4893 u63 63) u72 72) u127 127),Z545,Z545⟩,⟨Z1414,(R (R (R Z5679 u63 63) u102 102) u127 127),Z1414,Z1414⟩,⟨(R u49 Z2497 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3794⟩,⟨⟨(R Z771 u80 80),Z5089,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1506 29),Z6046,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2731,(R (R Z7188 u16 16) u80 80),Z2731,Z2731⟩,(R (R Z4117 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4428,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1031,Z5313,Z1031,Z1031⟩,⟨(R u104 (R u103 Z2009 103) 104),(R (R Z6315 u16 16) u80 80),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R Z3182 u64 64),Z7516,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4769 u72 72),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1307,(R (R Z5508 u63 63) u127 127),Z1307,Z1307⟩,⟨(R u106 Z2272 106),Z6550,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3550⟩,⟨⟨Z568,Z4941,Z568,Z568⟩,⟨(R u60 Z1432 60),(R (R Z5759 u100 100) u102 102),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u49 Z2524 49),(R Z6817 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3861⟩,⟨⟨Z905,(R Z5122 u112 112),Z905,Z905⟩,⟨(R u29 Z1554 29),Z6094,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,(R Z4156 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4262,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z960,(R (R Z5182 u63 63) u127 127),Z960,Z960⟩,⟨(R (R Z1657 u80 80) u88 88),Z6156,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2895 49),(R (R Z7435 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z181,Z4545,Z181,Z181⟩,⟨Z1127,(R Z5347 u112 112),Z1127,Z1127⟩,⟨(R u106 Z2175 106),Z6364,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3339,Z7734,Z3339,Z3339⟩⟩,⟨⟨(R u106 Z489 106),(R Z4802 u72 72),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1358,(R Z5572 u112 112),Z1358,Z1358⟩,⟨(R u109 Z2324 109),Z6632,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3637⟩,⟨⟨Z611,(R (R (R Z5020 u63 63) u100 100) u127 127),Z611,Z611⟩,⟨(R u29 Z1471 29),(R (R Z5970 u16 16) u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2578 49),(R (R Z6937 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,(R Z3998 u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4333 u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z990 24),(R (R Z5221 u63 63) u127 127),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1788 u39 39),Z6220,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u60 Z3007 60),(R (R Z7455 u16 16) u80 80),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z261,Z4688,Z261,Z261⟩,⟨Z1193,(R Z5421 u100 100),Z1193,Z1193⟩,⟨Z2210,Z6426,Z2210,Z2210⟩,Z3427⟩,⟨⟨Z519,(R Z4838 u72 72),Z519,Z519⟩,⟨Z1393,(R Z5623 u102 102),Z1393,Z1393⟩,⟨(R u45 Z2386 45),(R Z6700 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3756⟩,⟨⟨(R Z695 u16 16),Z5071,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1494 93),Z6012,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2616 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4054⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4384 u100 100),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1006 24),Z5262,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1838,Z6288,Z1838,Z1838⟩,⟨(R u60 Z3068 60),(R (R Z7481 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z300,(R Z4751 u72 72),Z300,Z300⟩,⟨(R u24 Z1218 24),(R Z5459 u112 112),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2240,Z6516,Z2240,Z2240⟩,Z3493⟩,⟨⟨Z550,Z4905,Z550,Z550⟩,⟨(R u60 Z1420 60),(R (R Z5707 u63 63) u127 127),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u113 Z2508 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3811⟩,⟨⟨Z776,Z5096,Z776,Z776⟩,⟨(R u29 Z1510 29),Z6060,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2754,(R (R Z7196 u16 16) u80 80),Z2754,Z2754⟩,Z4123⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4466 u63 63) u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1038 u88 88),(R Z5318 u102 102),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u103 Z2016 103),(R (R Z6323 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z3207,(R Z7565 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u24 Z359 24),(R Z4773 u72 72),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1323,(R (R Z5520 u63 63) u127 127),Z1323,Z1323⟩,⟨(R u45 Z2300 45),Z6560,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3574⟩,⟨⟨Z579,Z4952,Z579,Z579⟩,⟨Z1441,(R (R Z5781 u100 100) u112 112),Z1441,Z1441⟩,⟨(R u49 Z2529 49),Z6842,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3873⟩,⟨⟨Z921,Z5136,Z921,Z921⟩,⟨(R u29 Z1565 29),Z6108,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u120 Z2817 120),(R (R Z7401 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩,(R (R Z4188 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4306,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z969,Z5194,Z969,Z969⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6173 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2939 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z191 u100 100),(R (R Z4551 u63 63) u127 127),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R Z1144 u88 88),(R Z5363 u100 100),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u106 Z2182 106),Z6378,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3357,(R Z7753 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z497,(R (R (R Z4812 u63 63) u72 72) u127 127),Z497,Z497⟩,⟨Z1369,(R (R Z5586 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2329,Z6654,Z2329,Z2329⟩,Z3644⟩,⟨⟨(R Z616 u80 80),(R Z5042 u112 112),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1476 29),Z5978,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2588 49),(R (R Z6943 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R (R Z4014 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4361,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z994 24),(R Z5230 u112 112),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u103 Z1809 103),(R (R Z6236 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7468 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z265,(R (R (R Z4707 u63 63) u112 112) u127 127),Z265,Z265⟩,⟨(R Z1198 u88 88),(R (R Z5430 u63 63) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2219,Z6434,Z2219,Z2219⟩,Z3452⟩,⟨⟨Z531,(R (R Z4850 u72 72) u102 102),Z531,Z531⟩,⟨Z1402,(R (R (R Z5646 u63 63) u112 112) u127 127),Z1402,Z1402⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6716 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3761⟩,⟨⟨(R Z720 u80 80),Z5075,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1498 93),Z6024,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u60 Z2637 60),(R (R Z7078 u16 16) u80 80),(R u60 Z2637 60),(R u60 Z2637 60)⟩,Z4070⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4402 u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1017,(R Z5275 u100 100),Z1017,Z1017⟩,⟨Z1934,(R (R Z6300 u16 16) u80 80),Z1934,Z1934⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7486 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z321,(R Z4755 u72 72),Z321,Z321⟩,⟨Z1254,(R (R Z5468 u100 100) u112 112),Z1254,Z1254⟩,⟨(R u60 Z2248 60),Z6528,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3500⟩,⟨⟨Z556,(R Z4916 u112 112),Z556,Z556⟩,⟨Z1424,(R (R Z5720 u102 102) u112 112),Z1424,Z1424⟩,⟨(R u113 Z2513 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3820⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5104,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1530 93),Z6068,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u120 Z2764 120),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z4130⟩⟩,⟨⟨⟨Z141,Z4471,Z141,Z141⟩,⟨Z1042,(R (R Z5326 u63 63) u127 127),Z1042,Z1042⟩,⟨Z2083,(R (R Z6330 u16 16) u80 80),Z2083,Z2083⟩,⟨(R (R (R Z3313 u112 112) u124 124) u127 127),(R Z7587 u64 64),(R (R (R Z3313 u112 112) u124 124) u127 127),(R (R (R Z3313 u112 112) u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4783 u63 63) u72 72) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1333,(R (R Z5531 u63 63) u127 127),Z1333,Z1333⟩,⟨(R u45 Z2312 45),(R Z6568 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3591⟩,⟨⟨(R Z586 u16 16),Z4966,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1447,(R (R Z5809 u102 102) u112 112),Z1447,Z1447⟩,⟨(R u113 Z2550 113),(R Z6855 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3877⟩,⟨⟨Z926,Z5142,Z926,Z926⟩,⟨(R u93 Z1582 93),Z6118,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u103 Z2832 103),(R (R Z7408 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z4211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4314,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z980,(R Z5198 u100 100),Z980,Z980⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6194,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u60 Z2959 60),(R (R Z7444 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4602 u102 102) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1148,(R (R (R Z5381 u63 63) u100 100) u127 127),Z1148,Z1148⟩,⟨(R u106 Z2186 106),Z6388,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3382,(R Z7786 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z4821 u72 72) u112 112),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1382,(R (R Z5597 u63 63) u127 127),Z1382,Z1382⟩,⟨(R u45 Z2337 45),Z6664,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3672⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5056 u63 63) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1486 93),Z5990,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2602 113),(R Z6958 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R Z4042 u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4365 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z998,(R Z5242 u112 112),Z998,Z998⟩,⟨Z1821,Z6256,Z1821,Z1821⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7472 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z281,(R (R Z4732 u63 63) u127 127),Z281,Z281⟩,⟨(R u24 Z1203 24),Z5443,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2223,(R Z6448 u64 64),Z2223,Z2223⟩,Z3458⟩,⟨⟨Z541,(R (R Z4866 u72 72) u100 100),Z541,Z541⟩,⟨Z1409,Z5661,Z1409,Z1409⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6741,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3765⟩,⟨⟨(R Z745 u16 16),(R Z5083 u112 112),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1502 29),Z6038,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u120 Z2667 120),Z7101,(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z4099⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4418 u63 63) u127 127),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1024,(R Z5298 u112 112),Z1024,Z1024⟩,⟨Z1949,(R (R Z6310 u16 16) u80 80),Z1949,Z1949⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7495,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4759 u72 72) u102 102),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1287 93),(R Z5494 u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2260,Z6542,Z2260,Z2260⟩,Z3506⟩,⟨⟨Z560,(R Z4928 u102 102),Z560,Z560⟩,⟨(R u60 Z1428 60),(R (R Z5742 u63 63) u127 127),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u113 Z2518 113),Z6803,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3825⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5110 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1534 93),Z6082,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2778,(R (R Z7298 u16 16) u80 80),Z2778,Z2778⟩,Z4138⟩⟩,⟨⟨⟨Z160,(R (R Z4512 u63 63) u127 127),Z160,Z160⟩,⟨(R u93 Z1077 93),(R Z5330 u100 100),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2121 109),(R (R Z6338 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3320,(R Z7622 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z460,(R Z4788 u72 72),Z460,Z460⟩,⟨Z1347,(R Z5537 u112 112),Z1347,Z1347⟩,⟨(R u109 Z2316 109),Z6582,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3615⟩,⟨⟨Z593,Z4979,Z593,Z593⟩,⟨Z1456,(R (R (R Z5856 u63 63) u112 112) u127 127),Z1456,Z1456⟩,⟨(R u113 Z2554 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R Z3976 u72 72)⟩,⟨⟨Z932,(R (R Z5148 u100 100) u102 102),Z932,Z932⟩,⟨Z1606,Z6132,Z1606,Z1606⟩,⟨(R u120 (R u104 Z2872 104) 120),(R (R Z7416 u16 16) u80 80),(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩,(R Z4234 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26541 ok26541)
