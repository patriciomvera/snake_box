import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s19978 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16912449632) (lf 57349) (lf 57349)) (node (lf 614467) (lf 7674674287159932289060) (lf 614467) (lf 614467)) (lf 13282160193960214593576) (lf 3211609)) (node (node (lf 1138699) (lf 140754333843470) (lf 1138699) (lf 1138699)) (node (lf 1663115) (lf 107758045675588) (lf 1663115) (lf 1663115)) (lf 62129856913489) (lf 13087703092)) (node (node (lf 88255274414894044227608610) (lf 1130517868027969592) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 1098999269653364932) (lf 1684411689229664342) (lf 17047683139)) (node (node (lf 1071953480082866342) (lf 828759097586679816) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 843877) (lf 1157564759124410608) (lf 117659287601196))) (node (node (node (lf 1335435) (lf 9298122893429356281928) (lf 1335435) (lf 1335435)) (node (lf 125908377247941) (lf 140748494929956) (lf 125908377247941) (lf 125908377247941)) (lf 16040943787) (lf 3309929)) (node (node (lf 918828891447050372) (lf 1130493676490096662) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 114912724033677) (lf 17180590150) (lf 114912724033677) (lf 114912724033677)) (lf 141303419347121) (lf 16107462768)) (node (node (lf 819750800901554310) (lf 140754334285892) (lf 819750800901554310) (lf 819750800901554310)) (lf 1108007568553951382) (lf 9372063017957968363734) (lf 16912449552)) (node (node (lf 31339638464533) (lf 140746615734280) (lf 31339638464533) (lf 31339638464533)) (lf 1925315) (lf 3293449) (lf 2031790))) (node (node (node (lf 11074084997) (lf 1130504670667014152) (lf 11074084997) (lf 11074084997)) (node (lf 40136939708425) (lf 1153049059096592422) (lf 40136939708425) (lf 40136939708425)) (lf 132507057823917) (lf 3187075)) (node (node (lf 14161436819) (lf 137999715713060) (lf 14161436819) (lf 14161436819)) (node (lf 130856783577230) (lf 9076897092324469669996) (lf 130856783577230) (lf 130856783577230)) (lf 16577880243) (lf 136352864206915)) (node (node (lf 15772000427) (lf 138004279394392) (lf 15772000427) (lf 15772000427)) (lf 2056413) (lf 1153058410315284712) (lf 109963377180712)) (node (node (lf 101717107859607) (lf 96766553423886) (lf 101717107859607) (lf 101717107859607)) (lf 16443580645) (lf 3309861) (lf 9298113875234985246772))) (node (node (node (lf 9597689991) (lf 1130504670935449612) (lf 9597689991) (lf 9597689991)) (node (lf 57730333745161) (lf 17181311064) (lf 57730333745161) (lf 57730333745161)) (lf 16175194343) (lf 1597480)) (node (node (lf 1515671) (lf 1130537658029604902) (lf 1515671) (lf 1515671)) (lf 131955422757064) (lf 139104933028021) (lf 1135023667417153620)) (node (node (lf 103915460010125) (lf 140754334629998) (lf 103915460010125) (lf 103915460010125)) (lf 16980353237) (lf 9445872513900345131228) (lf 1080976068271767592)) (node (node (lf 136351858475188) (lf 1153022669743390742) (lf 136351858475188) (lf 136351858475188)) (lf 7986798663) (lf 3342661) (lf 116561923440716)))) (node (node (node (node (lf 548871) (lf 17047617648) (lf 548871) (lf 548871)) (node (lf 1728707) (lf 882795692824231972) (lf 1728707) (lf 1728707)) (lf 136905372803301) (lf 3391835)) (node (node (lf 13624254603) (lf 16845766676) (lf 13624254603) (lf 13624254603)) (node (lf 59928820162629) (lf 1153035866970128452) (lf 59928820162629) (lf 59928820162629)) (lf 132507192107241) (lf 13422362691)) (node (node (lf 99517413499013) (lf 1130534360702631992) (lf 99517413499013) (lf 99517413499013)) (lf 134155184283844) (lf 136905775538359) (lf 112155286634512)) (node (node (lf 132503030849709) (lf 140749300629512) (lf 132503030849709) (lf 132503030849709)) (lf 843811) (lf 141304157634800) (lf 17047060524))) (node (node (node (lf 1089541) (lf 1117024662674341964) (lf 1089541) (lf 1089541)) (node (lf 8412634141899923931268) (lf 936845490657034278) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 68727060930637) (lf 3285391)) (node (node (lf 11745222795) (lf 1130511268676403222) (lf 11745222795) (lf 11745222795)) (node (lf 8117504253868195217548) (lf 140751447720016) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 132506789224625) (lf 2031683)) (node (node (lf 8486322024707295297670) (lf 138004547862598) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 53332287332425) (lf 9372063017957162926262) (lf 136353669611536)) (node (node (lf 101716973740197) (lf 1062924286098604040) (lf 101716973740197) (lf 101716973740197)) (lf 1876069) (lf 3244303) (lf 12215287860))) (node (node (node (lf 13221798021) (lf 137997836812296) (lf 13221798021) (lf 13221798021)) (node (lf 57730333745223) (lf 1044936280431722552) (lf 57730333745223) (lf 57730333745223)) (lf 139104127590605) (lf 3473789)) (node (node (lf 10182981059645083369476) (lf 1130534359360454692) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 62127843418185) (lf 68727329415253) (lf 112156629106755)) (node (node (lf 59926403915789) (lf 17181925464) (lf 59926403915789) (lf 59926403915789)) (lf 1728715) (lf 1153058410180968632) (lf 16107044904)) (node (node (lf 135801968320663) (lf 9076861011850404134926) (lf 135801968320663) (lf 135801968320663)) (lf 15906676933) (lf 3309863) (lf 14228570196))) (node (node (node (lf 11208351879) (lf 137998105247756) (lf 11208351879) (lf 11208351879)) (node (lf 128107132035209) (lf 1153029269094957112) (lf 128107132035209) (lf 128107132035209)) (lf 16175194287) (lf 116561319460904)) (node (node (lf 1548429) (lf 138001864065092) (lf 1548429) (lf 1548429)) (lf 14295916691) (lf 139104664461525) (lf 117660831187030)) (node (node (lf 8707709976289488486540) (lf 6125057697579801018376) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 2072797) (lf 9335178535360133824700) (lf 1080980466318344232)) (node (node (lf 1466539) (lf 9076861016248450646038) (lf 1466539) (lf 1466539)) (lf 16577798375) (lf 3260743) (lf 138552156323916)))) (node (node (node (node (lf 1204357) (lf 7822338331533634011208) (lf 1204357) (lf 1204357)) (node (lf 97926681115943860034904130) (lf 936838888352776228) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 1117024664621465828) (lf 3473761)) (node (node (lf 1155085) (lf 138002668584980) (lf 1155085) (lf 1155085)) (node (lf 100344827939109294114947140) (lf 1153049061109858372) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 132507192074417) (lf 13691805772)) (node (node (lf 1026915284114751620) (lf 138001863196740) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 65426915254295) (lf 136905775440087) (lf 12080021520)) (node (node (lf 16107577516) (lf 7674728314962298044424) (lf 16107577516) (lf 16107577516)) (lf 1990885) (lf 3260675) (lf 12081020980))) (node (node (node (lf 4630585349) (lf 136355548889184) (lf 4630585349) (lf 4630585349)) (node (lf 12027664485213765386246) (lf 8560118003799113007142) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 110016382146554406048989228) (lf 3178869)) (node (node (lf 44531361898509) (lf 1130534358420930582) (lf 44531361898509) (lf 44531361898509)) (node (lf 14966988943) (lf 1153056758496673872) (lf 14966988943) (lf 14966988943)) (lf 8892402629997261095088) (lf 16913031292)) (node (node (lf 31338833174537) (lf 17181925446) (lf 31338833174537) (lf 31338833174537)) (lf 761931) (lf 136905775554745) (lf 11543085096)) (node (node (lf 134702591025317) (lf 1153051256106614792) (lf 134702591025317) (lf 134702591025317)) (lf 7047258149) (lf 3277077) (lf 16644472884))) (node (node (node (lf 2617319431) (lf 1130537656016338952) (lf 2617319431) (lf 2617319431)) (node (lf 57729796874309) (lf 114361021104198) (lf 57729796874309) (lf 57729796874309)) (lf 8855504637150434525356) (lf 548880)) (node (node (lf 1252047976952643590) (lf 138000521805862) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 62128917192777) (lf 13724936101521842143284) (lf 1135019269370642508)) (node (node (lf 97318390292645) (lf 1130538761970434152) (lf 97318390292645) (lf 97318390292645)) (lf 1810525) (lf 2056427) (lf 918844280247222312)) (node (node (lf 1107986675685179542) (lf 140749836845076) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 15369543845) (lf 3211577) (lf 16912924796))) (node (node (node (lf 40134926016521) (lf 1130538755796418572) (lf 40134926016521) (lf 40134926016521)) (node (lf 127556839309448) (lf 1098979471933505592) (lf 127556839309448) (lf 127556839309448)) (lf 17114718439) (lf 16644595752)) (node (node (lf 157236471185422) (lf 138004279984232) (lf 157236471185422) (lf 157236471185422)) (lf 1744981) (lf 9298276040563618513108) (lf 139652338729027)) (node (node (lf 97318524477583) (lf 738665111585325064) (lf 97318524477583) (lf 97318524477583)) (lf 17114587351) (lf 1153061709118619870) (lf 136355548889128)) (node (node (lf 12685058221) (lf 747687704002871332) (lf 12685058221) (lf 12685058221)) (lf 16577781927) (lf 3440973) (lf 138552693194836)))) (node (node (node (node (lf 1204359) (lf 8855392028460266979400) (lf 1204359) (lf 1204359)) (node (lf 97926681115943859833552900) (lf 9002947946860493013028) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1117024664621449416) (lf 3162467)) (node (node (lf 13758472331) (lf 138004682096660) (lf 13758472331) (lf 13758472331)) (node (lf 100344827939109294114897932) (lf 1153055658179723332) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 141303419347177) (lf 14362894422)) (node (node (lf 10847144904496058220550) (lf 1130533261996294212) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 122060220809366) (lf 140204310421687) (lf 14227767312)) (node (node (lf 12282388627) (lf 936823494653034504) (lf 12282388627) (lf 12282388627)) (lf 1990887) (lf 3482023) (lf 14228504660))) (node (node (node (lf 2483200005) (lf 1130485978969063432) (lf 2483200005) (lf 2483200005)) (node (lf 1646665) (lf 140748629000230) (lf 1646665) (lf 1646665)) (lf 139104127639757) (lf 3252619)) (node (node (lf 1225023080250851336) (lf 1130494776941264932) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 130856783577290) (lf 140753461166168) (lf 130856783577290) (lf 130856783577290)) (lf 16577896691) (lf 2080963)) (node (node (lf 57728185999397) (lf 1130534362313244752) (lf 57728185999397) (lf 57728185999397)) (lf 1558297154291384394) (lf 141303956283625) (lf 900818886352863272)) (node (node (lf 1098979476296319140) (lf 1153029266142167052) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 7852564549) (lf 3359007) (lf 7896107282434980642868))) (node (node (node (lf 4764852231) (lf 137998104690700) (lf 4764852231) (lf 4764852231)) (node (lf 57729259970569) (lf 1107999869354557520) (lf 57729259970569) (lf 57729259970569)) (lf 140203907735787) (lf 17046200336)) (node (node (lf 14429642887) (lf 1130517866820010022) (lf 14429642887) (lf 14429642887)) (lf 14027432137) (lf 139104664576213) (lf 963886881576763476)) (node (node (lf 97318390243469) (lf 1130538762238869612) (lf 97318390243469) (lf 97318390243469)) (lf 6241820749) (lf 208915598770268) (lf 136352864206888)) (node (node (lf 12416639157) (lf 1108015258624950292) (lf 12416639157) (lf 12416639157)) (lf 7047274567) (lf 3195205) (lf 131954818023496))) (node (node (node (lf 9740205152083120300038) (lf 1130504671069667342) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 5167996939) (lf 1153051259327840312) (lf 5167996939) (lf 5167996939)) (lf 9372026984762366017710) (lf 1425571)) (node (node (lf 1368227) (lf 138005219508342) (lf 1368227) (lf 1368227)) (lf 64327135043605) (lf 9298262528114529304756) (lf 138551552344160)) (node (node (lf 131403384971431) (lf 6789149491433807593480) (lf 131403384971431) (lf 131403384971431)) (lf 1585320401457348696) (lf 141304359002353) (lf 7527082324569524437036)) (node (node (lf 16980091053) (lf 936845490522816548) (lf 16980091053) (lf 16980091053)) (lf 13282160193960349040680) (lf 3391829) (lf 16644751446))))) (node (node (node (node (node (lf 90117) (lf 2080864) (lf 90117) (lf 90117)) (node (lf 680003) (lf 8560118002699601379364) (lf 680003) (lf 680003)) (lf 136905372803303) (lf 3277145)) (node (node (lf 1006739467) (lf 137998775795732) (lf 1006739467) (lf 1006739467)) (node (lf 1679437) (lf 1044942872669372484) (lf 1679437) (lf 1679437)) (lf 62129722695761) (lf 1491107)) (node (node (lf 88255274378863047984037892) (lf 138001058037816) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 120960574963908) (lf 205616661184598) (lf 139654889758844)) (node (node (lf 1071953480082866318) (lf 936845488643768328) (lf 1071953480082866318) (lf 1071953480082866318)) (lf 942181) (lf 141304291885304) (lf 131952938975276))) (node (node (node (lf 1597579) (lf 9298239987019668127816) (lf 1597579) (lf 1597579)) (node (lf 117111747289221) (lf 1153049058962374692) (lf 117111747289221) (lf 117111747289221)) (lf 9224444023324234301610) (lf 3342697)) (node (node (lf 1171471) (lf 1130494776001740822) (lf 1171471) (lf 1171471)) (node (lf 121509793800333) (lf 1108015258624950342) (lf 121509793800333) (lf 121509793800333)) (lf 132507057660081) (lf 16107044931)) (node (node (lf 1035927981531652258) (lf 138002668585030) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 53332287348821) (lf 9372063017957968363702) (lf 2080784)) (node (node (lf 64325255864357) (lf 936823495189987336) (lf 64325255864357) (lf 64325255864357)) (lf 1990851) (lf 3326217) (lf 16912859260))) (node (node (node (lf 13221568645) (lf 1130511267736879112) (lf 13221568645) (lf 13221568645)) (node (lf 48933703852103) (lf 9076861025044543668262) (lf 48933703852103) (lf 48933703852103)) (lf 139104396091597) (lf 3219847)) (node (node (lf 115460667523219) (lf 137999715860516) (lf 115460667523219) (lf 115460667523219)) (node (lf 130856783528078) (lf 1153056760375722092) (lf 130856783528078) (lf 130856783528078)) (lf 16309182643) (lf 139651399090243)) (node (node (lf 15772016811) (lf 138004547862616) (lf 15772016811) (lf 15772016811)) (lf 1827027) (lf 1153058410315284664) (lf 117659958689832)) (node (node (lf 135802102669479) (lf 1153022669206519822) (lf 135802102669479) (lf 135802102669479)) (lf 15638241477) (lf 3326245) (lf 1144030865664933940))) (node (node (node (lf 10134560903) (lf 1130511268005314572) (lf 10134560903) (lf 10134560903)) (node (lf 128107132035269) (lf 140753059053672) (lf 128107132035269) (lf 128107132035269)) (lf 132507192058031) (lf 109962102112296)) (node (node (lf 12416376969) (lf 1130538757541249062) (lf 12416376969) (lf 12416376969)) (lf 5839167571) (lf 136905641205973) (lf 139652204494915)) (node (node (lf 130303739076749) (lf 1130538762775740532) (lf 130303739076749) (lf 130303739076749)) (lf 1810645) (lf 9445872513900345131196) (lf 136353132675112)) (node (node (lf 1548467) (lf 1153029266813255702) (lf 1548467) (lf 1548467)) (lf 7986798631) (lf 3162439) (lf 117661435084876)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16913465468) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1613893) (lf 1153029267752779812) (lf 1613893) (lf 1613893)) (lf 136904835899593) (lf 3318163)) (node (node (lf 11476787339) (lf 138001057775636) (lf 11476787339) (lf 11476787339)) (node (lf 44535388872717) (lf 1044942872669519940) (lf 44535388872717) (lf 44535388872717)) (lf 141303419363565) (lf 13423370312)) (node (node (lf 125906229502117) (lf 1130537659237564472) (lf 125906229502117) (lf 125906229502117)) (lf 1761367) (lf 140204444672231) (lf 16643325968)) (node (node (lf 11879694508) (lf 8560117987306438590472) (lf 11879694508) (lf 11879694508)) (lf 106994141370981130044981282) (lf 3187075) (lf 7527172396562072010796))) (node (node (node (lf 872488965) (lf 1117010369559838804) (lf 872488965) (lf 872488965)) (node (lf 8412670170696942895236) (lf 96768164036646) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 68727060930605) (lf 3309935)) (node (node (lf 11745222791) (lf 137998776188950) (lf 11745222791) (lf 11745222791)) (node (lf 8707854109071898132620) (lf 1153049061915164752) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 141303419117745) (lf 2031811)) (node (node (lf 31338833174565) (lf 138004682096710) (lf 31338833174565) (lf 31338833174565)) (lf 1549287205854937160) (lf 9372058511608756486326) (lf 136353803845648)) (node (node (lf 134702591025331) (lf 140746615881736) (lf 134702591025331) (lf 134702591025331)) (lf 7315726437) (lf 3457297) (lf 963870387895713844))) (node (node (node (lf 882795696314450053) (lf 1130531058946473992) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 48933166964745) (lf 140749837828152) (lf 48933166964745) (lf 48933166964745)) (lf 139104127590573) (lf 3506557)) (node (node (lf 1243039680132456452) (lf 1130537657895387172) (lf 1243039680132456452) (lf 1243039680132456452)) (lf 44535388905489) (lf 68727329169461) (lf 112163273048140)) (node (node (lf 164929764360204) (lf 1130533264412213352) (lf 164929764360204) (lf 164929764360204)) (lf 2056403) (lf 2072827) (lf 2031656)) (node (node (lf 828762948696850582) (lf 936838887815544852) (lf 828762948696850582) (lf 828762948696850582)) (lf 15906676901) (lf 3326247) (lf 1491040))) (node (node (node (lf 11208417415) (lf 1130531059214909452) (lf 11208417415) (lf 11208417415)) (node (lf 127557309112516) (lf 1098979471933358136) (lf 127557309112516) (lf 127557309112516)) (lf 17114718443) (lf 117653515862051)) (node (node (lf 1810573) (lf 16845766726) (lf 1810573) (lf 1810573)) (lf 16309215443) (lf 139104664461493) (lf 1080981571400237142)) (node (node (lf 8707709974640019669132) (lf 792723703497785352) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 6510338135) (lf 141304358953199) (lf 1135023662652096552)) (node (node (lf 2056371) (lf 792724804888477732) (lf 2056371) (lf 2056371)) (lf 15638257831) (lf 3293511) (lf 17047322700)))) (node (node (node (node (lf 1335429) (lf 8855355999663247949896) (lf 1335429) (lf 1335429)) (node (lf 97926090784102505085681668) (lf 8560226089090658467876) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1080992019110461640) (lf 3490145)) (node (node (lf 42334217707533) (lf 16845045780) (lf 42334217707533) (lf 42334217707533)) (node (lf 100344237589254090412032012) (lf 9076861041537218084932) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 141303419363537) (lf 14227767363)) (node (node (lf 1026919682161262724) (lf 1130517868833275972) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 65426780905495) (lf 136905775440055) (lf 1490960)) (node (node (lf 12282405043) (lf 882780299661443080) (lf 12282405043) (lf 12282405043)) (lf 1876163) (lf 3285391) (lf 1491118))) (node (node (node (lf 1409392645) (lf 1130480481410842632) (lf 1409392645) (lf 1409392645)) (node (lf 12027736542807803314182) (lf 1153022670817132582) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 139104396091627) (lf 3195253)) (node (node (lf 44531361898505) (lf 1130537656955863062) (lf 44531361898505) (lf 44531361898505)) (node (lf 16040730767) (lf 140753058463832) (lf 16040730767) (lf 16040730767)) (lf 9445818463007429755056) (lf 2080803)) (node (node (lf 57728185999399) (lf 138002668650576) (lf 57728185999399) (lf 57728185999399)) (lf 778323) (lf 141303956300009) (lf 900814488306286632)) (node (node (lf 846777897163571364) (lf 1153055654153191432) (lf 846777897163571364) (lf 846777897163571364)) (lf 7852630117) (lf 3162391) (lf 138550545711156))) (node (node (node (lf 4764803079) (lf 1130538755527983112) (lf 4764803079) (lf 4764803079)) (node (lf 44535120437257) (lf 11811881030) (lf 44535120437257) (lf 44535120437257)) (lf 9298226494919463764140) (lf 1597456)) (node (node (lf 12282159251) (lf 1130504672680280102) (lf 12282159251) (lf 12282159251)) (lf 53331750363153) (lf 139104933028083) (lf 139651667558467)) (node (node (lf 97318390292621) (lf 140754334580840) (lf 97318390292621) (lf 97318390292621)) (lf 6510321749) (lf 2072701) (lf 954873077803057192)) (node (node (lf 1107986125593821334) (lf 17180442644) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1892455) (lf 3350935) (lf 2080950))) (node (node (node (lf 9740205138888510980100) (lf 140754333827084) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 127557309112456) (lf 140749837107256) (lf 127557309112456) (lf 127557309112456)) (lf 140203773452463) (lf 138551552344104)) (node (node (lf 303139) (lf 138004548419692) (lf 303139) (lf 303139)) (lf 64327403610181) (lf 9298276040563618513076) (lf 139652339621974)) (node (node (lf 131403519221927) (lf 8560027915313891016712) (lf 131403519221927) (lf 131403519221927)) (lf 2089183) (lf 1153061709118554334) (lf 17047683112)) (node (node (lf 1548469) (lf 8560036937906308562980) (lf 1548469) (lf 1548469)) (lf 1108016365787996326) (lf 3457357) (lf 17047388244)))) (node (node (node (node (lf 1335431) (lf 1117009269242888264) (lf 1335431) (lf 1335431)) (node (lf 117111747322053) (lf 9076734923155465437220) (lf 117111747322053) (lf 117111747322053)) (lf 7449976939) (lf 3195235)) (node (node (lf 11610988677) (lf 138005084798996) (lf 11610988677) (lf 11610988677)) (node (lf 114912724082885) (lf 114355115524166) (lf 114912724082885) (lf 114912724082885)) (lf 132507057856721) (lf 1335392)) (node (node (lf 1324114368157466630) (lf 1130534361507938372) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 1108007568553951382) (lf 140204310323415) (lf 14362001424)) (node (node (lf 16308953267) (lf 74772696842248) (lf 16308953267) (lf 16308953267)) (lf 1892547) (lf 3383707) (lf 14362722390))) (node (node (node (lf 4630683653) (lf 1130493675550572552) (lf 4630683653) (lf 4630683653)) (node (lf 44535120453701) (lf 1153035864956862502) (lf 44535120453701) (lf 44535120453701)) (lf 139104127639725) (lf 3277175)) (node (node (lf 1225023080250834952) (lf 138000521789476) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 122059750981774) (lf 140753863868504) (lf 122059750981774) (lf 122059750981774)) (lf 16443662547) (lf 918844288233209928)) (node (node (lf 57727112224777) (lf 1130537660848177232) (lf 57727112224777) (lf 57727112224777)) (lf 1827037) (lf 141303956283577) (lf 954862082686615592)) (node (node (lf 1098981675319574692) (lf 140746884169740) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 7852564517) (lf 3178789) (lf 1117002670830846004))) (node (node (node (lf 2617434119) (lf 1130493675819008012) (lf 2617434119) (lf 2617434119)) (node (lf 57730333810761) (lf 140751448440912) (lf 57730333810761) (lf 57730333810761)) (lf 16175194347) (lf 12215148584)) (node (node (lf 14429905047) (lf 137999850078246) (lf 14429905047) (lf 14429905047)) (lf 16174948557) (lf 139104664576181) (lf 116554675683395)) (node (node (lf 130304007577765) (lf 140754334613612) (lf 130304007577765) (lf 130304007577765)) (lf 8389369941) (lf 141304224719085) (lf 1135017065582231592)) (node (node (lf 136901614297269) (lf 7674584207470803320854) (lf 136901614297269) (lf 136901614297269)) (lf 7047274535) (lf 3227973) (lf 16644636744))) (node (node (node (lf 13490004103) (lf 1130511268139532302) (lf 13490004103) (lf 13490004103)) (node (lf 1679563) (lf 1153052358839484472) (lf 1679563) (lf 1679563)) (lf 1974385) (lf 1425475)) (node (node (lf 1400995) (lf 17181925552) (lf 1400995) (lf 1400995)) (lf 102762974726248130400632900) (lf 9298276040562678857908) (lf 17046437955)) (node (node (lf 131403384971407) (lf 747672310840082440) (lf 131403384971407) (lf 131403384971407)) (lf 1585320401457348688) (lf 141304358969585) (lf 12215222316)) (node (node (lf 2072765) (lf 96768029818916) (lf 2072765) (lf 2072765)) (lf 108807456308923179341512744) (lf 3424597) (lf 138552827412566))))) (node (node (node (node (node (lf 155653) (lf 16644964464) (lf 155653) (lf 155653)) (node (lf 1614019) (lf 1153022670682914852) (lf 1614019) (lf 1614019)) (lf 132506789404873) (lf 3342681)) (node (node (lf 9597722763) (lf 137999715434516) (lf 9597722763) (lf 9597722763)) (node (lf 44535388921925) (lf 140750642266180) (lf 44535388921925) (lf 44535388921925)) (lf 1657386792662171728) (lf 138550679928899)) (node (node (lf 88255274414891845003001860) (lf 1130531062167699512) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 134155184283858) (lf 140204444672243) (lf 327696)) (node (node (lf 1071953480082833550) (lf 96766150770696) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 827459) (lf 141304291885296) (lf 16644407340))) (node (node (node (lf 1597587) (lf 139654621364296) (lf 1597587) (lf 1597587)) (node (lf 8412670172896167502018) (lf 9076861023945032040484) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1941613) (lf 3195245)) (node (node (lf 1140973575) (lf 138000521674774) (lf 1140973575) (lf 1140973575)) (node (lf 130305886822541) (lf 140753326932038) (lf 130305886822541) (lf 130305886822541)) (lf 141303419314385) (lf 16107724912)) (node (node (lf 1035923583015338118) (lf 16845045830) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 48934106603593) (lf 9372063017957968232630) (lf 136352864206864)) (node (node (lf 64325255864341) (lf 1153035862943596552) (lf 64325255864341) (lf 64325255864341)) (lf 1990819) (lf 3326221) (lf 2080942))) (node (node (node (lf 11074117765) (lf 137997836664840) (lf 11074117765) (lf 11074117765)) (node (lf 57729796874311) (lf 936849889374634040) (lf 57729796874311) (lf 57729796874311)) (lf 139104396091565) (lf 3391869)) (node (node (lf 46732801122323) (lf 1130531060825522212) (lf 46732801122323) (lf 46732801122323)) (lf 1712209) (lf 9224480056519836713138) (lf 954875276826345539)) (node (node (lf 8633859947400709554314) (lf 138004682096728) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1827019) (lf 1121531563521933496) (lf 16644489256)) (node (node (lf 135802102669463) (lf 1153029266276384782) (lf 135802102669463) (lf 135802102669463)) (lf 15638241445) (lf 3162407) (lf 13423263816))) (node (node (node (lf 11208302727) (lf 137998105100300) (lf 11208302727) (lf 11208302727)) (node (lf 114912455598217) (lf 1108015262517346412) (lf 114912455598217) (lf 114912455598217)) (lf 17114734831) (lf 109964249595944)) (node (node (lf 1515657) (lf 140754334040102) (lf 1515657) (lf 1515657)) (lf 14430150867) (lf 136905641205941) (lf 139652205404244)) (node (node (lf 6936768500368374268044) (lf 140754334679156) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 16980353229) (lf 9445872513900345000124) (lf 139651667558440)) (node (node (lf 1548459) (lf 140747555258390) (lf 1548459) (lf 1548459)) (lf 6912794663) (lf 3211591) (lf 131955086458956)))) (node (node (node (node (lf 1106053) (lf 2081016) (lf 1106053) (lf 1106053)) (node (lf 46734412161093) (lf 936838887815823396) (lf 46734412161093) (lf 46734412161093)) (lf 136905372803273) (lf 3375457)) (node (node (lf 13624270987) (lf 138001863180308) (lf 13624270987) (lf 13624270987)) (node (lf 59928820162573) (lf 1062957271447437380) (lf 59928820162573) (lf 59928820162573)) (lf 141303419363561) (lf 13691543628)) (node (node (lf 810742502000967812) (lf 1130538758749208632) (lf 810742502000967812) (lf 810742502000967812)) (lf 65426915254343) (lf 140204444672215) (lf 17045979152)) (node (node (lf 131953275027628) (lf 1153022668803866632) (lf 131953275027628) (lf 131953275027628)) (lf 1892581) (lf 3195139) (lf 7822320301741961707564))) (node (node (node (lf 1409359877) (lf 1144031967324061780) (lf 1409359877) (lf 1409359877)) (node (lf 8412670172895966150788) (lf 1044931881714122790) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 62129722466349) (lf 3457393)) (node (node (lf 95667109314694) (lf 1130531059885998102) (lf 95667109314694) (lf 95667109314694)) (node (lf 8707854107422429315212) (lf 9076861048134287851600) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9445818464107210014928) (lf 16912769148)) (node (node (lf 22542605918217) (lf 138005084799046) (lf 22542605918217) (lf 22542605918217)) (lf 1549291054346977352) (lf 141303956300021) (lf 16643784720)) (node (node (lf 134702322573477) (lf 1153049057083326472) (lf 134702322573477) (lf 134702322573477)) (lf 7852597349) (lf 3522833) (lf 112162266251316))) (node (node (node (lf 1105927) (lf 1130533257969762312) (lf 1105927) (lf 1105927)) (node (lf 57729259986953) (lf 107763951403076) (lf 57729259986953) (lf 57729259986953)) (lf 9298240007368016167116) (lf 3383707)) (node (node (lf 1237015) (lf 1130538757407031332) (lf 1237015) (lf 1237015)) (lf 62128917192781) (lf 13724936101522781667380) (lf 1080976073842098252)) (node (node (lf 164933992292364) (lf 1130534363923857512) (lf 164933992292364) (lf 164933992292364)) (lf 2056395) (lf 2089211) (lf 16912449576)) (node (node (lf 1107986675685277862) (lf 90165859352596) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 16443547845) (lf 3391789) (lf 16107618416))) (node (node (node (lf 1122313) (lf 1130533258238197772) (lf 1122313) (lf 1122313)) (node (lf 114362699776136) (lf 140749836959800) (lf 114362699776136) (lf 114362699776136)) (lf 140203773485231) (lf 117660831105064)) (node (node (lf 1810621) (lf 138002669371472) (lf 1810621) (lf 1810621)) (lf 14430134419) (lf 139104664330421) (lf 136353803845699)) (node (node (lf 97318524510375) (lf 6789140484234552836104) (lf 97318524510375) (lf 97318524510375)) (lf 794719) (lf 9445881521099734106334) (lf 139652204494888)) (node (node (lf 2056363) (lf 6789149506826970382372) (lf 2056363) (lf 2056363)) (lf 16577847527) (lf 3342663) (lf 131955623329876)))) (node (node (node (node (lf 1597573) (lf 1117004871196311624) (lf 1597573) (lf 1597573)) (node (lf 97926681079912863791333380) (lf 8707800041680603316260) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1117020816129425608) (lf 3514795)) (node (node (lf 81000834017446539126980612) (lf 138004279394324) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 100344827885064449117683724) (lf 1153051260133146692) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 141303419363505) (lf 14228676692)) (node (node (lf 8412526040113556504708) (lf 138001863344196) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 135804653068439) (lf 136905775308983) (lf 13422362640)) (node (node (lf 12148170899) (lf 8560172030501967134728) (lf 12148170899) (lf 12148170899)) (lf 1876131) (lf 3326211) (lf 13423198280))) (node (node (node (lf 2483134469) (lf 1130481580922486792) (lf 2483134469) (lf 2483134469)) (node (lf 98531217821732469624815622) (lf 1153029267886997542) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 132507057873101) (lf 3277173)) (node (node (lf 44531361882121) (lf 1130538756467507222) (lf 44531361882121) (lf 44531361882121)) (node (lf 16040681615) (lf 1108015258624950360) (lf 16040681615) (lf 16040681615)) (lf 1990771) (lf 2080931)) (node (node (lf 57727112241161) (lf 1130531063778312272) (lf 57727112241161) (lf 57727112241161)) (lf 778315) (lf 141303956299961) (lf 109962840309800)) (node (node (lf 9002857885867424759972) (lf 7674584201973245181964) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 7315693637) (lf 3277079) (lf 17047126068))) (node (node (node (lf 1543626759) (lf 140754333794312) (lf 1543626759) (lf 1543626759)) (node (lf 57730333745221) (lf 17181311046) (lf 57730333745221) (lf 57730333745221)) (lf 1957999) (lf 112163272884240)) (node (node (lf 14429642899) (lf 1130511269750145062) (lf 14429642899) (lf 14429642899)) (lf 62128917192721) (lf 136905641320661) (lf 139651668533324)) (node (node (lf 95119232770189) (lf 1130534364192292972) (lf 95119232770189) (lf 95119232770189)) (lf 6510321741) (lf 1711436585663037532) (lf 963880277192015912)) (node (node (lf 1515577) (lf 140751447654420) (lf 1515577) (lf 1515577)) (lf 7449944167) (lf 3547567) (lf 136352865108040))) (node (node (node (lf 79791760605864921497911300) (lf 1130485979371716622) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1044949476249731208) (lf 1153049060304551992) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 16040911023) (lf 11544059948)) (node (node (lf 319523) (lf 138004682637422) (lf 319523) (lf 319523)) (lf 48933972254741) (lf 9298276040563618382004) (lf 131952334995552)) (node (node (lf 131403519221903) (lf 1153011673687425032) (lf 131403519221903) (lf 131403519221903)) (lf 12986944728738600517712) (lf 1148555360443678942) (lf 11678351404)) (node (node (lf 16980091061) (lf 1153012775078117412) (lf 16980091061) (lf 16980091061)) (lf 1908841) (lf 3178833) (lf 14362083414)))) (node (node (node (node (lf 1597575) (lf 9298113886230101524552) (lf 1597575) (lf 1597575)) (node (lf 125907840344261) (lf 1153035864822644772) (lf 125907840344261) (lf 125907840344261)) (lf 16040960235) (lf 3178857)) (node (node (lf 13758472325) (lf 138005219033108) (lf 13758472325) (lf 13758472325)) (node (lf 112713566560397) (lf 140751447654470) (lf 112713566560397) (lf 112713566560397)) (lf 132507057856689) (lf 786499)) (node (node (lf 100617059360903) (lf 1130537660042870852) (lf 100617059360903) (lf 100617059360903)) (lf 135254360342678) (lf 140204310323383) (lf 16107044880)) (node (node (lf 8929043885775664726162) (lf 1044909887320539144) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1892515) (lf 3178761) (lf 1425504))) (node (node (node (lf 4630814725) (lf 1130494775062216712) (lf 4630814725) (lf 4630814725)) (node (lf 48933166964805) (lf 1044926379995103270) (lf 48933166964805) (lf 48933166964805)) (lf 139104396091621) (lf 3309943)) (node (node (lf 1543675923) (lf 1130504672546062372) (lf 1543675923) (lf 1543675923)) (node (lf 130855844003982) (lf 9076861061328427384936) (lf 130855844003982) (lf 130855844003982)) (lf 16443662515) (lf 954873077803057187)) (node (node (lf 57728185999369) (lf 1130538760359821392) (lf 57728185999369) (lf 57728185999369)) (lf 1810643) (lf 136905641238713) (lf 963869282075574312)) (node (node (lf 1098981675520925860) (lf 9076861010750892507148) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 6778560549) (lf 3195173) (lf 8855392017465150701620))) (node (node (node (lf 4764917767) (lf 1130494775330652172) (lf 4764917767) (lf 4764917767)) (node (lf 48933703852041) (lf 127555160834136) (lf 48933703852041) (lf 48933703852041)) (lf 132507192090799) (lf 12214362152)) (node (node (lf 963870385950048390) (lf 1130531060959739942) (lf 963870385950048390) (lf 963870385950048390)) (lf 16174948553) (lf 139104933028069) (lf 116561319559252)) (node (node (lf 103915728511117) (lf 1130537662861443182) (lf 103915728511117) (lf 103915728511117)) (lf 8389369933) (lf 141304224719069) (lf 139651399090216)) (node (node (lf 16711622839) (lf 936845489583292438) (lf 16711622839) (lf 16711622839)) (lf 7449927751) (lf 3260741) (lf 138551887888456))) (node (node (node (lf 13490004101) (lf 137998239318030) (lf 13490004101) (lf 13490004101)) (node (lf 15772262603) (lf 1153055657374416952) (lf 15772262603) (lf 15772262603)) (lf 62129856946281) (lf 16644423747)) (node (node (lf 1466531) (lf 1130511270958104632) (lf 1466531) (lf 1466531)) (lf 102762089264516544363790356) (lf 2023543) (lf 139654083772483)) (node (node (lf 131403384938639) (lf 8560036922513145774088) (lf 131403384938639) (lf 131403384938639)) (lf 1585320401457315920) (lf 141304224751857) (lf 112161729380396)) (node (node (lf 565315) (lf 1044931881579905060) (lf 565315) (lf 565315)) (lf 13282128667113555558440) (lf 3473749) (lf 17047404630))))) (node (node (node (node (node (lf 155655) (lf 138554572243056) (lf 155655) (lf 155655)) (node (lf 1663171) (lf 7674728330355460833316) (lf 1663171) (lf 1663171)) (lf 136904835915977) (lf 3359067)) (node (node (lf 11476770955) (lf 137999849668628) (lf 11476770955) (lf 11476770955)) (node (lf 59928551710789) (lf 936856480538820676) (lf 59928551710789) (lf 59928551710789)) (lf 1657386792527921232) (lf 17047142467)) (node (node (lf 88255274414894044026257412) (lf 1130533261190987832) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1098999269653364932) (lf 136905775538391) (lf 109955994943504)) (node (node (lf 1071952929991475342) (lf 1044931879700856840) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 942183) (lf 141304291852528) (lf 138550008840236))) (node (node (node (lf 7158066364012550996100) (lf 9298113888429124780108) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7822338331541218279556) (lf 828759099599945766) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 68727060930667) (lf 3244397)) (node (node (lf 1215980696489771014) (lf 1130504671606538262) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 8707854109071898132676) (lf 140753863868486) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 141303419314353) (lf 2031779)) (node (node (lf 1035927981061849222) (lf 138004279394374) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 53332287348809) (lf 9150697582724241866934) (lf 136353132675088)) (node (node (lf 64324987297813) (lf 1044909887320686600) (lf 64324987297813) (lf 64324987297813)) (lf 8929278100447367282850) (lf 3162383) (lf 136355549397104))) (node (node (node (lf 13221601413) (lf 1130517864806744072) (lf 13221601413) (lf 13221601413)) (node (lf 44535120453641) (lf 101166881636408) (lf 44535120453641) (lf 44535120453641)) (lf 132507057627309) (lf 3416479)) (node (node (lf 1243039680132456466) (lf 1130533259848810532) (lf 1243039680132456466) (lf 1243039680132456466)) (lf 53331750395977) (lf 2007157) (lf 963882483530252364)) (node (node (lf 1417261) (lf 138005084799064) (lf 1417261) (lf 1417261)) (lf 2056415) (lf 1153058410315186360) (lf 13422362664)) (node (node (lf 135801968418983) (lf 140747018387470) (lf 135801968418983) (lf 135801968418983)) (lf 16443613413) (lf 3260711) (lf 13691699276))) (node (node (node (lf 10134610055) (lf 1130517865075179532) (lf 10134610055) (lf 10134610055)) (node (lf 128106595131529) (lf 882806687940509752) (lf 128106595131529) (lf 128106595131529)) (lf 140203907735727) (lf 112163272884264)) (node (node (lf 12349259912) (lf 138001058758712) (lf 12349259912) (lf 12349259912)) (lf 16309199059) (lf 136905641074869) (lf 117654187327555)) (node (node (lf 8707709976289488486564) (lf 140754334695542) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1810637) (lf 9445872513899808129212) (lf 963886874261880872)) (node (node (lf 2056381) (lf 1153035863883120662) (lf 2056381) (lf 2056381)) (lf 16040927463) (lf 3227975) (lf 16644669516)))) (node (node (node (node (lf 1138821) (lf 17047715964) (lf 1138821) (lf 1138821)) (node (lf 46734412128261) (lf 140748494782500) (lf 46734412128261) (lf 46734412128261)) (lf 9150666052579048063176) (lf 3408225)) (node (node (lf 909820592747806859) (lf 16844898324) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 59928551661581) (lf 140750642413636) (lf 59928551661581) (lf 59928551661581)) (lf 132507192074449) (lf 13690830915)) (node (node (lf 1026919682631049378) (lf 140754334187576) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 48934106488855) (lf 140204444672183) (lf 11543085072)) (node (node (lf 16107577518) (lf 882780298453483528) (lf 16107577518) (lf 16107577518)) (lf 1925349) (lf 3219847) (lf 7822338316140471222316))) (node (node (node (lf 2483101701) (lf 1117024663211212884) (lf 2483101701) (lf 2483101701)) (node (lf 12027736550504451858498) (lf 140749300875302) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 68726792233005) (lf 3482023)) (node (node (lf 9346855575561) (lf 1130533258909286422) (lf 9346855575561) (lf 9346855575561)) (node (lf 14027415695) (lf 1153055658985029712) (lf 14027415695) (lf 14027415695)) (lf 9445818464107210014896) (lf 16912449603)) (node (node (lf 57727112241189) (lf 138005219033158) (lf 57727112241189) (lf 57727112241189)) (lf 778333) (lf 136905775554793) (lf 136355548889104)) (node (node (lf 103916265447589) (lf 9076861008551869251592) (lf 103916265447589) (lf 103916265447589)) (lf 7047258181) (lf 3195157) (lf 131953475846196))) (node (node (node (lf 1006706695) (lf 1130534357481406472) (lf 1006706695) (lf 1006706695)) (node (lf 48933703852101) (lf 140750643134532) (lf 48933703852101) (lf 48933703852101)) (lf 9298240007368016167084) (lf 1335312)) (node (node (lf 5838659603) (lf 140754334023716) (lf 5838659603) (lf 5838659603)) (lf 53331750395921) (lf 13724904574675183108148) (lf 136353132675139)) (node (node (lf 1351139264859242508) (lf 1130537662458789992) (lf 1351139264859242508) (lf 1351139264859242508)) (lf 1126021967398977738) (lf 2056435) (lf 2080808)) (node (node (lf 1107986675685277846) (lf 101160975794196) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 16443547813) (lf 3178809) (lf 2031798))) (node (node (node (lf 22541129293831) (lf 1130537656284774412) (lf 22541129293831) (lf 22541129293831)) (node (lf 1044949476249731208) (lf 1153035866164822072) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 16040943791) (lf 131954482479144)) (node (node (lf 14765490316) (lf 16845766744) (lf 14765490316) (lf 14765490316)) (lf 8929188018558074372242) (lf 134705544077493) (lf 1135024766928781398)) (node (node (lf 97318524510351) (lf 7674584199774221926408) (lf 97318524510351) (lf 97318524510351)) (lf 1827031) (lf 1153061709118619886) (lf 136353803845672)) (node (node (lf 137451571396778) (lf 7674593222366639472676) (lf 137451571396778) (lf 137451571396778)) (lf 16040911015) (lf 3391821) (lf 16644735060)))) (node (node (node (node (lf 1138823) (lf 7896161336625625464904) (lf 1138823) (lf 1138823)) (node (lf 97926681115941660810297348) (lf 8781587017975575740452) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1117024664621465800) (lf 3539297)) (node (node (lf 11610988683) (lf 138004547862548) (lf 11610988683) (lf 11610988683)) (node (lf 100344827939109294114947084) (lf 1153052359644790852) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 132507191877809) (lf 14362001475)) (node (node (lf 10847144904496058220550) (lf 1130531062973005892) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 135254830145746) (lf 140204310421719) (lf 13690830864)) (node (node (lf 16308936883) (lf 1153029265873731592) (lf 16308936883) (lf 16308936883)) (lf 1925351) (lf 3350935) (lf 13691633740))) (node (node (node (lf 4630618117) (lf 137997836255240) (lf 4630618117) (lf 4630618117)) (node (lf 12027736550504384708614) (lf 936839987327451174) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 132507057873069) (lf 3342709)) (node (node (lf 1225023080250851340) (lf 140754333909014) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 16040845455) (lf 140753326932056) (lf 16040845455) (lf 16040845455)) (lf 7986913395) (lf 2080835)) (node (node (lf 31338833158153) (lf 1130533262801600592) (lf 31338833158153) (lf 31338833158153)) (lf 680011) (lf 136905775456441) (lf 100067638149160)) (node (node (lf 1098981675520925874) (lf 1153022669072302092) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 7315693605) (lf 3326231) (lf 7822320306140008218676))) (node (node (node (lf 2617368583) (lf 1130481581190922252) (lf 2617368583) (lf 2617368583)) (node (lf 48933166948361) (lf 114361021169744) (lf 48933166948361) (lf 48933166948361)) (lf 1648379043718709350) (lf 16643547152)) (node (node (lf 12282159239) (lf 137999849930790) (lf 12282159239) (lf 12282159239)) (lf 12396716465226405969936) (lf 136905641320629) (lf 963886874261880899)) (node (node (lf 103915728511141) (lf 1130537662727225452) (lf 103915728511141) (lf 103915728511141)) (lf 8389402717) (lf 208915598835804) (lf 1080973869248479272)) (node (node (lf 171527639564328) (lf 129749620555796) (lf 171527639564328) (lf 171527639564328)) (lf 7986815079) (lf 3178821) (lf 17047683254))) (node (node (node (lf 9740205152082650513412) (lf 1130494775464869902) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1663051) (lf 9076861034940148318264) (lf 1663051) (lf 1663051)) (lf 17114718383) (lf 13087637548)) (node (node (lf 1351843) (lf 138005085290612) (lf 1351843) (lf 1351843)) (lf 64327403610133) (lf 9150688575524852891828) (lf 131954482479200)) (node (node (lf 96218744414351) (lf 792724803009429512) (lf 96218744414351) (lf 96218744414351)) (lf 12986944728738600517712) (lf 141304359002361) (lf 98967589650476)) (node (node (lf 1548461) (lf 828759099465728036) (lf 1548461) (lf 1548461)) (lf 13282160193960349040712) (lf 3211601) (lf 131955757547606)))) (node (node (node (node (lf 1204363) (lf 1117010368754532424) (lf 1204363) (lf 1204363)) (node (lf 117111478853765) (lf 1044925280483475492) (lf 117111478853765) (lf 117111478853765)) (lf 15906726091) (lf 3211625)) (node (node (lf 13758734477) (lf 17181925396) (lf 13758734477) (lf 13758734477)) (node (lf 130306155323589) (lf 127550328864838) (lf 130306155323589) (lf 130306155323589)) (lf 141303419347153) (lf 1597536)) (node (node (lf 127005875364007) (lf 1130538759554515012) (lf 127005875364007) (lf 127005875364007)) (lf 135254830145686) (lf 140204310192311) (lf 2031632)) (node (node (lf 1482805) (lf 1062924286098456584) (lf 1482805) (lf 1482805)) (lf 1990891) (lf 3211529) (lf 16107552880))) (node (node (node (lf 9463472261) (lf 138000521560072) (lf 9463472261) (lf 9463472261)) (node (lf 57729259987013) (lf 140748629147686) (lf 57729259987013) (lf 57729259987013)) (lf 132507057823949) (lf 3449251)) (node (node (lf 14161207443) (lf 1130511269615927332) (lf 14161207443) (lf 14161207443)) (node (lf 1071978771065159822) (lf 9076870070726705397868) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 16577880275) (lf 963880282359513160)) (node (node (lf 11745468587) (lf 140754334384208) (lf 11745468587) (lf 11745468587)) (lf 1810635) (lf 141303956185273) (lf 1490984)) (node (node (lf 101717107957927) (lf 7674584203072756809742) (lf 101717107957927) (lf 101717107957927)) (lf 15906709733) (lf 3260709) (lf 1117009267900710964))) (node (node (node (lf 4765048839) (lf 138000521592844) (lf 4765048839) (lf 4765048839)) (node (lf 57729796874249) (lf 135251742343256) (lf 57729796874249) (lf 57729796874249)) (lf 140203907735783) (lf 1335336)) (node (node (lf 1237129) (lf 1130533259983028262) (lf 1237129) (lf 1237129)) (lf 132505178579145) (lf 139104933028053) (lf 136353670520916)) (node (node (lf 130304007577741) (lf 1130538762373087342) (lf 130304007577741) (lf 130304007577741)) (lf 14832804045) (lf 141304224653533) (lf 954875276826345512)) (node (node (lf 16711622837) (lf 96767090294806) (lf 16711622837) (lf 16711622837)) (lf 7449927719) (lf 3293509) (lf 17047289928))) (node (node (node (lf 109960357789828) (lf 1130533258372415502) (lf 109960357789828) (lf 109960357789828)) (node (lf 1925323) (lf 936856480001867844) (lf 1925323) (lf 1925323)) (lf 62129856946257) (lf 12080930868)) (node (node (lf 29140078370853) (lf 138001057890360) (lf 29140078370853) (lf 29140078370853)) (lf 102762974726248130400632852) (lf 205616661282902) (lf 138555109113923)) (node (node (lf 792729753094504590) (lf 1153012773199069192) (lf 792729753094504590) (lf 792729753094504590)) (lf 1585320401323098192) (lf 1157564759124410608) (lf 116559775957036)) (node (node (lf 581699) (lf 140749300858916) (lf 581699) (lf 581699)) (lf 13282160193960348811304) (lf 3178841) (lf 2031712))))))
set_option maxRecDepth 524288 in
private def p19978 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2dcc1858231046907061f581c1142118e628283a68c37014c5d244bd897a07ba0e3c1c703dd01e6506805307022d32001ca1300f2000c119c2331789000e0018a1d143618e4506438b8c86186c1c54bb1877e2eea50ec3bf07d22eea0e0c0f9024a27e40b889bf009e07041e183c1140e28640188b8f0a0601ca0e0cbb11439000e50681c100060fac4f781311789000e0018bc5976e2802001c05303fe04c44f789f901f2000a0e0ca0d046628040e083e9143618e60298a11174a08c62f186410b3a0e420e0ca15142227e40298639038227bc1f285a901ea014c1188391972201ca118c1ff0b3e168c32185d30c3617b41c88231046916a602985a913b6071431cca1b174a178c320859d00e600c450383c30c7116a602981ff061e16a411a4ba98bca2d2231cc411094e28721c8c391096a10441c584911751070602981ff01f20fac0e0812713b6070c50d8b7d062616a62f185e90c8218a42ce85b500e600140684233941a014c0ff813113de27e407c83eb000704945cf8171142e26fc1ee82330bc6179c32086390b3a16a4053800300e52f0e07a805107c70f8c08c4bc1883a11425dfc1c3024d2ef60fe8031042d2eee208849914392ee606880bd13952ede29f8a1c976b0bdc4e54b3b828607ba281cb3b0bb113fe281838709fd2ece0188b8e80f301e45094bb187d6129c2084baf81ea0f9408c4bad87d60702118c30b0a4d01e6506823113de014c03c8bab8b46174c2f68b489753106c50b4231941a014c50880790b46174c2f68ba514360fac07c823113b607240934ba583fe0f841868234846307fc1878230973f05cc57b4a37809a2e944b7806300ca28344ed89ef146e2e7c1248a10973f2e7c50881ff061e2e6411a4ba5942a2e9409a807113f227bc5d48a0d07b207fc03589db009a284418782350bd6182c31083f6975311ec23e818f02e6285a5d2cba5174f098450846238b46174c31183fc974b2e4450683d9009a2e8e5c68076974319042ce8076973f04cc0728a0096bf182c2e4421596be175a0afc15f01420a0c1528a07006208525cec00d002e0eac50a83af02be281c15280a097370eac1fe4b9997260ff25cbc3fd172b2d1c5c9cb290c392e4601689ca971f07f41dc82f3042d2e362d18b8b8ba617b45a3431f83fe08c218ec31d06860c7a5c4c04300fd2e1e25c83cd074d2e1617a821697072df45bfcb7f01a12e06018807696ff06f42f44b7d87c20c4c11a4b7b96ca014c31080770b43182c2d04b79878214f420a4b2181e62c825bbc4f1032e13d259ec6390b51045e07a8131022e2cf403b4b7587b6016c08c4b73897214c42934b7181ea02f408c80d116df171c0dec6290b6906e60de81e303712db61b7831696d70dcc232856c96d30d0419d857096cf143c2b744fb81ee011408644f589f60e4427a408d85820ae404680ac96cb0f641fe4b6387a204525b0c5d30c452d7e32085e3168d28de1ec83db146d040e07980350292040a5acc4b916b12d7604280ac96b7021405045298a9a152c2c145258a4a0e642944b5987da15ac2914b5786c60c125aac5230a42072418c4b53838a0c625a8c2e709892d3e2f286338c8618ca5a6cb47166a01e259bc053166d2d2e00d83a696930f945a3c1ff04652d160ba818e968707fc02f82348c6b16fc31486349683064c0f74b3f81f20fbc1d34b3d8c8a167259dc6430b3d2ce6322861c966f07fc1198075166b178c320859c9667097c12288448c7f242c0d0889a8bf718fc2fd4b3187ce1042597c0f315b6041a2aac3570aa92cb60fe8214965707fc1174b298c82178a593c0f302052c8e2a78b22964b07f41d7825104292c8e25d834e964306841d8803902092c7e1d7825507f92c7607a805b022e17160eb85c50c82173a198c13f011602b214cc42f0ab10a5614a833105312c6e2a5836109be15a22b3c3650acd2c662a8837308d615ca58bc54b0aca159c25c83c7074d2c5607b8041079e06c4089458f8b3e1636005858f0b192c4e1e2841296230ec408141c181f207040934b0f80da039a57bc0f907d604920bbc08b02ee02b2004c00900022bda586c19b03dd2c2e27385449613064c0e64b0782e20492301c5bd0ba1164e2c9860306552c1607c81268aeb15342ba4b01840a2c02581c20501ee01240134b01845a0b641154aff86be0d3a57ecafb07f9170e00380010b8516be32185ae95f716f430f4af987a2012411445df8c16177a090c0f902412b5e1b4834e8b87032456b832a8b7b190c2de45978b2e170a0b6c16d03dd2bde1d783fd15aa085a57ac6290c052bce004800115b2085a578c1e701dd16e6077834103dd166e2dc859b0c1a0dea577c3f1024d04a607c812895db0e7c2794aeb827e060a574c35f06052b9e56e837a95cb15341b984770ae50c261b183088b6318a42d846278c72189a56bcad70b5d2b8e2a5856695c3190c2ec4adf8c4e18e42ed45cd8c8e173256ec37d0c1d2b6e2ef860b0b812b6619585d915af190c300456f8a9a15ba56ac5d90c86187a569c41d089d18b609f818088330e342914417882e0e3420c45998b3218b2568c1e9030d2b3e07d80fd03dd2b3609f81689597081c104834e9593064c563c13f03e207ba322c6410b89186604880b68b17162c30c838a86ff0b94182437d8c8e1912197c37f065e0df2562c27f0571) (ReplayFast.packedGroup 6 0x27e61f781248c9b0cec326400b8b62002a326c33f0575191e5658b228c770fc45aa411780a2045a317c24d16f50f8e1ed83e28b6b01442da45d9840a1762314c2491769115e1f384568c2b01445034613840a2e1a305c05f16bd18260798b10820303cc080410781e6041a082c0f3020908460fe8210842707f4109421983fa086208dc0f5023508d60ff8234846f07fc11b45d584aa27e22d6c5d50b59174e30a86128b2b174c2ca45a58ba616922d1c5d30b4517ae30585ea8be718bc2f945ab8c5e16aa2c8c6470b2117be32385ee8673193419c46078c5218ea19cc6070671164630483388017164400545958b2a002a03cc05900f12ce602f8bae8c37092c30d4b2181ee2d8a1dbc54f16a1040e1db8102962715345b54b0780be2d222b3c54b0acd2be609c8b2095ef0fac589417780d205da262c54f0989051607d81448adb15342b645718a9a15c22b9c54d0ae5049607c8124824703e4091411581ee0452089c0f70225043e07b810e822303dc0884227840a089a116c2050459108e2a884228acb152c2b245638a96158a2b0c54b0ac1067607e819c85df0824177410d81ee04322b4c54b0ad108a61028228844b081411245b380d616ca50cc373143128360358bac93b701a457b4605840a2be22ecc2a1045108be1ec81ff173208ba0afc2550c09000e0af80df000504661ed80f50bb20462001c9db000601745064aef80ca03e45834ac5867e0afa50dc06500fd284623e83f680b7016c07a8b7316de2dd2500c255170927e601d8b8485470f2415149ef80ca2dc22e5c5d30b95272e056818b16ba063c04584a102d526fe13d82aa936b0fb45ce496f883a2b12321c3710ae9000e5068003142209244e583d903fe190c5bf44ff89fe17a2321c0df02bd181601d8b1f15aa2e121f1c13307c6176659c83fc8b6703e40e48aee8b532e4c1fd432186920c820afc96f02be014c506415f800625bc2d4813d140203844ed815f1395049e07c8127024a06fc0b6415f800625bc50685a9026a27bc07c813d140227e42d9806902be286c0e183f11776048a0afc00312de16a409a89ef00d226fc006824d03fe2df418985e50c0a190c05785d902be26d22d9c96f017a000c506824d03fe16a409a89ef027a28045b885b314352dc607c8b708b5325bc0018ba70b512f1e17d8bc58c1e17e632385f8970b07f41d78b84972b07fc5ca4b2396460d3c05f82ee97730dcc1a745a992de28340298bb90b51085e0fe8216977f03d408c4bbb82e60af25cec56b0a4128de057807482bf27e44b78003002e2e740af8a369773168c2e985ed00062ede1ec8b46976b0eb45b24bb1805a01da5d5c0a9004d2e56187823497170f645ca4b7187e22efa5b0cad516c92d362d18b6107f5286623b85748a07140c03b4a1780b62dc2320c35f0609115e248841280071904001896f00ca27bc03189db141a0f9407a804d03fe2844187845680072834001824b1421281e0d285b48c4b190c3124641941a000c11c8a11049608f44b78b89140d115e22b811a858309ec1a742bd857a0d1416045b5826217141f145a7814e19042d344578b96174c2f682368007000c2da80e508ad285605e8a1385ea00ec06444579426115c00145e38972148222bc5b501c2115c4f7804d13b628341f28bb088af16d4026806b13b625bc50684570a6e14f45088a1b14320c3c30d85e30c8217fc5d5445787d628345c5847b13f2124424e8a17142a0f7403c841b0bd6182c22b4605805a2d322daca0d0c0a01944f783e500c6276c0ff804d0b692d365a6807297070e045a34b4d8b46174c2f6831e8c0b25bc506804d01ce01ac4f78a0102622d322dbc02d070916ce1898b828007000c4b78a1301be28342d989db14220c3c02e82670c0a281a2d9c5b300ba01fc0218a071396284418785b68463017c1184605939616de05e82f501a20cac2db85d30c092ec60ff85b594220c3c11a85e90c5216d45dc422b840a08aa5d4c3e908212e461a48345062d18f60f4817e8c571764321805f175116ce06f89da80df19042d94003942601bc00142a3840a011c15144ff8c5202f45c84231974a08cc1f1406f8c562edc03741c184f60afa037c231140227e409889ef0c5601bc50683eb01f2049c0e085eb0bc6182c320863d0bfe28445d88a1b061a13fa5d8c52f039228644ed830f17572ed419543e381ea0f8a5d0c41b086118ae118862b00de28344f783e503fe04c450080e11422272c5bfc9db017a0c3c5bf8234972316d40684b73817a0342315c23100de27e45cf8a1707d601b45068bb103820f745d08a1488af18ac22b42318462283257bc17115ed08c65c8823096bf07fc5be8baf04672d7c2f542318462286c029823316e52e862f5841b0c1618ac22b847b1717104420b83c304d92dce1f08b4685470a9411442318462283214ec2a3053a0d3a118c23113de01445a6cbab00a216a250ec36f069d16a65c88076870b2d24119cba10bc508c650680f907d2014c09381c913b608cc03b800514220c3c06885b50c5217a4118423380a6168c2e985ed046327e40e0cb9f142e01e61ee8b468007284c0018079046608c40e089ef070a28321c8cb8b0b950e1650d805114222e942f186410b3a01441c8423180f207044f789f902622804028838507020fa450e8a15076628645088a0d0b52)) (q (ReplayFast.packedGroup 6 0x1440278a4313b627221c8cb7f0b39089e02b89af0b7e09040238a9282c316745948079154505761e18a92824f2afc02b89af12b205840068029044e2af45e98391137a011c0228a93144a27640968137077a290c5328a7707d6276c09389c902ba013c27d8aad016601cc2cf8ae10bce2ad21c8ca65044e2af401485a714860f7c5518057135e01441c8811a8b4f015c4d789db1392013c04180af00e6169c2ce4227801a003c02b89af026a04ec5218a65144a01240228a93137a09645518057135e089c5ec89c882c32afc0b089bd17a62b025eac24d15452f4e5518057135e092c55a4ac195822a8a0abc157035e0432561c53f15852b0602b89af12b2089c4e48ac1157a04d409e813b148629dc5328a2500d205c40908125037e0e3450ac113022206bc50a4ac180ae26bc4ac8a6513b6290c0968131144a29dc1e281130222055c0a881a9835207ba113c02b015e2f520f0c3dd00a600ac05a8bd3168d058655f8057135e25640b08a25027604b409b802f157a290c5328a7713b628341f589c913d22f6c0a3815d024e2a8c2df80790bca17a457085bd15ea2f540598aad0952063c08e8227082207841d4819f020d089e2df853d156a2b041878b8f06562a4c17882a104c6089a2dfc057135e08e412382410b7d2f560278bd497b7015c4d78161144a299409d8abd0322129c56144fb895206420b0c057135e2f5c53b8161148604d427d4bd780ae26bc09e84fb94ca2af40b6c159167905864ac8a6502c2056408884fb071a0e3c0d4812702da005c0a281ee97ab01e45e9cb3500e505860d78160972b0f3c0894afb807a08fc0828afb16c9030e06a80c2842701040328212967b0f140884a1d85ca2872503c03d077a179c0d08a018bc2165c08245e785ea085a02bc05714c905860b0810c8b7f2ab454983c30bb1084e1f583c5160a04940898ac90221029e1e8811280af015c5218065014e281c5cc8a930b7e2ad2053c05714862dd455f821313922a8c02c80790bce2cf45ca89bd0106280455680b1014d280655a8057148601945cc8a9313b22e544de8033042627245ba8abf154601e42f28ae105ea280410b8abd07520fac5e8c269179f12a42094b998086099403f4b958426272402b8a4316ea2afc55180790bca2b8403289d9007e01fc503826904ca2af455a85d51525281e02b8a430426281a5b0c3d1022116561878ab489ff0564088405781be27a455189d9156a165410989c900ae0f9427f4a1796d60c3c2c9c5930bd1165655a8595157a09245514595956a165454985bf847a2a8a2cac5bf155a12a411c82131392015c07a89d900860f0c33585d90826018c4de83d3154627a4041803303fe02f418785950bda08da2dfcab504862a8a109c9d900c2084c549866b157a010c03f8aa3156a2f3c11c80df13d2163602e84ff861e13fc5b5421396c2163403089590b7e28940208213157a04cc5218aef02e20e3409081110226064c0ab8a1582a207ba109c041142a08e44ed8269078a290c55a8aa3155a04441f28159137a0a2c4ec821317aa175a50ac58d00c201fc0208a2501ca29dc2dfc13902562af44ed8a428b1b018455a89d90b1a2af43358a930076285c0208a25077a039453b81a1020a16fc2d88a1517a5285e030807f04722e62335c04304ce01fa2c6c0df179e2ad44ec815f15260184021807f154607fc11c8b95137a00cc4f4831d017a2dac02e830f142e17943358a430b1a05c404080ac97332e6455e89db14862a8c55a8a1787ca037c4f48a1713b12e665cc8ab4979f0f4c1ed8aef14852e6655183d917a12e565cc8bd7155a2f3c042803f00c201fc11c8b95144a0ec455183d907f618745bf8a4317b305c40564b9580c200fc03f823917322f5c556808502b20284088838d043a2bbc5498b9514852e665eb8085007e01845ec807f144a05640508111043a0d9c5cc4bd7810a00fc0308bd700fe2f64512815905b202825ecc13916c12f5e030803f00fe0acc55f83d5047209945518a93156a2f465e88bd596522dac5e9c0df13d12f461d7861d16c92f3e532806109022afc0ba8b5c972b0f6c5e78b9516a92f3e30f8ae1156a17544ec4b9588f6120455f8b4514c92d860728a768e5b0f6c09a8bbe8e57014409a8bb0842700ec10947298e561cb4191872893f30ebc5b08b4882fb05f44fc4b6396c62d225c2cb8516552dae02e8b948bef134c1d342d7806e0a2c16b45f586f2164430742d785ae17dc2fa8ae116522daa5e6c19303652f2e1f88124876f066c1db4bc982860e9a5ddc34306920afa503c065140e0af25cbc3d9075e2e5a5dac421010e05125d7c0d3004d2eb656a83f6964b0a245924ba789222cc2109c2f504252e761878b72973309ec1534b87892a063a5c2caf50bd10cb65d2830d06592e0e1d5848307ed0cb62f48af50659033e067858c8b532d1c24085a8936b12e429689b496ff2ca45834b49806e2d225bec3b9042d10561f485370829285e1878a16962300fc03f45e387d214bc2f149f7962227da5bdc30306920aa210ac3d904292dd60328a06880308a411383cd06090ffe200838107fd2dc61e489be96df23041a74b6b97062cb25b1cad516a92d7e5aa83af0076187c570821696ab0ebc1fd4b51960e08ce1198b3896930a2c5924b2386860d2415d4b1193fa04cc4f54a0782e6) (q (ReplayFast.packedGroup 6 0x308e0f4816a8a27142428983a69843116c23083a688c707c40c4810b027e059a22ec45d08c60e9a16bc23b05ad30261308c088b5309142d44bfb89422fea5ebc05117ad2f6e1258bda95f70ef457d49f9848a27e25b1c25116c52e5e11f8b9697d3139c5f44b4d879a2d325b8c27b16e128461ea8a10980b0eec60244fb80a613ea55ec2ed1579305e0f981b6873f04cc1cf472b84c21caa0f0c24703c10f7e1e183de828b04ec0a245e78076179a60ac1f5182d29de1b98c148c0700f43014a2586d229da087c3cf021d0d6e1ad8a249767095c5d94421807610825b0c04916c12b0e1b48ac2964301245904c1f8a9607ec2b4844908720d3c17583a6983b0d54166837a97d3064c5f44b4d844a0d9c5a64b7196e20aa24dec1951379306e55a88698b122b92019c869069d002e0418033001530662738304982f13842b149bd8302060c04289bc92b307c44ac81b4982b11c4285856c98270b6c4df4c1184f60ae2607c4670add18e62858638981b00c41d7862e981700bc1d8862e98130ebc5d68bb294230eac5084c0786be09ec50e4c05834e04122d4c05f0b51300e26f85649803019c06e4a01877a00f45004bff80c20aea500c421034e2802593c03d077a2c9a5a5c01d16952b9e573855897fb0a7c3024163808a058a5fdc55b0b012a8e0248aa297db12741f58bec82c70f2c0b1811097f3115c1614bf784d601fa5d4c53717512a8e0ad8aa297eb0f145e74bf380a6175c59484fa97e3028c15d4bef825a01d25eecbdd060909f61fb8ad516910326123827c8017002c0644bed877e104a5f5c50d062d0e16187838497bf0f24021826517bd2bb6576844e97d3076c0db4be785e619a20a2c05302892f8e029823497c30f5c1fe4bdf853e08a25edc053026e01da5ebc13100ed164e1cb8452887f0c342c98ba4821f06c40874435886a10fc1d34a778afa29da5eac57d03f60da45618ae309a62e325e9c4e706112f061728302973f081410382a6971b10f421983a6970f136c27583a689ef0e641c684f6970309ec5a682a68c2f0cbc05b85ad8b5a185a038c07101752df6202826a969b0f341158b47813a03ba59ac0a305850c861b783210585070616d81c095b3094c12889ac95232a244cb825f15212b0e0fd8564957f0da453b4abd86de035418d4ab58a1a2862556c4670ae50a061e7811082470fc4091408f8502023a551c3cb02210e261e3838908a10d761ae855895270f3c1e5856894ef07ec571429986ba0a62532c57b08ce2d9a521c3c7178110de2208437074d28962658556850b0a1417d4a15860a0d2415549e987de048a1c5c38b0bc927660968a2c93930b9418c49bd80d2009a4d7c64b0ba60dd24acc1e902cd192632485f3052d1cb61e2810e870b014412583e500ee2cd411a42b385ea00ec56c8216837f0f140208110824f16fc0d185a680e700f42df8adb171d015e02b89af157e049c0398aa300ae26bc1598aad048e2994396807313b6290c5f081bf00ae26bc1c28aa28e5b015c4d78bdf1546015c4d78abf00ae26bc55e824d07b22e340df805700ee26ba2cac48f0825108617c8b7c837f01cc0938057135e05f4521812d037e28920bec06902f906fe0938057135e04c409a8a77037e2af21cfc3db163d0e261cf84f6863f0114088407393b2015c4d7831f14ee01cc521813107110c7e02b89af13b201cc52189c9009e0c7c55e8ab504c21cac2ce86450e590e3e1e88bda863f01cc5218057135e0c7c512812d071300b44e4804f07122f4c03b438997a61674594807314862c1c551431f824e06fe1e28a6509222b0c598415d824a2b24582407380e629920abc3d1009208b20a8c62107fd05161ec824d005e0ec45a64073824e0fbc4e48057135e25640b98595024a048c00b800d00e6124455e813d027629dc51281bf02ae07bc0a880cf88420512039c12702e60fbc039838f08f20dcc5c3857080e7049c0b983ef024a01ac006812300ae26bc4ac8073157a04f409d8a77144a06fc50a4073954607fc4f48057135e013c093815d16622b0c53b8137144a2f5c4de802b010602bc039859f0b3a2ca45a3831f0712033a2cac12707de27245c08abd173e12440358aa313d20574549859d16522a8c02b89af1392013c2ca831e82bb015c4d78239048205742094b819392015c4d78be317aa2a4e02b89af009e28dc4de8a93144a00bc03b4a9380ae26bc0ac804502220f445c08a9297c7015c4d789c9009e2f8a5f2c39f071e13da5f1c057135e16745948aa3049a2eda0c6c171031928de015804f146d2f8602b89af17bf014c5514bdd8362044a5edc04904552d365a6807482c32b54596412782c22af402b89af17aa2a8c02b89af024e2afe01689d88b530f542d4412782c22af402b89af00a62afc1ea812682c305845324127824e2e8a5ecc3c304c6176602385d88b7f068c2df4ac1878214e42074603877a2cb22dfc3bb020913ee1208b4682c32f4c02b89af02c226f401584fb024e2afc55183dd174509f61ee827c87bf12a4131841284fb00ac05a8b36844f09f4211416d8326073a0b0c057135e0584014802f02da28920b0c4fb024e015c4d781611486089c2ce85bf00ed089e55f83df09f62ca45518227168d058627d8127157e015c4d789db139216fc0b080768b7f089c55145a78c06075a27dc057135e) (ReplayFast.packedGroup 6 0x7cc63381b68b37160c2948ad681e30db42cd80f0930f0b1c39340c3832a030a2c9c38d0b25003e007800d015925ee1e48c3c92e7010403f41af808231d20d4c1af035125b64e581f1031525a64b9897b12da04bc09d896892f725cc09e813312d125b64b6813513d925ce4b9897b025604dc4b4497b946204b44c54973940627cc09889728e130b4c163870892e3261c4b8812f027625ea4b8c971026a27c24c3ca1f134e04b451e498183e2011c62249779302289c516813d12ed26064ee8987026626024eec135026229220ddc1bb0ff1260e1e581b8870b2774514898314a2000c0968384888304fc2208cd31959055604b81f3159e29640aa8c8c9a2b0d8c0f98c4316ae0c0c27785d898ab12ac15e4a5983e62b3c62a81ee948b019c03080e68b6b29644c18a290b6a2912689c2cf0c2d33c652e8985049a294a62ec7ef06521f6a623c2cf0ea1021e2bd80870f9d2ebe1ab835506a6209a266c33f057106ee19187ee810f07cc23283730a9a064c0f78acf0aea146428e8d1518860d8c5658087099a31740dd44cd99e20dcc2a68363159607cc0c984650aea2b3c1a4827f186213bc6234087832607bc0438acf1a2607640e584cd00ce2eba68ac46506e615d42bc857b032607cc0ec84b899e311941b982c298d30d2416144b9836e12e458cccc318d106ee0f98c4306c6055456581bb09de0e9a521c2d3059e205226ac4d519e115861b98b190ac215c20e8cac314862afa06bc0d7023a07425e0c3631781344e0bb81c6969733f45a583a6980300646004d1186c60c0a687c0e512d5006600f8019015930ee5658c3b069d2d2e5a580230159343622584dd0ac5342e1b083009a13139c0db4d0586c607dc68245078a0e0bac18b4d078a220c72682c09b01dd340e0fc84d30ac934060fc81ee99ff0f2c2264cfd8042006c0564cfb8876112c6184c0386e60e9c61884710ae92b160cd81cc8bef0cec562456786c2300a0e7c199039d158631c8365089213742b0417b86ca159c2b28439089217da045c17b01152bb61e38aec99f30f140894cf78a2a036c18e4cf5827629d2053c049014d33ce1e084f299e3138c1d34cef808a2e52268c209040a0c02266c04503650e0e2688383099930ce2368c3299db064c0ec831e802f005c00680a099d707d427683610ad133a601f8a1a99cf0b74672c40504dd338e667804103653386035818699bf0dbc5654c4783e6311c183497f826625fa66ec3c5078206e266dc1df18c7139c6314cd985ca2ba610d8ae899af0f1c2274cd587e2149a669c0fb01f20602668c1f3063e310a667c1b319860442666c3cb089d332e0c984e509ae309259dc551167533262378475074d033e02281b88117022c0674cc786ce07cc5a34419897210642784cc585da0d3a18fc31f198706cc1e781b699830dcc65fc465182132d61b284430ad131fe2068548966b139426b8c208b1f163c03b497d827228b24bcc2dd18fd25a64bc8969027225f24fec34b06820c0a0b0c28f02c127ae5838a6c84ef17bc2d58297016e09dc59a49d988d632d24b5c96b13fa27644c3496b92d604d409d89ea82ff0184032817e997b07a40d6816699772624517812d13fd25ae4b5812f12ed32e61f78478996f0dcc2b9857108d630c265ac471170d32ce1f584109963100c2a34caf85d6141c26b84c4995b10dc655cc57074d32a63ce8ae51005329e19d833f0585329624682bc994720fc473813d11e1328613d82c2993f239c4688131107d32761988b5d02d1326e1b782b898a30dbc6284c99921e254c09c88ce992f0fc40348124992b0fa42914c9390aa04c44724c9181be073a4faca3312fe04dc4fa4c8d81363232647c065160932360f8809718aa06ca645c2f314d1118e2128486888311042314c8988ca2d9a091c09f06ce26fa090c123024201ac18e451f8a3e15d2643c57d15850c7e18f81b2990b04fc0fa8445031215a40d8816699072d840dc4c2383e2308c0d94c818aee2b9263fc40d04e50b2e0a18c5680e30b2c0384c5198a20c6263ec27f08d6108a2aec55d15962e1a63dca19189a0fc40c04c7388ca31ca0e0c373038131e6221856698ef119415c49bd81ba039a2d7c20d0529032e0f489bc818f16bc0658005018d319e07e8c54981f062409f846718ce303a62ec55118b931d6030807e98b3042c62c4c7386e615ca5b3c57b16cd304616d8c1098e30b945ab4c2d985a21a25d5c0ab17552b1e0ca8ac698df04240dc428186ce0a02636cb5d001a2d6a635c1f102aa06ca634c4f1036d2b7e56f843098cf18b41f88c4c98cb0d7c61b428183e6305c07781b3013a0a02631c1b916c20c22630c52f182d317e1f7806b024931760a081ee98b7081c16146f7989a07a40f281b6898b065c26246f58dea1bdc1d34c5989ca06e2321c50d0c85315e13f842298ab06540134c53812203ba618c51d186131461a482b8989f0d9c1534c4d830231240c14bc9959e2f240f74c4b808a2cf2624c0691609311e5b081ba988b308c0dd4c4386c603ba620c207057130fe06f8272987b011c1164c3b897e0e9a61cc065024130de10d82a6986b07c4614c367185130ce23983a6986314641d34c2f8af62b92616c50f143130ae1b381f7185113fe02284fe9853027c077435d88520d72284c50908b9309e10d8308984b0e9c289811f0399)))) (q (q (ReplayFast.packedGroup 6 0x329c0b7833f03d2060c09089770569012e07381f3194e005e07780170095191e00782bc8097012c67680dc8b7313ec16e82728b371fc419187fa89f7123400784a5057905be0f9816e857f03f415f4441808e08a2152c2a512f50afe0f48197195503860ef80e084bf16cc18b40e181c2003c043858319d613b424f848b16ae097c1a182be81c31104234848b010e160c0fa836901de2ed40704441801e315400782bd05ba12940ec828198ba0a020c2c1f102ca25640db810b03090e165088b9309f50cfe19f8a5d149a26144e08a53009e2e5a19fca5d130a04f4523408592ee0adc0424331995e0c5c28882b0856f0adc3a983230ea90ade19483270ecd0ad63ae83290ed90ac61d3814119590abe4c985b9134d0a0667887c484bf0d2419f8304844b07d42b441a994ae29744c289c104be02cc3834185832e30820b7c31f01dd022e0fa855d0ad102160c28985149a29745158259026a1cd2025c01f00220282007c08b001e1254042848b03e211a40258c9c82cb03dc386408b810a07c400782b708b6118415a84690916021c67e81df0116160a0a9c3690ad102160b28085001e11a4245808702a600a20b2c085001e125415a8493091a122c04381650afa09cc0b78baf02fa25dc384838482cb003c15b845b08c20ad4234848b010e160c0fa8cfd0117166c1b4820913e50216007808b0916021c0ef80e10b05008e4b581a911e220fc09a88d0801f003c0118085050202140b2800e810b003c042802513e1033e1a3834d05710216011800f010e021416d849f0052139c06780ea810b008c0078085044a0a0605580a909ce2d5c0dc830905d22c0a112c00f010a0596011815389ce039c0f98be918e23002042c023001e021c0a98085096203ac2c184ed0886033a0a9c087001e1264014412383d2064c62640eb83e6310a042c4a1005333ac2c14023801e021c0ef80230b0500962228cea804707cc6218ceb09da27740238308801f021401481f1001e077c01184ab0562127c25282af00960cc401280f702cd012e03380e6804b077c4c081f1185231641128331193a05a4075804b004a2b2a025c0e701522eac4c580c30c8e00966518280804702140ef8029004606240128a4512d900960f881590355008e007802903e2021461481df18b20894011804b0366291407381e903d6064c0ca816501ba03ac66f8154804702140ef80290246008c00e8025188202b41a3836f159226f2091c029010a07c409184b102c606aa091c1df03e2100c29c8499036e29140cb84411939012e04d804a817f25c43848a56810b00a40f8800f010e160c222808504f60b6c1b28cb513da0aac27580470455021601480850312021c2c1844503e20da4077815316ba019c07080e6810b00a40f880870b060da4077809b0122003c222856913be14a4051808501ce06cc52280f7193a048c25882b1055e2b2c2cd80bf1755021601481f1010e160c1b480ef0122003c2228569014611ec0d8812309620b1462e80848247129462e8122821307c40848c6f13be06ca0a2c1451516090454f470d81f6059a37bc145132616e611f899a828b093412c8a8081e30d541a987e0810b27ec4c2861714ba05145294029801e00a40ef8085094212ac078855f84f605be2af81f306ce2e040dc40f18052003c2be8085094e12ac5d781df0146039c066872501e207cc0c5870902de05c44b481ad063e16e2042c0290afa021c04282db175e0b141c2428191d620fc4788c0d11d1021601486f703e60d9c077808503be29145ae81f306ce03bc663828119da07a4633839b18991bde014800f0dee15f424c81f30e1a02ac0f9859303be067c39284d709ca14b42298551074216d45828193179116d62da89770e111c960f980cf03551c3663681aa8def00a40ef84b10806102429c8c1703d2064c0cb8c570dee2d2a2afc38f189d0e161b6837b0c1e0df4407878905321faa067c0cf16b506ae26680ee81870bb40614029810e003c014858305b61c92014c00f00520b1405180870b0607d41b480ef0122317419786110b5602dc3914029801e028c04389f1005206ac25084a7031605bc0b881f50a960da407781ef0ad202440d689690e12317430b870c835700a44f881f506d203bc18f8ced16b631b40f480cf030231342ad83eb096100a64f880290942062c0b780e183ea152c1b481ef035615a2014c00f18ba003c4f880290962157c0fa80a3130d00a624c8a1f01c207d41b480ef0ad22d6c2758b79036200a420a83eb063a1ca45218384943f028c0fa8369130f03bc04881238246295a4bcc25700e51c263848c470e0d20563028225079a06e2392c1f506ca32d42218b808c170f041e281b48247048c68982d31029048e4c3872481970d5c1a987f0801f25e4065800f010e160c22282dd03e213342b484eb0246182a4efc1f11979182e116826c81970b7413984050932129c00782dd010e2cf40f984cd0472160c2b484db01de2d6c13d8b9f193633b430580e7199e300407e80ca8c1703846248521037627ec5158a53130a297c4ef812d0c15003e16e8273010e0b742668499080a003c165858300260054501c1f513e72e1c2b444cd867613324e5c0111395260604d81090096308c29d898093e3021c2c149ed86ca0a9a4eec369088a110c5ad80ee939701245e680dc9317) (ReplayFast.packedGroup 6 0xdfc1a1834b05ce30ec11381e9039615cc29540ad86be296c24e8a1480df04ac50d8a3a800b017449f81d70ba2173c2de864500de2ce40688a3b000a084c2df8002812b067c089833e81030aac1a48c1880cf015429b83e90a6629cc080806701022634536824314de2f44525408187d2097404a40678a6e14cc033898d0102037c4f040818a6614dc0808067131a29b402a8a730a5e29f41338081040a0fa420980b300ca02b2059ca1707ca0f745198a7b01f2323c2848bca815b28cc1f28a16812b29bc1ef8a4a80cf14dc58785370a6629b429b852f0a6629f4539806701030bdc4e840678a6614dc2d98a3300ce2dfc3184067820214dc297853314fa01541f4839100ce17b4583406780a6169403389c314960f7c53780b3010226dc108802f17dd020e0ac8b60810302cc0158a37010604b45028b611546051c53c828d0129019e03385a5040a08640968a4b140a0f7c07b8b6100922a8c537814702b2044c53c89b7033e0ecc14680b50056133c04a84b501020e9c05f80ac8433014c10c4281861e0caa10ccbb113a10846502810782b2312a080c5330a6e29a4539852f14fa08444c68bb30bba2bd408084fb14da0cac4c68bb30bae2ca40834211820214cc297853714e613ec5348a7d00aa0fa4525821117a229ba108c3b9042229b418789e10b6628cc4f585e515c2179c4e8421186560ee43008ae104222e3c144828b007a29e44db8163140905761f28b42820f0c3c4f085b3160e28ca080c5370a6629a4539805507d208e41278a6f179e292a02ac5370a660f0c2af810709260ad410c810700aa157c27783c308120f141d4852f0a660a040c88147020208f401e8b2702ba2a9a080ca990346169c08042cb951208f454e42b58b72041a10cc1070abe0f0c1df85330ac2041c02a855f09de0f0c1e283a90a6e14bc2998281149e08f401e8a6d154e16fc0aec21905e617042148460820f14cc29b8a730a6614bc55d8533078a01541e18a8f144200f409340f3878614cc0798a8f0a6603cc4d585330abe03cc1208aa081e701542af84ef07860efc1e283a90a6e14bc29980f3020e05744d98975131a086601e82f303460ad42df415d8a660f0c2af8107132d03ce07989b104ae2a52079c0f3020f092c12b8a8481e710ac21489751366265c1798b27007a0b2a02ac55f07860f1429b853300aa116c198825708dd0156299852f077e0f0c0ae8055151e07f428a84ef078a0ea45108abb156e03cc095803d034610a4213842b14c228fc0838b750b76170455c85df04322a8426483dd0b15015628a815d09de0f0c1e2840b075214dc29785330b7210ac1c18a99141615740958a4f146a276c6748b750b6627144dc8a9713c6015401a8107150a16ec18783dd165208da1c1c15d09de16e421584290a2a157c2978533047a0ea42948383154d16e62af83c3077e14cc2b0ca95047a2a9228ac55f0a6614dc53983c3092729a411e8a6c82bb05742b0855f078a14dc29983310a2a20020aec5610abe0f0c29785f7081218d40c8856109260f1429783e90a66288455d89490256068c51f87b300ca057228ac3270ff614543e844938abe0f0c29b852f0b72191c326849314e1193611e82f314d5191e5338329100118d62b0855f078614bc2998a610bef1f4428a87fb064a16e618487f08b6b00f40834561877e14cc55f455f88161f1428787de89df14bc29b83c5037213ba27dcc8b14f913be20487af081610243ec84fb09dd157653481a3141514a61e183c50502288227dc3c30a5e0c22277c5330a5e10241df8abf09de1fb426587cd0a2a1fdc1928aba89df1024403449385f2273a242c28f02921de222dc45b132d11be4cb823d134111862ef8218870700f417981a30705116e505813714d10e0e5978218867f000c55781a314dd0cc65398a21026e26aa165cadb04310ad631a83828503283c11e8a0a844b064c0ec81b6835313841124185890a166430841838aee15820b7c40704d5059621c822682ab11242748568825304ec60541258a762fea090c02f17b504260fc8d0c81c314b45ac40398072301205fc46f059502161b48c1e80530d5c5734025864e0ca436c4017868e0aea007c029094a12ac00b802503e2127c0b2849305ba0b6c00780870212329c02580ef1a2a205405f8c5901c22bac0738085067d0386025836f18b60cc2042c085056e01ac65181250736055205fc1f101de160c294822513be31ac0f74025805212ac00b84a505ba021c0ef81d90b060094140408b86de0c62014c00f0052125415e40298052005c0f8800f010e30a404582bd091611a4230845b02ca09cc32680bf01c20074330812512ed03860f88165166a061205fc19f0b0614a41128a030aba00741b78125136a16d2045c01703e230a404381df03b2160c2948025088a0da41128c8502ca12c40d8846108b609cc4f4808b017e0dbc68782b68053003c652401781c2003c043801701ce00a416d82dd0926127c675858309ce31c40f98ca700960c1418184ef045200344e5404b868631a2014c0e1002e318c00b8087001e012c2458028809717dc5dd830509ce13b42c1401781c2003c04384fb0096122c249846908c2125407382730abe005c06c80db025225dc15a81a8802f07cc3268016809713ec070800f010e16e432382db09562054073804b01b6)) (q (ReplayFast.packedGroup 6 0xf4c65981ff0836160448e891511aa247c1d980f50c3612dc1c545818952152c2a6862f0b022522317c3c5095210441e986310c5d18ce0988bc28c632fcc5d9462f8a9615342bf89648bef153c2a589fd09e1165601a891b128a25544af83b50c36179457085e71131142608384a908b60aa41e285510a9e03dc20383a7002a044467c815917a614242a5854d0daa1c0c37284291232250c17a88968a130d341a3834106961b3428483170dd616541868943122a0a3c0194595923e015c14788708a13077c0f58c60855306bc154806d006a1534284841715ee1d7464f853f11f5142625288fa855312a408382e0835f06bc154850388b620fa154c1af055221320d7c3c5069a0d1c1348457035e0b0a154c3c5068e0d041a58843076a140c15488510a1210441f4830110920c5c429852985e60c3441545098a521424429452990a2210c1e280350aa2153c1a38341069603dc27e830110920c5c179830d102e1b6424dc407074d0aa642183c5006a153c2a5883713fa2124278852f10a60c341594035847200d415486050721115e1f38594820f0a9c1a6834108b6041c15642a9806a08e422b838f07210a9e1a683410552058c153446f8a522114491825d1249115e22b82390bee105c2378c4b02b2126c5ec803511d614a6294884704862122294c247049624ca24dc457047217dc20b846f02c600d41a68341054e1294294446f869a0d042378b610552126c15645f7806a17dc05383908bef0d041a58c1888df07b41a681e70682111c15584a902d1115e22b80351096249c125840a88af00d4126c46f049a115a237c46f108908fe5998847049a248a01ac041006a33e4053823f0662249a11fc035014e010467c85f7047e18ba2fbc331122d046e2e88604806b17dc0308347003a15441a6854f01ee00d408d8927078a18cc1d3411b8bee018c455806511ae067c114863102662c7201ac5f7033e019408d82490c62236c09980348c6308e41a0834b06620e1c1c785c7962a0c1208dc5f700c6019402686310c6a237445683e50236171c0de8941173a225231ac5f700c208e41a68347078a2fe2318c5f700c20d1c1a6863111e218ce1f382c28c6317dc00e85510a9e03dc14d83a7078a245c317c23d128117de020823900fd177e12d8243124d089e4928941048a089a2e8c34d06822a8c04182aa8b9f106c23e84308b8b246422d88e88b8312ac42a45bb80622c922dcc30d165507262a7854d07e2072429545b78a9e15341f885208b4f08fc21045a596fe23aa0a8c5a102a1158629a89528abf01442db88948abb153c2a68521061608ca294c3df126114562528930846708cc0ae45098a662152281c4a510a91406022815916b5116e251845a89f7140c5de44ef875618ba264c02b005a216225ac3d308f6116c4838b8b1735124e1478b2c891f12ac2c0445b8aa2152c22d446f84922122230c5510a9611ec23e884d08b7056c66643f9875611f41fc445784c22492205c941049a21221efc921048221521c8c39110922494120891487230e44421824b12210e4611e825710890cfe19f891504a224ca1c3c903049223fa1c1c25b11dd0cfe12a825b12250cc6198823f04922452198c92504aa2442165c0df11590af647f805f11a50ad646c805f12450a6e2a8854f01ee08141e883a684530f641ed88d6844f250c5ef893284330ebc1d6891c842701944b94211859a10a401441d7875e08fc5b2412785e60ee42674101861a0f8428040d1885600a205ec36d005102ce13d8afe815b06c46774095942e0c3c1c3832b099e18cc300400b801602f44d040358b8a2ce2002c533000a00d402183e901020f7c4c48a5504962982040c081012a2a841238aa8812b092c12e8a9c810326ac4d28243134101564fa8131025625d201ac53300aa00d454e8a85049e2a8202ac05507d208e420984a90a6629840408a54800b01541f48239082614cc0028095016612a40568a4f04ae298205eca8504ae2a82056c05507d2104c25480ac816702cc4cb89ab049e2692059c0b304ba095c54440b3951e094c55440958a660fa402a8005012a2a8411c80550a660fa400280950166097405e805504520fa4209853305b6296a05ec3e90a660f7c54e40b38a662682056c5331311025611c8413001608a404a8243049626941ef8988812b26ac12382db1551002e00589ab04822a3a005c23d0496265a002c05507d214cc002800b006a2f445308081847a293a01ac035151e08ec554403584860b2a005c00500aa0fa42998a851542093c1658bd114a9001611c8005012a0154114822b07d2104c033852f0a66286c3358c751472271c55389bb009a018c4f2800b037e283c01a812b024d002e03380f50a6626ec1af80550a5e0fa4223800b0256283c52a8cf907be0202005caa70016044c5078035024d002e178819f03e208944e9865d017a002a04ac23917b20154115852f18ea2c8c5ab406f825628ba002c23900aa019c29b852f0a6602b45ec80b304862abc04a80050006020c52d400597b201bc335806313ce0c3c00240b380aa2f642998a6108ae31d415e40ad84720154114822b06be0fa42098533015a02cc068849d137d034629980ad14c102ce5e88a60815b08e402a822904560fa420985370a5e14cc12180df143619ac00d80ad17be123c14d835f0c82) (q (ReplayFast.packedGroup 6 0x220c2d98b51110d000601a864d0002001c1ec8009163e057c30e8b2916d6220c04a889d0b662c1c443409587b216e2004c64d000e0f6401a888d00121634454400980120f3c32680f7006a0254000888d01be09c4421805317621674594866b0c36247a004c00707b200043268095006a0864004891d07fa18745948b6b1152044c48e834b06820c0401a81e703d61d4c138888d01c6033447e40098c9a002417982f5113500260038001006a0f640048b96819b06dc0d2873a800f025448b80010c9a00d44fe889505ea1d4c06682708003193404a80350a9e152c0008007122e212c029810d079e27f444a84f905ea06c4073843f120a254409885b311b9043604a8007122e000442580310c9a09c401a834106960c044a782f31766206c2eb85dd0bc22ca457a85a30c360a044a888ad0b6623745eb8561120904061e785f6800f0f64000864d006a001c421813511aa23a436f845b12362464508861d1652186c5b5891f0b6622a2003c00707b20254326800104e2153c2a58101021a05861e781b113fa13e2086c64d00020f64086842508b6140c2a5854d11ee302423d858511f50436326834b06820c0404a800104e20f64003810103fe00d408688f711e6152c179881b0d7a207441f83af18122ecc47d84270bae14d42c584b711f1043632683d9000204344ab863110990436326834b06820c0404a800104e20f640038101021a05840d7885082c300d41a683410a960bcc40e8161085610a43c6862f102105861798c0902c10436326834b06820c0404a8271006a1b7c086884f10a2118417981618b822062086c34b06820c041ec8035021a0e144ae410d87b200d460482f308f611f440d817312c214d42ca41019946210422d81350552234c080890b181211ec23e81731211040601a834d06820f3c27f89fd11160ab40808860800f0f6404a864d000209c401a834d0682075409e81331946210c41e850308b6001c1e784ff13fa20dc156883302030bd41478810800f210c0ea827106820d2c180885105e6285c40d88390b661512000c64d012a00d40208001079e2c5408880cd02020ebc003888b0266221c444845b16ea056444b889910b2284401b8160820300d404a864d00022c5406683d911fa171409988d511d22dd448d8a110c3a2ca45b588a90b6616e448f4007806a0254326804100022e540cf80cd0baa175c59485dd0b62284c0038bb6819b245c44a82f501be22b41878a1707020aca03cc30d0b8610fa000c64d012a00d40008917129e0b2c1dc830f05662252000c64d006a0f6410c8001123a03345b588b301c600043268219123a0334485813311c223dc22d8b7512ae01e44ae40cd806a179457085e711350006326834b06820c041a3810d00020404066830f063208542188535006a0f64326838b16d50856326803507b22dac2f5862106960d1c06683190a9e15340f581cb0a560fb410a81331212239c508845b120d085646a82f3142d0406086810101be228c09988a68203193401a83b301c6228c02f8883042a1752000c10d0432193401a810100020bcc48f88a901c60f8a000c10d0202193404a85090a5200041d9c0e3115100061868035076618042ff8ae116522e3c0008ba48a53038c45a4509868e0d2c18b834106021514284882b02660c3447143b3806a0caa080c3470c9a0d2c18b821907b20d041808095006a0c3c5b585e90bd6181c31083f708f60404179882b0c8e1502080c91f096e0402086c64d07b204341d98035142d0436326834b06820c0410c86e5006a043407188b511520bcc1868af3087d10c641583b385e6044e17b888c821b0d1c326834b06820c0410c86e5062e025401a85450862116c5ba8113076617ac3108a11021914261a3834b062e243429488fc8863142447c4113812a19342a2834706960c5c1a0830108b62dd41d98079021b257c294891a80f30864020803503ce07ac508847d00f2106c30f8625036e044c086838d028e0564577843110ae0a3c43d46e587b2193401a83f10b661b945b588a516ea2bbc458807910e91b961a583470c9a16cc18c83d9006a15342f5862107ee1b9438385c505e61c0a383c3d908fa285c179891b16ea23a2372c5b30dca229423e8b7511611c0e187882c8dcb229422d88ae8dbf125c0b9466b965215442a78665074e0fc458388d48cc3153c2a683f10386148a1c5c5e515c20e2a2c0c58107f519763ad875309961ce2326c64d11de12ac4a4464d9292191e2a5854d0b0918d60e681310e810f8e46a88fd00be0f8a317c159055905ce2a8854d02e632e2281c5031099169e07188548b03215409a88e48717259449085a7113d0aa6483813d109906be09a88e0812b0aa41e2838b012a06bc2fb850986960d04180834709fa0c5c47488ef0a5223da0d7c347069613f418b83c50aa2153c07b8407074e005467c8bd311d223bc18686d905ea222204ac38b055206bc1e280350aa2153c07b8509080e0e9c00a8cf917a623a40cf806d11f214bc29b80950b6623bc47b8c9f17cd025647788f7114a0ee417980948a130e2c474834b06820f142fb8301071615442a780f711f20fa41d388ef11ee0bcc36f438b878a116c254850908220fa42fb838b07670d2c1a08301068e0c5c4ab8919128614a402b438b878a17dc0d7845b09522cc420883e90b2a) (ReplayFast.packedGroup 6 0x2c7a003c923000300041538009000e219c476834d068e044a003c001054e001c04a800900b224d40588101019a24dc1ec8035075e00dc570861f051e24ec1a0854b0696224418382f90f1e209c21583f6820305bc47640cd828e0254000800900b224d41d78035126e033449c841b08fa0404433828f15be00da080c0090002056447640cd8012000402c8935000e0d341a3810d11b204d4099884701ca2402058c3af006a0d341a383cf11da05bc27f893710ce0a3c01b85db0c4e03340a385cf1272043446c8135026602c2066c3cf0222043c0208901027a211a058c847162a240202cc001019e00240008059091a24fa02cc55107ce0d341a3854d08f20aec0ba88ec8013025400082a70aa20d342a783470a9a03dc0d78009078a0f9c1d38059016211e415d817511e6153414486d48163124424688fa80b315442a584890899002604a805905120a2c004894b02c621aa004c009035e025402c828b059500260d7809500b20a2414580b100020a9c01a816f092a252c43684ff0a020f3c43f838b001102c600082a7069a0d1c085894b10da044c1654059835e025400082a700b202c4478810b12960ed401a817311ba005c280827d10d502c602c8001054e00d4058826b102502c60d78059016205cc00082a70216001c1a683470906237c09a884d02020aea058c001054e01640858035002e033403680b0819b23cc1378483102501660d78001054e016410a816302de21ac15980cd10ad08560d78215092a23c40d78215092a0164165c001069a0d1c15d80cd82fa217c4688045000e000409a80cd107d085602c81af000e0004153834d068e12cc086821505660b2c280885d026a040441942cb90ee04d4099883501ca21e2159c34d068e2fc210ac34d068e21ac089c04502b22d6c15d405988f606bc04a8001006a0d341a38113042a043402c894b11ba0ed413ec62b006d01661a3834d000206bc086809500b22d24570861f012a0ebc1ec8001006a22040808580842b11ec01a8495042a23c2089c1af0916044a10ac3d9075e09f2089c001054e05bc47d40b18002040441f405980b202c416b410b8aa2152c67f409580020a9c2a8854b0216245c1e280950226246204ac10b122e00044898551069a0d1c2a6809508f611fc48d88e903ff0f9c0ebc47902ea0aea04ac095035f00040674095884a042c48b83c50002244c153855103da153c0f380f707ce0e9c00a8111012a218c0b4828d09221b3204ac10b122e0f1404a4017869a005a085c00112260a9c01a83d9021621ec00485eb0c4223a40b78b83123105be2a8854b0796056c229410b87ea001c0008101108604d446a817d019d040602080cd80c22fda004c059176d001e0008007054e15442a5800912320f2c22680cf09162482004c001000e244c15380350aa2153c2a584250012245c1ec83ab09060fec30e80cd0cca1d6c3a88757085e0a34399886302b212c40858b3f02022352085c0350682152c1a583cf02160c1c32e891c819b0024066410d82fa0aea080c64516710026000803501ee0f1400485510a9e19941d3803b87ce033a004c3c50002001c48980350aa2153c07b803b001211fc48d88e902e62d4446a409589fe23a201dc921091a033a004c0090cde126c3b84009881a101433883a6800f000415380350aa2153c07b800900760f140038289012a1d42003c03b078a00240038001054e00d407b810113fa153c2a584f109f214bc0cf8933127a0bd403c41018aa2153c1a0854b06960c1c49d81af05f202543b5866908520e9c202876880770024003803b00020a9c01a83410a960d2c08083cf060e04341ec816f12760be43b5875f08522d7a0b7cb2515aa0852086c935129e0a2417c875e8203002400082a70a9a040449a82890ec90406080800900020a9c086828909061d82086c009076a000401a810d09fe219c01b8ae10c3e075a086c00111d9040600483b5000e00ec000803508f604041ec83fb16be187c17a8ae1164a24ca080c47b00120ed4003803b00020a9c01a854f01ee24d414487510cce2cb413785db0082189c0888147174230844a64009800e000415380350aa2152c00489370796113423d816f126a0f645af82f5126500260038001054e00d42a8854f01ee27f408683cf020207fc15982f50ea619a400442b38aa2153c2a5894312821134201840d0cca0e9a0ffc34d068e0d041a583d902be27e44a181630065043600389fd000200d408683f504d61d4c17a82f9128d043600389fd00020a9c01a82b303fe0be43a9866904d604342a8854f0a9603dc0b183cb10d60e9c202844c8567079c1a08c5285032cfc06742198a9a252c2f18056842b0f642418b5483ff255c0b1886e812b199c04a41af8ea60bcc4994037806e124a0b7c499127d044e2268489019d04361e2886d09fe23ca066c00104d502561d384070ec5001e00082a7006a224404a875113fa001c3af889304da0bcc58a889a812b0a24145889702c62162003c8931116000401a81e70a9607ac07b89fd000e0f3c1e28cc3113609ac32e40078aa2153c1a3834b000e0c5c44e830d0cda1d543b7800982de0e9a003c00713fa15442a783470696002418c85b3110e02540ae88950bd618841cf40958aa2153c1f483a70aba19a429782f3113500263368755074e0fa41354007861e))))) (q (q (q (ReplayFast.packedGroup 6 0x98c080890d057a0e3c178843e80af008c00080a7001206c414d83d3009200d4132807f071e23fc03182f10077285c453402d8002029c00481b111fe002400080a70362222c420802d00460f4410280350aa2153c029803b121a186c21f85ed0bd60bc42d1862102ae1cac03b829f11a60aa459f8a11121100ee02980090002029c0d8888b00460a6c01a83f111a61cac09a8151096a239a011c0090002029c01184e716c200ec00488930002029c0d8890305360f4c01a860504ca098c4248941124a00b409e8053174500ee0f681e705420a7c0b489490057152c2a6848e8047000405380090362240c1c7815704ca098c150829f109225044928943099204f4277400980020f441a0834b060a0124580400780020a6c00382c507da033a003c009007600ac1fa8001014e0d1c1a58b0b00ae001c18b876e800f008c003404191a204cc4734023801200ac0118001053600d41f7807515460104477407591be04cc48340578046000403a80591546015a03ac0010046250c55188ee801300ec00483410696171a02bc929061a015a01dc2c500020f4410285510a9e0a0401d405991d623e418688ee80770b1406782c50002055c2e888ef00020a6c1f682c502ae174401d8075111100ee000800905360fb416281570ba200ac053819f006a016401d40758002002416281570ba200ac01a82f711ee016658a804191d6239c46880ad11f100ee47b83ad11d6234447c805f096e2e945a784ce8057002401180010056099c4a58aa311e100ae01182c500020a6c0538b61006a18141c7811b005623ac178819f03ce0d1c0f5834b036e139c47883e9082e0c5c2238219112e01e44a1402b80020e3c302800906962c543204009800200240118929154623aa004c023058a000414d80090236020c551884d10da00ac483803b12aa0324154813112960fac46f403b87ce09ca015c001058a1744020815680130b142a88001040a153c1e88281107e02bc01d802300020a6c1e980a7006a23cc0b1885f005601640048b3680b311ec2a5854d07ce23d40648c9f11f614fc2bf403b8046000414d8059007623cc478816307ce217c0f088f480770b1401d884a80b320fc1fa80010046029c01a805300120544057807500560162057c023016a0166479816310bd008e02c8023107e00045b0842503da079c0118169058a001c000829b069a0d1c15d847500c22d72011c2c500020a6c01d80af0002029c16285d102ae152c2a680410046139c2c285488047000416285d1015e152c2a6857f004620c439780b1859e20a2057c00116c2062416285d102ae046c14d81eb008209cc05783f1192230e2057c2c50002046c13985d102ae010405381e703d602bc68483470a9a07ac1a580df03960c6429240af80020a6c1e882050a9e03dc61083f2815b04cc1184059884a0b14000829b00da0164056811b080a09ca056c001058a0a6c01d8001058a0f44102854f01ee3084258405980da10941628001053602b405780f50162016207ac47f11e20f9c47a40af80020b1408d829b015e02c61f38006815f01b413940ad80da109416283f5090601661398001006a0d341a0834b0c0a0e3c08d87570556328c0568640808300041e8804906820d2c5ee40238906254a004c06d03da008c6514007858a033a000c007058a0a9c0008041001224a2020c001122201644938007058a0104036826f054e00d41a68347051216ec3a88ae1026a187c46b810d142224aa02cc04100022444018806d000e0b1415380350aa2153c07b83c500b224a41da8289165a176c31380af028e02c449583e7074e09b435d40b188fe2e82057c0011222001c02c8929051201040188035076a2cb42eb8645078a07f42a8854f01ee1cb459e8015074e0fa41f580f5125e235c4968633036223fa02cc001000e0b14153810b093224c2020c00111d601040008845037e051c48883c5000e0b1415380350aa20d341a3854d01ee05bc27f892910ca0ed414480370bb6189c02c847b08fe07fc49540598aa2153c5d0892b07ce124436683a68083001c1628001108a01045fb8007058a0d341a38bfe801305bc47540078002001c0048059124e0f14422826908ae02c449540598012001c02c8001006a244449381fd076a0f14057810f111e24b421085d701ea24c4252853f082103d61e983e707d20fac495892f11ae106c25b80f50b1502be00081eb11fe045c05783e907d6101c46b81cd02621d12057c001022e23fc1e280590aa2153c2a580f7074e02bc33985150cde10a416c8666815f03dc2a78551078a0e9c0008911026223ac46b810713b613fc43e8865051e02bc32a4117806a04045fa88ea820323fc0f583e907d618d446b40cd8956191a04ac4ab0b09002600089110202001c004809508f600043238930812b000401a8095125623fc4928117019a0ffa08bc133022d025602c83ab000200d4422809515c2187c1fb83d7045227bc49740098202001c00080091255045e47586df11ad00260188001006a23ac36f88d7045204d4004811711fd00260008035021e24b400489248203040400341138baa222a087c54f0a960582080c059000200d448889251422033630f8ae10baa223a058c04108aa0d341a38c75058502560008911006a2c544968421111d0166000892908b623aa004cb8f15aa) (ReplayFast.packedGroup 6 0x142a785511262252408c88e5167e0fbc07c824907ea0d1c1a58967062e0c3440f854109aa0f3440b892105ea227a08cc05f0002233c097824907620462015c001119e15442a585e50bd616f431086090056051c23d847d089e256a090c4b70776049c3df86370812165c3de842b0b6901364988005024203e42a8854f009a254c1f58169074d013600088cf009a04a442a4121921e0004467804d10aa04dc4728931167204842e44169921e0004467804d10aa04dc0f381eb07820f0c305896507be05860d18738824316840908948809b013447d41458a9e153464a4063800a03e42a8854f049208f44a9892107d60f0c1d3404d82a223940a28161009a018c49888b707ca2ce42e485eb046e0c3c4a4416183ce0d0458880ee82a3079c1a0814999d203ba0a2c145121e000446781ed069a079c1a081eb193204ac44f81b311ca0684674806517da21cc5cc895b02d60ab42428920828b243c000814902a232644a9814512ce0f5c0b44145800a24fc2a8854f02c2239407c8ce916ea0fc41d38873028a25841e483d509022d8c49041618002233c1d883db02c105a600088cf076205861fe861f0b7a2be444f4151800a05244878001119e15442a781e70682152c0f5834b02a22394095866302b2259c1f483a70782182c1e18965060219720acc1eb09fa07343a0415199d22fb40a24149927e25241218930828b256c49f8001119e07b41a681e706820aac439816b051a05243c540f3882e0fa40798412823703fc0a7411789c206e2087c5fb0be1001634f80050d55043616a832e82170c4c4b34107827a04e44ba40af93ee02bc095897c818f000446188bf05e6232a057ca27025e292200ec185065d005656c8a90800b1ae42a6810d002a00142bb86b0800b031c00a80af000a0e841c98205003a113408386ef0dc21b441b5832305c62a3c55b82870be902b62f98610810f021c639400586e602b4002868a820f0d5c1aa86d082032b0c250856881eb111451240c98886289200ec3730039031e10282091a21029e0fd80ee803b152c1b48aca802b0814104801d0d3e0d5c00a86a51a221a541ad864b0ba6194c1b6807f85aa0dea00ac015040a082418180050d160814206827100fe00740cf855307260e8c27c80e518fd01fe00a855300fe15ec35c407f840e08242c2854d17710076002868b040a007434f80150d021a941ab81f301de194c04882d506da03441bd86770c2230ac2d585990d2202ec214806d090e0fd4138401d840a007202bc60f06fa0d6a00ac01506d21ac200ac69f040a08241b3805700fe1a64191801480ff1aac05786b880af01fc34f80570d4a154c1a883a107260814348844d08522a3455b85850b1202bc34c836b06ea183c1be855506c61a5417c89d680ff1a7c02b86a5059a0d9c3484057800a1a2c19d80ad0d71007620682dd04d500566888694800b005400e823900fe08e41cd8393040a015c0028025082612940054025828a092c13082571505001602b8005018e12940538024818f081400540a7840a032411e82491329015e02b80c6804b0814157400584720e6c102800502161bdc08389a6800b03d41d0839b07260e8c002830b021e08f419380250dea029c08086cb089a1be4214899e821f0e4c1cd8239040a1bdc20989a6820308141048d0a800b03d410283910202001436c820d0d8e1bcc086c37306ce2b2a002c10b040a1bdc4d38393073608e4207820906de0012080c393073608e408582050dee269c20783a10412029c180833b06c211344d48101000b001418b410b87260e6c11c80f5047a0954209899c804b009437483250db9041e560800a82031b1c37584290ddd03d611c8393073608144c9898f0492104c4ca40af86e602ba064c98f04aa2672063c205018e264c4cd823b1345031e10280c7048e094c54040c7840a2a1c1208a9a80af015c10280c7131e090c4c840c7849e08f44cc405784ae015a05ac60f065d02be1048bea815b081c16e8c76814f0d7c26840838be60a4202bc20504ba092c53f404984d212a420b4035969209445d6402d871a0e5c228402b87620fea011c42b06ae1562004c29f093e0b82003c03d042d00060008007001200ac178802280570024003893300020a6c01a802b126a0fa41f5802c80570024003893300020a6c01a802b12720fbc1f6802d92460ad421f893c8057001c00488ed000e00244488001014e067c01a8aa3126e2844063861e8047055c2e888ec8013015c015802d00460004053800905360f4402480351602067c2a682f109ce1dcc09e8133106e211441e807907e2214a02bc001014e00240d88049006a0d040f5834b04ca084c03f838f1832018c0e587d48057008c00080a707a22d84024803503da079c1a383410696015c1328bdf00fe0e3c2ec8c1900c605a44e4802b103e24c403ac30f116d015e00080a7001206c414d803500ae211449382630201015e0168001014e00240d8829b006a153c0f3854b0a9a07ac02b838f02ae2c6413182df00ea23741f885850a8d01d603a884a80af00b40118001014e002414d819f006a0bc4273805704c62254425807912a20fc446e80758262157a02bc02d00020a6c1e88b61006a07b40f38bfd0bb21d640b4802b12a60fac649402d80460004053800903620a6c01a8057108200b448283e907d6)) (q (ReplayFast.packedGroup 6 0x72c02088ef11a2222445287cb064e016a024c647005500fe09c812f11a500e600b802b007200fc25384170a7201e402440539206068c4a34049807200fc01584a70092105c29c83410696019c1e1804300a5019e0f58039005600fc2538049082e14cc00b853902a200040f381b5068215341a583010f8607ac0e6800103ce06d40638075012a0bcc485806711c102560f581cd1206019c46d407583d6073447e806711a9012601c802b007e129c00b800103ce0d042a581eb06960124420883b1092105c079853910a606d442881a300ea0fac5f68413109a0f0c180884305e604843e04075800220ec42081eb107a0734033c12b0e6d012601c803f0056005c0244053860a08aa024c4a7082e03cc29c8049058a01d42378053000207ac0f381b51206251c09b816080a70d2c1a38317000207ac0f381b500a604dc39c87550346258c186892c80a70d2c1a3831700ce243447f8053087d019e00081eb03ce06d4178806712160bdc44540678a9604dc32e82b712c6019c4964075800207ac0f381b5069a0d1c1a0854b0696230c46588cd04ba0c5c5b78053061a10fc3dc84cb10410126000854b0a9a012404a80028093129c02483c308260fac03a8059026e04b446940758a96153404a846e80b315343ae40498092152c2a68137009b02544804049894e105c29c800103d6079c0da854b0a9a033404a8933127625e4489403f807200fc2a5854f0056005c03a80cf06820d2c024805907860c0447788f7009a20fc47482f304ae1eda066c34b06820c042a5890b019a197202cc53303d6016407c81cd01f2327c32d4059800a153c2a885330a9601d4067834706960e9c18b83eb009a016464f873c8093012401540cd920623f412b884080eb00040f381eb036a14e4024404d8002239c45d81a311ed00fe01c8017005600042a781e70a9607ac06f81b300ea00fc50d81cb009a033403c80cf8a7233ca066c34b068e0c6c00081eb03ce06cc47781eb0396229447c83110f5501e60008079117a232c0d2888480f318fc0d181a7111501d61a08af080bf000446681a1113901362998144807323c40158039009a005c482802b0072017c00088c5109604dc0ac89510a9a152c04a8551069a0d1c2a680cf092a0fb40eb405f80022314425802f120a04dc2a5892700a6013403b859f0b3a2b842de8b290b7e253c02f8917077a2ef408282f1033e13d44a0852d174a254202fc00501f2000446289050aa2153c0f3854b03d60f340d98895074e13e40d083f105e2254403c8940809b152c2a6809500bd00e600088c5002e241401581e703d6033449a80df036622540d08941115a0d1c1a585df124e0c6418787b8802f00e4026802b002e0334478406780a6092c1964039802e00ac033807511a200e4072883e8073042c0318039027623e4477826117c21874594861b11d5042e29a866080eb018c01c83db025e039441f88ef04c20ff42d2861c80cf00ac066801680c7000406688ba807300042a683b10756042c45d8125118d005e00b806300ce00e40008135027622e200bc0e500ce00ac0268063002e0004423883d109e20ec1d8812f0b522112033c04d00ea01340318001118a237409680398e8e01340334017802e23c44768383002e00e42a68824807323c400088bb0762234409783db0a760ff447b861f0b7a00e44444017892a2d1400b410b80020ec41d688ca80cf019c49a894104ba01d6072884a80cf039411f4063819e05f400b405f847e24d44258247124d01761a0834b08010136015853f0093105c24684a5019d00ae00088cf009a24c40158953113e012449083bd129208f42f385d716520174472805f02ba2e941858129028e259a02ec04d126200ac4a980631292227c00088cf009224841de823d0bce175c594805d10aa0bd41a583410606283408c89ef116e042c40b405d83aa0004467812d0c3623944b380670cc1012600289310056254c031804d078610544b383e1113e000446785510a9e0d1c1a58949062e0c34024805d0d7e17a41d381bd07d62394096805f10aa038c5b988b6809325240158953078624c402683410696092c1218855127e010c11588fb060a14f402440638056254c498804d068e0d2c03a81270a6e04a418b894900c6092c2d341278056254c02683470696049c0a28b53028d049e1a3834b062e049a031c1eb00c6074c3a141278ede00ac4a9830b028e049c4b341478a9e15341f48520824f049c49840758056254c498804d00ea1d64094c53712ce049e186894880eb00ac4a98931009a1d5403a896107ba01742f685cb0232239402f8bbe82330d1c1a58a0d063101760ae823511ca017450688b680eb00140158953009a000446785510a9e0f9c3318b79074e25941e189211402227a015c9310002233c1d88949049200ac4b3830d045e000446781e7068204bc09d88e502922152015c04d0002233c015812f027623944f78854805724c44a48249009a1534093866111ca15741c6802b0a4a071403a8232805724c408c89611292092400088cf07b201341a3834b06160c640ae80e3005600bc42a412784920f6400088cf076214c41fe89650c3e16f401c889e823324c44a4824907b2013400088cf0a9e0d1c2a6834b023223941f781270c76070c4f785310a5621544b2830b02762f8c5c98628824f) (q (ReplayFast.packedGroup 6 0x1a0c0af86a6825b1a9c0ee868281db05841a48ae880df197c009806e81d3129c24e8abe802b2a4400a8aab04b2269202ac05514662814096898c80271ad434d81390cf203f41ce854d072a0e9402980ed15ca12840748c130956062407b864f0cea004c34682cf000504e60ac86ad0c9e1a8409c835705aa0db40c8837b0c1e0df42ac842918561a3209ccca902b216142a6819103ee2b3a07dc4650381008616a80d080370d5c4d7835a8027004c07d801b0042197c04280ff0cfd028605080a6801304e400440b385ce02ca0c5c37105ca0a745e0418589be321a0c1c1891599054e0fd8152806300c427d40e3863a038c13840778af62d9c0ee850f08b2117c03b854280cf076c033416186be0582066c54f019905262bc814882bb0d840ae415586ca05520bec1f3063d001602e800480e3024c038408b85ca022a0bdc5770acd05d62bc8c7882e7137c0fd8b1b184e0c2415180a682df0d5c3a6416b8a963402037c0f901ee32ec072806e820307ec1b4810082d3028c30c416586ae0de2037c0f901ee27fc0378a4a805310ac168802882c30b7c61b415f8a6607320aec4df06fd05662a581fb159d05462c38ae2829310cc2b9833b068a2b8c0f28422828f01442b741058a3604120a2c4670ae9050e276837e817302e42d6837a82670a4c19b82fc825f050c0b240a786d2029a095c32702530b4c1974127850a0ce2067c36b019d049628d8517005d04860fd8369168d046628684d300fa0412089c32305c60ddc5e282fe811f04fc04b80a9011d042e0568290820b0dc42b6407d88e211ac017407b80fa01ec0134043872e076c0c98399071a010a081c1f91a060424571843b005d03ce1f68ae3083a00ca067c35306f103360f5854b03ce00040d984f8818f011c152822d079a15a2002c0050561027e0028a02812b001415f4085800a296203cc005030501de00284d480eb001467d4073800a300a034c00502f5019e0028cca80cb00146644063800a30ca02fc00513b101760028c2080b7001465b4059800a2eaa029c005179101460028c30809b001431c4049800a10da021c005184901060028084807f001422e403d800a144a01dc00517a900e60028b8c806f001421a4035800a2e1a019c005162d00be00283a6804f0014013402b87b6014409b802f00ee0ec4311401786e214342b6400987622bf457c4007806e00d40038033007e00e41fa8017005600f40048545069a0d1c01d817d05761b7c6518065171100ee1a6834705860ae40348c9702e22e646514009800a03e41fa80010aa207b41a6854f03ce0d1c2a581eb079a2cfc1d381b307a613e4178803b00d60b0c15c80090bb205ac0208b8919450106255818c807700041a6834706820d2c01d813916de285c450403b807623fa01ec007002e00042a781e70a9607ac01e83cd036613ca01ec017006600040f581e7036a01e43dd4037806a001c019803f01f200e41fa8017000215441a6834706820d2c01b8b6f07b201040cf803d07e2184c03c403d86960d34000834706822dbc01e854f0a960c5c40f8545079a13e41788b850655010601f8035006e0d2c1a68001068e0d045b7803d002e00cc0f381eb008213f418b81b30f710106002803f006a00dc1a5834d00020d1c1a08b6f007a00e401980f90aa2153c46683f1074e0ea4117403d80020c2c186830f119a07244504037802e00cc00081e703d606cc39c800500720ec400b803f0066153c2a880f9000e00dc1e683a707e200d401e8041061a08ba020c8ff0342223a01ec05f121900de00b8079000207ac0f38017036a00cc39c4035806600e400b80011186240c1d88139124a2d9430f85bd15f2224a003c0330072005c0158035122a0004461803d120604e41d8854f0a96249457d8b65033e014c30f8ae10b7a001c3018b2705e213e41e38943164a10b421788ef009224ca01ac033007e00e400b802b006a0ec401b88fd122204e45b2861f0b7a2be444640378762152c2a6803711fe0f64020813b11ce21045ba890900860fdc240804c8087187c570811280830f640af888a806f0ec42a783470a9a0d2c09c8073006e0104606892d008600f41d8854f0a962b842de80070c062c9c08282f1033e13e41e38929164a10b421788eb12460126255882280830ec42a783470a960d2c422885115f62d940cf861f15c216f40038603164e0bc427c84f5078e14b4426831710a610bc1868820806f04e401b80408087187c5f0892f0a5a18ea020ca07111d00de09c8a0700e60ec457d8b65033e187c570800705e233a42a7854b1136216427c8037078e225a01ac001069a0d1c1a0834b117a22fc5b783d900c6000c020883b006a22ea020c13d181900d61d7800119d22dd442d88c9090200d2019c0390662005c01c803f070e000402088c302720fd449283d9081609141138933006616f430f83f9128a1b7c4774033924a0fd4205800111860d341a383410696040c674803280830e1c00082610492096c4608845124604e45ef8929008224ac1ea83f90c3e16f40818ce910c9010636f88ea807f00e4020824d007d0106024802b0082125425584a1007207b41a68341007e0cfc0218c75030e01740c5809f055500fe00b803900b2000402d803f1179016e0008139026622e2020c0df002e00e402081eb03961d0400b803903d6) (ReplayFast.packedGroup 6 0x183c13b8610805f32bc272802e822b045402280a6825b04fc09641198232292a09dc13b13fd01be2a58abf06d201ba09ac107135901be03781a4825b04740f7819b023e04b2098c131027a263409a8a3281c7038c2a341498122185a0a3c3711559017616d836f081a01740854121955e29bc51d8ab113aa18544d2407d84f60ae45b8807c813707e426e8120812f1374017408d8a9a04fc0f74077993609b40a4827280c307dc0e1405f838a017c286831d038a017c2868abd03ee036404d8b6d067a03ba02fc1c506e2023403089c9038a023402f8147014e025c61580c700c20c74615806101da0da41b881f7014203e403b8c5106320b8417681b480c3036406a809b014d017e0e2808d01da0da40e48c3501b2031c02f818f00c2314418e8a4505c209c403b8ba8828f10ec5f2815280bf0da40fb805f08e2054c0d280a1028d063e1b883210586145c28d827f034a027a046c1c506e207dc04683631a0a03bc04b81bd139102360e28371031e074c0df846518ba0b7404641d3838a306c3d040b185aa02c20c7c1c5031e06fc3d0418f838a162460d818f14c1073616a82cf0fc9072e38c872106b61c420e4c1f70186070a09ec13d0261071e19785ad017507164068cf70fa506f606c81bc838703bc04dc097013506660cc816a83831fa43f0835b0f5906fe0c4813f06e2119c0a2851f0a3631320dec0d5004d06de39382cd0e5d06d603d8270811b023406c8c508213143418e404d821201320d9c355065208341bb80ad815a0a5204dc09b004d040e1fa8539020502f605e87fc803f07ec0bd801e81ef15dc08480f71a06018c285856e817b02f43fc857715ca1e6a0d8c09b014d06be03e82b8829b024c216814c834b112c21d802e831b071c2608cd4817b02f43fd418384460c2205ec7f90f36060c05e87f50e361fdc1b6802118561e0205ec79b030602f20c5c35706f62b7414c4183985e1ff205ec71b0fea1f8c16787f7085202f209ec13d12fd05962a78b0c802f005c2c74019897e0064177416197760ba402c40058af60012096c0490259057e0ef8c58800b2c4c232850514ee01240028409095905261e1807c828f0bac262413988b20522090c44b0ad1042e13d82d9193503ce04880a6802f005c34e408b85b2319200bc08b0272005a06dc0d9014e02be04c809d004d02862b580f280ef0f041df8152803f0dcc1b4854b0aee01e45618abf14ee03dc26984dd00ee02bc1a782ef003e0044050408b828e022c35781fb163610940bd81850dfa05cc369836d03fa08041aa82cd02163072045c017028e022c37f80a701221bb432b836d064e1b0409080db0d9d04865748343024219f206dc1fd04020d541678293015a0dea045c15f1782087c04580d901aa036c013868705ca0d8c2a68371069e0224053868482bf2f0463883cd0dfe1c0405380b50881051e1ab80170406080409c836d067218341bd865105a6051c16a81608273057c35b867b156a1aa206fc50d04f604e416c8c9b05d60c7406f826d043a01f20b0c6890d4600de16f803682bf1a5c191869280bb141c135821d00b9051e32882cf0d1d050e2be803b0a2232c200bc0170d51041622f8104816b152c0c580a681070da40a1401782be005c35781610d39005e041801703f607f41018abf1586159c26380b50df61b4c371835308860bec37e85f90c1e1bec0868658816b2b0c55f83c7015e1a5a041c5770d6d005e00b81fb03fa080404185770df61bf41aa82cd028e1b8c58d8425016a0a420a3c35503fa080c10080b5052210940a984c705f62f1419740b58bde02d2041c017050607ec55f8ac30ace1094263818301060594373836d028d020e141818303fa080c10086fb0dc61bf417d82cd010617f20b2c3c7015d005e14181fd040608045128185190e00ec2be8425018e060c263818d05f617f42f9829102ca1b9c00b86fa831b1b5c00b86e282cb0b14163816514ee1bc20b2c01716fa1b0a00bc45f002d05861b6816482bf1a740b0868f06aa057a0c1c1830db60d64364418386a60d54362416182c21a741b586af02cb080410183570b22183c0b241618d3a19440b0869302e61aa20b0c6b706a60dac0fd81fd040605d435182d506ea183c2fc82fb098e2b0c2bb86a882bf0dac0a341598b0a32a2063c1fb06d2031c0534147840608042fa410f8526043c17e41398a1a2db2018c3bd04ae00c2098ca75135a04c4520412d827e078c0cc816703060114013412184f607ec0aa812106c2152c1a780b300ca0ba402c8ca081db11142bc8abe806f086c1af8d1101da2dec17482e7006e026403d8ce4824b0fa42088527174e148c25383150ae504664c48131145d040e231815280ef0f1c20f802e8027004c03b40fd8026051a03dc01300f501f6009807c81f3004c09240f3802603ca07bc013020502be00981188087004c02140058026001204fc013013d01e6009807880eb004c03a4073802601ca034c01300d1019e009806680cb004c03240638026018a02fc01300bd0176009805c80b7004c02d405980260162028c01300a10136009804c8093004c02440418026010201fc013007d00f6009803c8077004c01d4039802600e201bc013006d00d600980348067004c019402f802600ba013c013004d01be25e85648027004c07c865f01ee04b4057806f01fa)))) (q (q (ReplayFast.packedGroup 6 0xe6008800f00f2201403c86110b560b543d08367039e11dc053816902250046307837d001e1c74011872100f21c7a007c7890082001c020800b06da00443918039007e032c1bd82d3001e2032020c00b06da00443918039007e010c02080bc808700dc40787df06ae0b4c1bd40418022002c01c803f019e1fca01fc60f06fa0d9c3da880f06ae0d6c2ab87a50fe6131c182830903060b9c110803f05b6058201ec7ef006e1f6c097812880730044064880c802320340088808804f138c56982b880230044391836d0042203a008c72306da07ec0b98011004e1fb41a980d3019e1f6405e80d506de341c13d810b19ee0c7403480e10081009e0b982d506f60d4c3f940119012004405e87a5017e009a008c72300160b5430885990c1e17340b987f30f6a1e943e9832303ba00e426380db014e024404e8099029600440d0852d14e500e60ee8ac302a6040c2248439007a151201ac373016609ec0fd8155035d00be0fd8174805b015c06740278a9609ec1b3836f01aa341c1a7804105d6025a00acb2104e900460ee80d70022009a005c19f00ea005466d800a801b0de43c2800d0e3d00962bd8aac802b00540058025185e1f4a015c723101e04b43f5402583e6064c0338224802b002c01680cb06da07cc0128015017a00bc3bd802b0646166c3f680210e3100ae3bd836d00560de4048860f01de0df41b38114805f15340ef81f30326010c1128cc300a50096005802d01960db401780bd0f120094067837b0fda0b5438c402f8f12002c061802d03be07cc0c8802f198e0d9c66780ef03d2026405781bd02fe039a017c36d005e1c5c0b6871c805f0db40e6837b004b183c1be8024805b0da4053811702c606a2015c36d06f218442d587130f9a0b5405b80a308ee0dcc65087c7085a04f2012c8090046203a00ac1df195e1434321847308da018c0178cdd0a89003e02e87de801b04bc01b880b025a1f9a005c00b0f9e07cc0c981d919c5002e00581d90f9d002e00680250016029c0be8197001e2b0c55f81ad0072011c02a400b8016003601a802501ce014400680a706d203542c3819102fa04140e881e9005a3132006c1f30322012a005c02501ce01440068083001e069406380a715862afc0be84eb09b606b401c81e9007e002c0c080e90946339c00a8709005629ba005c3eb001609c43a0400d80a207cc025800d199e065c0ca8101008a13ac01f405183e6064c18f80a6808b003406e8ccf03d20512012c05103e600d42c180e7004a064402580d900d60464582838d07de0fac09d8b61022201141388cc701de0b84266406b804a0db40a8404b801a333c0ca81e0804b039c01a858300a207cc03580d9004a11a41b780810096015409883c509fe12a40d540818232027c582404787d6011c09a898c808f011c67a8a04808f04dc0838a22804b039c035802501d633441b18bc103d6011c0de80891439009601a80510e16039c03580d90b0607cc0668469010207a40f581970096061c0548085004a3374254849d16ee04940908095080a1c22012c0a302de0db407c8b9119360b1416e80b90eb2076c01240f98b061064291815719ce002c3ac404b86de05c4025825e819b00d4035858303e611a41b7808103d2048c2348181013f0fac6088593095d02061b78c1709722c6425d831680d7039c01a858300a207cc0068ccf03d206540f080dd00d605140ea8491092e30fc040875880a3064c0f98c1702fa334466180cd09e203bc25c8b41158a05e40bb8ca6806b014404380a706d2039c0be81e9032e065404f80350322051407c80dc83c3003406e8ccf148a01ac31e4087810e21a20a2ca4519c101460f98193063e029c616819300a233440a2409f98f600d6239846d00c600d44c1809e83b72d34641414583e605f425c814501dd075e1a980cf05c62f1a045c27b0115014e26b8052805728ec555800300562692033cb3b00cd04ee531813b13110216663808483ab04c459e8054839f15341b982c082af055c0dc41c986de32fa0b6c2110e4101d60b6879080e701d42ad807281a70ca4069416d8f4a1e840ef87930a1e0dcc0b641b3858e06ca0d2c1f518f10676261819c82a31c14398874900421d32097c7f9064e1f6a08ac1a50f8d034e1698376800f301c66c80068023034c0e7400d8022003406e40bf825e107405f410583ea06a40a8405b8aca2b8c1e3805a81fb07ec1b48a93022903e62bc810501f1014609c857901fa2da428e80508283161c0e440f78aee03da039c073028231f20b6cb0902da317c2ba41d3859216ba0e4cabf07122b0a026c577182a13840ef843b009a150a07bc0f7067615cc2b8846d009906d616e8002833304fc0cc418f83ee023207ec579027206d41c680fc80e71364274807280a314640288039031d03f622f80fc838b15ec2338b67181d051619d814483871e1c108878280eb054c225843b00ea0edc039418b885a201a096c2cf03150006000812c828f15e40a3401b8652006a0cdc355033506de22a813c82270d0c65040b1816206da06dc36b022501362bb804c819f0c8c06740d581aa036a059c54f0165045e0ef8116837f017c05e411386a6044a07cc579027207d40da8035067a158c21e803901f213120dac1f5006a15920d2c7d105321dea0cdc18b053210bc19a8648831f07d42758562827b) (q (ReplayFast.packedGroup 5 0x1ec4167874b01fe06d200bc00700060024078836d06f2183c2e6871f002b05344024013818e02f438f87b10fde1f6c00980930032075c0d38a0880271fbc10687da8013001c3f38003800e002c001877d0eee0d541b6870f059e0dec3ba860f06fa00243c3835b0aae070c3bf84c716ae0d0c01287888013000c3ba8c810f11000e009800306da04b4108871d0e46322438940038012004c1aa800b0e420db4167837b0c1e18442e685ab0e9a024c3d9807101fe1f7405d811b00da005c20682dd002a000a00bc42f031500260098007001202f40ae80c7002e15f4512803b02860db4212840303ba029c04880230f8a06cc3e440238a22038a00bc013003e005c2168808802f007c1b6801306aa03cc0058723059e0dec30785cd0f6a046c3a740098026005c0c280f300121e6464087f28013321c263803b08060f4c51284250afa0dac00580fd06aa033c19182e30366183430785f905fe2884559812700122aa453984a303ba039409d873e802f0dac0fd8013003e005c26f8b1b014e0c24212809104162024010c2cd015a307200bc01f0fe6033c30885ab0c1e17bc2e68323002603cc00580fd06aa202421682cd03a60a5414b820f04f2008439187b50d66046c06281c7016e013c00b4021819e183c2fc832305c60d5417f89cd0fa61ed40ee81a3139d004e00387c719ee001c01187c706da1c5c3f480210fca002c3d687e3005a1f84009802a8047001c3cb8c810fd500661aa82c7041a0ca400c860f06ea0cd4199810e803317bc2fc8132802307ec0bd400f827215e456184f700662c4a006c323105d001e0038785001e1dec2878a190ee9001e00780070392003c003802f002202f41b58019006e008c09587dd06ae31cc2bd800c80470dac390871506ae0c9c1bc4019817a033c1b38719007a0dcc0e780fb08ca15ec61780190ad9001e0118007001e008c013802906e200442a6836704f6073c1758035198a0b6403b807d013201ea01ac0cb06da00e4069803e80531c74390836d00521c7c06f8714804f003c011801106ce07ec05a80d502121c7c40282d5065e317418e80a10215008e008800f001602f41b580cf004600d4095803906e600fc613808b004e2bb201fc7d900421f72013c27b184e022c16c80268073032c03f87ec806b1c74390871906e6034401482c50e2a309c045896f19ad008e00880bd019e003c0118079007200d416282d9025e0cba01cc7ed03760432011c0cf0e3205cc38f40118022330400740118c1e0df400780110072306c3cf80230f45004600780bd06d6004401c803f00421e7c61687cc8083032c2ab84cb0fd900fe3d18c2d0fa1) (ReplayFast.packedGroup 4 0x4c012800505ba0052009c36d002630b43e882110081004e3cf835d0f45003600e800d0006004c3e7400d8046008405e801d0052000c076872f0162003401387a68053007423d802101621c7c0dd80030f42009e0fd808d143211dc00c80a30292029a011cc2b0005008602f8002803b000c02f87a103ee063c434800788ce005c0038a18803706fc0014019800e2b4200bc1890c5900563ca87a300361e62009c1f906c201cc02d400f83ee01ba003c5b7000d0026060819c800f07a40c6400380061e141b6800906aa0064167837b0c2216ac096800b000e000c0078013002e202c07e80148033000c38f401785e20d541b6871f0f6202c4402809306f610b43078611004217342d5811b029e02dc05d80a50061004e00483550006002c38f836d025a0de4405861101fa16ac0098805002b1c7c00c87db00e21d2a009c35506da0de430785cd0299003e0018007001e1f9c1b681bb01e21c7c167812d06f61e84405860f0b9a004c0a3880c802700543f3400f80060024007871f01260b3c0cd880a801f000c0058013001e2032009c00b00260024003800302820dc4078871f016220141b6809306f610b40db801c8027002400380f100060db41bc860f06fa0a6440580070012000c00580fd0026006400b400f83f60da400740198e3e))) (q (ReplayFast.packedGroup 3 0x184032811d01562b42003c7a5000b00240018005038a017c0fb8007031d0016002800b001215340c78ac9001a002c09f808715ca286423b815f03be142c2968c4d0372056c04a400d800a002c004854d158e063c02f81f1009a06c402c8a1908ee0062002c005001a002461687a8801b0024002800301ee1ec2004c075000b0014009800d0022067c001801500121e7a00ac00d0af631ca009c36d08f600340028011033e000c615801300132864572818f185a14b40048b5680271e8c1088796800b003400f80230006032c1b68005004202f4067837b0e320b3c3f0400586e60db4006819f0c1e0df40e081cb059e) (q (ReplayFast.packedGroup 2 0xc615800303ee001c0048005011e11a40004005800a1f4a000c189027e059400b811f000201240b340098012006c1b580050fd62024108880e8013000c002800901ea2032004c3690006001c002800b013600243e9400b800e00143eb8003027e0014004838d0b0e003a004c369027e07dc0cc816502d6) (ReplayFast.packedGroup 1 0x240008005000e000c5328802800700043e580010006154c0ac8c2d0009002600087ca800f00043ff400580021e72001c0011002200c00f87fe8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19978 : (runProg 6 (evenMask 217) (s19978,get4 s19978 0) p19978).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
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
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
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
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h31 h60 h64 h74 h76 h78 h80 h84 h99 h103 h108
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u72 := (R u80 (R u78 (R u76 Z814 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u31 (R u29 Z1468 29) 31)
  have u21 := (R u31 (R u29 Z1474 29) 31)
  have u13 := (R u31 (R u29 Z1475 29) 31)
  have u61 := (R u31 (R u29 Z1476 29) 31)
  have u95 := (R u31 Z1553 31)
  have u32 := (R u31 (R u29 (R u15 Z1556 15) 29) 31)
  have u27 := (R u31 (R u29 (R u15 Z1565 15) 29) 31)
  have u23 := (R u31 (R u29 (R u15 Z1567 15) 29) 31)
  have u63 := (R u31 (R u29 (R u15 Z1569 15) 29) 31)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s19978 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z5745 u32 32) u96 96) u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7514,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2654 u60 60),Z3726⟩,⟨⟨Z194,(R Z6168 u64 64),Z194,Z194⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z7734 u99 99) u108 108),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2846,(R (R Z4428 u32 32) u96 96)⟩,⟨⟨Z905,Z6504,Z905,Z905⟩,(R Z2183 u108 108),(R (R Z3023 u27 27) u60 60),(R (R Z4727 u60 60) u63 63)⟩,⟨⟨(R Z1196 u95 95),(R Z6818 u24 24),(R Z1196 u95 95),(R Z1196 u95 95)⟩,(R u49 Z2490 49),(R Z3312 u96 96),(R (R Z5458 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5777,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1755,(R (R Z7551 u64 64) u108 108),Z1755,Z1755⟩,(R u113 Z2720 113),Z3799⟩,⟨⟨(R Z296 u72 72),Z6240,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1963,(R (R (R Z7781 u64 64) u99 99) u108 108),Z1963,Z1963⟩,Z2881,(R (R Z4538 u32 32) u96 96)⟩,⟨⟨(R Z983 u84 84),(R Z6568 u64 64),(R Z983 u84 84),(R Z983 u84 84)⟩,(R Z2241 u99 99),Z3046,(R (R (R Z4857 u32 32) u72 72) u96 96)⟩,⟨⟨Z1321,(R (R Z6855 u64 64) u99 99),Z1321,Z1321⟩,(R u113 Z2516 113),Z3357,(R (R (R (R Z5539 u23 23) u32 32) u60 60) u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5988,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1822,(R Z7622 u64 64),Z1822,Z1822⟩,Z2773,Z3866⟩,⟨⟨(R u65 Z452 65),(R Z6368 u99 99),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u103 (R Z2028 u99 99) 103),Z7846,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,(R u113 Z2934 113),(R Z4579 u60 60)⟩,⟨⟨(R u93 Z1077 93),(R Z6632 u108 108),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u109 Z2316 109),(R Z3099 u108 108),(R (R Z5353 u27 27) u84 84)⟩,⟨⟨Z1394,(R (R Z7111 u24 24) u108 108),Z1394,Z1394⟩,(R u113 Z2550 113),Z3495,Z5636⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6060,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1838,(R (R (R Z7672 u24 24) u64 64) u108 108),Z1838,Z1838⟩,(R u103 Z2819 103),(R (R (R Z4272 u32 32) u84 84) u96 96)⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z6440,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,(R (R Z2082 u72 72) u112 112),Z2985,Z4668⟩,⟨⟨Z1138,(R Z6700 u64 64),Z1138,Z1138⟩,(R u109 Z2361 109),Z3205,(R Z5386 u84 84)⟩,⟨⟨(R (R Z1461 u84 84) u96 96),(R Z7352 u64 64),(R (R Z1461 u84 84) u96 96),(R (R Z1461 u84 84) u96 96)⟩,(R u49 Z2589 49),Z3641,(R (R Z5718 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z5749 u32 32) u63 63) u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7524 u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2665,Z3735⟩,⟨⟨(R u65 Z227 65),(R (R Z6188 u24 24) u74 74),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1936,(R Z7747 u64 64),Z1936,Z1936⟩,Z2867,(R (R Z4515 u32 32) u96 96)⟩,⟨⟨Z926,Z6520,Z926,Z926⟩,(R (R Z2188 u74 74) u108 108),Z3029,(R (R Z4790 u72 72) u84 84)⟩,⟨⟨Z1231,(R (R Z6828 u24 24) u64 64),Z1231,Z1231⟩,(R u49 Z2498 49),(R (R Z3316 u96 96) u112 112),(R (R (R Z5463 u32 32) u63 63) u96 96)⟩⟩,⟨⟨⟨Z35,(R Z5811 u60 60),Z35,Z35⟩,⟨Z1761,(R Z7570 u24 24),Z1761,Z1761⟩,Z2748,Z3823⟩,⟨⟨(R u103 Z342 103),Z6256,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1972,(R (R Z7802 u64 64) u108 108),Z1972,Z1972⟩,Z2885,(R (R (R Z4543 u32 32) u60 60) u96 96)⟩,⟨⟨Z988,(R Z6584 u99 99),Z988,Z988⟩,Z2253,Z3050,(R (R Z4886 u60 60) u72 72)⟩,⟨⟨Z1335,(R Z6864 u108 108),Z1335,Z1335⟩,Z2522,Z3385,(R (R (R Z5587 u27 27) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6004 u108 108),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1826,(R Z7637 u24 24),Z1826,Z1826⟩,Z2777,Z3877⟩,⟨⟨(R Z483 u12 12),Z6388,(R Z483 u12 12),(R Z483 u12 12)⟩,Z2042,Z2952,(R Z4603 u112 112)⟩,⟨⟨Z1114,(R (R Z6652 u64 64) u108 108),Z1114,Z1114⟩,(R u109 Z2322 109),(R Z3104 u108 108),(R (R (R Z5369 u32 32) u84 84) u96 96)⟩,⟨⟨Z1406,Z7165,Z1406,Z1406⟩,(R u113 Z2554 113),Z3505,(R (R (R Z5656 u27 27) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6076 u108 108),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1863,(R Z7696 u64 64),Z1863,Z1863⟩,(R u103 Z2823 103),(R Z4288 u84 84)⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z6456 u24 24),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,(R u109 Z2116 109),Z2989,(R Z4676 u112 112)⟩,⟨⟨Z1145,Z6793,Z1145,Z1145⟩,(R u109 (R u78 Z2365 78) 109),Z3209,(R Z5399 u84 84)⟩,⟨⟨(R u93 Z1493 93),Z7390,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2603 113),Z3647,(R (R Z5723 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5754,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1733,(R Z7539 u108 108),Z1733,Z1733⟩,(R Z2676 u84 84),Z3761⟩,⟨⟨Z247,(R Z6204 u74 74),Z247,Z247⟩,⟨Z1945,(R Z7758 u64 64),Z1945,Z1945⟩,Z2873,(R (R Z4520 u32 32) u96 96)⟩,⟨⟨(R Z932 u84 84),(R Z6536 u99 99),(R Z932 u84 84),(R Z932 u84 84)⟩,Z2199,Z3033,(R (R (R Z4827 u32 32) u72 72) u96 96)⟩,⟨⟨(R (R (R Z1253 u72 72) u84 84) u96 96),Z6840,(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R (R Z1253 u72 72) u84 84) u96 96)⟩,(R u113 Z2508 113),Z3323,(R (R (R Z5510 u23 23) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5863 u60 60) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1787 u39 39),Z7582,(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z2757,Z3842⟩,⟨⟨Z357,Z6280,Z357,Z357⟩,⟨(R u103 Z2012 103),(R Z7817 u64 64),(R u103 Z2012 103),(R u103 Z2012 103)⟩,Z2889,(R (R Z4548 u32 32) u96 96)⟩,⟨⟨Z997,(R (R Z6600 u64 64) u99 99),Z997,Z997⟩,(R u45 Z2299 45),Z3082,(R (R (R Z5316 u32 32) u84 84) u96 96)⟩,⟨⟨Z1348,(R Z6877 u64 64),Z1348,Z1348⟩,(R u49 Z2526 49),Z3417,(R (R (R Z5605 u32 32) u60 60) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6020,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1830,(R (R Z7652 u24 24) u99 99),Z1830,Z1830⟩,Z2783,(R (R (R Z4007 u32 32) u72 72) u96 96)⟩,⟨⟨(R (R Z536 u12 12) u27 27),(R Z6404 u24 24),(R (R Z536 u12 12) u27 27),(R (R Z536 u12 12) u27 27)⟩,Z2047,(R Z2972 u60 60),Z4616⟩,⟨⟨Z1122,Z6668,Z1122,Z1122⟩,Z2329,(R u109 (R u93 Z3151 93) 109),(R Z5373 u84 84)⟩,⟨⟨(R Z1411 u95 95),(R (R Z7247 u64 64) u74 74),(R Z1411 u95 95),(R Z1411 u95 95)⟩,(R u113 Z2558 113),Z3582,(R (R (R Z5661 u27 27) u32 32) u96 96)⟩⟩,⟨⟨⟨Z160,Z6096,Z160,Z160⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z7715 u108 108),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,(R u103 Z2830 103),(R (R Z4304 u60 60) u84 84)⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),(R Z6472 u24 24),(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,Z2136,Z2993,(R Z4691 u63 63)⟩,⟨⟨Z1180,(R Z6799 u108 108),Z1180,Z1180⟩,(R u109 Z2420 109),(R Z3260 u95 95),(R (R Z5412 u60 60) u84 84)⟩,⟨⟨(R u93 Z1531 93),(R Z7494 u108 108),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2616 113),Z3674,(R (R Z5736 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5770,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1737,Z7543,Z1737,Z1737⟩,(R Z2680 u84 84),Z3765⟩,⟨⟨(R u78 Z282 78),(R Z6220 u74 74),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1950,(R Z7767 u64 64),Z1950,Z1950⟩,Z2877,(R (R Z4532 u32 32) u96 96)⟩,⟨⟨(R Z960 u27 27),Z6552,(R Z960 u27 27),(R Z960 u27 27)⟩,(R (R Z2237 u99 99) u108 108),Z3038,(R (R (R Z4852 u32 32) u72 72) u96 96)⟩,⟨⟨(R u93 Z1292 93),(R Z6848 u99 99),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u113 Z2512 113),Z3335,(R (R (R Z5535 u23 23) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5968,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1818,(R (R Z7604 u64 64) u99 99),Z1818,Z1818⟩,Z2768,Z3854⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z6352,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u103 (R Z2024 u99 99) 103),(R (R Z7829 u64 64) u108 108),(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,(R u113 Z2921 113),(R (R (R Z4552 u32 32) u63 63) u96 96)⟩,⟨⟨Z1004,Z6616,Z1004,Z1004⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3089,(R Z5342 u84 84)⟩,⟨⟨(R Z1357 u74 74),(R Z7000 u64 64),(R Z1357 u74 74),(R Z1357 u74 74)⟩,(R u49 Z2530 49),Z3460,Z5611⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6036 u74 74),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1834,(R Z7665 u24 24),Z1834,Z1834⟩,Z2815,(R (R Z4047 u63 63) u72 72)⟩,⟨⟨(R u76 Z547 76),Z6420,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u103 Z2057 103),Z2978,Z4652⟩,⟨⟨Z1133,Z6684,Z1133,Z1133⟩,(R u45 Z2334 45),(R (R (R Z3182 u30 30) u61 61) u64 64),(R (R Z5379 u60 60) u84 84)⟩,⟨⟨(R u76 Z1442 76),(R Z7285 u74 74),(R u76 Z1442 76),(R u76 Z1442 76)⟩,(R u49 Z2578 49),Z3633,(R (R Z5713 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z6128,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u45 Z1880 45),(R Z7726 u64 64),(R u45 Z1880 45),(R u45 Z1880 45)⟩,Z2835,(R (R (R Z4378 u23 23) u32 32) u96 96)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6488 u24 24),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2156,Z2997,(R Z4704 u112 112)⟩,⟨⟨Z1187,Z6807,Z1187,Z1187⟩,(R (R Z2458 u16 16) u64 64),Z3292,Z5434⟩,⟨⟨(R u93 Z1535 93),(R Z7504 u24 24),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R Z2650 u60 60),Z3708,(R (R (R Z5740 u32 32) u60 60) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R (R Z5746 u32 32) u63 63) u96 96) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7516,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2659,Z3729⟩,⟨⟨(R u1 Z195 1),(R Z6172 u74 74),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1924,(R Z7735 u99 99),Z1924,Z1924⟩,Z2852,(R (R (R Z4470 u27 27) u32 32) u96 96)⟩,⟨⟨Z906,(R Z6508 u108 108),Z906,Z906⟩,(R (R Z2184 u74 74) u108 108),(R (R (R Z3024 u27 27) u60 60) u63 63),(R Z4732 u63 63)⟩,⟨⟨(R Z1198 u95 95),(R Z6821 u24 24),(R Z1198 u95 95),(R Z1198 u95 95)⟩,(R u49 Z2492 49),(R (R Z3313 u96 96) u112 112),(R (R Z5460 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5784,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1756,(R Z7556 u64 64),Z1756,Z1756⟩,Z2731,Z3800⟩,⟨⟨Z300,Z6244,Z300,Z300⟩,⟨Z1968,(R Z7789 u99 99),Z1968,Z1968⟩,Z2882,(R (R Z4539 u32 32) u96 96)⟩,⟨⟨(R Z984 u84 84),(R Z6572 u99 99),(R Z984 u84 84),(R Z984 u84 84)⟩,Z2243,Z3047,(R (R (R (R Z4858 u32 32) u63 63) u72 72) u96 96)⟩,⟨⟨Z1322,(R Z6856 u108 108),Z1322,Z1322⟩,(R u113 Z2518 113),Z3359,(R (R (R Z5540 u23 23) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5992,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1823,Z7625,Z1823,Z1823⟩,Z2774,Z3868⟩,⟨⟨(R (R Z455 u74 74) u77 77),(R Z6376 u108 108),(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨(R u103 (R Z2029 u99 99) 103),(R Z7848 u64 64),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,(R u113 Z2939 113),(R Z4587 u63 63)⟩,⟨⟨(R u93 Z1083 93),(R Z6636 u108 108),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u109 Z2318 109),(R Z3101 u108 108),(R (R Z5357 u27 27) u84 84)⟩,⟨⟨Z1395,(R Z7127 u64 64),Z1395,Z1395⟩,(R u113 Z2551 113),Z3496,(R Z5637 u63 63)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6064,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1856,(R (R Z7677 u24 24) u64 64),Z1856,Z1856⟩,Z2820,(R Z4274 u84 84)⟩,⟨⟨(R u76 Z599 76),Z6444,(R u76 Z599 76),(R u76 Z599 76)⟩,(R u45 Z2084 45),Z2986,(R Z4671 u63 63)⟩,⟨⟨Z1140,Z6704,Z1140,Z1140⟩,(R u109 (R u78 Z2362 78) 109),Z3206,(R (R Z5387 u60 60) u84 84)⟩,⟨⟨(R u93 Z1485 93),(R Z7361 u64 64),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2590 49),Z3642,(R (R Z5719 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5750 u32 32) u60 60) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1712,(R Z7530 u64 64),Z1712,Z1712⟩,Z2668,Z3756⟩,⟨⟨(R u65 Z232 65),(R Z6192 u74 74),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1937,(R Z7748 u108 108),Z1937,Z1937⟩,Z2868,(R (R Z4516 u32 32) u96 96)⟩,⟨⟨Z927,Z6524,Z927,Z927⟩,Z2189,Z3030,(R (R (R Z4796 u60 60) u72 72) u84 84)⟩,⟨⟨(R (R (R Z1248 u72 72) u84 84) u96 96),Z6833,(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,(R u49 Z2505 49),Z3318,Z5464⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5840 u60 60),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1762,(R (R Z7571 u24 24) u108 108),Z1762,Z1762⟩,Z2749,Z3824⟩,⟨⟨(R u103 Z345 103),(R Z6260 u99 99),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1974,(R Z7807 u64 64),Z1974,Z1974⟩,Z2886,(R (R (R Z4544 u32 32) u60 60) u96 96)⟩,⟨⟨Z991,(R Z6588 u99 99),Z991,Z991⟩,(R (R Z2266 u12 12) u60 60),Z3051,(R (R Z4891 u60 60) u72 72)⟩,⟨⟨Z1337,(R (R Z6868 u64 64) u108 108),Z1337,Z1337⟩,(R u49 Z2523 49),Z3395,(R Z5592 u27 27)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z6008,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1827,(R (R Z7642 u24 24) u64 64),Z1827,Z1827⟩,Z2778,Z3878⟩,⟨⟨(R (R Z485 u12 12) u14 14),Z6392,(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,Z2043,Z2965,(R Z4604 u112 112)⟩,⟨⟨(R (R (R Z1116 u21 21) u24 24) u30 30),Z6656,(R (R (R Z1116 u21 21) u24 24) u30 30),(R (R (R Z1116 u21 21) u24 24) u30 30)⟩,(R u109 Z2323 109),(R u109 (R u93 Z3141 93) 109),(R (R (R (R Z5370 u32 32) u60 60) u84 84) u96 96)⟩,⟨⟨(R Z1407 u95 95),(R Z7207 u74 74),(R Z1407 u95 95),(R Z1407 u95 95)⟩,(R u113 Z2555 113),Z3506,(R (R (R (R Z5658 u27 27) u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6080,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1865 u99 99) u108 108),(R Z7702 u99 99),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,(R u103 Z2827 103),(R Z4289 u84 84)⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (R Z6460 u24 24) u99 99),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,(R u109 Z2121 109),Z2990,Z4680⟩,⟨⟨Z1146,(R Z6794 u24 24),Z1146,Z1146⟩,(R u45 Z2383 45),Z3242,(R Z5401 u84 84)⟩,⟨⟨(R u93 Z1495 93),(R Z7489 u24 24),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2605 113),Z3649,(R (R (R Z5724 u32 32) u63 63) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5757,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1734,Z7540,Z1734,Z1734⟩,(R Z2677 u84 84),Z3762⟩,⟨⟨Z263,(R (R Z6208 u74 74) u108 108),Z263,Z263⟩,⟨Z1946,Z7761,Z1946,Z1946⟩,Z2874,(R (R Z4527 u32 32) u96 96)⟩,⟨⟨(R Z933 u84 84),Z6540,(R Z933 u84 84),(R Z933 u84 84)⟩,Z2209,Z3034,(R (R (R (R Z4838 u27 27) u32 32) u72 72) u96 96)⟩,⟨⟨(R u93 Z1281 93),(R Z6841 u108 108),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u113 Z2509 113),Z3324,(R (R (R (R Z5521 u23 23) u27 27) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5956,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1788 u39 39),(R Z7587 u64 64),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2762,Z3843⟩,⟨⟨Z360,Z6284,Z360,Z360⟩,⟨(R u103 Z2013 103),(R (R Z7822 u64 64) u108 108),(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2892,(R (R (R Z4549 u32 32) u63 63) u96 96)⟩,⟨⟨Z998,(R Z6604 u108 108),Z998,Z998⟩,(R u45 Z2302 45),Z3083,(R Z5317 u84 84)⟩,⟨⟨(R Z1354 u74 74),(R Z6882 u64 64),(R Z1354 u74 74),(R Z1354 u74 74)⟩,(R u49 Z2527 49),Z3422,(R (R Z5606 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6024,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1831,(R (R (R Z7653 u24 24) u99 99) u108 108),Z1831,Z1831⟩,Z2785,(R (R (R Z4008 u32 32) u72 72) u96 96)⟩,⟨⟨(R u76 Z541 76),Z6408,(R u76 Z541 76),(R u76 Z541 76)⟩,Z2048,Z2973,(R Z4619 u63 63)⟩,⟨⟨Z1124,(R Z6672 u64 64),Z1124,Z1124⟩,(R u45 Z2330 45),Z3158,(R Z5375 u84 84)⟩,⟨⟨(R Z1412 u95 95),(R (R (R Z7264 u64 64) u74 74) u99 99),(R Z1412 u95 95),(R Z1412 u95 95)⟩,Z2575,Z3613,(R (R (R (R Z5662 u27 27) u32 32) u63 63) u96 96)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z6100 u64 64),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1869 u99 99) u108 108),(R (R Z7717 u64 64) u108 108),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,Z2831,(R Z4308 u84 84)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6476 u24 24),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2150,Z2994,(R Z4692 u63 63)⟩,⟨⟨Z1181,Z6800,Z1181,Z1181⟩,(R u109 (R u103 Z2422 103) 109),(R Z3261 u95 95),(R (R (R Z5416 u60 60) u63 63) u84 84)⟩,⟨⟨(R u93 (R u78 Z1532 78) 93),Z7495,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,(R Z2626 u99 99),Z3675,(R (R (R Z5737 u32 32) u63 63) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5771 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1749,Z7544,Z1749,Z1749⟩,(R u49 Z2682 49),Z3767⟩,⟨⟨(R u78 Z290 78),(R Z6224 u74 74),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1951,(R (R Z7769 u99 99) u108 108),Z1951,Z1951⟩,Z2878,(R (R (R Z4534 u32 32) u96 96) u112 112)⟩,⟨⟨(R (R Z962 u23 23) u27 27),Z6556,(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,(R Z2238 u108 108),Z3042,(R (R (R Z4853 u32 32) u72 72) u96 96)⟩,⟨⟨(R u93 Z1293 93),(R (R Z6849 u99 99) u108 108),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u113 Z2513 113),Z3341,(R (R (R Z5536 u23 23) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5976,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1819,(R Z7611 u64 64),Z1819,Z1819⟩,Z2769,Z3855⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z6356 u24 24),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u103 (R Z2025 u99 99) 103),(R (R Z7831 u64 64) u108 108),(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,(R u113 Z2927 113),Z4556⟩,⟨⟨Z1005,Z6620,Z1005,Z1005⟩,(R u109 Z2313 109),Z3091,(R Z5345 u84 84)⟩,⟨⟨(R Z1358 u74 74),(R (R Z7008 u64 64) u99 99),(R Z1358 u74 74),(R Z1358 u74 74)⟩,(R u49 Z2531 49),Z3488,(R Z5614 u60 60)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6048,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1835,(R (R Z7666 u24 24) u64 64),Z1835,Z1835⟩,(R u103 Z2816 103),(R (R Z4266 u27 27) u84 84)⟩,⟨⟨(R u76 Z548 76),(R Z6424 u108 108),(R u76 Z548 76),(R u76 Z548 76)⟩,(R u103 Z2059 103),Z2979,(R Z4655 u112 112)⟩,⟨⟨Z1134,(R Z6688 u64 64),Z1134,Z1134⟩,(R u45 Z2335 45),Z3195,(R Z5380 u84 84)⟩,⟨⟨Z1443,Z7312,Z1443,Z1443⟩,(R u49 Z2579 49),Z3635,(R (R (R Z5714 u32 32) u60 60) u96 96)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z6132,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z7729 u64 64),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2840,(R (R (R Z4379 u23 23) u32 32) u96 96)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z6492 u24 24) u64 64),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2157,Z2998,(R (R Z4707 u63 63) u112 112)⟩,⟨⟨Z1190,(R Z6811 u108 108),Z1190,Z1190⟩,(R (R Z2459 u16 16) u64 64),Z3295,(R (R (R Z5443 u27 27) u32 32) u96 96)⟩,⟨⟨(R u93 (R u78 Z1536 78) 93),(R (R Z7505 u24 24) u108 108),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,Z2651,Z3710,(R (R Z5741 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5747 u32 32) u60 60) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7521 u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2660,Z3732⟩,⟨⟨(R u65 Z221 65),(R Z6180 u74 74),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1925,(R (R Z7740 u64 64) u99 99),Z1925,Z1925⟩,(R (R Z2864 u24 24) u64 64),(R Z4507 u27 27)⟩,⟨⟨Z907,Z6512,Z907,Z907⟩,(R (R Z2185 u74 74) u108 108),Z3026,(R (R (R (R Z4788 u32 32) u72 72) u84 84) u96 96)⟩,⟨⟨(R Z1199 u95 95),(R (R Z6822 u24 24) u108 108),(R Z1199 u95 95),(R Z1199 u95 95)⟩,(R u49 Z2493 49),(R (R Z3314 u96 96) u112 112),(R (R (R Z5461 u32 32) u60 60) u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5787 u60 60) u63 63),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1759,Z7559,Z1759,Z1759⟩,Z2734,Z3811⟩,⟨⟨(R u15 Z305 15),(R Z6248 u24 24),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1969,(R (R Z7790 u64 64) u99 99),Z1969,Z1969⟩,Z2883,(R (R Z4540 u32 32) u96 96)⟩,⟨⟨(R Z985 u84 84),(R (R Z6576 u99 99) u108 108),(R Z985 u84 84),(R Z985 u84 84)⟩,Z2244,Z3048,(R (R Z4865 u60 60) u72 72)⟩,⟨⟨Z1323,(R Z6862 u64 64),Z1323,Z1323⟩,(R u113 Z2519 113),Z3380,(R (R (R (R Z5541 u23 23) u32 32) u63 63) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5996 u99 99),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1824,(R Z7635 u24 24),Z1824,Z1824⟩,Z2775,Z3874⟩,⟨⟨Z469,Z6380,Z469,Z469⟩,Z2030,Z2942,Z4595⟩,⟨⟨Z1091,(R Z6640 u108 108),Z1091,Z1091⟩,(R u109 Z2319 109),(R Z3102 u108 108),(R (R (R Z5360 u27 27) u60 60) u84 84)⟩,⟨⟨Z1396,(R Z7136 u64 64),Z1396,Z1396⟩,(R u113 Z2552 113),Z3498,(R (R (R Z5653 u27 27) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6068 u99 99),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1857,(R Z7680 u24 24),Z1857,Z1857⟩,(R u103 Z2821 103),(R Z4276 u84 84)⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z6448 u64 64),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,(R u109 Z2110 109),Z2987,(R Z4672 u63 63)⟩,⟨⟨Z1142,(R Z6708 u64 64),Z1142,Z1142⟩,(R u109 Z2363 109),Z3207,(R (R Z5389 u63 63) u84 84)⟩,⟨⟨(R u93 Z1486 93),(R (R Z7369 u64 64) u99 99),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2591 49),Z3644,(R (R Z5721 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z5751 u32 32) u60 60) u63 63) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1723,(R Z7531 u99 99),Z1723,Z1723⟩,Z2671,Z3758⟩,⟨⟨(R u65 Z233 65),(R Z6196 u74 74),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1940,(R Z7749 u108 108),Z1940,Z1940⟩,Z2871,(R (R Z4518 u32 32) u96 96)⟩,⟨⟨(R Z930 u84 84),Z6528,(R Z930 u84 84),(R Z930 u84 84)⟩,Z2197,Z3031,(R (R (R Z4798 u63 63) u72 72) u84 84)⟩,⟨⟨(R (R Z1250 u72 72) u84 84),(R Z6838 u64 64),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,(R u113 Z2506 113),Z3319,Z5466⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5842 u63 63),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1763,(R Z7572 u24 24),Z1763,Z1763⟩,Z2750,Z3829⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z6272,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1975,Z7810,Z1975,Z1975⟩,Z2887,(R (R Z4546 u32 32) u96 96)⟩,⟨⟨Z992,(R Z6592 u99 99),Z992,Z992⟩,(R (R Z2267 u12 12) u60 60),Z3079,(R (R (R Z4895 u60 60) u72 72) u112 112)⟩,⟨⟨Z1342,(R Z6873 u64 64),Z1342,Z1342⟩,(R u49 Z2524 49),Z3399,(R (R Z5599 u32 32) u96 96)⟩⟩,⟨⟨⟨Z88,Z6012,Z88,Z88⟩,⟨Z1828,(R (R Z7645 u24 24) u108 108),Z1828,Z1828⟩,Z2781,Z3881⟩,⟨⟨Z512,Z6396,Z512,Z512⟩,Z2044,(R Z2969 u60 60),Z4608⟩,⟨⟨(R (R (R Z1119 u21 21) u24 24) u30 30),Z6660,(R (R (R Z1119 u21 21) u24 24) u30 30),(R (R (R Z1119 u21 21) u24 24) u30 30)⟩,(R u109 Z2325 109),(R u109 (R u93 Z3147 93) 109),(R (R (R Z5371 u32 32) u84 84) u96 96)⟩,⟨⟨(R Z1408 u95 95),(R (R Z7208 u74 74) u108 108),(R Z1408 u95 95),(R Z1408 u95 95)⟩,(R u113 Z2556 113),Z3528,(R (R (R Z5659 u27 27) u32 32) u96 96)⟩⟩,⟨⟨⟨Z141,Z6084,Z141,Z141⟩,⟨(R (R Z1866 u99 99) u108 108),(R (R Z7704 u64 64) u99 99),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,Z2828,(R Z4292 u84 84)⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R Z6464 u24 24),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,(R u109 Z2122 109),Z2991,(R Z4683 u60 60)⟩,⟨⟨Z1175,Z6795,Z1175,Z1175⟩,(R u45 (R u15 Z2386 15) 45),Z3258,(R (R Z5402 u63 63) u84 84)⟩,⟨⟨(R u93 Z1497 93),Z7490,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2612 113),Z3651,(R (R Z5734 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5758 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1735,Z7541,Z1735,Z1735⟩,(R Z2678 u84 84),Z3763⟩,⟨⟨Z270,(R Z6212 u74 74),Z270,Z270⟩,⟨Z1947,(R Z7762 u64 64),Z1947,Z1947⟩,Z2875,(R (R Z4528 u32 32) u96 96)⟩,⟨⟨Z934,(R Z6544 u108 108),Z934,Z934⟩,Z2234,Z3035,(R (R (R Z4849 u32 32) u72 72) u96 96)⟩,⟨⟨(R u93 Z1286 93),Z6842,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u113 Z2510 113),Z3327,(R (R (R Z5532 u23 23) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5960,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1789,(R Z7596 u64 64),Z1789,Z1789⟩,Z2763,Z3847⟩,⟨⟨Z366,Z6288,Z366,Z366⟩,⟨(R u103 Z2019 103),(R Z7825 u108 108),(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2893,(R (R (R Z4550 u32 32) u63 63) u96 96)⟩,⟨⟨Z999,Z6608,Z999,Z999⟩,(R u45 Z2303 45),Z3085,(R (R Z5330 u23 23) u84 84)⟩,⟨⟨Z1355,Z6951,Z1355,Z1355⟩,(R u49 Z2528 49),Z3427,(R (R (R Z5607 u32 32) u63 63) u96 96)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z6028 u64 64),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1832,(R (R (R Z7659 u24 24) u64 64) u99 99),Z1832,Z1832⟩,Z2787,(R Z4016 u72 72)⟩,⟨⟨(R u76 Z542 76),Z6412,(R u76 Z542 76),(R u76 Z542 76)⟩,Z2050,Z2975,(R Z4620 u63 63)⟩,⟨⟨Z1127,Z6676,Z1127,Z1127⟩,(R u45 Z2331 45),(R (R Z3179 u61 61) u64 64),(R Z5376 u84 84)⟩,⟨⟨Z1413,(R (R Z7271 u64 64) u74 74),Z1413,Z1413⟩,(R u49 Z2576 49),Z3620,(R (R Z5669 u27 27) u60 60)⟩⟩,⟨⟨⟨Z164,Z6108,Z164,Z164⟩,⟨(R Z1870 u108 108),(R Z7722 u64 64),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u103 Z2832 103),(R (R Z4326 u32 32) u96 96)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6480 u24 24),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2151,Z2995,(R Z4694 u112 112)⟩,⟨⟨Z1184,(R Z6805 u64 64),Z1184,Z1184⟩,(R Z2456 u64 64),(R Z3263 u95 95),(R (R (R Z5420 u23 23) u32 32) u96 96)⟩,⟨⟨(R u93 Z1533 93),(R Z7500 u64 64),(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2628,Z3689,(R (R (R Z5738 u32 32) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5772,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1750,(R Z7545 u64 64),Z1750,Z1750⟩,(R u113 Z2708 113),Z3793⟩,⟨⟨(R u78 Z291 78),(R Z6228 u74 74),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1957,(R (R Z7775 u64 64) u99 99),Z1957,Z1957⟩,Z2879,(R (R (R Z4535 u32 32) u96 96) u112 112)⟩,⟨⟨Z979,Z6560,Z979,Z979⟩,(R (R Z2239 u99 99) u108 108),Z3043,(R (R (R Z4855 u32 32) u72 72) u96 96)⟩,⟨⟨Z1304,(R Z6850 u99 99),Z1304,Z1304⟩,(R u113 Z2514 113),Z3351,(R (R (R (R Z5537 u23 23) u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5980,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1820,(R Z7612 u108 108),Z1820,Z1820⟩,Z2771,Z3856⟩,⟨⟨(R u1 Z408 1),Z6360,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u103 (R Z2026 u99 99) 103),Z7835,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,(R u113 Z2928 113),Z4561⟩,⟨⟨Z1009,Z6624,Z1009,Z1009⟩,(R u109 Z2314 109),Z3093,(R Z5346 u84 84)⟩,⟨⟨(R Z1359 u74 74),Z7029,(R Z1359 u74 74),(R Z1359 u74 74)⟩,(R u49 Z2532 49),Z3489,Z5634⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6052,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1836,(R (R Z7667 u24 24) u108 108),Z1836,Z1836⟩,Z2817,(R (R Z4267 u27 27) u84 84)⟩,⟨⟨(R Z564 u79 79),Z6428,(R Z564 u79 79),(R Z564 u79 79)⟩,(R u103 Z2062 103),Z2983,(R Z4656 u112 112)⟩,⟨⟨Z1135,Z6692,Z1135,Z1135⟩,(R u45 Z2337 45),Z3196,(R (R Z5381 u63 63) u84 84)⟩,⟨⟨(R u76 Z1449 76),(R Z7335 u24 24),(R u76 Z1449 76),(R u76 Z1449 76)⟩,(R u49 Z2587 49),Z3637,(R (R Z5715 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z6136 u99 99),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u109 Z1905 109),(R Z7731 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2841,(R (R Z4411 u23 23) u60 60)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6496,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2158,Z2999,(R Z4719 u63 63)⟩,⟨⟨Z1193,Z6812,Z1193,Z1193⟩,(R (R Z2460 u16 16) u64 64),Z3301,(R (R Z5455 u32 32) u96 96)⟩,⟨⟨(R u49 (R u1 Z1669 1) 49),(R Z7506 u24 24),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2652 u60 60),Z3712,(R (R (R Z5742 u32 32) u63 63) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5748 u32 32) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7523,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2662,Z3733⟩,⟨⟨(R u65 Z226 65),(R Z6184 u74 74),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1930,(R Z7741 u108 108),Z1930,Z1930⟩,(R (R Z2866 u24 24) u64 64),(R (R Z4511 u27 27) u63 63)⟩,⟨⟨Z908,Z6516,Z908,Z908⟩,(R Z2187 u74 74),Z3028,(R (R Z4789 u72 72) u84 84)⟩,⟨⟨(R Z1200 u95 95),(R Z6823 u24 24),(R Z1200 u95 95),(R Z1200 u95 95)⟩,(R u49 Z2496 49),(R (R Z3315 u96 96) u112 112),(R (R Z5462 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5800,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1760,(R Z7567 u24 24),Z1760,Z1760⟩,Z2736,Z3813⟩,⟨⟨(R (R Z323 u23 23) u39 39),Z6252,(R (R Z323 u23 23) u39 39),(R (R Z323 u23 23) u39 39)⟩,⟨Z1971,(R (R Z7795 u64 64) u99 99),Z1971,Z1971⟩,Z2884,(R (R (R Z4542 u32 32) u60 60) u96 96)⟩,⟨⟨(R Z986 u84 84),(R Z6580 u99 99),(R Z986 u84 84),(R Z986 u84 84)⟩,Z2247,Z3049,(R (R Z4873 u60 60) u72 72)⟩,⟨⟨Z1327,(R Z6863 u108 108),Z1327,Z1327⟩,(R u113 Z2521 113),Z3382,(R (R Z5581 u23 23) u60 60)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6000,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1825,(R (R Z7636 u24 24) u108 108),Z1825,Z1825⟩,Z2776,Z3875⟩,⟨⟨(R (R Z482 u12 12) u14 14),Z6384,(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,Z2041,Z2946,Z4600⟩,⟨⟨Z1095,(R Z6644 u108 108),Z1095,Z1095⟩,(R u109 Z2320 109),(R Z3103 u108 108),(R (R (R Z5363 u32 32) u84 84) u96 96)⟩,⟨⟨Z1401,(R (R Z7144 u64 64) u99 99),Z1401,Z1401⟩,(R u113 Z2553 113),Z3503,(R (R (R Z5654 u27 27) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6072,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1860,(R Z7690 u108 108),Z1860,Z1860⟩,Z2822,(R Z4280 u84 84)⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),(R Z6452 u24 24),(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,(R u109 Z2115 109),Z2988,(R Z4675 u112 112)⟩,⟨⟨Z1143,(R Z6712 u64 64),Z1143,Z1143⟩,(R u109 (R u78 Z2364 78) 109),Z3208,(R Z5397 u84 84)⟩,⟨⟨(R u93 Z1488 93),(R Z7376 u64 64),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2602 113),Z3645,(R (R (R Z5722 u32 32) u60 60) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5752 u32 32) u63 63) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1730,(R (R Z7538 u64 64) u99 99),Z1730,Z1730⟩,Z2675,Z3759⟩,⟨⟨(R Z244 u77 77),(R (R Z6200 u74 74) u99 99),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1943,(R (R Z7753 u64 64) u108 108),Z1943,Z1943⟩,Z2872,(R (R Z4519 u32 32) u96 96)⟩,⟨⟨(R Z931 u84 84),(R Z6532 u64 64),(R Z931 u84 84),(R Z931 u84 84)⟩,Z2198,Z3032,(R (R (R Z4802 u32 32) u72 72) u96 96)⟩,⟨⟨(R (R (R Z1252 u72 72) u84 84) u96 96),(R Z6839 u99 99),(R (R (R Z1252 u72 72) u84 84) u96 96),(R (R (R Z1252 u72 72) u84 84) u96 96)⟩,(R u113 Z2507 113),Z3320,Z5474⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5847 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1786 u39 39),(R (R Z7577 u24 24) u64 64),(R Z1786 u39 39),(R Z1786 u39 39)⟩,Z2754,Z3830⟩,⟨⟨Z354,Z6276,Z354,Z354⟩,⟨(R u103 Z2007 103),(R Z7816 u64 64),(R u103 Z2007 103),(R u103 Z2007 103)⟩,Z2888,(R (R Z4547 u32 32) u96 96)⟩,⟨⟨Z993,(R Z6596 u99 99),Z993,Z993⟩,(R u45 Z2297 45),Z3080,(R (R Z4898 u60 60) u72 72)⟩,⟨⟨Z1344,Z6876,Z1344,Z1344⟩,(R u49 Z2525 49),Z3413,(R (R Z5604 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6016,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1829,(R (R Z7651 u24 24) u64 64),Z1829,Z1829⟩,Z2782,(R (R (R Z4006 u32 32) u72 72) u96 96)⟩,⟨⟨(R u15 Z525 15),(R Z6400 u64 64),(R u15 Z525 15),(R u15 Z525 15)⟩,Z2045,(R Z2970 u60 60),(R Z4611 u60 60)⟩,⟨⟨(R (R Z1121 u24 24) u30 30),Z6664,(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,(R u109 (R Z2328 u77 77) 109),(R u109 (R u93 Z3150 93) 109),(R (R (R (R Z5372 u32 32) u63 63) u84 84) u96 96)⟩,⟨⟨(R Z1409 u95 95),(R (R Z7241 u74 74) u108 108),(R Z1409 u95 95),(R Z1409 u95 95)⟩,(R u113 Z2557 113),Z3581,(R (R (R (R Z5660 u27 27) u32 32) u60 60) u96 96)⟩⟩,⟨⟨⟨Z147,Z6092,Z147,Z147⟩,⟨(R Z1867 u99 99),(R Z7711 u64 64),(R Z1867 u99 99),(R Z1867 u99 99)⟩,(R u103 Z2829 103),(R Z4300 u84 84)⟩,⟨⟨(R u78 (R (R Z722 u74 74) u77 77) 78),(R (R Z6468 u24 24) u108 108),(R u78 (R (R Z722 u74 74) u77 77) 78),(R u78 (R (R Z722 u74 74) u77 77) 78)⟩,Z2133,Z2992,Z4688⟩,⟨⟨Z1177,Z6798,Z1177,Z1177⟩,(R u109 (R u103 Z2419 103) 109),(R Z3259 u95 95),(R (R Z5405 u60 60) u84 84)⟩,⟨⟨(R (R u93 (R Z1499 u77 77) 93) u95 95),Z7493,(R (R u93 (R Z1499 u77 77) 93) u95 95),(R (R u93 (R Z1499 u77 77) 93) u95 95)⟩,(R u113 Z2614 113),Z3672,(R (R (R Z5735 u32 32) u60 60) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5768,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1736,Z7542,Z1736,Z1736⟩,(R Z2679 u84 84),Z3764⟩,⟨⟨(R u78 Z281 78),(R Z6216 u74 74),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1948,(R Z7765 u64 64),Z1948,Z1948⟩,Z2876,(R (R Z4531 u32 32) u96 96)⟩,⟨⟨(R Z959 u23 23),Z6548,(R Z959 u23 23),(R Z959 u23 23)⟩,(R (R Z2236 u99 99) u108 108),Z3037,(R (R (R Z4850 u32 32) u72 72) u96 96)⟩,⟨⟨(R u93 Z1287 93),(R Z6847 u64 64),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u113 Z2511 113),Z3328,(R (R (R Z5533 u23 23) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5964 u74 74),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1791 u39 39),(R Z7597 u99 99),(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z2764,Z3849⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z6292 u64 64),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u103 Z2023 103),(R (R Z7826 u64 64) u108 108),(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u49 Z2895 49),(R (R (R Z4551 u32 32) u63 63) u96 96)⟩,⟨⟨Z1003,Z6612,Z1003,Z1003⟩,(R u45 Z2306 45),Z3087,(R (R Z5340 u27 27) u84 84)⟩,⟨⟨(R Z1356 u74 74),(R Z6991 u64 64),(R Z1356 u74 74),(R Z1356 u74 74)⟩,(R u49 Z2529 49),Z3430,Z5610⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6032,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1833,(R (R Z7660 u24 24) u108 108),Z1833,Z1833⟩,(R (R Z2810 u23 23) u39 39),(R (R Z4039 u60 60) u72 72)⟩,⟨⟨(R u76 Z546 76),(R Z6416 u99 99),(R u76 Z546 76),(R u76 Z546 76)⟩,(R Z2053 u39 39),Z2976,Z4651⟩,⟨⟨Z1132,Z6680,Z1132,Z1132⟩,(R u45 Z2332 45),(R (R (R Z3181 u30 30) u61 61) u64 64),(R Z5378 u84 84)⟩,⟨⟨(R (R (R Z1437 u12 12) u27 27) u60 60),(R (R Z7273 u74 74) u108 108),(R (R (R Z1437 u12 12) u27 27) u60 60),(R (R (R Z1437 u12 12) u27 27) u60 60)⟩,(R u49 Z2577 49),Z3632,(R (R (R Z5706 u27 27) u60 60) u63 63)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z6120,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1871,Z7725,Z1871,Z1871⟩,(R u103 Z2833 103),(R (R Z4328 u32 32) u96 96)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6484 u24 24),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2152,Z2996,(R Z4696 u112 112)⟩,⟨⟨Z1186,(R Z6806 u24 24),Z1186,Z1186⟩,(R Z2457 u16 16),Z3291,(R (R Z5432 u32 32) u96 96)⟩,⟨⟨(R u93 (R u78 Z1534 78) 93),(R Z7501 u24 24),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,(R Z2649 u60 60),Z3690,(R (R Z5739 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5776 u60 60),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1753,(R Z7546 u108 108),Z1753,Z1753⟩,(R u113 Z2713 113),Z3794⟩,⟨⟨(R u78 Z293 78),(R (R Z6232 u64 64) u74 74),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1962,(R (R Z7776 u99 99) u108 108),Z1962,Z1962⟩,Z2880,(R (R (R Z4536 u32 32) u96 96) u112 112)⟩,⟨⟨Z980,Z6564,Z980,Z980⟩,(R (R Z2240 u99 99) u108 108),Z3044,(R (R (R (R Z4856 u32 32) u60 60) u72 72) u96 96)⟩,⟨⟨Z1307,(R Z6851 u99 99),Z1307,Z1307⟩,(R u113 Z2515 113),Z3352,(R (R (R Z5538 u23 23) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5984 u24 24),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1821,(R (R Z7617 u64 64) u108 108),Z1821,Z1821⟩,Z2772,Z3861⟩,⟨⟨(R u65 Z447 65),Z6364,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u103 Z2027 103),Z7844,(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u113 Z2933 113),Z4566⟩,⟨⟨(R u93 Z1070 93),(R Z6628 u64 64),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u109 Z2315 109),Z3096,(R (R (R (R Z5352 u27 27) u32 32) u84 84) u96 96)⟩,⟨⟨Z1388,Z7087,Z1388,Z1388⟩,(R u113 Z2549 113),Z3493,(R Z5635 u60 60)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6056 u24 24),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1837,(R (R Z7671 u24 24) u108 108),Z1837,Z1837⟩,Z2818,(R (R (R Z4270 u32 32) u84 84) u96 96)⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z6432,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,Z2068,Z2984,(R Z4664 u60 60)⟩,⟨⟨Z1137,Z6696,Z1137,Z1137⟩,(R u109 Z2360 109),Z3198,(R Z5383 u84 84)⟩,⟨⟨(R u76 Z1455 76),(R (R Z7336 u24 24) u108 108),(R u76 Z1455 76),(R u76 Z1455 76)⟩,(R u49 Z2588 49),Z3639,(R (R (R Z5716 u32 32) u63 63) u96 96)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z6152,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z7733 u99 99),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2843,(R (R Z4426 u32 32) u96 96)⟩,⟨⟨Z894,(R Z6500 u99 99),Z894,Z894⟩,Z2159,(R (R (R Z3022 u27 27) u60 60) u63 63),(R Z4723 u60 60)⟩,⟨⟨(R Z1195 u95 95),(R Z6817 u64 64),(R Z1195 u95 95),(R Z1195 u95 95)⟩,(R (R Z2461 u16 16) u64 64),(R Z3311 u112 112),(R (R Z5457 u32 32) u96 96)⟩,⟨⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7511 u24 24) u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2653 u60 60),Z3725,(R (R (R (R Z5744 u32 32) u60 60) u96 96) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19978 ok19978)
