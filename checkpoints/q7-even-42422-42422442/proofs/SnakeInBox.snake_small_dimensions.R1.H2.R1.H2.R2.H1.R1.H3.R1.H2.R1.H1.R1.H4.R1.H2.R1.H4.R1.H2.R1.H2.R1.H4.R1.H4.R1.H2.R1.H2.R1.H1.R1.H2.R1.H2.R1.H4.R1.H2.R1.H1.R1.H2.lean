import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s20656 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1134986279256702992) (lf 90117) (lf 90117)) (node (lf 15906218125) (lf 6051171644292049518604) (lf 15906218125) (lf 15906218125)) (lf 1728595) (lf 114852565098911132447113276)) (node (node (lf 900803498022609028) (lf 7822338307344378200092) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1515577) (lf 7231862348601457147924) (lf 1515577) (lf 1515577)) (lf 119311307448473) (lf 3359023)) (node (node (lf 46731190542357) (lf 14227767374) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564735) (lf 1044949473899970598) (lf 1564735) (lf 1564735)) (lf 827427) (lf 3187075)) (node (node (lf 85837127663780156267462668) (lf 8265096220299510841420) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 128107668906121) (lf 1958119) (lf 954862087988478004))) (node (node (node (lf 1597587) (lf 116558433779736) (lf 1597587) (lf 1597587)) (node (lf 1581231) (lf 7674593209172499939340) (lf 1581231) (lf 1581231)) (lf 121510599237781) (lf 17249050817)) (node (node (lf 95118293049483) (lf 117659287601196) (lf 95118293049483) (lf 95118293049483)) (node (lf 106115288719541) (lf 9002749780780306956310) (lf 106115288719541) (lf 106115288719541)) (lf 1810587) (lf 3547567)) (node (node (lf 7822230220957885309074) (lf 8265060173910305767468) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1614019) (lf 1153055657374416952) (lf 1614019) (lf 1614019)) (lf 8929278100447367282850) (lf 878296495001272336)) (node (node (lf 6510092305) (lf 140750776483867) (lf 6510092305) (lf 6510092305)) (lf 44535388872717) (lf 1908945) (lf 138549404860494))) (node (node (node (lf 1543626759) (lf 7822338305145354944536) (lf 1543626759) (lf 1543626759)) (node (lf 93091568025198314593337380) (lf 1153052355886694412) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 103367511432038939215151174) (lf 3178761)) (node (node (lf 1171471) (lf 112162266251316) (lf 1171471) (lf 1171471)) (node (lf 94905178124558540946620442) (lf 9002839860469435924516) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 8389369885) (lf 3244369)) (node (node (lf 963870385950048390) (lf 7527136372163099492404) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8412670172895966150788) (lf 9002947965552190685254) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16577798375) (lf 878307490923020316)) (node (node (lf 3691372583) (lf 7969660047360073564168) (lf 3691372583) (lf 3691372583)) (lf 8707854109071898083468) (lf 139104664576181) (lf 109960827043856))) (node (node (node (lf 7305658333200028598407) (lf 138548935098396) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339772698647) (lf 1044936278149627918) (lf 31339772698647) (lf 31339772698647)) (lf 5973401673) (lf 3440925)) (node (node (lf 5435957257) (lf 12885540928) (lf 5435957257) (lf 5435957257)) (node (lf 4094074909) (lf 9076770951952484466724) (lf 4094074909) (lf 4094074909)) (lf 1827031) (lf 3440993)) (node (node (lf 119309428007063) (lf 918839882334961728) (lf 119309428007063) (lf 119309428007063)) (node (lf 40136939708425) (lf 9003074076237361938520) (lf 40136939708425) (lf 40136939708425)) (lf 16040943787) (lf 14362894422)) (node (node (lf 3154485291) (lf 1153029265873731592) (lf 3154485291) (lf 3154485291)) (lf 53331750395921) (lf 16577781943) (lf 7527082309176361648144)))) (node (node (node (node (lf 1138821) (lf 85772107743256) (lf 1138821) (lf 1138821)) (node (lf 61026049777679) (lf 6051207673089068548108) (lf 61026049777679) (lf 61026049777679)) (lf 14295916691) (lf 1153060608667254972)) (node (node (lf 13624254603) (lf 954848888547295260) (lf 13624254603) (lf 13624254603)) (node (lf 3825655861) (lf 7674593213570546450452) (lf 3825655861) (lf 3825655861)) (lf 1008925627905638552) (lf 3506485)) (node (node (lf 99516071190675) (lf 117661971955796) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953575607) (lf 1153052357631524902) (lf 12953575607) (lf 12953575607)) (lf 1990885) (lf 3416479)) (node (node (lf 990895282651873428) (lf 9298167936022699835476) (lf 990895282651873428) (lf 990895282651873428)) (lf 8560262138234951729288) (lf 1958125) (lf 918841539252813888))) (node (node (node (lf 4630618117) (lf 7084324427007554584600) (lf 4630618117) (lf 4630618117)) (node (lf 1581201) (lf 1153022669072302092) (lf 1581201) (lf 1581201)) (lf 134705007206597) (lf 17249050849)) (node (node (lf 112709673787525) (lf 100067235512366) (lf 112709673787525) (lf 112709673787525)) (node (lf 105565532897460) (lf 1153040261929697302) (lf 105565532897460) (lf 105565532897460)) (lf 1728715) (lf 3211591)) (node (node (lf 1237015) (lf 8265096202707324796972) (lf 1237015) (lf 1237015)) (node (lf 1613893) (lf 9002902928456405270596) (lf 1613893) (lf 1613893)) (lf 15638241477) (lf 864780748316999696)) (node (node (lf 319523) (lf 140751984590875) (lf 319523) (lf 319523)) (lf 100344237589254090412032012) (lf 16443662547) (lf 684626313432203280))) (node (node (node (lf 4764917767) (lf 8265096191712208519192) (lf 4764917767) (lf 4764917767)) (node (lf 134702322573461) (lf 6789140487533087719438) (lf 134702322573461) (lf 134702322573461)) (lf 135804653068487) (lf 3260685)) (node (node (lf 9961593105863934074886) (lf 123157382692916) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 1548443) (lf 7969876235535350530084) (lf 1548443) (lf 1548443)) (lf 15101304989) (lf 3391829)) (node (node (lf 5972893719) (lf 7527172400960118521908) (lf 5972893719) (lf 5972893719)) (node (lf 98531217785703672605851654) (lf 140753059233862) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040911047) (lf 12080930868)) (node (node (lf 1035927981531652258) (lf 8707601867903835865096) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 61028197523471) (lf 134705544077493) (lf 117657408552976))) (node (node (node (lf 4899086345) (lf 9297933718055750565916) (lf 4899086345) (lf 4899086345)) (node (lf 105015777091751) (lf 1153029266276384782) (lf 105015777091751) (lf 105015777091751)) (lf 5973385241) (lf 3277089)) (node (node (lf 9731940489) (lf 138551351017536) (lf 9731940489) (lf 9731940489)) (node (lf 8389107741) (lf 1099005863434027044) (lf 8389107741) (lf 8389107741)) (lf 123710025179345) (lf 3539297)) (node (node (lf 119309428007049) (lf 9298077853035035983936) (lf 119309428007049) (lf 119309428007049)) (node (lf 48933703852101) (lf 1108015266275442796) (lf 48933703852101) (lf 48933703852101)) (lf 13429720636300764741676) (lf 16913031292)) (node (node (lf 59926403915789) (lf 9002902895471056437256) (lf 59926403915789) (lf 59926403915789)) (lf 12396644407632502292496) (lf 7852466233) (lf 8264961079325340647440)))) (node (node (node (node (lf 1138823) (lf 94568200896536) (lf 1138823) (lf 1138823)) (node (lf 11745452175) (lf 7305649320498383061004) (lf 11745452175) (lf 11745452175)) (lf 48933972254741) (lf 16577847519)) (node (node (lf 24740957921293) (lf 9298167905236374257692) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825655833) (lf 6125057705276382412822) (lf 3825655833) (lf 3825655833)) (lf 761931) (lf 3440955)) (node (node (lf 86321931657349) (lf 138552827412566) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564847) (lf 1044943977549709368) (lf 1564847) (lf 1564847)) (lf 1990887) (lf 3539325)) (node (node (lf 4362313753) (lf 140746884603916) (lf 4362313753) (lf 4362313753)) (lf 15772262603) (lf 17248936145) (lf 963875884313002048))) (node (node (node (lf 13221568645) (lf 8264916047727113371672) (lf 13221568645) (lf 13221568645)) (node (lf 12148170899) (lf 1044949472155140108) (lf 12148170899) (lf 12148170899)) (lf 9003002018649834406036) (lf 3162371)) (node (node (lf 112710479093893) (lf 11677581358) (lf 112710479093893) (lf 112710479093893)) (node (lf 105565532881048) (lf 1044926384021225508) (lf 105565532881048) (lf 105565532881048)) (lf 6510321741) (lf 3457353)) (node (node (lf 100615582834835) (lf 8264961095818015064110) (lf 100615582834835) (lf 100615582834835)) (node (lf 117111747322053) (lf 9002947964452679057476) (lf 117111747322053) (lf 117111747322053)) (lf 15906676901) (lf 1135014318145765392)) (node (node (lf 1466531) (lf 1099008059235991579) (lf 1466531) (lf 1466531)) (lf 114912724082829) (lf 1108019665060905138) (lf 702640711941718032))) (node (node (node (lf 11208302727) (lf 100066027552796) (lf 11208302727) (lf 11208302727)) (node (lf 134702859460773) (lf 1044925283033186318) (lf 134702859460773) (lf 134702859460773)) (lf 9076798002144061571222) (lf 3260687)) (node (node (lf 95667176464522) (lf 112162400469046) (lf 95667176464522) (lf 95667176464522)) (node (lf 1466539) (lf 8707755005684329529380) (lf 1466539) (lf 1466539)) (lf 16980353229) (lf 3359063)) (node (node (lf 3825410057) (lf 7896161325630509187124) (lf 3825410057) (lf 3825410057)) (node (lf 1035945575462789314) (lf 1062977069367787600) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 15503777959) (lf 13423370312)) (node (node (lf 3825524773) (lf 7969822176946659196936) (lf 3825524773) (lf 3825524773)) (lf 44535523156041) (lf 1103514964915290292) (lf 6641602564839673528336))) (node (node (node (lf 84122371432581) (lf 7084360458003596869660) (lf 84122371432581) (lf 84122371432581)) (node (lf 135802102669463) (lf 1153035863346249742) (lf 135802102669463) (lf 135802102669463)) (lf 123709622509781) (lf 3457321)) (node (node (lf 936828446616682632) (lf 117661166649416) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16980123837) (lf 9003083054849314373668) (lf 16980123837) (lf 16980123837)) (lf 141302345441489) (lf 3285391)) (node (node (lf 972878684850667656) (lf 9298113881832055013440) (lf 972878684850667656) (lf 972878684850667656)) (lf 12101460473106039095364) (lf 15906676941) (lf 918841537910636588)) (node (node (lf 11068532865973856059404) (lf 9002947931467330224136) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 114912724066449) (lf 206716105588792) (lf 900799095546380304)))) (node (node (node (node (lf 1204363) (lf 105563317338136) (lf 1204363) (lf 1204363)) (node (lf 16040452239) (lf 8781388846397831544844) (lf 16040452239) (lf 16040452239)) (lf 102762974708232082422267924) (lf 140753462083774)) (node (node (lf 81000833945388945089052676) (lf 109962706092076) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3825639449) (lf 7969732112650693017622) (lf 3825639449) (lf 3825639449)) (lf 104576584825608356753915930) (lf 3440961)) (node (node (lf 117108257235077) (lf 9297969755648862617644) (lf 117108257235077) (lf 117108257235077)) (node (lf 141300197728441) (lf 1153040264211398712) (lf 141300197728441) (lf 141300197728441)) (lf 1925315) (lf 878287698908119056)) (node (node (lf 6510092317) (lf 127554490163238) (lf 6510092317) (lf 6510092317)) (lf 1679437) (lf 2105581) (lf 1135014321366990912))) (node (node (node (lf 11074183301) (lf 900803493592891416) (lf 11074183301) (lf 11074183301)) (node (lf 8929043885775664726162) (lf 1153040261258608652) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1761367) (lf 3260675)) (node (node (lf 7527046280383705464964) (lf 138550143057966) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 516139) (lf 7969822192339821985828) (lf 516139) (lf 516139)) (lf 8389369941) (lf 3490125)) (node (node (lf 118209782161559) (lf 8265096203806836424750) (lf 118209782161559) (lf 118209782161559)) (node (lf 8412670172896167502018) (lf 1062977068562481220) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7449927751) (lf 10940022812)) (node (node (lf 1026919682631049378) (lf 6789041405042750504968) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 8707854109071898132676) (lf 8389566517) (lf 95667175669776))) (node (node (node (lf 13355835527) (lf 10469621788) (lf 13355835527) (lf 13355835527)) (node (lf 9002857885867424759956) (lf 9076536752677232869390) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 53332287348821) (lf 3440913)) (node (node (lf 1140973577) (lf 123157516910646) (lf 1140973577) (lf 1140973577)) (node (lf 4362575917) (lf 1044949473765752868) (lf 4362575917) (lf 4362575917)) (lf 6510338127) (lf 3490139)) (node (node (lf 84122774184073) (lf 8265060179407863906358) (lf 84122774184073) (lf 84122774184073)) (node (lf 1035945575395639430) (lf 1153052360450097232) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16040960235) (lf 1597518)) (node (node (lf 162731479318564) (lf 7674728314962298044424) (lf 162731479318564) (lf 162731479318564)) (lf 44535523123217) (lf 7986667575) (lf 7527055287578597376016))) (node (node (node (lf 7379382255801213173892) (lf 8265006121918684200988) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 9076653869361651925142) (lf 1153052356020912142) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 123709622509721) (lf 3440941)) (node (node (lf 14161191059) (lf 116561923440716) (lf 14161191059) (lf 14161191059)) (node (lf 12684992669) (lf 1044936279760240678) (lf 12684992669) (lf 12684992669)) (lf 1153045214564942032) (lf 3408249)) (node (node (lf 1269907) (lf 8265060189303468556360) (lf 1269907) (lf 1269907)) (lf 128106595147913) (lf 1957999) (lf 864786796906020910)) (node (node (lf 95119232770189) (lf 140753058725896) (lf 95119232770189) (lf 95119232770189)) (lf 15101206729) (lf 14020088513050675347548) (lf 8265060158517142978576))))) (node (node (node (node (node (lf 155659) (lf 8265096187314162008080) (lf 155659) (lf 155659)) (node (lf 103915460010125) (lf 7674485122781442850828) (lf 103915460010125) (lf 103915460010125)) (lf 5839167571) (lf 1153060609204256988)) (node (node (lf 1006739467) (lf 7896125283639350624284) (lf 1006739467) (lf 1006739467)) (node (lf 35737953558581) (lf 7305649324896429572116) (lf 35737953558581) (lf 35737953558581)) (lf 123709622395033) (lf 3391797)) (node (node (lf 46732801155093) (lf 14362001486) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362592311) (lf 8707800042780114944038) (lf 4362592311) (lf 4362592311)) (lf 106994141370981130044981282) (lf 3219847)) (node (node (lf 103914386137229) (lf 9298113888429124780108) (lf 103914386137229) (lf 103914386137229)) (lf 8560262142083443769540) (lf 1958063) (lf 900825489529700416))) (node (node (node (lf 7158066364012550996100) (lf 117657945423896) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433745) (lf 1153012773467504652) (lf 1433745) (lf 1433745)) (lf 134704738771141) (lf 2105569)) (node (node (lf 112710479093899) (lf 123156845821996) (lf 112710479093899) (lf 112710479093899)) (node (lf 101717107974297) (lf 9076536757075279380502) (lf 101717107974297) (lf 101717107974297)) (lf 1827027) (lf 3195205)) (node (node (lf 7822230218758660702340) (lf 9298077842039919706156) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1630403) (lf 7674737355146901635140) (lf 1630403) (lf 1630403)) (lf 7315693637) (lf 783715955024183312)) (node (node (lf 1297071878934036496) (lf 140751447654427) (lf 1297071878934036496) (lf 1297071878934036496)) (lf 59928820162573) (lf 2105553) (lf 1135030262339436640))) (node (node (node (lf 2617368583) (lf 954846689524039704) (lf 2617368583) (lf 2617368583)) (node (lf 93091568025198314593337364) (lf 6051198666989325418510) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 103367511432038939215151126) (lf 3178765)) (node (node (lf 43433863553039) (lf 12080234548) (lf 43433863553039) (lf 43433863553039)) (node (lf 1564861) (lf 9076626836764408348708) (lf 1564861) (lf 1564861)) (lf 15101305045) (lf 3293521)) (node (node (lf 1253401) (lf 7822284277342989189172) (lf 1253401) (lf 1253401)) (node (lf 1630279) (lf 1153035867104346182) (lf 1630279) (lf 1630279)) (lf 15638257863) (lf 1008895937198424092)) (node (node (lf 88859811120685952352403462) (lf 6789077433839769534472) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 61028331806791) (lf 139104664461525) (lf 112159850332176))) (node (node (node (lf 1122313) (lf 7084324429206577840156) (lf 1122313) (lf 1122313)) (node (lf 93696104730989123407855654) (lf 1153022669206519822) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 53332287332425) (lf 3490077)) (node (node (lf 10035389073414974177288) (lf 116561118134336) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8389107765) (lf 1153040262869221412) (lf 8389107765) (lf 8389107765)) (lf 1843297) (lf 3473761)) (node (node (lf 101715094446217) (lf 7822338327135587500096) (lf 101715094446217) (lf 101715094446217)) (node (lf 48933703852103) (lf 1153052360986968152) (lf 48933703852103) (lf 48933703852103)) (lf 1071986469458493610) (lf 15033720928)) (node (node (lf 11745452171) (lf 7674737322161552801800) (lf 11745452171) (lf 11745452171)) (lf 53331750363153) (lf 16577650871) (lf 7822230214356251344912)))) (node (node (node (node (lf 1204357) (lf 6346382606463792283672) (lf 1204357) (lf 1204357)) (node (lf 11142112669538808283150) (lf 6125057699778824273932) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 14430134419) (lf 1139544861982818492)) (node (node (lf 11476787339) (lf 963856087936253980) (lf 11476787339) (lf 11476787339)) (node (lf 4362543159) (lf 7969822183543728963604) (lf 4362543159) (lf 4362543159)) (lf 977398781112287384) (lf 3522869)) (node (node (lf 117108257235091) (lf 123159530176596) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953575599) (lf 1044942878038065208) (lf 12953575599) (lf 12953575599)) (lf 1876163) (lf 3441021)) (node (node (lf 990895282651873420) (lf 127553751810056) (lf 990895282651873420) (lf 990895282651873420)) (lf 8560262142083443769480) (lf 17248936169) (lf 105564055650368))) (node (node (node (lf 9463472261) (lf 774702704026288152) (lf 9463472261) (lf 9463472261)) (node (lf 105564794618000) (lf 1044942875085275148) (lf 105564794618000) (lf 105564794618000)) (lf 134704470204565) (lf 17249050817)) (node (node (lf 95118293082253) (lf 105564793733166) (lf 95118293082253) (lf 95118293082253)) (node (lf 864792845495992472) (lf 7231871364596804927524) (lf 864792845495992472) (lf 864792845495992472)) (lf 999920077649821850) (lf 3227975)) (node (node (lf 47832447000599) (lf 9298122878036193493036) (lf 47832447000599) (lf 47832447000599)) (node (lf 46734412161093) (lf 1153030369411907652) (lf 46734412161093) (lf 46734412161093)) (lf 15638241445) (lf 918823943845543952)) (node (node (lf 1351843) (lf 140751984877656) (lf 1351843) (lf 1351843)) (lf 100344827885064449117683724) (lf 16443662515) (lf 8264825971336519286800))) (node (node (node (lf 4765048839) (lf 94568469331996) (lf 4765048839) (lf 4765048839)) (node (lf 103916265447573) (lf 7231862345302922264590) (lf 103916265447573) (lf 103916265447573)) (lf 135804116066455) (lf 3162383)) (node (node (lf 96216999387275) (lf 138550545711156) (lf 96216999387275) (lf 96216999387275)) (node (lf 1564851) (lf 1044942876695887908) (lf 1564851) (lf 1564851)) (lf 14832804045) (lf 3424597)) (node (node (lf 1677893641) (lf 900818886755680308) (lf 1677893641) (lf 1677893641)) (node (lf 98531217821732469624815622) (lf 1153052359779008582) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16040911015) (lf 12886237248)) (node (node (lf 1035923583015338118) (lf 1153011673687425032) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 100948774286038799349235726) (lf 1135041812513980628) (lf 123154966773776))) (node (node (node (lf 79791760533807327459983364) (lf 6715398554930970476572) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 135802505339063) (lf 1044943974731137038) (lf 135802505339063) (lf 135802505339063)) (lf 6510288969) (lf 3227943)) (node (node (lf 114908697043081) (lf 112163608428616) (lf 114908697043081) (lf 114908697043081)) (node (lf 12953559221) (lf 140753058955300) (lf 12953559221) (lf 12953559221)) (lf 141302345490649) (lf 3162467)) (node (node (lf 828746454143238280) (lf 1008911876090347584) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 44535120437257) (lf 140753327947884) (lf 44535120437257) (lf 44535120437257)) (lf 16980484331) (lf 783720904101576748)) (node (node (lf 11068316684945203691532) (lf 1153030365385375752) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 12396644407632502259728) (lf 206716105818168) (lf 7527136352371890192400)))) (node (node (node (node (lf 1204359) (lf 95667712540696) (lf 1204359) (lf 1204359)) (node (lf 16040452267) (lf 7969732107153134878732) (lf 16040452267) (lf 16040452267)) (lf 102762974726248130400632900) (lf 140753999085790)) (node (node (lf 42333143965709) (lf 95669054717996) (lf 42333143965709) (lf 42333143965709)) (node (lf 4362543157) (lf 6789140491931134230550) (lf 4362543157) (lf 4362543157)) (lf 778323) (lf 3350935)) (node (node (lf 99516339658901) (lf 138553498501216) (lf 99516339658901) (lf 99516339658901)) (node (lf 1581121) (lf 1044949475107930168) (lf 1581121) (lf 1581121)) (lf 1892547) (lf 3383707)) (node (node (lf 6509797401) (lf 747687706351681572) (lf 6509797401) (lf 6509797401)) (lf 13758980235) (lf 2105583) (lf 963877535526600768))) (node (node (node (lf 10000375941) (lf 8264952076524132401176) (lf 10000375941) (lf 10000375941)) (node (lf 16308936883) (lf 8707800028486463782924) (lf 16308936883) (lf 16308936883)) (lf 9002984002601856041108) (lf 3187075)) (node (node (lf 112711552966797) (lf 116559910174766) (lf 112711552966797) (lf 112711552966797)) (node (lf 499755) (lf 9002758795676143108132) (lf 499755) (lf 499755)) (lf 8389402717) (lf 3391821)) (node (node (lf 118207768879251) (lf 8265006131814288850990) (lf 118207768879251) (lf 118207768879251)) (node (lf 117111478853765) (lf 1153035866970128452) (lf 117111478853765) (lf 117111478853765)) (lf 16443547845) (lf 734172511369134104)) (node (node (lf 1351717) (lf 140753327317100) (lf 1351717) (lf 1351717)) (lf 130305886871693) (lf 2007157) (lf 8264843985735028801552))) (node (node (node (lf 13355786375) (lf 105563585773596) (lf 13355786375) (lf 13355786375)) (node (lf 134702322458773) (lf 8707601871202370748430) (lf 134702322458773) (lf 134702322458773)) (lf 9076770979996205891734) (lf 3326223)) (node (node (lf 95667176464518) (lf 12214452278) (lf 95667176464518) (lf 95667176464518)) (node (lf 855787295240175770) (lf 8781541981979301953572) (lf 855787295240175770) (lf 855787295240175770)) (lf 14832738461) (lf 3359067)) (node (node (lf 5972893705) (lf 8265096207105371308084) (lf 5972893705) (lf 5972893705)) (node (lf 963880284776317062) (lf 140753059315792) (lf 963880284776317062) (lf 963880284776317062)) (lf 15638257865) (lf 13691543628)) (node (node (lf 2617548809) (lf 1044936277746974728) (lf 2617548809) (lf 2617548809)) (lf 53331750412365) (lf 1135041811574325428) (lf 774698305979777040))) (node (node (node (lf 110511187370117) (lf 7379508363183486566428) (lf 110511187370117) (lf 110511187370117)) (node (lf 135801968320663) (lf 1044953870335934478) (lf 135801968320663) (lf 135801968320663)) (lf 119311441764553) (lf 3522857)) (node (node (lf 1543675923) (lf 123158724870216) (lf 1543675923) (lf 1543675923)) (node (lf 12685058221) (lf 1153052357497307172) (lf 12685058221) (lf 12685058221)) (lf 9445746397716005191888) (lf 3309935)) (node (node (lf 972878684850651272) (lf 8265105220901695832128) (lf 972878684850651272) (lf 972878684850651272)) (lf 128106595147973) (lf 16980484301) (lf 94568939372588)) (node (node (lf 90673421238057828838834188) (lf 1153035862943596552) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 15101206733) (lf 206715971371064) (lf 8265042144118633463824)))) (node (node (node (node (lf 1335435) (lf 109961363914776) (lf 1335435) (lf 1335435)) (node (lf 11745468561) (lf 9002749775282748817420) (lf 11745468561) (lf 11745468561)) (lf 102762974726248130400518164) (lf 135255903944894)) (node (node (lf 86321394720907) (lf 112161729380396) (lf 86321394720907) (lf 86321394720907)) (node (lf 532537) (lf 1044925283570057238) (lf 532537) (lf 532537)) (lf 1827037) (lf 3473729)) (node (node (lf 117110136316053) (lf 8264961094718503436332) (lf 117110136316053) (lf 117110136316053)) (node (lf 1153027620231151800) (lf 1099005864776204344) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1925283) (lf 10939924496)) (node (node (lf 4362280977) (lf 140749836845083) (lf 4362280977) (lf 4362280977)) (lf 44535388921925) (lf 1941713) (lf 109956397858851))) (node (node (node (lf 13221666949) (lf 7896107267041817853976) (lf 13221666949) (lf 13221666949)) (node (lf 1482805) (lf 1062977064804384780) (lf 1482805) (lf 1482805)) (lf 65426915254343) (lf 3449251)) (node (node (lf 7527046286980976582794) (lf 100067638165556) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 516123) (lf 1044936279626022948) (lf 516123) (lf 516123)) (lf 6241820701) (lf 3539277)) (node (node (lf 963853893275631750) (lf 9298167915131978907694) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 7822338331541218279556) (lf 140753059217476) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7986798663) (lf 13087506460)) (node (node (lf 1026915284114751620) (lf 1044913188002447368) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 8117504253868195217548) (lf 7852433461) (lf 98965710602256))) (node (node (node (lf 11208417415) (lf 116558702215196) (lf 11208417415) (lf 11208417415)) (node (lf 9002839869819446395028) (lf 1153011674090078222) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 5973401685) (lf 3277079)) (node (node (lf 5435957263) (lf 138550679928886) (lf 5435957263) (lf 5435957263)) (node (lf 4362575901) (lf 1153035864822644772) (lf 4362575901) (lf 4362575901)) (lf 6376054863) (lf 3318163)) (node (node (lf 119307280507029) (lf 7822320312737077985344) (lf 119307280507029) (lf 119307280507029)) (node (lf 1646665) (lf 1153055658985029712) (lf 1646665) (lf 1646665)) (lf 15906726091) (lf 14228414548)) (node (node (lf 162731479318536) (lf 7969876220142187741192) (lf 162731479318536) (lf 162731479318536)) (lf 53331750412305) (lf 16577880279) (lf 783705505234534416))) (node (node (node (lf 900799099506311300) (lf 900805692616146972) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 9076626847213796245654) (lf 1153055654555844622) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 119311441666201) (lf 3457325)) (node (node (lf 7748434236364146507923) (lf 117661435084876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980091053) (lf 1153022670817132582) (lf 16980091053) (lf 16980091053)) (lf 1153045214564909264) (lf 3424633)) (node (node (lf 1269899) (lf 963880277192065096) (lf 1269899) (lf 1269899)) (lf 128107668906181) (lf 61029808201775) (lf 95668451000366)) (node (node (lf 130303739125901) (lf 1153052355618258952) (lf 130303739125901) (lf 130303739125901)) (lf 14027399313) (lf 14020088513050675347516) (lf 9298077826646756917264))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9298113855443775946768) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709974640019669132) (lf 8707502790911056789516) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 14430150867) (lf 1153060609204256956)) (node (node (lf 9597722763) (lf 8265060165114212745244) (lf 9597722763) (lf 9597722763)) (node (lf 3825655861) (lf 7969732111551181389844) (lf 3825655861) (lf 3825655861)) (lf 1008925627905638600) (lf 3424565)) (node (node (lf 46732801187861) (lf 15033172046) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362592303) (lf 1153035864956862502) (lf 4362592303) (lf 4362592303)) (lf 1892581) (lf 3375485)) (node (node (lf 846763051944411276) (lf 9298167931624653324364) (lf 846763051944411276) (lf 846763051944411276)) (lf 7969930299079227113608) (lf 16040960233) (lf 900827140743299136))) (node (node (node (lf 872488965) (lf 123155503644696) (lf 872488965) (lf 872488965)) (node (lf 1581229) (lf 7231952416195958210572) (lf 1581229) (lf 1581229)) (lf 119311307415701) (lf 2105537)) (node (node (lf 86321394720901) (lf 138550008840236) (lf 86321394720901) (lf 86321394720901)) (node (lf 106115288719513) (lf 7969741119849947774998) (lf 106115288719513) (lf 106115288719513)) (lf 1827019) (lf 3227973)) (node (node (lf 7822230220957683957892) (lf 1008900880974069804) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1663171) (lf 7969885260326791331908) (lf 1663171) (lf 1663171)) (lf 7315693605) (lf 810737552788455440)) (node (node (lf 1297089471120080912) (lf 140751448006736) (lf 1297089471120080912) (lf 1297089471120080912)) (lf 59928551661581) (lf 1153052362330144976) (lf 83572547584016))) (node (node (node (lf 4764852231) (lf 1008889885857792024) (lf 4764852231) (lf 4764852231)) (node (lf 93091568025198314593222676) (lf 6051207674188580175886) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 135804250415303) (lf 3195149)) (node (node (lf 9961593089371192508422) (lf 116560312827956) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1548467) (lf 1153022670682914852) (lf 1548467) (lf 1548467)) (lf 15101305037) (lf 3342673)) (node (node (lf 1677910037) (lf 8265006135112823734324) (lf 1677910037) (lf 1677910037)) (node (lf 47834058006599) (lf 1044953874094030918) (lf 47834058006599) (lf 47834058006599)) (lf 15638257831) (lf 11544059948)) (node (node (lf 100617059360903) (lf 6789140484234552836104) (lf 100617059360903) (lf 100617059360903)) (lf 44535523106831) (lf 139104664461493) (lf 9664315408))) (node (node (node (lf 1677860873) (lf 7895981168451274506268) (lf 1677860873) (lf 1677860873)) (node (lf 101717107957927) (lf 1044942875219492878) (lf 101717107957927) (lf 101717107957927)) (lf 6510288981) (lf 3522845)) (node (node (lf 9731956877) (lf 117660629778496) (lf 9731956877) (lf 9731956877)) (node (lf 4094009373) (lf 1062977066414997540) (lf 4094009373) (lf 4094009373)) (lf 6510288977) (lf 3490145)) (node (node (lf 119307280490633) (lf 7896125303430559924288) (lf 119307280490633) (lf 119307280490633)) (node (lf 44535120453641) (lf 1153055659521900632) (lf 44535120453641) (lf 44535120453641)) (lf 1941613) (lf 15033983072)) (node (node (lf 8633859947400709554314) (lf 7969885227341442498568) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 101553310987325458780586000) (lf 1112522164304265398) (lf 8264952072126085890064)))) (node (node (node (node (lf 1335429) (lf 7526974227183351070744) (lf 1335429) (lf 1335429)) (node (lf 11142328850567594852390) (lf 6789140486433576091660) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 8929188018558074372242) (lf 17249001711)) (node (node (lf 7453250302387237781643) (lf 1008892084881047580) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362543159) (lf 9002839851673342902292) (lf 4362543159) (lf 4362543159)) (lf 1008925627905540248) (lf 3359031)) (node (node (lf 117108525670547) (lf 138552693194836) (lf 117108525670547) (lf 117108525670547)) (node (lf 1581247) (lf 8707746009480191049784) (lf 1581247) (lf 1581247)) (lf 1876131) (lf 3473789)) (node (node (lf 8117414155484147122316) (lf 738667312957390860) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 8560262142083443753096) (lf 16040927441) (lf 954868685058244672))) (node (node (node (lf 10000343173) (lf 7822194189957278826520) (lf 10000343173) (lf 10000343173)) (node (lf 3691421747) (lf 1153029266142167052) (lf 3691421747) (lf 3691421747)) (lf 9003002018649834406084) (lf 141304224555201)) (node (node (lf 112710479126669) (lf 109962840309806) (lf 112710479126669) (lf 112710479126669)) (node (lf 101717040857240) (lf 7305658340891777351716) (lf 101717040857240) (lf 101717040857240)) (lf 1810525) (lf 3260743)) (node (node (lf 10256632912558071889926) (lf 9298167914032467279916) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 97926090784102505085681668) (lf 7969930296323065118788) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16443613413) (lf 918841536031588368)) (node (node (lf 1368227) (lf 129757942603884) (lf 1368227) (lf 1368227)) (lf 100344827939109294114947084) (lf 16577880275) (lf 85771570872336))) (node (node (node (lf 9597689991) (lf 95667980976156) (lf 9597689991) (lf 9597689991)) (node (lf 134702591025317) (lf 7305649321597894688782) (lf 134702591025317) (lf 134702591025317)) (lf 9076798002144061571270) (lf 3211535)) (node (node (lf 96216999387271) (lf 105565330604086) (lf 96216999387271) (lf 96216999387271)) (node (lf 1564843) (lf 7969885242734605287460) (lf 1564843) (lf 1564843)) (lf 16980353237) (lf 3473749)) (node (node (lf 3825410069) (lf 8265060178308352278580) (lf 3825410069) (lf 3825410069)) (node (lf 98531217821735768159698950) (lf 1044953874765119568) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16577781959) (lf 13087801408)) (node (node (lf 1035927981061849222) (lf 1044926382142177288) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 100949364644900102929432590) (lf 1135041812513980596) (lf 138548129792016))) (node (node (node (lf 84122371432583) (lf 8264925057125391384604) (lf 84122371432583) (lf 84122371432583)) (node (lf 101717107859607) (lf 1153030365788028942) (lf 101717107859607) (lf 101717107859607)) (lf 6510288921) (lf 3375401)) (node (node (lf 14026940557) (lf 13422411848) (lf 14026940557) (lf 14026940557)) (node (lf 12953559213) (lf 8781713118765142343716) (lf 12953559213) (lf 12953559213)) (lf 123709890961617) (lf 3178861)) (node (node (lf 972861642219094152) (lf 7896161332227578953792) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 48933166948361) (lf 1153056760375722092) (lf 48933166948361) (lf 48933166948361)) (lf 15906726093) (lf 864785697394393132)) (node (node (lf 11068532865973856059428) (lf 7969930263337716285448) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 12396644407632368042000) (lf 1693418338862694456) (lf 864770298527350800)))) (node (node (node (node (lf 1335431) (lf 98966247473176) (lf 1335431) (lf 1335431)) (node (lf 11745419407) (lf 1044925282898968588) (lf 11745419407) (lf 11745419407)) (lf 102762089264516544363790356) (lf 140753999085758)) (node (node (lf 42334217707533) (lf 98967589650476) (lf 42334217707533) (lf 42334217707533)) (node (lf 4362543157) (lf 7231862349700968775702) (lf 4362543157) (lf 4362543157)) (lf 778315) (lf 3375425)) (node (node (lf 117108525703317) (lf 8264925065921484406828) (lf 117108525703317) (lf 117108525703317)) (node (lf 1441187619047702584) (lf 8707800052675719594040) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1892515) (lf 94568939282476)) (node (node (lf 4362313745) (lf 127554355945508) (lf 4362313745) (lf 4362313745)) (lf 15772246155) (lf 1958097) (lf 1008911880586788928))) (node (node (node (lf 11074117765) (lf 8264961083723387158552) (lf 11074117765) (lf 11074117765)) (node (lf 12282388627) (lf 8781587004781436207116) (lf 12282388627) (lf 12282388627)) (lf 9003002017000365523092) (lf 3195139)) (node (node (lf 6346382602072256233604) (lf 117659421818926) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 499739) (lf 1153012775078117412) (lf 499739) (lf 499739)) (lf 6510321693) (lf 3440973)) (node (node (lf 100615582834823) (lf 8265060175009817395246) (lf 100615582834823) (lf 100615582834823)) (node (lf 125908377247941) (lf 1044953873959813188) (lf 125908377247941) (lf 125908377247941)) (lf 16443547813) (lf 10939990040)) (node (node (lf 3557138469) (lf 140753863868443) (lf 3557138469) (lf 3557138469)) (lf 114912724033677) (lf 8389566579) (lf 9297861653864642740240))) (node (node (node (lf 10134610055) (lf 109961632350236) (lf 10134610055) (lf 10134610055)) (node (lf 6936804533563976614036) (lf 8781388847497343172622) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 9076798002144061472918) (lf 3375377)) (node (node (lf 95667109314694) (lf 116560447045686) (lf 95667109314694) (lf 95667109314694)) (node (lf 1548349) (lf 9002902910864219226148) (lf 1548349) (lf 1548349)) (lf 16980353181) (lf 3391835)) (node (node (lf 5973155865) (lf 9298167918430513791028) (lf 5973155865) (lf 5973155865)) (node (lf 1035937878814244998) (lf 8781713142954398154832) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 128108541542600) (lf 13691805772)) (node (node (lf 3825524745) (lf 1153022668803866632) (lf 3825524745) (lf 3825524745)) (lf 44535523155985) (lf 2023543) (lf 8264916043329066860560))) (node (node (node (lf 110511187435657) (lf 8264952078723155656732) (lf 110511187435657) (lf 110511187435657)) (node (lf 7010591510958326464662) (lf 140753058775054) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 119311441764505) (lf 3375405)) (node (node (lf 10134659219) (lf 138551887888456) (lf 10134659219) (lf 10134659219)) (node (lf 12685058205) (lf 1153055656032239652) (lf 12685058205) (lf 12685058205)) (lf 1013431976714764496) (lf 3482023)) (node (node (lf 237595) (lf 9298167925027583557696) (lf 237595) (lf 237595)) (lf 110514274869385) (lf 16980484269) (lf 1008900885470511148)) (node (node (lf 11068532865973856010252) (lf 1044953869933281288) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 123709085556881) (lf 1024123) (lf 918813494055895056)))) (node (node (node (node (lf 1597579) (lf 112160387203096) (lf 1597579) (lf 1597579)) (node (lf 1433773) (lf 1153011673955860492) (lf 1433773) (lf 1433773)) (lf 119311307530389) (lf 2105597)) (node (node (lf 95117487743115) (lf 11543363628) (lf 95117487743115) (lf 95117487743115)) (node (lf 4362543129) (lf 8707601875600417259542) (lf 4362543129) (lf 4362543129)) (lf 1810643) (lf 3506497)) (node (node (lf 117110136348821) (lf 8265006130714777223212) (lf 117110136348821) (lf 117110136348821)) (node (lf 565315) (lf 140753059119160) (lf 565315) (lf 565315)) (lf 1990851) (lf 13087408144)) (node (node (lf 6509764625) (lf 140749837393976) (lf 6509764625) (lf 6509764625)) (lf 59928551710789) (lf 17248886993) (lf 112161125417036))) (node (node (node (lf 13221798021) (lf 8265042148516679974936) (lf 13221798021) (lf 13221798021)) (node (lf 64325255864341) (lf 140753058758668) (lf 64325255864341) (lf 64325255864341)) (lf 48934106488855) (lf 3514795)) (node (node (lf 7527046286980775231620) (lf 105565196386356) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 417835) (lf 8707691955289546227748) (lf 417835) (lf 417835)) (lf 8389369933) (lf 3359055)) (node (node (lf 963870386017198226) (lf 819754093462863924) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8412634141899923931268) (lf 7969930297422576746566) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 6912794663) (lf 783715955829489692)) (node (node (lf 8412526040113556504708) (lf 1152999579059339272) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8707800064226900869260) (lf 68727329169461) (lf 100065222246416))) (node (node (node (lf 13355901063) (lf 117658213859356) (lf 13355901063) (lf 13355901063)) (node (lf 9002857884217955877012) (lf 1044926382544830478) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 6510288983) (lf 3424537)) (node (node (lf 44531361882121) (lf 109964048269376) (lf 44531361882121) (lf 44531361882121)) (node (lf 8389140541) (lf 1044953871812329508) (lf 8389140541) (lf 8389140541)) (lf 15101321431) (lf 3375457)) (node (node (lf 101715094462601) (lf 7896107289032050409536) (lf 101715094462601) (lf 101715094462601)) (node (lf 44535120453701) (lf 1071984269159415896) (lf 44535120453701) (lf 44535120453701)) (lf 15906726059) (lf 14228676692)) (node (node (lf 162731479302152) (lf 1044942874816839688) (lf 162731479302152) (lf 162731479302152)) (lf 53331750395977) (lf 16577880247) (lf 9297942718657935556624))) (node (node (node (lf 900803497552822404) (lf 7896107269240841109532) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 9076653869361651826838) (lf 6051207677487115059220) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 123709622493385) (lf 3506477)) (node (node (lf 1220629) (lf 123158993305676) (lf 1220629) (lf 1220629)) (node (lf 16980091037) (lf 1044943976341749798) (lf 16980091037) (lf 16980091037)) (lf 1153045214430691536) (lf 3449251)) (node (node (lf 1286173) (lf 8265096218100487585864) (lf 1286173) (lf 1286173)) (lf 119310502109321) (lf 13503516619794991923246) (lf 1008901984982138926)) (node (node (lf 11611185293) (lf 1153055654153191432) (lf 11611185293) (lf 11611185293)) (lf 15101206673) (lf 14020088513050675216444) (lf 963849490866487312))))) (node (node (node (node (node (lf 1106053) (lf 9298167898639304491024) (lf 1106053) (lf 1106053)) (node (lf 1433647) (lf 1152999579327774732) (lf 1433647) (lf 1433647)) (lf 16309199059) (lf 1153060609204125884)) (node (node (lf 11476770955) (lf 9298077833243826683932) (lf 11476770955) (lf 11476770955)) (node (lf 31339772813337) (lf 1044925283435839508) (lf 31339772813337) (lf 31339772813337)) (lf 8265118743802991411352) (lf 3473717)) (node (node (lf 86321931657363) (lf 16912449614) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228309039) (lf 140753058971686) (lf 4228309039) (lf 4228309039)) (lf 1925349) (lf 3391869)) (node (node (lf 990878240020267148) (lf 1135030259721961550) (lf 990878240020267148) (lf 990878240020267148)) (lf 8560226109437932765320) (lf 16040960209) (lf 918839888039215168))) (node (node (node (lf 1409392645) (lf 138548666662936) (lf 1409392645) (lf 1409392645)) (node (lf 1417361) (lf 8707691942095406694412) (lf 1417361) (lf 1417361)) (lf 134704738771093) (lf 17248821441)) (node (node (lf 95117487743109) (lf 98967723868206) (lf 95117487743109) (lf 95117487743109)) (node (lf 106115288703129) (lf 7969822184643240591382) (lf 106115288703129) (lf 106115288703129)) (lf 1826971) (lf 3162439)) (node (node (lf 7822230220957885309060) (lf 7896161321232462676012) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1728707) (lf 1044943978355015748) (lf 1728707) (lf 1728707)) (lf 16443580645) (lf 819744752043212816)) (node (node (lf 1335331) (lf 127557845606488) (lf 1335331) (lf 1335331)) (lf 100344827939109294114947140) (lf 16577896691) (lf 7526956208386795044880))) (node (node (node (lf 2617434119) (lf 7896161310237346398232) (lf 2617434119) (lf 2617434119)) (node (lf 101716973740181) (lf 6125057700878335901710) (lf 101716973740181) (lf 101716973740181)) (lf 135804116164807) (lf 3244301)) (node (node (lf 81605370723237347941498886) (lf 117659824472116) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1548459) (lf 7305793448880598712356) (lf 1548459) (lf 1548459)) (lf 16980386013) (lf 3375445)) (node (node (lf 3825410071) (lf 9298023803242437673012) (lf 3825410071) (lf 3825410071)) (node (lf 98530627489893313900199942) (lf 1153040265150922822) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16577847527) (lf 11678277678)) (node (node (lf 819750800901554310) (lf 1044925282630533128) (lf 819750800901554310) (lf 819750800901554310)) (lf 61028331806735) (lf 139104664330421) (lf 116557896908816))) (node (node (node (lf 40133852274697) (lf 8264916049926136627228) (lf 40133852274697) (lf 40133852274697)) (node (lf 135802102669491) (lf 9002893891570336563214) (lf 135802102669491) (lf 135802102669491)) (lf 5973385289) (lf 3211553)) (node (node (lf 9731956873) (lf 123158187999296) (lf 9731956873) (lf 9731956873)) (node (lf 8389107757) (lf 1071984265669754916) (lf 8389107757) (lf 8389107757)) (lf 12986944728738600517712) (lf 3514795)) (node (node (lf 119309428007061) (lf 8265060184905422045248) (lf 119309428007061) (lf 119309428007061)) (node (lf 48933166964745) (lf 1099008067020685420) (lf 48933166964745) (lf 48933166964745)) (lf 68726792233005) (lf 16912769148)) (node (node (lf 1417261) (lf 1044943974328483848) (lf 1417261) (lf 1417261)) (lf 12396576851988690042896) (lf 7986683961) (lf 9297969740255699828752)))) (node (node (node (node (lf 1597573) (lf 8264843990133075312664) (lf 1597573) (lf 1597573)) (node (lf 11142328850567594852366) (lf 7231862344203410636812) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1744981) (lf 17249001695)) (node (node (lf 1155085) (lf 8265096193911231774748) (lf 1155085) (lf 1155085)) (node (lf 466999) (lf 1044942875622146068) (lf 466999) (lf 466999)) (lf 761939) (lf 3359035)) (node (node (lf 117110136283283) (lf 123159664394326) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564855) (lf 1153029269094957112) (lf 1564855) (lf 1564855)) (lf 1925351) (lf 3506557)) (node (node (lf 1946361873) (lf 140746883817484) (lf 1946361873) (lf 1946361873)) (lf 5302231115) (lf 1958121) (lf 954870336271843392))) (node (node (node (lf 11074084997) (lf 7895981166252251250712) (lf 11074084997) (lf 11074084997)) (node (lf 12282405043) (lf 1153030365653811212) (lf 12282405043) (lf 12282405043)) (lf 8117540287063797563540) (lf 17248821441)) (node (node (lf 95118293049477) (lf 112161863598126) (lf 95118293049477) (lf 95118293049477)) (node (lf 105565532897432) (lf 7969741127546529169444) (lf 105565532897432) (lf 105565532897432)) (lf 6510321749) (lf 3293511)) (node (node (lf 84023517546404981246148614) (lf 8264952088618760306734) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 97926681079912863791333380) (lf 1044949475913236548) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15906676933) (lf 1008895936393117712)) (node (node (lf 1400995) (lf 17181769883) (lf 1400995) (lf 1400995)) (lf 100344827939109294114897932) (lf 16577880243) (lf 7379400270195359711248))) (node (node (node (lf 10134560903) (lf 98966515908636) (lf 10134560903) (lf 10134560903)) (node (lf 134702591025301) (lf 7969732108252646506510) (lf 134702591025301) (lf 134702591025301)) (lf 8191327264458147414166) (lf 3244303)) (node (node (lf 783705509597364358) (lf 109963377180726) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1564827) (lf 1044943976207532068) (lf 1564827) (lf 1564827)) (lf 14832803997) (lf 3539285)) (node (node (lf 5972893717) (lf 1008905279020580916) (lf 5972893717) (lf 5972893717)) (node (lf 118210990497927) (lf 1153040265822011472) (lf 118210990497927) (lf 118210990497927)) (lf 16577781927) (lf 13423108168)) (node (node (lf 8486322024707295297670) (lf 1153012773199069192) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1712209) (lf 1135041812513849524) (lf 6420241635954756255760))) (node (node (node (lf 110511187370119) (lf 9297942725255005323292) (lf 110511187370119) (lf 110511187370119)) (node (lf 135802102669479) (lf 8707800029585975410702) (lf 135802102669479) (lf 135802102669479)) (lf 5973286937) (lf 3408169)) (node (node (lf 14026940553) (lf 116561655005256) (lf 14026940553) (lf 14026940553)) (node (lf 12953559197) (lf 1153051257985663012) (lf 12953559197) (lf 12953559197)) (lf 141302345474265) (lf 3309933)) (node (node (lf 972878684850667668) (lf 8265096213702441074752) (lf 972878684850667668) (lf 972878684850667668)) (lf 48933703852041) (lf 16980484325) (lf 918828892922937388)) (node (node (lf 11068532857727317475340) (lf 1044949471886704648) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 14027432137) (lf 1693418338862694456) (lf 8265006115321614434320)))) (node (node (node (node (lf 1597575) (lf 100065759117336) (lf 1597575) (lf 1597575)) (node (lf 16040452263) (lf 8707601870102859120652) (lf 16040452263) (lf 16040452263)) (lf 102762974726248130400632852) (lf 140753998954686)) (node (node (lf 42334217805837) (lf 105564659515436) (lf 42334217805837) (lf 42334217805837)) (node (lf 466997) (lf 7305649325995941199894) (lf 466997) (lf 466997)) (lf 680011) (lf 3408193)) (node (node (lf 99516071190661) (lf 8264952087519248678956) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953575609) (lf 1153035866164822072) (lf 12953575609) (lf 12953575609)) (lf 1990891) (lf 734172510832263184)) (node (node (lf 6509797393) (lf 1098968476816801819) (lf 6509797393) (lf 6509797393)) (lf 1053954476615417994) (lf 1941737) (lf 1135012670153392192))) (node (node (node (lf 13221601413) (lf 8265006119719660945432) (lf 13221601413) (lf 13221601413)) (node (lf 16308953267) (lf 1153035863212032012) (lf 16308953267) (lf 16308953267)) (lf 9003002018649834291348) (lf 3219847)) (node (node (lf 7526974222789667537028) (lf 123156980039726) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 516147) (lf 7305739405685070168100) (lf 516147) (lf 516147)) (lf 6241820749) (lf 3457357)) (node (node (lf 118207768879239) (lf 1008901980485697582) (lf 118207768879239) (lf 118207768879239)) (node (lf 117111747289221) (lf 1153040265016705092) (lf 117111747289221) (lf 117111747289221)) (lf 15369543845) (lf 13087473688)) (node (node (lf 810742502000967812) (lf 1152998479547695112) (lf 810742502000967812) (lf 810742502000967812)) (lf 130305886822541) (lf 8389566549) (lf 94567664025616))) (node (node (node (lf 11208351879) (lf 112160655638556) (lf 11208351879) (lf 11208351879)) (node (lf 9002857885867424759972) (lf 9002749776382260445198) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1777753) (lf 3408145)) (node (node (lf 1187857) (lf 117659958689846) (lf 1187857) (lf 1187857)) (node (lf 4362575925) (lf 1153030367264423972) (lf 4362575925) (lf 4362575925)) (lf 6510338135) (lf 3440987)) (node (node (lf 84628054252196339615170568) (lf 8265006136212335362102) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8486466154191170060422) (lf 9003074071839315427408) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7449976939) (lf 1335374)) (node (node (lf 3825508361) (lf 7305793433487435923464) (lf 3825508361) (lf 3825508361)) (lf 53331750412361) (lf 7986798679) (lf 9297933711458680799248))) (node (node (node (lf 684626317392527492) (lf 8264961085922410414108) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 9076653869361651925158) (lf 1153051256509267982) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 123709622509769) (lf 3391789)) (node (node (lf 12013707411) (lf 13690847308) (lf 12013707411) (lf 12013707411)) (node (lf 16980091061) (lf 1153056755543883812) (lf 16980091061) (lf 16980091061)) (lf 1153045214564942040) (lf 3252619)) (node (node (lf 1286299) (lf 918844280381472840) (lf 1286299) (lf 1286299)) (lf 119310502125705) (lf 9298226494919463764140) (lf 1135001675037114412)) (node (node (lf 15906218155) (lf 1153040260990173192) (lf 15906218155) (lf 15906218155)) (lf 14027432081) (lf 2072701) (lf 7822338300747308433424)))) (node (node (node (node (lf 1335443) (lf 10201186328) (lf 1335443) (lf 1335443)) (node (lf 12953444497) (lf 6789149493632830849036) (lf 12953444497) (lf 12953444497)) (lf 134704470319301) (lf 17249050849)) (node (node (lf 112709673787531) (lf 116559775957036) (lf 112709673787531) (lf 112709673787531)) (node (lf 466969) (lf 8781388851895389683734) (lf 466969) (lf 466969)) (lf 1810635) (lf 3522881)) (node (node (lf 7822122132367603810436) (lf 7896125292435443646508) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 581699) (lf 1153051259327840312) (lf 581699) (lf 581699)) (lf 1990819) (lf 774708755769425936)) (node (node (lf 6510092313) (lf 127556503429188) (lf 6510092313) (lf 6510092313)) (lf 59928820162629) (lf 2105577) (lf 1008918477656555596))) (node (node (node (lf 4764803079) (lf 918817892102406168) (lf 4764803079) (lf 4764803079)) (node (lf 93089501971846011145191444) (lf 1153051256375050252) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 65426780905495) (lf 3547567)) (node (node (lf 7527046286980976582788) (lf 109963242962996) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 352283) (lf 8781478931584518651940) (lf 352283) (lf 352283)) (lf 6241755165) (lf 3178833)) (node (node (lf 963870386017198214) (lf 8264961099116549947444) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 8412670170696942895236) (lf 1044949476047454278) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040927463) (lf 864780749122306076)) (node (node (lf 1368103) (lf 6789068426640514777096) (lf 1368103) (lf 1368103)) (lf 8707854109071898132620) (lf 139104664576213) (lf 105562780467216))) (node (node (node (lf 13356032135) (lf 123155772080156) (lf 13356032135) (lf 13356032135)) (node (lf 9002857885867424645268) (lf 1153012773601722382) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 53332287348761) (lf 3391773)) (node (node (lf 5435957261) (lf 112163071557696) (lf 5435957261) (lf 5435957261)) (node (lf 4094074925) (lf 8781623046772594769956) (lf 4094074925) (lf 4094074925)) (lf 1843423) (lf 3408225)) (node (node (lf 119307280507017) (lf 8265042170506912530496) (lf 119307280507017) (lf 119307280507017)) (node (lf 48933166964805) (lf 1099005866923688024) (lf 48933166964805) (lf 48933166964805)) (lf 16040943819) (lf 14362632278)) (node (node (lf 1400875) (lf 9002893888271801679880) (lf 1400875) (lf 1400875)) (lf 44535388905489) (lf 16577781975) (lf 7084360451406527102992))) (node (node (node (lf 900803498022609030) (lf 8265042150715703230492) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 9076653868811560468630) (lf 6125057704176870785044) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 123709622493337) (lf 3522861)) (node (node (lf 29139004497941) (lf 138552156323916) (lf 29139004497941) (lf 29139004497941)) (node (lf 9298023808193998979228) (lf 1153030367398641702) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 843877) (lf 3539321)) (node (node (lf 1946329101) (lf 8265105225299742343240) (lf 1946329101) (lf 1946329101)) (lf 128106595131529) (lf 1958123) (lf 864790095440904244)) (node (node (lf 15906218149) (lf 1153056753664835592) (lf 15906218149) (lf 15906218149)) (lf 1008921229187940496) (lf 14020088513050138345532) (lf 1008885487811280912))))))
set_option maxRecDepth 524288 in
private def p20656 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bd435b46b18dea1ac2338c6f50ce11a1637e86848c731c2431c46b38e121aca369c7130da51a36389868c8cd31bc433446c18dee1b02322c7030c8918c6380863089331b5c24c46d38da61262348c6d9093118e636a849885831a4416040058c720012318c6310009012e29e804b078a0d22617c177185d31462a48350986301146184c05835630125f5c04b17d52f1e1928bc68c6f0c8431b4bc186422f02331c1770cc503ee0bc80fa83cb06bc0f241cb835a072a0e4c1ad03910e5e1928396830b05dc0c2418782ee061a0c6c177031906f60d581bc837306ac0dc41bb835606ea0e3c1ad038d0cee190833a86830c841a0435786460d5a11cc1b104711036193840c836f06ac0db46eb85d21baa19ec32106790ce6190833884e7016c139444b8a9a112a5dfc05b177d022e0d7808a842b015c10a4bd5861e2f520e7c05f039d2ec61908bb0989f01140258a46989b03a403b4c4b86ea2eba18cc0531745092e18c824a839b01440e6426584ca0b4a5d5c0770012033a139c1ad04e62eaa624c26d0279311e0d6826f0a9e07220e6c1ad039911162a684448d931c243644c4580be2e82045c55d0115310e21281670915112602c8ba2839b153c0e642118892084220ec41d0955112e191805d08960d5a620c4cb086130fe2a183558646014c1aa4c3d8132082432180c70c971c043254c3b8032035261cc165005a01f2616c529185930de2618c358c4630ce26f84f88007000c0964c2d884a30b2347c7130d1e0b02618c53907920d225cdc1ad173510de0168076886710cc24e8436867f0c8419f4c2f899e061a56dc5450d5f0dfc357424b84960ac22b4c24f084e1742123c24b048e0b4a223c5570ad1085610a8bba8423111c25541f789c21862045c21103ee022c0f24ad98b560b4a379cadb15b11b6e2a183730d5f14a42aa457d8d5e15f436d86f295b7167c56d41cd84de0732616c321007630b25dfc545177d30b61bd833e98570c7c29d843b069530a610b8bba984f109c1278122984b17942a383ae984712941dc44558a2e172a229c45309461152610c40508a1307e2d385330a413076299842317c9034e19080d284fb057c027807c84f709ec165827c8cb7149c2aa464f8dee193a1a8c32306a1097e378865a84b7097c162825a9737017c5cd4c1b822a133c2184445888a0d4248cc2dd05ae0b6448c4c198936305e1878616827f00ac03b8011017104f609f8013027930560d58035036d174e261847d09e9173e2e985090b9d304e26383f9182318a427c4c0f8c3e1862606c5f5097a02545e88567181707c4604c70d0cf71bd433d4c078b7216ec4b8467f8d4219fa107c1e1041d301629b81bc810b021405a4c038b4e1732600c5a70a661732135c26b04ce0b4a5ffc73503361d2a5fec819102a0a0c40b4bfb81ea04ea5fcc62309f52f2604280b8821b04345fa44fd97922fe227dc4fd093613ea5fcc82517ef063c42f4bf5899e2dba5f9cbf117e6068440c4bf3904a2fc60ce819b11cd062e0bb818a97df2fbc0cd819510112fbe40c818f10a52fb620385b097d714f41a4c31f0691201640287e70b6e1f8a402c5b90b762012361c6db0d851a9e5ee86be8c831a9c380864097d3104c5f3c70b0d971bf43654be586420df4018833e97c714842d684aa97c30c1418a46fb8e1617b431dc63b0df52f7e25985f8865f0c741974bdd8e021a9a2fdc5f50bf517e62fa85f897b717d417185fa8b5316a42554bd98b8e181a05fc38f09620ea205dc0bb001202fa5ebc4cb06620eea5eac4e10bc6185a5e9c5c30b7e14825e8c2e70ace17fa5e6c30d09be189c30b854705e2131c304855902410ebe26f8bcc87570eac24883ae979f12bc23184e6979b189c5e5c30d0c312f260ce81971011049e26886088243181c30485a70a5a1482040c1210016049a03fc081000e01fa31bc03b067518d600286370c692f1e2af8396978b02241d880b886b301741ac465d8dfa19721acc323089615341ac4bc38622186a5e0c52906712efe0d6826d03992ef618786148853109c244441f883e10a42554bbb835a15140e54bb9846e0b4a5dbc4cb077d2ed61178276976710142554bb18a6e00f419e417b8a862eba046c17b01190d4e1918352975f0c8c1aa4bad803205025d5c54f0399198e264866297530be40c44ba7821604640114189899e06225d2c4cb085d2e8e191835897430c8c2a88358972f05dc5cb41cf835a15440e746478dee191a5cac17717291af638986bc973f169c2e5468b898a0eea31fc63f0d152e7626382f70c111a8e38186a2973715440e646d18e261b4233bc7090ced2e6638386de972305dc5c84b9789a62e56177818a8167134c0594b938d0a1bf43304b9189aa0bf40c54b8f8b720b8c2fe4b8d8d0a1bf43854b8b8c7a1c3a5c4c2e117111bae2fa86ea971317d426085b90bf9197e384865e970f2df418a4b858d2e1a0e384868297070c9419384aa9703116c201841696ff17d414a85b9062a17ec5bec7070d2d2dee42a881b117e2de617a811316dd2dde0ca87c096eb062c0c382f502451bae26085fc8d3f046c0b940d38a660cfa068c0d10022034a319c63f0d3d140e31986eb0a051a06389868096e7101421847078e121c1a5b8c2b903e102ce0bb80b30cc70be40c5463d8c7a198a0c4c177022a06225b7c1770311) (ReplayFast.packedGroup 6 0x29340248beb0d5a097c097843f14b2150432d825b14ae08f44a5463592f21bca318c6f312f22b3a2f4c2ef16dd13fe3d7831f149a09f45228a4f087a13fc01386f309ca25fc27d897b0b16295218fc027000603a418f450198ae012a21dca9908762a8a27fca510f5e009c13e8c6f0de50c7e37980db0f81009e00186f3004e1ebc0748c5d01b6313c3e2858f18d5009e13e86f3004e291443f8a51149a0d8c527816502d2307456d8a431492295c12d8a47047a09846338a5509fd0c76028807a804f000c3d7802702ca03a437980db18c21c0a013c00300561bcc013831d0a520cfc23f831e89ff24f413d85410d5d0c7e07480db18c90c760138c1d0de61ebc0b48ae881a708d407d40278f5e000c01586f30e06036c294833d004e319c6354027804e01b43e24027873200ac542807a8007050c13e86f30006034c0b285e90f5e009c5008a4b148629341d0817f14a2314c43d89770133134c0c3402784fa000c06981650de6050c2f487af004e25e450840278de609f400180d302ca050c2f48bf70f5e009c18e84ff0082020c01483a111da0f145418c7901e6026432186470c621a94280832e804f2fdc27f8041141e2a04563808301e6009c18f83c5018a19343cd863489ff282454b8a95179a020c01483a1078a011404c86430c8e2f7435284fe8bd32fdc2f48a5118c631722f4c7af0bd20104324835d078a283c5408083004e05fc062864d0ca21914334809907ba0692324c041158e284463c80290742020c04c86430c92192c33480c507ae06922f4ca9706ba2a52069c0030bd22944379800501a521fe02986fd14a11fc621784a9077517a63f88c630de6000c00285e912f22b322f4c6f30fe2318c001800511da31ac62f85e890e7129427a47f18de609f400180050f5e31ba2f4c4e511e5001656480530dfa316456e4003806200140018a010bd205940b48c1d1486292452b825b02fe08f44398c2f030e134c19d45e98006001452880d3949e09f45228c63149a10f4379858f14aa25ea001c0050062050c13e86f3152614a4631833f01a605940b48c1d08fe30bc5fb894914fa2b6c1e280030fe1034e5498c63000a1bcc069816310fe13ec2c58c7481a7001454986f30062318c13e816f01a625e45668ab70bd22b52549c00500621bcc3d78c7102ca05a460e89791291000e02283c510aa23cc0cc8b7511ba012c10f86ab0d5a22b4327825f0382000c0624a7d84b629f45498aa1171e2f3663b8a089293096c5088ab715062b546138bcd047a061c269894898f328440bf8a8290ff1bcc002803110fe25e61e288ec90ff2844636887f184e061c269897898ef05fc53e487f942231b4541817f10fd31d663588ec98e70f145674c7184fa1bcc3d7800518df2b3c1e2897b15ba10f454d4c6d89ca2b32635c3c7078a2b4a069c42b01a51ebe0298352800b00143d78c698b3e296a631c0530df91ebe01880050a520cfc37987af00da318c23f8bf718c9319e29f86ae98c71ebc029806d18c60012509ca1106c6284a631cc630de51ebe0028adb0f5d31963e283d70f95318e5fb8c618de61f141eb83c7078a1f2c5698c5f8b1613ea3d7c00504fa317c0b28169183a1abc12d859f0a8209ec3d78ac498bf00c4002807b0dfa14a419f833d09960e6419086f3150a042c62a8597077e0e4c011875707ae1d8a62dca9906c62a5a002c27d0de6316c0298051000a294262dca510de60d4c381816502d23074574cabb04b62b3c5748a87078a08f446141a987260232002c70302d22aec0b28143159e0c7c0228a9b142a2ac4543826101e6020c01381a9025a097c00247af851e0a5c45d44ff865e13fc1a4427d809e09f4005813b18be013c62d86fd04fa00b401587af0de5317e0278c5b0dfa09f4018800b0de62b240af813a98bb29341ae8a4a98b709f4005804f02763174379827d006200ac62d802d0f5f057c03887ae98b7013c62d4c5d809e0d4a62dc353189f313c5674c5986d22b2a62bc6a707d5313e1ae8aca984f0e641d083a3158e2b443f9c52f067909f6027835304fa01f40ac8c270de6313c3f94c558b3e13ea5e6c28104b62a0c5088bcd15a9313e4768c4f18a7163c52a4c4f949a31361e3858f15a51fce1a987f2987b295447647f38de62b3c3f988ec984f01ec3798703159214a419e8399150b1c0c06b80e90b1e2a141118bba950b2a145568a4d150628445698043010605fc0138209078e309a542cc4f06c629545278aaf150a284c56f808302fe009c61e4c27818e0264322864c983f026c01147f3878a29423d7cbf70fe21fcc1e28a4f14861ebc50047f3959a284454187af89ca05fc3f987af181b13240c34bf781b6037c5004a55878a0f0c52a4bd1898a13e2381c70315b9085e10b854b03952f360bf8b8f847a21ca564cb8f159a0d745644b8f86d20d8c5634b7594fe05fc505471387d61c26271848c8e070d8c56747018aa20d5a37ec54306ad1bde0bb8b748deb0b9c60646f180563132373c167184d1b961908c1e8db306745fb46d78bea2f4236acbcd075d02fe1e980be8c0317d4300418182ea0602196c31d0659070e0d481c286970c7c1a546a18bea2e3a2fec5f50bf90d1e18f8346869b0c7c1a645ff8bea17fa339c6a10ce5199635086648d231b9c34846b98dce1b92349c6e70d71194e34986528d6f)) (q (ReplayFast.packedGroup 6 0x18461fe84fa8c1b137423c84f68bcf21cc1df45d7823609622d5c5750c11161638786b909cd15f625c86a08ac3206c0cd87c08abb215446e81911035152660481ec8a7f15341a8453d8e0e1a8229dc4b90a7316dc2fe45378b6e1baa08ec11d16dd14a6186831a8a0313242f444ff845a1a3a238c4dd08e1123616f84b7012e122e082818088e311c427b44878a8a072221fc63b0e1510f6349870e887714d40dc442b8e1618ec2f94421872e12aa20ec70d0d6e0eb2208c0ab03150fae216803b0fe50fa601c81b687cf159c51f43e58a5606e21e0c4c917290ef6264818a870301741a9437986120a9418d43758a560d3601781ba82f705ec169434b8806104a02ac055187605021a4c03503750d1e2d58238865b00dc19d431f81122f1a0bdc56103c9037602e817a80d708bc13c403f8aa2072a012c539007e00941e180dd06921904035431d82362dca13ec13301f509ce29581ba84c3128c27a425f87a61ea211ec537037508de0fe81ba842f00bc0db41fb96d2167c5b641cd82260bd42698b6e834b0ef424f83c0800b108420e400180020012064c1fb0aba012a063c6390dbd011611782548083153c0e540278856095a001c23717d9000600080c9039a009c02286f3078a000c1ad80c707022efc02086ab06920d1c2eb843b087a2b82020c0510a8a072c10380db0c9e1b0418f80411532057462440f3887e240a064c0270002000c1ad80c7070201443798217019209cc11e80db078a139462b804518620d1c21e8a9e819315142cb8051042e072c1038045078a032455c8ac3157e2af4615853b0aae15f2064c0c90b3e2bda064c5e70479031e001800100a2009c37980db008a0f141ad821715ce30c4355864f0f8a03a40d240c588560d02041c5610097021c0f2404180820322013c003004e012c56783811599012e1bb837915b9009e37980db0de6000c000845700a2085c0628083159e31ac1bf8027177e012c0aa8ab6818b000402886f30006085c22b807509ca03145678c6b18aa1ffa062c001010701445d0404b97f62b1c56686f318da2a0c20888451086130c2e984a3085d010e26985e880030004002cc6914a1000600080050b3e2ad2002c00300020e0411e800306b61bcc002804309ca035c13e404380060d6c19680058002000c1bc80f28003000c37980050086020c55880450de60f14001835b00961aa435586a30c9e09841be8acb01b60324062820900022b9c0638589081e2b94244839f09c6097a130c6f301b603241048adf0b262b8a041c075078a0d2a021c00500062b741bb8ace800b0c74130834d15621bcc001845706520e0c02986f117ee00141ad804301050d36379800308ae0ca41c18053000a01d41a5c0db0f890cb6379804b0d561b041e280db0de60fac22e87fc863f13941f5431d8de6000c1ad80db09ca2ac413ec3c50a010986565800306ea2b3a12fcbeb0d4e0f9211ec59f15c5052618782d2828f131c301402788ae009c54b412f8a5e0d02041ca1501060e8427280c5025e0f920a2c4c3085d031e196839f0b122b92002c3c7174615245734003818e1bcc002800300a21c045268a51185230f2063c00300a2001406387010de630a463a40c78006014438080050c61011e08780fa80070014001827d0de6031c631823d149a051c52a807f01ae291c29e8a45008e1bcc12f883b069605140a486ab1486293c3608c2d0e12292c2c283ed073e294a12fc43f087a2964527848d09161834261861109f1051e11e80c718c62934523827d148a00140018beb0d561b0403f80d70de620e40a48146847b08f40028634847b1bcc0638c63189a001447640c7818e29420a3c713149d031e3d786f318e62ac43798003000a1ebc03f80d7018e03a40a3804100961aac32781a5818a020c50a4147808228440418839018a05140a4864b15062b3435f802d184e1c241f240c7800601fc07480d70f5e001413e86f3152e2a4450480450096020c355864f0d82031c1048a9f07ce0e8c2c48a9c8093067c479400580061bcc0248005148e0144380814718b9001613e8049148a001400186f3008e29446318a4d18ba14f429481a5073201fc06b81c3091a1abc52c84e30a7e10fc52a834d0d4e0fa2024c003009208f402885450396088c03f423d8092014438080030de6313c0a3c03100f904b6161827e8093000c03f8049000a1bcc246848b098604b41ae83c501d2167c2cb858f044613e425283bf034a051c55541a5806214a419e414791620824579412d8006012403f87af0de62ab42c7822318d62b4c10488b081e7167c56b40498f5e1bcc13e8003000a012455d8a9b18e603ca08fc4a509f103ce03f80d701e603a450a40f38082313c04180c50ca219a42468c4309c62a1c0a2817f0349012603f80d7189e00c403e801315622a6c020826101d22b3c50a83c5028e020c062865104be04b40798a87084a121c08f84c90ded001600186f3000a01245288a4f18c60d8c5264005800a00c4028807c838715042aa4049800609f43d7804900fd04be32986c480931bcc62d80d700821c0c2c780e918d6284c04180c50c9e1aac335802706c62abc56f853d04120d340e1812b103d009e5668149103d000e00180e909fe0c7c3d7827d004e000c015831d148a291c3798143149a05940b48a5118a629241308a4301e6) (q (ReplayFast.packedGroup 6 0x135417e8838950b14d40de4a4389aa290a541c115185d21fe17a887e8daf12c42c286d6950307840f84a7d8c46298e2c18a4c94b3188c27b493d8bc624f252ac115085d294e09b8170949b0c4430c4a4b8b0617545e14a4589922de2521c113141d28fe0568b909427131c26f8c10941f0bf45b74a09898e1c0a500c0ad030d27fe26e847909e926e6186862712ed18b6263862c9087210c0f5497f8a9e07224bdc4b30d411bd60f086f492f30bc4304497785d60a9c18d494b812e07c24a4c44b0e0209da2d5c5ab0e1524f609c827891db137c27b48eb8d0a0902467c30d117f188418d48ad89c22f2a44cc2df036a0a5c122487f8226061240dc531037518b631686088b5b03e42d6840c843f13241d78595186904363138c32814f14c40dc4049821a012414f881a8093012444c821f11ea029c46e887f11e608a411087c1115a078437a88ec90ff050c08680491132087c47a80a711ba08a411087c1115a065c0f088550dea23ac269829716f5043605388dd0c4a012444c80a711ba087c47a810d103621fc47988bf045208843e088ad032e21541778379119e070457d81c700a2015c4ea80d914c522fe25982e7054e0a9445f88cf045a06d42dc86a111df2e34120487f90362264173887f054e0a9445f88cf045a06d42dc82410d0a1c2c3ff88ed8ea223aa43fc62f0452088445687c111da03440618a62821b029c46e8143021a08a411087c100fe22b403288ed01a2030c4dc41818ffe2e2c0c0475187e6131461a410d8092226410f88f505ce029c46e893d119e0a843a8887f117e1a142dc870b0a7617f43ff86eb11de12b425988eb10aa23cc1f98b9705de18bc27d80b1182a04345b786e715e924f605388dd127a189411088ad038208a40a187c100fe01944e78c4713fd24f62ea85d911e2138418686250c2d21fe17382a10ea222fc43f85b9048911c6261847090ff03f407f810310aa23bc1778bf490f70eb424a84e690770af41204751854206d445f46d5845a0a24120463d8cfa18f40c0421f8092226410f82e510aa0b7c45f84d5014e23741788b6f0c56181c1278528843f029c46e8621043d1a26257846509cd158629a85310c15087e10f80a711ba0bc4093c573024d15760568b96843f029c475821f11e623743a787510da9087e05388dd05e21884186831b043e23bc02488990ac220ec15388bf0b7606d42ae86870d1219ec31e81f5091a159442a84d50c1120ee05388dd1036067411487c0843f029c46e82f100922264266821f10aa062408e8b6f103622fc31086090c0e14b421381b9036a11b4571421f899a012444c8561014e2374178819703261f0440d821f115a078431086090c0e15942d9830d0636157442181f08ac3023c04b8b9110a915761408379054e233c45f822d036a0902053c0490aba15843e08b770286068442a88f309922dec14a80a68fff159c25e86008e270bf4304464f897a1b5a053c8990ffe132416c80a70e26193c47583f318691c4e3ff808f03d22e4460688f501fa045412288ef0d0a1c2c29d40a78e26023c5c880a68fff16e42dd88f511de1ff617e81888e27132432080fd16de0bf4053c8f5014e2f6a327c4c90e2623d417e8b6f031203f4477864f0b761902327c5650c9d190616c86408e2712f43508567014d1576024889905b215740a1871311e6066442a87ff0ffa23d426a82fd17222dec5b7808f052a16ec07e883b0c83190434b831505720adc422c1f10486210e34286788c8319dc34186409077159441cc61d0c111ff638988f30ffe066442a855d0286012444c82d90a761c34388867b0c661ff445f8b7b02260bd4269818511d6023c2b382d903ea07c40d982b9062a0a041468255045e233a3fec04911320b643ff853b0e2218cc38586850ff91ffe38988f3033221542ae81430092226447784cf022a06245bd818705fa023c05688f511d612cc35085670e1a19ec16c8b7116fd1ff616c8293036a16f418a82b704811ea618a82b704851e6e1c783ac8e27012444c82d90e06132442a84c511d6025c25684c711ea1b5c387863d0302159c14d87110c661c3433d804911320b64053831510aa0ae40bf81f08887100c22d84428c8307c415e82428abb0c4c2ae881b033e23cc176c4c90e05029e16c870b0e1a1c44342867b0c660c5415c82b703e2023c1de8c0d05ea03f445f85b904850126053831305da15742b0881b0c820122384c63f0dfd16ae365841685db16ac17688f48b57029c17d85ab11e606640d088550c6a1f02176c143014e0b7411387c116ee068442a88f305f202cc5d484c911d623bc5bd8b6f097a16dc14a86a101fa1c441768633056e0c52381c3fd18691bc61498be08cd316e433440a7844a237204ec0a701391b1614d8314813b027401146c1894a0efa35fc6d30d961abe1cd84128d231a4438746ad970e17f2355c5bd05d91aa625c85ed087e17f2353c31516fa17fa352c4c709be1a3e30f84f68cd70bec2d54669845a0bb617182ec8ccb11e427d45ab898e16aa329c533067919462a581c88c9f187c304464185f21902326c40901f5192e33286ce8c9317cc18a86478c661bfa2d5c6290b55191623f864387fa2fe2320c4c908210bb612186850e1617f2100c2ed0c422e4426a82010c1118e6202844e8c6b02ac5c842638382098a318c0fd16dd) (ReplayFast.packedGroup 6 0xce21c1c52f0705097616582c304b921a614d8cc285b70b6c16c82dd10d12e7e5588af9812a024442b484788ba11944234ab18f86025c3d64149845e05224e6cbf5173d271e4e38ab103a2075c4e64ab195f2074c4e949c795762ac40ea89c692db1174232896c99af08c408480fa99ab2a6c3df81990f59334e25984b111fd334616c82dd0eed333e1ee86d6999b12cc2588968975706ac0d88baa999711b42328820999311944864af7815a2bda5d5c51f0a1a2eaa663c1e10b6e33162b38c7499870a3c4664cc18c9e1f3265fc6f5112d256e235846512b5260e25984b1095e260a65ec45d11c930ee23288f88a6b138c5f987a5033e1efa12cc2590b4e14d461d4cbb89ae110220ec56705ce107265cc4cf082132de28e850b0ba132d604b8c74996707841064cb1807a029c64acc15034912862508c95135932be2668bd30c0d329e60a83e90309302660488d89937045421a4989993626244aa4c9b8b72329a54fc4cf153d14a6177852898133024412417b803208d40bd4c97815e04440c24c91992e326c4a24c65801231925f1cb8317c5224664889ba847308e416945af912206544ba448b8b5e08e2170c2e10976122a656c1c717d6016c0b54cab82ea217a650c4d302223282654c8e7032a217a5becb7d17c11a462018690820716cc30140ff81fe040a653c5b712a5329621d80a70c09326e1898c9a99470b5c1214ca18162061a64fc2e30c0132765078ab70245326e64b829d106532662ec845b0bd926262dd898889ff0c1c27f41038206223a475c8eb0581325e14a8299106d32562b2897898a70c3c6294c938d0a0b02616c3ef185932460eb8a508d57130408286aa991f14142e6493f970a0902145c28b127e0a4c4ab428b850a0a2c4a24c8d85ee322e30e812699130a9c4674c8785b207c2234c469154d31660088007017130ce17b85c7099a182a21ec43d190d0d2617a834892fb320401782548693044c1a4887e907b20f4237846912f920f64248467107910f66198c5887570eac21e864e990f30cc4ab4c858a56149c12d4c83807a0692604c12b121d11ce2398405174b0cc45d2496b92d6098c4b345fb981217ea640c2550a6a06ea63fc4cb1765319600380ce8bcb319438045179796185428b850f0bc931f625c85b7011e31d21a4c5350692095263dc7070a7531e6382853a8a6b095429a825898ef1acc36483a9092e104a63ac2e703e230243004c7381fa283a638c0950ace07ba637c1e103d531b6186862512ed1ffe17387ff18122f0a635c52d0a4e169262ecc5d008209e2634c2eb0c4a0c6a633c67b03d531961278a0e98c71354507824f0c1531860fe825498bf0a6c14f883698bb08bc13a4bab8b96095a2a7c54f00ae072a026c04d1755316e57d89cf03ae2ad262cc291106d315e328897f0c29073e4bf81cf038e016c2294c5585ba17f2629c5e30c35219e16d82d910cd313e08d825a989b0a8c56f45e589c21792102c2cd0409303e0d88c0e9893126c3604c4383c207b2346c3d9068a0f2a105c68d0d020704145820a983711d42028c1a987f01a40ee46a98b6e11a435442638c9e10f45ed420b84c60af41054c3d80b6072a61dc5cb04b130ce14e828d106930c626583b8985b0cc40d24bdb897a159c5ed4c2b860a22da614c28d11b116c611985b0984f095c12c8c1d807206ea60bc4bd09822212607c23100452f762f08bdc980b00dc1c6403396de00cc0c54bfb86062362498c305126100ce01980b89793062c5b78033179124c6181893097eb142428285e4870700dc1a04319871a0c641c14beb80a2071a1dcc33107712f762ee852097b702543cdc3d50f352f0e2b38bc294ab120452a4bd98cf62a4a11bc035046d047617a811c979b12a41dc4bc3812a07c25dfc1f1075a2e86349867c96ff044c17a818c955b0bd45b7493d861e24f254fc405153d2a5e1e98aac804b0d9401248cf85e2233a3ffc2e70ffd104617c8410823b133c08e444586461112124c2dd16fd08f6177818881ef092407b40c58a66031201ec03d047918b6178862c8e03135454b405f80be1c025c7c03d18092e3641d81ea9717062c55b80b896f7137c60b4b77898a0fcc2794b75815621fa5b9c62517952dc60568a8296db0bd40c44b6985ba14ea57bc4d303152ba618885830c2903de07b8346818b00ec0624ae786fe30fa570c007175d20260cc8808859f129c1678c0e935b1cfc4d6499981aa03c24cac98b1332074c4ca4adf827205ba0ffc02f03fd2b765f787a495b70d7c02441ff83fe206a56ac4230ba12b4e1b08048936703ac4d7c02b00f526b64d6859f13651d0e00380d48e7f16642cb89ae8e672b4c39f8733033e1d0a569c74b03221cd201fc05f007d2b3633d869a95970b3c253861895931d340c8873684a700e41294ac78a1e15da126c53504992b0e26682f717b12a6e0d08a9a849b09340dc4abf8ada15c42904ab98a5e14b4216455f8abe12aa55bcb910066283a129c25315092abe190832507712ab6258879a955715bc2b58520954717042e285209543144428285d085670e341c28543174507d625484a508a107be0fa82b303dd2a7e23a8a549537065c4294a99965e27bc1b08b3e952f0bf4303441d897a10743ff471389aa1c4a507c4d5141d2a56089825a95270b645404a918e162a1e34288989073)))) (q (q (ReplayFast.packedGroup 6 0xba404b8180859f0b44163825483df005c45140a9836a07ba03dc00f013e02a2010c00f014a307a00eccc311f9005e4258199112d003e007859d0a79003e03d8b2d059e003c00b801d00421d941fe862309be1d443b88759149a0c8c06a8a70859f0c843b4407b80f614f41af832480f70c843c2807b064a0b3c23c853c859f0c843c9853d06421e1403d8457064a167423f82cf0e821e3c3cc84bb080614dc2db870b0d96104c3a8871c8baf1b2c35a435f89060d7a192c0210eca16741924323801e0c8c5a183c916b10b3e00782cf0bad1d3626f86128e772b0c244432586420c9239bc30f0c3118e627086388e630a84467472d8c422f2a390c9f903a62c1a38cc2a7152915de350845d0b091476186861488a705a40ae84528a3325e424d8bca86430c8429e450b93e6074c5824321875e003e01087650b3a00843b2800f07e6131455785650a39003e2ca87550e6e089439d874d0e6e003c190801d017a08a42c787190126142c396839f1455142e007850b0a3215dc00e80bd06421d745194719801e142c28c8577003a02f419087190e621c842b3875c8e9b00843b287370b1218b239bc74d165a1cdc3b4877180921d641e887548ed300843b2835f09060c923b0c0e700011d7659c83a114751cde010876507fa003c00e85890b1e089c05e8b510e5b003c28581bb0de60c8451881e90ee20e9459747198e32007400780b70e621cb428c850b0e4215dc04b8cf48e3b1e243c2453d80421d9228ec9ad16450c9e3808427141d0c96564873a8043008428e83250c3a0bf438084d5064e067c39b432796f2062465b43258a3a0c9c192802103421c72193c7550042147429e84cf06420c9c0cf8d2319361cda29ec51d02ee14f45c184e10eb20f4c3b4875d056a1d8229ec51d0eb2133c1e984d900421da43ae868917322da228ecb1100431d3411480208473139c29e86de80431c743a686250a320074112822103ca065c010819d0e6d008618680210a3a1cec4ec817705de0a9c15282389a5315cc3894d2785420c6a692c30d05a5348e285851d0b9a04742e54d218996046c21a4d1f8e0216643054d1d89762c2e2dd8b8093a7135417e8713024e15d45c543bb9616274a192c3250642134c1fb80ad0775342e2ba89789927324c11f4cef8c562b0a602c2fd031928062698a00967b16dc356c2dd0d5927961718b870af927861e986d693b314a439d46ab87f22fe22ebc4c7164516760bb89d886bf188c27d83f906bd144e11686aa86bf012403dc51306be01ec2eb89e080f7168c03d435f8a260da41af807b0646167c2d18b3e80f71674007801706b601ec4f280ef0b392cb639d81950e39279619183211a1527861918321164e0d8c59747898f120cac3c7451386b6144c285832313c215545a249e1801e005c1ad859d00f60c842eb80ef169a0d7459a45d786b6144c28585548b3b0c8419189e50bae2c942ce89e0964b33bc1b3836d164d27962eb89e50b3a27d4191832113db279c4edc35f13b9175e2eb89da93cb0c8c19089e093b70c8c1908b2513b627941ae89ec964b0c8c1908b2d06ca0dac5924b2d86460c84596836116792abe2628aae93b3132459145d78bae0c8c19089e313ae0d8c4ec49e386d20d7c4f145d786da175a330c6610d961052591c4df1705175e191832106de0d9c591426980563012132c26904c9148e2e385d68053148c0144431885e194c2184d1b87ba330a197c4c309e900a6014832e89fb13f467387ca9a3314d45f987ca865f0e941974d1799aa32a43e54d1590122094689c8e70322217a2c6c3f307fa16442c68d11817628f2017c051005e01ea4fbc2ef030927864f089f713d5343e0f482090ed5316e62d81d503a2272a685cd0b16862cac1b48b4693ef2cac1b68b4693c327844fb8361166d27861af836713c1342e6858b3706ba2d3a685c34306c6342a686c0ad0349342e599835f1685112e16182c50896017c13a49af876e26ba684c2f10c091bae26084e717321baa2ebc22f0546175a1cec6fb18a90ad623285b7097a17d420184d70d121b7436f86c90e0e104c2fe85f9056a0e743694d0785e218ac0934d0585060c52681c1b50de534062a1835094c315cc30e86028b5715f42de85aa912322445304a55899e295260bc4b3182d2e3616f8b8c929301744a44cff85ce17f267ec19f0e69336666c874a99f7004400380bc99f3119442d427d821209f2588c1990e750ede008800701690e0e1db838296172c2c1b08b1099ef33bc4fa4ce38952127c671843499eb159c51940198032002c05c4cf389aa182a678c4810715043e0058231021e3202023c409008d33be59a83611689102e25884af12c509f6205827c8fef12c425787f6998333043db4ced97620ce431b853304b5115629684550aed33ae61385110b95095e293852b04ad318e17b8c6292e312cc257897099d312d425884af1101339e27184fd0f4a064c3d64ce588ba11944844ce39762096a670c09310952576235895c99bf2284488856711f502a60548022808f08c4023451b8a1a146c2bb45318a620d3213ec23104f92b1e2828ac6997b32f40cc845d10b9337616882c712f9221e25984b50962221a5f6c2cb17d9336e55c857699b3066439c474f8e9e0f743a94cc391be066442b4809901220640c988529013067c4044bf58a5e) (q (ReplayFast.packedGroup 6 0xd6e4de81d314bd069e28a850d0aa9033e1cc8525035606b412a85a10e561c84140835b019e155c0198229044e088c06b81a70eda1dcc3bb87150ed6111c6688be10af61bb437786970a061b0c38385b513820fb2067c1ad035609542d0872b0aca00cc114822303d21d5c1e383c306e61cd40728a5f03a6033c39e4735936e074c5114373815a34341b98a2e8e5f0bd457b472b835a06ac28586f28e530f1c3bd472794ee07a452d4723835a06ac379872303d2280c51a820914411c8e5aa8b03041229ba2e9ca29162e0e8c58f401f801a007c2e984830245128628a84a08e43316c57d8ac503a627522e6cb53147a17345b5471b860a1d1a0d8c08f0b3200cc11482270a1a003428f801b017a06c45918c63141e1c6c08a85d0836300cc114822704461c8466887450ece1d4c0d8856713b11c863bc876d0f2e1e1c0f082e70ace302c327471b8b32318c15845cd83d20e8c3b74549835a06ac5848af303a627ea279c2e70c9e159c2a4447d83d2288a1dcc6f3143a0e8c57742558e422baa0d8c7530c9e1d12067c1ad13f2273c4de858f041227ea05ac4c307f211f42794033819e06c4019871b019e147c2868225001a06ac00d80b50ece1d1439c818f01221cd412a8749077206d42e68a1a84ab033c01982548b0b12cc2c2857c8e3f0a6c59e40cf819e29f20a8c2f30291033e0198767019e2ffc38d40cf8e36033c52289ac819f00cc06783e70e3e054423f87248e3f00cc06783e709921c8c38f872508fe1d6a392c6230ab11c8e26e89ff08f21c9238fc75f16d21c2c36584b907ce2e0407e87510e3d033e286851f0066173438d800d002a006c3bf85b90e4611fc241878d067e1e0c4f18751019e233c3c3832b14cd1c8e38d877f0b721c8c17189ad0ea21c7c3c380fd022a12f43c685fd0e161b2c5c0879109ba27fc392c5a309ed1c8e26489ac8e3f1324006801b16de275c6064717984a1e2212ac2eb04a91b06124874888430c4421043218e161c4434286330f510bee0e08a5e83630bbc0bb8aaa835f0a543564033835e2a2c00681ab003600cc39481b105f60bdc17e871f016a1c9438b8293036a28340cc80970e5e1cac31486c0836306c40198a7c83632a2c019872911da0ef45268716806706bc54581ad001a006c110822505e218ac68380330e461c7c05a831b0e561c5c18480970e4e07041478a1e835f06bc0d8877d05e20c5c190477d8efa19ac4f1822a8efb2a2c3948b5d0efa1c5a5aec01b00662e4450782fd154623b412782b115161cbc394850d0a3e066438b8a430ffa1744551497f807a00e421946518ca225fc3094b39800e0d4a1d5c56707550ec604483b1178d109e507861f084e1a92596c4b30b721bec3504b2385fa33ca41ccc7b0dbd15d62ba883884170c1c10541558996055218ec4750639060625f81808b07041468e45638c3a158a2adc3110b05148e17b85228767149c601417b8766156a0bcc17902f51a3626d868c96230b9c5e14ad58502271a54dca9b19511cb627085db0c2d151e27082f1061a18842a3872c8efb0664397473d8e7a1de40cc83e70ef92b26311814e955706bc0d88d2495172aac54580d714f92afe141822d19452abe17e8c8a95572a2c06b801b00662aac3b140338c56341c17884d51a1600ca555c1970e712a8e17e84d51a3d2a562cb859f0e252a2e06b801b098e2a2c17e866b0c52049c5c546c1898e143428f857307e61b040d28ad50c05108626f8618881b10342104a8b935a2a163168589075d23b631488ec94fb1d2c38d81a10ec5298650983e688a305740b4845084ab0a9c12a451b88f2190a1f3c739001a006c3b38a610c461d4428d80bd0ea61d1404b83e694c31ce41138a4d832a1c6a12ac1b103560952519c4df13a1278e26f8a7c93b712e42db845b0739095612a811b175527463118b7688ef11dc27d49c1896631524dfc4d114c1187e30f87008f03135460246478c8e17c21dcc5b90e9105561f783b882a316e43c0414f99b21d8a0a5c14b029e054c0aa89be8297052c4e8814d1381052e0a8814b1515276638687110cf618cc64382b90629275e17c80b8935b26b43a545e7898a179a4d6c1950e7123b6006801b0cd6049c05c46c1898e2ddc1f985730d81233e46787468ef708243bd48cf81861d5a37bc00d003e134c37b47818b6e1e022b1c56b119e186424d84a50c120b1c2b148cf85860b34304849f0ac51e663aa8bbc8bbf177c3c245838b06186a18ec5c70639150e2a184488f271f141e987c28f1f2c9467b89e313b6275a05bc011000e02da24bc3a9092e10521e6c4db07b20d141e646af8d5e1b4a2a3c5470c2d176e2ef85db0a411e2626f8627061a185a3c2c4e10c251dc62dc82950739156626488ec80df01cc03780228a6300f429881a48a8f151c304855902411da602c83528ecb06945c786f287eb13141fa84f88c1704c409a807a840700d4101825115090e0e01b8383068214cc305455b8ab602241cb475d8c2a2ef418682a8801f003c6074759801e32ba3aac00f17b91d060078ba68e3b003c55546b5801e2afa2d5c00f15450276007809c8b3b003c5e94121801e0482290c00f0a41008e00780228a7b2d742cf8b628943014c625435f88060c9625c85aa864700c419d4279808209e40e34079805a013c0ac8078864318ac25082d28303) (ReplayFast.packedGroup 6 0x189c4dc86f709ed024e35a871b0e2a05f43e483af044a034436080bb0126162466f8a048e2b1ad44f187148e371ad44f1871a8e3b0fcc624471b91ca1c540ca87c8865f11fc19747158d6a2174311810d0f9229142ac86f788fe1bdc2e780d10d8229ea37bc5b90b6e254235ac6e50626088435a46ef832e2172372c90f0dca2392376c2f9192d1b960d087c88d6b239448787c9032e21743e4810d047a089445a88a112120b9c0f0853b0d6a1c345cb81cd0cf6023c46386cf836a07aa361c62514c51b0645a80c31205024e360809501262192360c91f0122220a35ac8b511f61bd4450468f822202bc4fb410d821a208a07dc0fb00450436086819b0f91154e18288b4821b208c086885d031e1f22086c553021a2392301c32d0c6e30322e1c4d9120516b618188d68aa7243c3e48501833a208a0d7c5b9035d043628083c1099205dc26f83af0f12189c08685590762154c2d684aa8abf1ff41ad443b836e10ec4bf42c989c2101426686030c12170c16182c9078a157c30c463f899a06ac301461f890201d419883f10719182e30e8ac28bcf0c3c2ee861a8ac715fc2b145e38c4a2f522efcb85157d04662028331174a0e1408c810b069e008c03d839317ad02c605180b1004503561f780d48bb7044c13e887f004204dc036816c8baf11ec02445cd8d9e18fc44c456b8c3a1c4c380856b035616d62c085de8b5713644f0459d8bc6156a2c3cb7d0c9d15ee098813500410e0e17e84d507061e0401d80c5068214bc591455781fa28022a9c4e9099217a41e08177075e0ec400241818b6e060220ac3a90bae10521c8c391034d15261d786270b2a13ea19ec0070679151e31183510a7e151a263c4c70d1d151e2c0874c8a4b16e414a84bd0d590d6e31184c9186a05dc26f861f0e262e44550852d0ad6161c0bd835b0e99148628383968a3f08bc151893c8a2b16dc5f4450d8aca2c8a281c6d318f1123e03a816c88331064247841a88132c740eac9f903aa2c1a1b0cb3b06c22d2206ac3310902132c08a8a5501aa1fc420484070472028c03784f58aa60e32268c1070041128668d804888fb07845ed8ba116210f9e5de83e6888f078c04643ed85f2062a1f3c785027900360068546878b003439643b9801a1e62037c00d00dd0e66006860a86e700342ed4021801a008203dc00d00f50d6e0068be2867f00343ac4311801a1d52127c00d0e81092e006871c8473003435a41e9801a16aa04ec00d013906b600686e4835700342ce4121801a04820d3c00d0a41008e006802282ab2b64303414f86220c3c0e441278236120406ac15509522e92067c3f909f501f6259846b09b20f5c11c4033899227fa00fc4c707fa3042006c033044e00343a240158f1e0122006c015001a2a5400f400d802a00cc111874703c208a43a5800d0ece01f408e80cf18fa1d6a067c87f05ea0ef419f407d8ece00cc11182290e961c6c00686c0803f005401982290e960b641118747001a06b40d58aa31722283c2d9808f01d203f45408ad5138e19e412786850e92006e0da8244802b00cc114874b029e0ff4530400d803e187400f8565006608a4389800d0b2a284c0a7400d80fa06b40d582550aca007c2d0871300fa00cc1138223001a005400d80d505ee049c06740d58a2a143401985550aca007c2d0871300fa089c111800d002a147c00d81a70ba2133430482c30c32035425280f1186202f20d3c565003e1684389807d0066089c111800d002a006c30184d1019f02f44cc407d803e00cc0778a130066007c0748b910495007e2b280330452089c11180cf0b26168c00f878b0ef21db40f481a701ce03a4391807d0f2a0f5c3c18075185a1bdc399407d834a143400680150bce2f941be847f00f9069e01982230b46005400d81a7133106c627286f2834f00cc11480ad1591007e067801f0c4600cc113824b015a0e643a2401f8362033c2d18593003e0dcc12581a7067f33f43b141a78066039c2b2822704461434006807515060cfc0d281a70e8a1d1c3a78722849700cc114814e803f167c2d181ad002a06ac1f383bd181a132417a84f5003e30e44e38167049506c62b280cf0b4606c4624835b07331d9c2b3875286e700cc06785a30446005400d8998836300cc067859f035a06ac0748ad5138e0dcc05681b086e700cc11483e7029d0d6e01982270e8907a60198229044e1db43cb85670f0d069e3d187750ace1e7a067c565006606b40d580cf034e16542c7825501ce03a40f486f314b60d6c56b83c50ead0d6e0d583b90de6145400a8baf09420ddc0d284fb06b62b8a0f4c033035606b412a80e701d2089c2e681a50eae12845a48a75078a2d4a0d3c5650066089c0d58af30a9203bc07380e916b229e452081e907461dcc3b783c5034a12845a540cf8066089c11181ad019e03bc07380e906e6069c5388a371a1e2c120d3c03301de039c1b980e90aca089c0d581a7140e1c9c1d187730ede0f0c0d284a114d9069e0198227035a0f1c0d3847d0ee50dce0d681ab0de62ad40d38a5a819f00cc11181ad002a06ac00d82550b421cac0678ab5034e035452d435b89ca1e7a0d3c03304461ca2067c1ab035a09542d0872b0066089c0d380cf06e61dcc3b783c707460d6c072873486e706ac0d682550b421cac0d380cf006607a439a80e506b60f1c3d085670f39))) (q (ReplayFast.packedGroup 6 0x282441384bd13c61c0c40984c302ea0a6c1d247a78ace193c04b87a397b21c323d0c305035d1e7e25b8b808f3318740bc8d148d2312f433441758bea20a4405882b105e20b40ba838f09b61a445b4478d965e2d341b689ee82f31c4c2b7857509aa158c17e8177061e1db439581788ee71764596462780ee189c0cf88de8edb18742b18773067f141419f462780ee08a43cc45dd8bba0c44125876c867f16041dc4179877216040bc833f04962ee4041862703c91dd609588cc8d7f1c1435f870a8e9306d4621472b8ac6187427b856f0c11143648185ab122101de0cf8076847f16cc2868a9680ef067411f80770e5620245c8808f001a239422f84d70c3a1c4c2b2877509621e7c273472b801a08fc03b88e508be135c3ba872a80ef1d243c6822900ed1e36006853309ae117c114878c8e93064c11487ac8a6708a43e4423f844a089c3df413b857a08fa03bcb9100323164507800d01ee05dc271862b0e0210a4129862b08be04ec03b8aa9029304ac3de400d801a20740cf814888db0c0c46841498292003446f42c9899a2ae4164401b85320b7c00d400d801a11b40a488190e92167430e8817104e0c0c14682dd043a20445c3864e8a5f14bc2998d088f3f1b7c359879c8f371eb404b87b688db067c00681490f3611b425887750f3d1e6e36f87070e92187410e879b11d11e7e10984e68f3b2a5c470479b8c9e225a066c0cb019a008a3c3c61d0e911cae47486d7112d1b0e2d588c28293003427086c2801b00343cd8798801b05243cd8ce7001a02fc27087950e562044413856716e603443c385890b2a1df4537472b833a1edc39587cd0b561f1220ec5b908391e6e11481488f2f0c1c3cb47998f86067440e4797838232ca3cac7b9033a204a349c4b10d721a4c43d4791952e22c2132c5ab116101de6738b910c56274c0438011156e1c4c1788309063601dc2cb826504a91e3e1e989068f1b1f343db87930dad1e2e23584e68f0f0f8412f400d89aa00323c1c083048d1e0604a8ce08eff2ec41b0454b8a9630f23bec7550f491bb616c82dd124500e63768038834f18740d3477b81ae02fa3bcc2d913b11dde18288ae82931ddc0a4819f103907a630e856303d105263bb814907a616c60cf881e83d30bdc3b981e9093a18142b7824b06e616c23bbc1490eeb237c1e988e08ee70bdc0f486068edf1364458476d85ee1714302429185b22f820a4c291033e202429a881d103e204c0a48827063e208465c811d102220543b5c2950749052631a881310220b6440f84d9103a12c40a48817051a2f8434e86b909ce15ac6654587851a0e9616e8586863f2da45cc851c85230a44185c4e117aa164c629414997220bf426a8177061e13846298179063e020c2558149080a3272148c53510320a4446f88e911c211b426c86d7055f089c44b42918c3a206429a830b11be333440488cd11d22384148846d09b2139c36b86df112e1b2438382f9015632e40c288e301fa16dc20c8bdf074a0abc514430b89c220240bb84d517221c4c380852d02f616a40d341bd8fea159c3e9403986161faa01ac1bd007200d43c047678612349a3b1c5bb12191d7e24d8c228eb713846294759806200b421747578d422432226c6f303a32c4c0e88b0081bb037422647558186207a3a9cc610309069e2b18373034e16043c2474f91de327a18ec4cd06391d2e47080c311551d262708a628e8f12745e64473823611ca3a2c405089a0174610474192022da4483473d8f820f5c3e2473989c2156a2cec4e10b391cd626c87c48e670be45b745918b222f52396cc07128e16dc4a1472b88da1e9212fc25f0f4d1ca654f865318351c9e3e387bf16d21f32391c4650f8d1c6e2db84168e2b030c53d436186c227e2313c00902461e022ebc1370bad113e050862680a704dc227805302d91bde1f0883e8ddb0f6c1f089608dcb119447146c1895e12c447c46bb8b7a23e205fc0bf09c6089468b46898a3a238205fc21d017d18861ee8bce8baf04cc011434f869e0e122d3c133020e05ba1e5c47b079502fe11280be8797008c0378a52817f0be429a8189016602fc3fb83cb14861efc3e387c30f9a16dc62a870f0d7215a63e2851d89b20f4c34443cb8aea0be429a8189017e1f1c3dd846501661f0c3e687c5068713641e9858486170f4c3f640bf8166068446f82f90a6a062447188ab0dda13841858b7904fa21fc24e808f0142008c09b88e107c21364061838f0d121b7436f86bd0d660f2c05f83430656175c227430b83420c2c2ba88e88617068445e80b311be0be40d085350312238c2be870f0d720f84344821389b2238207bc0930c4202a42b4870109aa25e4296823d16f217442d38a0f05e20de407b8b9502ee1aec18581550426147235dc0c91a4915a604984d502ee02a417887c9172a283c31589d312f21c04043856f0d760c245dc831b0ad2166c27d8501121d1aee04984d50152283c3158701172a274c043817705e219fe07b8d248c4302a4310809289ef0c4457440a98f9202a427b88e481531b9404987c91722023c36086291a521c4c2b288e50336228448188fb104629143fe88c7121212dc3cd86bb0cfe02a2360c6e50cd6024a35ac4670b7617ca313c0af004500a6014841a89ef065442e410d892a1a22049c9110d6a278c049871b0d6a043426287c909be) (q (ReplayFast.packedGroup 6 0x6d40f74025818203c42a181430406228c0da86f3004a0e8c2b38a1914220f0c4c34025942e2bb4568802513910746154830f044e07441fd85a30b2a03bc5ea8619177a128c24d827104de0ac412a8b8f049a0fa421a848502d90746111822703a20bde0db821704d70024003899883a30304113822300a20ac414081d10413255448b894d125e0e944a241d18406093c0e84203930a259c00e877713ca20fa0efc1b515e22acc52b8209040507463798ae5074628520c5c8a3036a23220bac0090e85053e0da86f315ca04be1e88567130d04960f7801d036a2b94045c5671225014611380510116050c1584111829e311c30a408b8f520304028873f0b32166c2c480a70aca0aa43ae830f17aa1864251849b011601d403880e702c605a400087f3030e10bc17f81ef131209ac0da81df12aa253443a8c171969022e06082a90e7e166c0888a8301e20bfc045826a82230304154873f0b2e166c56380f1011609ac17f818702ce04440978015871a0d4400a4051844e0304563812502ea03042c482230b2e16640e8859b014e062c0e5805700a203c20c5c9c71a262324267818b058607dc0a9824f836a228a0e8c5cf1312324458d412583a2049406080a70b32165c2cd82230b122b1c127814f138e113403a80710fe62a0c02481ef003a0f4417b878508ea0f1421942f782a606d44a7424f8c321854251849b049e01d403887f3078a10d20e8c0c10b32173c0e8830f05ed07460608223024a16642c485970b362b1c30c81f70c2a126c127807500da054c0c381cb03a207bc024801d036a0f444a7424f814e0d3a092c5990b12165c2cd8223024a03040538597158e0cfc166814f138e01b40738165049e02341ca84a9093e336a19fc0a70b32165c2cd82230b12186430a84a309360cfc1e2c52d18050cfe1a7807502ca0faa092c0a701822b1c19f84550c2a186424d80c1069e01c4036815903960bdc13a82c5046a062c092434f81e2153c4e3433f861e115417bc28b13122c8213cc27904e9090e03683fb08f60d3a107c6f90be507d638486b48243175c0fa40c1844e030417b8c8b0452048447341a792fa05aa090c0c10242050c521820e824334540908175087a030430e8ac30e0217142e081a70e76302409e85e508d2242a090c5dd018308a406081210286090c51f81ee848724741e28920818308a447381210182090c18cc3f704ff15cc30e8563191618fc16185810c2a15042d242438ffa050c107c3c5003908365c78c948407080c49b410b846a042c3264153842e1d82060c2291192054c06088e70ac6187442f88d91216202c0478097003a15cc1fb89bf19162a8416181ac8183232406081be84070f1c68141bf844622da060c1530242050c30e8563061e2f5419f82430ae60fdc4df8c8b0b660b140d6808f04060e6418c8579018225bc417887881830a6c18281e105be06d40f586750cf21a04342863b041e083412280c1037e03f4000827f02da175422b85ee863331ac1dc41ad989206940d6861684870074367896f10f21fdc41741538452048451f817d02a625144a686410b69054e1118121028628fc0a98319045a0b7c1458b91011e283c07e861d0e021c4c2d9856504861a1c33d8561078a2a4c49a431992ae0f144ac41538242088c30e830f10f504861148d15172203b40748aa305fa2bdc0ba8799055610f430e85630e262a542c481210ad60c9c604813d154e054c4e1412185fa1354550838302420f9c3c2848918120c6441e8aa68f3308a43cc40038c3a158c19f8002804701ec01141798c3a05e23b6c075090205ca2b0c22911cd0efe03a83f101e1008e0d283bf066e0e4c011403585fa13542b080348d9f089c1e246418c82290c42f464190ea181630e87fd05fa1c0455085bf8ac62ba4531849b02410f1611185b50fd50dce55f82c98d061a5c14841ab8ac6187416481a7078a0dcc2df8bec8007158c30e863f035615bc001824a8b6b22dc3b6861d0b6a19044518c2903d2187456182f705221a5c34c86770c76217c04b8a930aca18142d988d9121632644874641919218743b685b510ce228c42f80970c821a5c14582908c83078436745b589aa290c17e871316de1c045c888a311b223242b280fd0b66023c141864083d318742da81e88edb22dc2ee830f0c3a21ec45188c910be219c0f08295012e2f8434b86cf8cee1b3a2eec5630c3a1db460c85e10bb921ee0bb8b910ffa290c17e87130e0203245dc88658ade17421a4c2a3069120fe5418980905f25cc325c2e10c96160a416c06d00450d2611783489057023c43f480b90162e4c170480b820a202a2a5c30f176a01ac2a5861a8213042408b8022901716ec55f42c988ea101416447f7923a025c43c40038622000a3f8c2c504fd1fae41281750f521faa3f6c75510251fae40e87eb044a278c3d28813102211f440f47eb950a209a3d4c22902e91df61e880488e37100c38d45038806140a0bac819104a05d43be881c8f470cac516477d8f46207c31184df13c611c405a881301a202a40248547068a1df453647a390422b74264862313c630d440980d107f20124301832b0efa29a20bac81d104a05d43358827097a278c381881309860c1414d8b3d104105d60ba88248b0f159c3d1864e82eb0bb44088a09104e05d431189e317aa204c2c3881682eb) (ReplayFast.packedGroup 6 0x96a12fccf7164a27b209ec365168904ae12b8c26821b097c37b83db04bd01de0c2814f00ee04ac175830d0c4a0c6c11482a101a2315c086412b88ba10e42718535101220640f6811d103a1224410812b102e1774413831f0b6104ae08e88210bb20a344ed88270c3a179458c407780ee0bac22f819d0872138c1868625063608a41508ce70f7a04f462b811d025607042448aa480ef067c271853503da01dc46f42af8fda1e92138c2eb0ecd09be150830918d1061600b818518da1404299426984fa044c43f809b014a00842eb820380da05aa0c2c01718da06120e7c071105902ae05587cc830b005c114800d05d6138c05f84fd172e05dc2698b6f05d60c3431284e117961e0c18d410d8f4a1d5417d88168157065c430409d904e06743e64017802e080c0a780ab021a0614054819910ba2dd4521887f11420274488418580ee208a086c01711c902ae00b820311f502760478586802f005c101800d029e138c04e8199015611d408d811d189a330c428828d074a07bc27182271a2d02ae0d08199013a07a466980ab021a330a055c00d05ea044c0c281cf04d202ac05f426985ea044c0c2808f060a09f4134802100da04dc0b58281074a2cf444f42698f8e331c3db41cf85ea044c0c2827d11f21f0c5b48b7500421c4444d806d026e18cc0b582810521043642d831f10b102760f48cd3060a003413e88ff0332068443087cd05ea044c0c2811d0bb62dd40478021121a11ec452806d026e23d416c816b07ba0cac14083150d2e1a7435986b9021a0ea200bc20311be00340a781e911d209a4137827108ea046c62688cd04d209bc429827d11c20f4c157846b11ba01d41fd816d039e04dc0e08b05151205fc510809d002e159c2cc8b02855f238413485ab055d09c642988df11c614dc38786b90d1109be2ed8b6d16ea21fc23d88e3112e023c46e83dd06560eaa134c0bf197e1efa101c203029d09260cc885c8407080c472819904922172101c4e303d209a41018199049207b4430826d05ba09c4202811b08ea31042d9826f18a909c616e82490332216c5b4826f8e2218cc271820303da0c1428f8869062909b625984b510c109a60f484e311d2080c12481ed10a609a4202811b08ea11cc62080490b6611ac10988e107ae1baa134c4e3040607b428f824910a607a447488e30a6e1c2c31d85b70dca21a42f94267896a12bc42d424d8c4e208a124c72f0405083625984af121908265e78048840714d40e68cd4829f053c45341fb845e0bd4089887f0af6069a0a7c1fb029e080c1148209039a08f43dc88af11660f8423282b5116a1dbc3bd86d71125080e0a781fb115606644268b6d039a22cc457831f1161053e0fd814f0405082642681970f71053e6448229054e1f743128529029d080e0fd88ab11720664521884c83f7229c0fd88130f2a189c2ae8193109907ee29a81fb0c4e204a0fdc4e303db1cbc68a41df8a22323a0e8c45d12b906fe26c83d70f1506e61468152830f0f4c273418387ee320a0a9c5d913b5053e0cb886e825f08b41838c92825b0b7c41d80f280f70e64085807a824b0fdc65840fb80e2058c07d401584520052088c2971491029e37980a70ec90056464801511cd03ce2fd81ec802b00541fb822701e6083414981110b260494451830f002a0fdc1138293018224640da81bf05221a5c34c86770c7631bc0478c490c36179c2ea85e1025a26242f5412d834a2edc19a8390824b167c11382a9030d044607982270222228c5ea830f002a0fdc113820d0526030448c81b5158a054c0df82910d2e19dc637808f1892185c30c826f0b1e0952088c0f30526089c127801507ee089c10682a9158903ce14980c1044e246411180150aca16242cc85710ada0ee449883150d2e19dc079892d0e9224ea079c223002a15c42cc85890ada0ee44988565049103b602889f481170b1409640258016001c0a040158452009404780c1044e088c60a801504060a5c0a781870b2e228c0da808b157900560128227182a088c04780c10502080c0a780150b3e165c07688a305be0492076c24f15dd00560608025011e089c11182810406053c15482b1182a03a407680e5022200542c98bd504aa00fc62380f2824b06d42b3897500c224ea00ac2a9061e0ac4060820305023054047875b029e0054092803f01e709b40c1804901e604bc12786f281e707ec12786f3153a2b441e880f2830733c44c485cf16ce022c45141258182080c60a8183024a15ec3f88188802b030404782810406053c154875b061e0ac413785e104ce09c400a414f9242259c3768935036a01861488acd18dd005660a80c1132a080c0c1810b002a01241a8814f00c200840f74015890200520c1c9890b9e077c4514015802a0e2c0b68269174633ec08a818306820b4c283804a822303041138223182a03a42c48599158e044412a412f825e0742028c78d06d20dbc4ee402580a203041138223004a06e42d0859f07ca080c14b8ac50ba606d449041d192420f4449241b9804a088c11380c104120fec07781d1171e06e40db8505000e2ebc101829707760122104c223044e0bdc0128223044e03040e8c1d10407251414d820883a30a5c0c3c8a3036a2aea012c223044e0144060828105520c3c0e885a10b3e0f942c78bd50c32126c1588209004a039c0b18001030e))))) (q (q (q (ReplayFast.packedGroup 6 0x4644b8821315ee0b1c16a8a01020e03f465080ad01ae05f40a18017117a225c0d188e311d2238433385bd0afa1a8c385870d0e1e1b2c33d86b90206039406688ab03c206d40538c6f01e613941eb80288233018457b82c705aa280408380fd194228fc0568b71002e0fdc07280cd024a22544528119113d049610681250332005c46287a1116506660cc81198b7a04642be4199829e0c1429c81e90e21049600b88cb121a22e40da829305221a5c34185bb0489046614a832082070f3c1f8820881cb06a441680f080c3018411c84b50332005c27181ef0406330c04b8469020608fc32f86df0dca061a030c199042608e4030801719aa080c1fb846901ca092421e81250b721bac1eb804900ea0462124c0e506323352072c239002e080c27181ef08e60414072843d0afa16f454840e599aa0fdc00b80610ae6158c30e8c8b01ca26fa08cc33109020e141c681190a8508e60cc8852835b0a5c2f94199833206b2085c131021506b666a81ad10ae099c00b884f1096088c4268305052a06bc148843d0d3a1ae4234851d030e216c0d58cbc835b33541fb84e303de0b6400b820300c20a54111884d17c21a5c383897b087a15cc30e8563191626fc13f80e585862a8407281ac824b09b422a406199aa138c0f780170406018412681251986040e4298097096a084c23483d3071e040c0d5841d11d1040e1e98249197a15dc0c3843d0dbe1b8426680030c3a1acc31d8489152e0a242ec8565020617b2092c24d002e08e4234812507ae0a342408048851b138c0f78017040606d427282a080c3088c030824d002e138c0f782030332330c16c8267109a0c1414a81af062a10f434e81ab0d7232f4146426d88ae32f42358049023301d41f8811884cf12d42588856849b093400b820309c607bc133845505c1099e22a824d1986099c27181ef05b2066400b826c849b115400b820309c607bc1268239024a06d4150cae3149e164c29e83c708d10936150824d08ae005c27181ef04060b866618ce910a611cc246865f0dbe0a32150c24d19d2115c00b84e303de080c0cc8cc305be09b6111884d04da0a36234818789b2061a136c2030dd218cc378424d802e080c27181ef049a018600b84e303de080c0cc82df047211a41eb8293036a01241df808f04460184426424d88ae214c23981050b760a5c44c8683041d08e61fb8238847f214c17084728473080c27181ef1962340a101c8bd0332213a0d2c3d309ce1b7c34186b3047e2afa0c1c5bb0305031e22e80c680df01bc242418385123262063c2890ee501ee22c835e802f005c25a84af096201ec0638183023a1cbc410819d0f8d060e00b807b04ce09b42718cef1a29031e313880d023a210203dc017095a2de4258807b19d2221c66182a7023630cc2e385230542096a03dc017095a2de425a84b3191a218200bc33f002e14d411d8017044601da00bc3b900f604740638b79093607ec0e68a43067e08ec0c188df11fe234447c828d0b6e0e742ea85d90ab6005a0c1c33f00f6290c08e81cd077207ec43f80c70306023c10185ab0c9e159c387869307ba01240d288d3120223840dc890284070cfc03d8a43023a07341dc818311d207ec52188db0606047448689070a3a1ba40f4c6330775069623d85da8307225c452889f113604a618f889c818f115c2ed8ce480f70ee419f823b09c607bc254818509ae14a406385dd087a11a417385ab198604a402483d709ce1b7c38385ff19fe15942d9807b0a7611ca03dc2a30236313c0c18399040601ea094c3b9067e031c2ee843d09c607bc11d84a9030a14a418784690b56330c1fb82e70546135c21c80750a6611cc2db84030a761c1438586d10d961c6c20980fd065205ac0948399088606942ea824d0b122ef2063c33f047612a40c2852909c607bc24480c7009207a4646843d0bb20d64239811b099611a41eb8345037e1b7436f86e30da21c1c3588cbb19fe10042d9843506520dc20f4c0c7067e08ec25481850a52135c27181ef198612841a784e7087a1b74305861d03d211cc4d489ab08061b4c1c78468818f0cfc24483b9047612a40c2852909c607bc03a83fb018e323421e835908e6046c2408ba50662049c20384f504710d662ec85b7051e0d62063c33f198608ec25481850a52138c0f78501067e08ec25481851986135c305861d08e6100c23483d3071e14744d289a3018d14ce08d876c8a5310e465e4501887a16ac23441e98c1607a424244a984460ee2244c8cd03322142239c85b0332238a234c8590332238222accf903321b92226c02519f62eb405e443d91d20664430424984922392212c8df03421f0a1e2c1a10f6d0ee61e28a43023a073419f836987560f9c1b483b903421cd21f5c3e307ba1f0a1f3c793034200e21e2c33f19a90eee16c86c487730eac109836887571c8c0d086e486d3139c36f87070e4e0684474889706d2238a1c8c84b032e1eda1b4c2e71072139a1acc6fb19fd0d3e66184a10dad0cfe11d8c6d044201da150c1ff05410c7618188da83f70a8c0fd42ff8b36168c38942fb8f022be444d42f7806e194a0ebc9f9163a075c57542a1863a046c61985c702d6096c012881a84af095c2aa424d8b3e168c1c38359188a2ed20f1c4230541032e006845d0499027e0f180cb0726027c04642b189ae170a150c03d084a) (q (ReplayFast.packedGroup 6 0x2e4407e808f034a341c0d187e0825301240a78129032e005c430884f00fa21620a7c1290052005c3e0813b8f761f3403e87c4825300a4094812d8f82065c42a4129804200a43158d07017604b4094819715f21e8c42b41298042341c00b81290f7504b6683862b0a5e0ce2094c7ad15621f0c08281a4824b1eec0cb884e82330fa410b8172804b00940b540a58bea16dc20189b10d5d00a61148021804200a444b40618b7612c42fa897b0d7e161201cc297036a2e32014c021014a00e447480290276237a01cc02100c21ff447184650052008405280610ffa283c46f80170072084c47180fd0962139c36f88bd0b761a0c44c40a5804200a40308017023217dc0a78567024a029409685cf0e5a04a427283fb16ae16645ad4129825a1cb42e7847b16c216645b240a5809204a4052895a8253193c38686b70e1e1ae42b381c507ba1a4c0478a8311c504960a781190042018400b81d1025225b4092412980ea07a2092c017004204642fb814f0c9e1c1438586cb02521b5c386867b0e5a04a42b382e7096617d445e88e511c6049420183a10d5e0afc0da81f283a304a402481d1199d07d607e8898835305cc0b681390551053e014802111bd0466010811911d1029608a8c2f014a1ca208cc1f5029e008401480610ffa283c5c881a9023107d60a780210052018400b894112d21ff450781a912c603f402481a38b760a5c0fa8898829f00840148061002e053c0d188e883d3045461784810eda05b42bd82a88347008403087fd141e2e444b680fd011e187447187010b661c4c2b288e50962100c20b86cd0d6e1e7208cc0fd011e04620a7c94112d225943fe8a0f0816258c07e85bb03d104ee3df826311c104a626b88e4824b22f447285bd08b20d2a08cc8e3034a2372063c2df036a1b52010c021078a008406388a10052226c0308119114a0494024812d0252227a096c115153e082461783330136175a092c021002e2254452807d11390466030802911361ff45078b910352227c07e808f034a0122063c0210052226c2588017112a018426b80c7114a15dc1e9889c818f12c400b88950ffa283c44f80fd16161b2436f851d113900860108125002e06843dd829502321f3466085670b721c2c34280c6823300840d080170f76018426a82fd0ffa283c5c887c701fa023c2dd801703421eec16c811902420c143de872b0f71046616c81b505260c5434b86770d0604ec0f54021824a053c010864f0e161a142b382950b72031e0da812c8043053c0d18061018e0084104890d002e04641014209822a11d42028189185e05bc0b682c5013601b407d4203852a11942dd85f3052a0b6437c86ff0d0618cc099c241056e0eea010c1a3029e01840638017026604e409b88db00420c0c1168a83121a16ec14a82d9023224fc1dd414f8346049406380171196193c388863305360eec1d28303029e167445d41c587ba12c41958621092a0e9a0d4ca0f172213443fe83830485069625883dd0656118c0cc86df09ce1254249841483331acc3648496824b031c0148061002e04942128199022a11d454f8c2f006e026c39485d7091d066647f88c119a6066461d87710baa1ce20d1c01700c21354063802902ee1ff45c8809b09c2158c30e83970e261c042d48864824b00a400b88c100c21ff450788f901fa0a542dd8125115e0b2444c41258f0e031a090c5df0351031e0148061024204540638125034630bc047891119be193c38686b7152e240a0d1c4d7024a031c2588029002e06840d187cd0f760f9c2bb41a380c2048408a8c2f011e049406380170346088c22e8295034a161c13241a5896222e4148869d0d72061c48341a39196117436140c7805223ec0928029002e031c0ccc77719a623040d788fe818f005c03080290242049408a8cd3118223fc22e80c70ee2109446885d5031230bc085857b00420714045412580c21ff4090c01700c200a41018ce50d820484463850d141e2e4407e808f0ac6187415889030e2606942b2856f11ae13dc1e981a2824300a4360819906d206640148017024208241e9890107a604943a085b70e1618ec0d64209802e00a409084d70d821b5c27386e9052a18cc14882231171048626b86c1119623142fa81210b6e1b5c20187050e161c4436586330d5e0aec1dd4199834200a43608061002e0e0c50780fd03321eec3e38b0b0d921b7c2b44199941e03f426b820907ba0f4c02488c30c3a06644808167052a100c585899d13362c3c365839b093108265c8808f05fa135c30e87130e02159455085bf0345080e460829511f216ec47d8ce50d82080c47f842b0241080e2dd8a0f01fa07a62e68b0a83530c0c68241a389ce1a4c36f867d0d662a4c3c841999722283c268806d07f62a541c641258f1e23fa090c64f13821aec4604119836a232a081c4e1155e05dc23a8c1b153e31fc19b8c0107260482079c297187d033629d88ca805300a406683c5112d0336066821300c200a400b88bd0f7e23841ed810311d203cc47180d500fa0122079c40f01e5040e557806081e70eac2c240cd834200a403080170f762abc3e684b30e6a0b6465081b7036a0a4c066808f01e61f1c06a873d0de60ed454f8577015103ce16c857d13ca1c3415c8c66819b2a0c04c87c701fa16f4190857c815b16f42be8be7083500a60308a3f16e2) (ReplayFast.packedGroup 6 0x3f4201845b064901be11e89f702de05ac050806e806b01dc45c803500ee027600188b680ef01dc04e84c9047610e43a88623186a156447f83f908fe241c2a388f5121a180c2e783450b760cac594409d80ee00d611d803480ef000c4898077014a000c2ba8aaf0c3a228c47e87010e2602542d98565152619e436580030ffa283c04e890a814b01dc2ba85630c3a000c38087130a5a16cc3ea82fd09aa08ec0bb87fd1722032c2e8804b0fd20c3c0aa4077847601dc052821f002d029617781771722283c315813a80ef01dc474409d81fa1e7a03bc0350043000c47340178006244a006c0651389000e0018017043a000c03b809d09c602940068d171486005c05982f30042260c26b845d084a0f9c27386df0e0e1c9c0d088e9056a238a001c0f901e6000c083819f1029041e001809d117903e6001809d117a06843dd40c78f5a041c42640bf8f9a068c45c4021831214d2001c003013a138c01080f31a290086001809d19a9000e0018129013a14d42ba802080fb03e40914003817e25ec3858685000616e40cf807d0286027427185351a2a280405980fd0036225a05fc003013a04b2014c3f70045000e04e8029017e031c05980030a69031e04e8808817f02740798029017e049405481850166031c04e83e6830b02740798cd4824b209c09280f303421f32092c09d11d100a604e84e30042209c0928003030a345450085b912f60a5407e8028830b0274010882712f61c2c34285b91052049400184e31a2a07d450041258042027429a410781862162063c4b3020d02761108625032602741148d0700fa031c06882af030a29c204ec2250442064c114833f013a20540ce87ba813b064c0cb82ef0452189419f830d09c60c6c1568ca70bc603dc092807d033a117c269809d030e17a42dc8ae308522bd2092c0d1055e049452d41a38186241a0cbc22919ce064e1128020831b30541f4818c830f06d43db41858b36165428c41839542196a072c07101de039c0724179845a07840da81c1050a264c4754125824a06d44084131820a04c20a7c105065604c6330848c81a7218c0da887081970a0c50780fd06e5032609880d2801b03240068003033e064c065855d0e5e22f2065c0f309c6345419f884e801b000c0a78a0101fa02cc11480c9033e225c065800c829f138c07982291a290036064800d045204b60cf88e8801b000c0798d07001904a651f8002819303cc0648129067e2052094c00301e6138c0f68814819308a40018129140203f407980c9104e02cc40880cb8b722a444bd40c9800603cc006ca3f1011000e114812901e6003403e82270446005c0928003103a20844238813103e03cc40c83430192209c374863502f218cc4088bfd0521000e079807d024a01dc65c80031032207440888130ed6209a001c07d01e6000c30e80cb05562ff41938b18825303cc404412580ee2052086c5d90be1041e26b857681e7089c01040ad897202b206fc1b501e5008e2658022819b12e438d40c98962061a028c45700a1031e08687ea81572dd40fd4077847601da052c23b030901f60a1862680f70be43a94035884e0d6a014c2d7064100860148021006a08f403d4029805202940da8021006a08f4014807d002e120421d862515c602ac05d8b9f143902ae1f781b080fb00a40108035047a029409680c71a0e02ac03e8859032e1f12063c021006a08f4014812d0c4a138c05d8b9f07d60ffc51b40a5804200d411e814e807311d40b940358072227c01c8021002e22542dd80a5006a173c11487b70c4a088444e80d10e2a224a01ac02105de00e400b8895006a283c31587130e0208841bc859715420a5c0e48b1d02c60952052c039004201ee114839080c3134c3184039802e01ec2e7802100c200e4462820d121a1d5c2dc870b0d0a029406388d4814b231417780de80f7008403082ef02ee005c26a8a0f172218ac1108609020e1c041bc80c9068e3492030c03900521f1c0cb885a8073008400b81290306173c01c80a500c216f4010847b00f5018623d8cc90b760182052c47b1196173c2db807b88ca01863128b648073060c0148021002e024c26b84590072018405280cd00f6161407e83db07c217a426988f6819b0b9c22c84d7095e03342db870b0e1e1b2c35c8b8109ce03f41f085e909a62302052c5cf119616ec3128221120e034438a88b880c3008401c81830052024c00b85cf0f9a1eec03d80fd0bd2134c2be870b0d961c1422c84d70b0a16f420184af0f86159c03080a50b3226d206fc1b5052e0a946538ac08073060c014809308b2135c09280ab029e16f42be85850e161c3406f86850cf600e2092c017024a02ac03d81050f59060e014802105e218ac0c18177141e2e444e9870106f2021c33f4183805204a40a780211a0e02ec31581a315f2263c4c88465147211ec16f862b05e2065c377822106f2213442881e1045a060c183863b0581068e0148129029e008468380bb0c561eb455887231472192c23d87c8829f005c09241298252012209dc7130e020de4064867e8253005c09485cf02760f8c231802109c6053c2dd862516ca2d6c24285951159053e25788cb05ce14ec38786b9037e230a094c0210252283c07e8b91011e069400b8d070346230209dc0490052005c0a7813a838b18ec35a414f804204a40148017141e))) (q (ReplayFast.packedGroup 6 0x3ea11cc00304670b74353423189be0fd2001c003185503fe00180fe843b000c12740c180060302109c0031851083600187ea8413000c3fb4203800626220fec003195507ee001828a83f3000c62f41f580062fea0f9c003104907b6001883083d3000c48a41d1800624ea0e4c0030fdd071600187f8837f000c43b41b18006255a0d7c003130106b6001890a8353000c42441a5800625ba0d1c00312710686001890e833f000c4b9419d800620da0cbc00312e9064e00189668317000c4af4189800620ca0c3c00312a50616001894482f7000c41a416f8006203a0aac0031235054e001892082a3000c48e414f800624a209dc00310f104de00188848267000c43a412d8006223a092c0030f650486001888c8233000c3d54115800624d2081c00310d903b6001893281c3000c48240d991d2064443040b7816e26ca059c4c916f20262058cb79016502b600185ae814b000c052890f014a137c00f885d118e278c2a98911098206ba052c0a5015a000c06080cb01be244c16c85b917121c2c38886850c660362056c0a5015a02c426f83fd13c6188c32187030ea2007c19780cf08ae12b4070804911fe2434201814e81c30a5435087710e2217542ec863316f60a4445440b18162137c00f8860816302b414a89e30c46190c3818457095a1a843b887110baa17643198b7b052221aa056c4df015a007c46540ad909e278c3a888a70f4e2302052c0ad014602c4052822712550296001890f0b7203841fe84df0c861d4419784570906029447840e18c86188c3a883fd08fe120c44185cf10fa222c1e88b5a816302c40518227114902c605680a3016200560018014816302c45c4870b0d96160c3228227113d02c605880df8006217a058c6450b9e0ff42dc82950162116c2158b68816322243118751019e2d6c3be8880815b089c44a40a591f6244448481050159028e0018a090181014602880488133037c01c407380e623142db88ca80e716e43b1403981f2003c07b8039013204b407680a318362a7c1d9837f15ce114c03940a380060dd42e789890161026601c800f01ee04b405180ed0132000c2e7898913fa012407087e50242029440181c50e15038600189890b9e03842d08b5a81db167c01c40a3801e03dc23d80a3022a06a2051c003025a26242e780a3007203e41f280b182522bd2051c00f01ee11ec096803901f2162c3ad83e5055205cc08a81248133045460d8a8308ea2a7c17b8ca102da026405185d6807303e401c800f01ee03b41544089800624744b5897480e7133c08a8405150611d43ac87290b4e05bc09b80b0807304b400780f709c200e40398133099e101423a810280e703e400780f702ee11ec03985a7079604640928c1b15062a7c044841e824b000c09285cf131204a45604039801e03dc0998115007104ce001800f01ee04b407c85cf131203b41458b1a825b2e4400780f70c3a01da076c59d0455014607680510f1a0dac59a41038eb2040c394407789c215ac03b41298006062a092c00305360a5c4a2412180061f9414a87ee815b0cac05640f9844a02ca052c0030fca029440340b38166037e00780f708f21c92059c21d0aea02cc010800318562324489852511f901ee16b8120801f01bc110800e80df01ec06f806f148a005c08e83490006239c07c890a81bf290c03740cf8906033a037c00f13c6032c007822100dd03565ed8ba118e1033600188d880df01bc2dc800f01be00840378035052a0874079800305c6093c06688f301aa242c4f2857d056e23ba06fc0df004201bc03d80f3052a041c091c00311f9041e2b380950ef2193a079c0031145037e001802100de0b8c3fc85b9097a17f438587110d0a18cc03d87d501b30a540da8132819b118406f81ad0ce61bfa050c2e3097a159c3ff82bd0e9d01ee10e800e80ef13540bb87010e262a840bd807680df000c4898605001d00d600187ca801f00d4007804f148a229a027c00f043e003c52280350abe01bc465804f148a22f2027c04f0ea2230437a8894809f132452282f917522dbc07e88c508b6013c5b4406f801e29142af80350fbe01bc3a887e080df003c52280350fce0b7403787d1097a161c327808f0e16303454186cb01fa20145c087e280df003c52280350fce132417c80b317522dbc3f088050fc603f425e85fd08b6013e5f380cc801f00d4007800301960bd40c4890a801f00d400780cb01e603e46368020801f003c01a83490195003e2078035087203cc2fb80d901f2008434780cb02260a9c43f8cad00f607f405082310466003c38c806f0b96013c29389c681f3000c46c8c2902a503ce00180350196290c48940d985f205dc065811310fe054415181f90089032e00188c8814b15f440140778b52092a01ac077006a17dc11d80a50196188c392847f01a2173c2dc8295164229ec0b480d913f9032e05284c9006a0b8c2fa84390c461d4461a87250f860fe423f87c5097a0e3c2a387c10f8e136c1a289a10a0502960018077006a0b8c61588b70f960a540d78be113ca124425e8695121623f435e80d511e62414061868c80ef029410f8076814b01dc01a87bf115616e4052889703c21ffc3a888de814b00d405280778042000c11d8035044a08f42fb8989116e1f2c48588a303c21ffc47e84d300ee17a2052c4c905f22ea45b788e300ef) (q (ReplayFast.packedGroup 6 0xa628a8b68803305a401485490031011e2ca83ae8063137c52c4029805200640b486aa80530214023802902d2058c04d80b700620c8c2d08087013e02c4050802d805a1f1a058c7c3032a237a04fca8f02fe28aa043c087166a216c0508856810f082442d4031803205a40b184c30062027c21740318032130c023816902c600c4043809f8946296204dc16917f20062043c4c3086102160b486430031011e0b48a330031010e470819510b100b60ca88e280530064059816309922dbc1628c0d02d203ac04d826101f5006600c82a500520a8c11f402980320a8c00a4019803200d401482a7002900a600c8035044e006401a80290182057414082a9004207d4079801705b2099c18a81ad0d2e011c38381cf0c9e027c09140298042057400c803500da0aa4060828100c607d401480e910fe0b6c066802b838200aa014c0c103d207441338103034608cc02385650ace00a408a402b862a1a6c33881da803300ac00c802d0072073454d402b8032035c0d2802b005b0064154402b83ce035c0c2806f016206c200cc0d7054e089410b81c5003203340b1822103e22fac0e08a7f0056282c0bf80de8057035c0158085135e02ec52383ef01b50066153822502c605dc17789f7005a17a40078043093a126c07b8019017211442458087062e0b4a0e2c2a7044a04a20d2c16302d20a1c029c313006a07140d2800f16f20734054849d093600e413e8052850f0c4c68b404986da0122034c0690091098e1ec80488413119c02441f386d601220f5c461009107261b2804882630d740244121897e04c2055c37b024101de5bf8076805f02ac01741b183d62a6a0d2c313013102c620880b0809f081c027419d81ae02ca0ccc0d70131007e00f80c0830b03040ce413b8c461d32049c0a9150a024a09bc18503620694289813a825b12e4260812c81bb308420280dc825714ac60e4121841a11fc5e0406780ce0122083c4b7033102b61e6804881130bac09585270aaa165c3168248807331b406b808902262ab40f9806f002e048c0798039020d022663681c901ae07cc63680ad026e02241318195024105ce5f782090f7d052e0b9814b041909962a885450459097e06081f284a70d14024422d870e0994024420f84be01220f9c5f700f606743988d18833b290c6448d1681430cac02440958132346203bcb950131018601080c1002e04745ba8411035a07e42568b3c803709bc0f880f303c2032c184812900ee005c00d855d09e6048a00dc2df06120bbc01a809518de19e4342862506360de414081f30b72028400d8061024501de03b819c812b023c5cb8094830f11bc024416f8bee0bc41bc807a82670bec3cd87c280270d4c0088013081903fe07f816f031204140d440ff81fe061c099420983221eb209ec13d07160122100c3610091040e2608103097212f40d18b71022907ae11280f2833b0bc445f41978c5e033a0a9c2090325049616e82e702a101ee0a98197002e04941068c8d041a341c0ce818902f615cc0f5816f164616cc639807a83d7083468381950339049600b8197040204941128197002e0804092820f01ae03e454d4125841e035c09284d505fa02645e48a950c5608840cf8a74824b083c06b80bb024a07ac14a41c9839205420f5c62b05e207c465280f303fa04a44c680df03c20b9406680cb03d613fc33a420f98da290c54d4201802e065c06b8d070526065c00b8d07153507260ca884a833f027406180e0824b035c09241378326065409b4197832e005a0a9c017018200d40cf8bf0824b1e040928152833f18940cf8016812b0254091419f818200d40cf814303920884683818f01e6037c06580cd024602740f0809505be1c4c3808a0f045a0a1c2b285b301fa21120cfc1430392065c0c7819e8393030410084fc833f088406080df0e02274c50785e50022094c21b81c7152a271a0cbc0c10069014e029844e83170e3c1ea83a880df01bc54d81c880df12b424d849d032e072426784d3034a064c1448099038a01bc089808f033e09f401c85b70516113c029845708f6062c1ef832b18ee083a145c1c909a60222017c2a3005d0a260ce8bf1039103ee03680fa827b0a2409e828a853f0a5c14f81888233115c08c429581ae026454d41c581ae21fc04c4125852a071404b8124852b02540488136830f04040c3429394860262148c9bb14ba074c528428d95fa074c567428b93ea0a2409e836313cd04f61b7813c851327bc5a68367167d0a161bb87ae84c312741304283860a099a102c2c3040909fe13f8b1307460e7c512427f961a2c541d08a2684db000c133c4b90e3d099654c826506d60d744f3426593ba0d945934259888a31443a6424f83ea008208fc49f023d0936052872c8497127c43942498a0a33aa121ca450e5e08320c0c1010301090624186aa83e3088404e40db81b61bca09fc2e50c7a07c2062c0bb012e28ea03bca0f1a0e0bbc26a862b0c0e031403b860904522adc5c88019027e1b9c54a859b00a30e3402840778c5608a40078b9100ee03da08cc42b0bf100b6016802b13ed00e6120811904260a0468b802f007108fe01c8d168427084c11f411997e60462017c22f001e044c17a811d148603dc022825902722b7c13d816b08f600ba120c14303f1075658e804903aa075c01f877e847f0a3c0d840fb82ba) (ReplayFast.packedGroup 6 0x6c3a88034807b0114114801b006a0894110821f150a0ebc3c4858f0b2a0134519804701a202fc222803c809b1f5c40087b501761fec3be80971461011e114801b006a0fcc262862f044a01fc4d784f909f6047c38e847f0d1615c45f24027808e0114114801b006a08943a88026807b08b401e8891188e0a42025c77d0ace2d42023c229003600d4112821f075e163c2c487510f621f4c3fa81bd0189009e01a87c30f6e12f42b3877d071e0b9c0f080270f5a0f040478bbe804f159c25e802717420212022c229003600d426f80450452006c01a862f016a065c1fc8225182600d427c84c9041a00fc3e687c30f5a06043db40458452006c01a862f07f22f4200dc0450ea200360f88225001a0784079400d845208841128045009608ec006804700ae0a9400d80d1033e0442023c01b001a011c025823b008a341c11282210452016c02680579962085c0db85a307de3194034819f1379013611280451a0e07c4023804b001a006c0268221045208ec0318beb038e015c1db8bf7014e168c1f780691395018e07985b905c60334183817880b707c402682e30bea134c11e85e9172e03f4047805b052e04bc122884302a9016e11d8202809b08ec0fe84d305de08f40c685cf0406265a00dc04b044a0872006c04500b6134c2f4822500b6012c022804701fa00340f681b503e20b8c5cb808f18de19e42dc8a86801b089402d82ef009608ec02284d3031a0a7c00d804d02520032026c05b0036012c11d8045053e089417784d3031a0884114804d0252067c524401b809608ec02d822500360ab202dc22909f9012e114805b09fa0894065826f05d60114110817709a62ab45cb830d0c4a0c6c123804b0106145a02dcc6d0195011e0228d07002d0116032862f044a01140238781045202ec03189b7044a016c03282171372089410b862f04e20d34284822900fe0fe423b871680b7016c1128045008e1e0411480bb00ca18bc50e4065844a0114023805b0452189427e80e101e605bc06a801680b7016c032858f075d0196022805b0c5e011c112878104523442031c62f00ca01a4067820c80b7011c36c820d044a00e40944047843e0384023821f03e1013e2648062808f0114112821f01e6006c23e807a808b011410f8122808b0114106818f10ad0116091822504520114317804f0176065c11080d111ee04cc0618263008e280a027c4c9009e016a031c00f00b7183407b4045844222ba020c31300561f1c02081ac807f00ac3e381ad007e238c020c1950336216c0ce8820807f00ac3e3803f104206b410f818f10b500fe11281ad032e00ac3e380690c5e227c01f804104e225dc15388d505960a3c0448b1c8083243401587c7035a23140da829703ba19bc33b868300e631c45c688f9011e0244262807710b500fe54281ac8057089c44f802b0452238a015c1ad07fa284c0d689e311660c14176885b03ce00ac3a888f880572434260889f0ace0a6c119402785ca252a011c12301e60e9404e40158182005c1148223002a008c13680ec804708a400a8283004100760b5816d0502046200ac1ad0452005408e8d15044e08a400a811d0046088c013801d007e00ac0f7403f8a3e093a013c2270452005408e80230446009c01f402b8182005c092864f0ace1c34388867b0c660eec015403f80f6084c0928c17003a07bc32785670e1a08e433d802b81da054c54040278056005408d8227044608bc151830f004e096c01e843309020104642816b007e25241164041844e00541518223046e06ec135803f8b4616840ea4027802a0a8c08d8223044e14cc2e4830f045e00fc0138c810012001c022854b062217842bf855506ae010439b4045894e0b4c1a981e50a1e15540e584090083168c116403f8b920c3c11782510082011413b806b007e016c5dd81d70b4604f4211822c808b183c2f0855503ad01062a5844b062217842bf85550e6e271c2d18041067a08b2015c0150236088c11380e701d2006403a802b045e042c4be81cf058e0234252839519c6152c2e48310805701c400c80e901de005408d822304520474113807b049e084c60b801d005616cc12d803d04e607fc13f402b8d5a054407681e1010d008e1118229002a047411383f70046018c0748531008a046c00c825b059e16cc072810b021e01ec127821305aa008435684c1020600ac0df40458452005408e8d14804708a400a811d044e01142c985990b3e0fdc06080171a2a046c09380b3016e05b409e805d070209f401140b78182005c0928d1508ae11d40f182810546093c01083150d3218ec066810d034102ce093811b024a0fdc3af874700a208b4690845708ea0e0422285b302d6186c14083010c920082022c229002a047468a80450c3e165c0934045802a04741148d1507ee011405980b7167607cc4fc40b7802a0fdc2c785970ebe1d1c69085270386184a059cb53166627cc569804916862d3c23a8d00808b0fdc113803d066a01145a986f30aaa15142854045844e00f41148015023a3454022858f0db602cc4fd89eb07860382059c1c90165011602282a303ad02ce36d855515ae15140e98afe808b27e40f981c916762d2401e8b9b04a9009e117803d004e011204fc2e905ce212a043c1510326159c043882b18e9026e080813e810f05440c981531989021604b85670759)))) (q (q (ReplayFast.packedGroup 6 0x202045c4050115024e001802b805e00aa00ac015000d02461048006801b1994006403180620032007c00f0019013e027800c811b0904006408b828a0032044c0ab0019021e09d800c810b024c006403380660032041c259001901f60ce800c80f7180c006407593a20032039c4c7001901c62a3800c80df1564006406d8b1a0032035cc3500190196335800c80c30ef4006405f8ea2003202ec47100190166352800c80a73034006404d875e0032025c4dd0019011e274800c807b11fc00640398986003201ac483001900be311800c805b0fcc006402b89f60032014c4f100190096276800c80471324006402189be0032002c4ab000a01f200fc9e3001900760cd877480370e2410740198cc60032009c7cd0f7a1a443dd400d8032003406b8012802f02c442b400388f211d40014013806a2a6c0098094801f291407c4003804e000c000806f0152003c68c4003800601ec5ea861d002d000e00d8027003a037c009802100060094011801e8007000c2ce81f48047086c04e401f8036007406f82f515ee009c00f82dd09c200a4106803f0046292c35440298036007406f82f515ee009c00f8b79095a2cf40a78065035d009600d801d01be009c00f8025060a0182012c20705ea2bdc011401f850209a40fc401d804e05f4037401b804e0c2c00d801d03f6007c06f812d019604dc02081050cd2033200fc001013100760fd85f7041a06a40c4817b055612e433480530aae346200dcbf10033000401a40158b6e1f32009c03504be047400a8013005e00e41128017009607d403a4013802600d200ac035039a004e00d8bf2800f00b442d4001800e004c00c8223002a0ff4000801d186e00aa00ec1910506213200cc01505da0004114801509be007c06c40138452089c44b82231156078400a83fd0c460bb4429801509be08a411388970002284c27c83f511d212b426188df0056159c023400785da0052000c0150c4600541188055002a0ff400a820d08fe120c0008013000e0cec19680f1044605d2003c20d0002001c00c801d002a11e401481350026120c043801508f211fc241822903061bf40128597028e093200ec6230029006600a8623041a000400380190026005423f8483003a08b40c18597028e01cc012c04d168227c45698b30803b005423f848306760cb407881750432108200cc01500321324241847900be00740b38b6f0a7e022a00ec015090611e402f853f04f5006600a848308f20094009c01900da057c1118013061e09e2009c01501d2039c1688235039e023424f8702800f00041068227000e01b4009815f02ca088c035401380da03bc07480e7002a089c130824b0026073c08480c880270a8c117808d088e0b34163897d02b23172003c20d000200541218007002a0ff400a84fb01220a8c0b881350296045c09c869f044e009415980130681001e1068001054608bc00a8243044e120c23f847919da0ff4111803d003a08b400380590c520d5c2a68070803b11fc24182a3045e007402e854100e3020c124405d854608bc12b8555058632140ad8274807b089c02f8265045a072c10a803c804b089c012405980b200f2014c15b0af63032000c0a3000100762cf85971739000602e820d000201540b3801508f211fc24184570502089c00e8071014a02140448567012e00ac25e80a1080600a204bc5ad04ce249a044c0710056244422b80150806028425b88db0446176426f8623117219440e080970112136c48340978c46137c20184570cda1b1c0ed81d9082606cc2d9825d0c320964483858f04a60a32044c227114a1a04368820b0f2e11041e48906810b23fc106801500aa11fc000805d003a01c4236807584ce00fa038c229044e23a444b856711bd00760b38169002a11e423f816108ae0a0401f8071003a217443081b910a10076113801d063a244445288db0bb2021200ec4bb0b6e0072038c229044e23a44728853119a027c26085d90b6e17bc21f860080bb0054000822904860aa202ac643002900961a987690079004e2828ba3089200f2000c20d0112004c00a8643002a039c077807508fe03a40b28c0d08ae01c41148227186a00940db80a50002034c015889711be22f447280a108060482012c49f093a05940af8cd7039e33740464013841a0054044805d090611fc012822707fa0154116800709d613bc59c83530ed20d4400880f10a22143c05e81770025009619d86370049001e00a83fd044e0d4c3b48c5106a2004400380f10b4a02f4563824315422a8a02ac20d0446121c2cf822700aa05ac095872080ab005411183fd0112089c02a80f105da1132026c04d165207244ef404d83e6013202ec089002a08340b8814b01ea050402e83fd0c2202462cf813c8113083428d8014810f0e04116408587760a6c323408385862ed2040c0a1166d01fe2c8875a80df005468b406b854608bc0d382c304f101962b3823280a7173c07f808104062a32022c04507f60fe401a83ef00ca01ac0cd820d00ae066423d811300a501ae01a8bf3009700d4025819880cb0fec1fc8d1680c7066c106405b94e629ac56d8a6480af003c07b404d93d204c44f8404b84be01bc5bc4031898611fc0184047812e026a01eccfb01e1009e114801b006a08941108045007a009c3ed87cf075e163c2c48595008e012c3ec40478452) (q (ReplayFast.packedGroup 4 0x2f1404c400d800e000c046805500960054017801f0022005c006805316e5005e02a822a802b00bc02e401197ea0cb45d8820503ee165404b40078126168c003400b80aa024400a8b5e800f000c0468093005a002c02a804f004e001a005c0030116046c01c8405085a0234025800b01ba06ac1d9400b80060234025801100e6002a008c08b00aa18e403c801a8017000c045811b0072101421681df011a012c1aa8baf009201440088745005a300c29082108013017c01480170076009401780090015009601a80248077000c01a8070802f009c01a8001005e000c0548d010286022402b803d002d002e0148035005e002a004c0350012165456540298006000402b8035007a009c054803b005200b404e8285002f00fc00b80430142094c5954053805a04cc036403b805e00ec01380030002015c01a805f012a010a01dc0030002009c0548057006a020c0138b4304a6010a019c03300ad007600e8148806f00dc01d80528093262c4d38049133d011e3a5819b032a0abc03e80c6804b026c116400b96a62d240e489f8801300b40128047000600f419c833b0a12141c004800b081902761be8322813700a41004099809600e45d9409797820ce4191833b0a0a2b8409e409584c61df43e1408182e62b72021c0430f89001e00b80070122) (ReplayFast.packedGroup 3 0x16000802d0f86002c0118003041a01143dc802f004e003403787bf0f9a115c14e83a50f6e006439980af01fa001408e80410e4e02842db8be70831001607e80010042008c0bb8013000a0ec439b400d85fe002e2ca80030002013404040098102008c035400791c2237c44b847d1155000e0468009000e16840018071000e000400f80d1005e00840018057001a016c0138595010e1cdc02c8031139a011c005400d800e00340168031064500360008003010a00340f5806913e9003600180010f921f140f58253005e2d1a003c0090055000e025800300ea001c001808d00aa00340bb8023006601dc007807b006e))) (q (ReplayFast.packedGroup 2 0xb400680050016003c00382ff11d1003e0228003005a08340c3800d11be00143a5800f00ce002c0118001079e019439983ed11d203f404784bd01c6195432b86590d7a1acc32e818b02ae0284017801111c6007402e8084802300bc0108045000201fc39b80850af202b2007c8e1001b0014001802d00c5) (q (ReplayFast.packedGroup 1 0x140018008800b007c013802d001a237c002874b008a000c106806700160f3c0c380070532053445e82f5023a0184471808f0142038c0838656800f) (ReplayFast.packedGroup 0 0x270002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20656 : (runProg 6 (evenMask 217) (s20656,get4 s20656 0) p20656).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [12] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h52 h60 h64 h79 h80 h88 h103 h120 h124 h127
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have good : Claims4 f s20656 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4881 u103 103),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 Z1137 88),Z6887,(R u88 Z1137 88),(R u88 Z1137 88)⟩,Z2083,Z3183⟩,⟨⟨(R Z193 u84 84),Z5158,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1413,Z7205,Z1413,Z1413⟩,Z2283,Z3536⟩,⟨⟨Z472,(R (R (R Z5285 u15 15) u79 79) u103 103),Z472,Z472⟩,⟨Z1553,(R Z7606 u52 52),Z1553,Z1553⟩,(R u49 Z2494 49),Z3866⟩,⟨⟨Z696,Z5797,Z696,Z696⟩,Z1864,(R u127 (R u120 Z2818 120) 127),Z4442⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4930 u15 15) u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u120 (R u88 Z1236 88) 120),Z6963,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,Z2175,(R u127 Z3294 127)⟩,⟨⟨Z281,(R (R Z5216 u15 15) u79 79),Z281,Z281⟩,⟨Z1440,Z7317,Z1440,Z1440⟩,(R u109 Z2317 109),Z3620⟩,⟨⟨Z508,Z5476,Z508,Z508⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7731 u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2521 113),Z3992⟩,⟨⟨(R u16 Z797 16),(R Z6597 u64 64),(R u16 Z797 16),(R u16 Z797 16)⟩,Z1937,(R u120 (R u88 Z2885 88) 120),(R Z4642 u103 103)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5022,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1329,(R Z7033 u64 64),Z1329,Z1329⟩,Z2210,Z3351⟩,⟨⟨Z300,(R (R Z5238 u15 15) u79 79),Z300,Z300⟩,⟨(R u29 Z1483 29),Z7519,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u45 Z2339 45),Z3691⟩,⟨⟨(R Z564 u79 79),Z5599,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1763,Z7773,Z1763,Z1763⟩,(R u113 Z2603 113),Z4148⟩,⟨⟨(R u20 Z941 20),Z6757,(R u20 Z941 20),(R u20 Z941 20)⟩,Z1976,Z2979,(R (R Z4774 u15 15) u79 79)⟩⟩,⟨⟨⟨Z139,(R (R Z5071 u15 15) u79 79),Z139,Z139⟩,⟨Z1368,(R Z7122 u52 52),Z1368,Z1368⟩,(R u60 Z2250 60),Z3454⟩,⟨⟨(R u16 Z371 16),(R (R (R Z5260 u15 15) u79 79) u103 103),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u29 Z1506 29),Z7550,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u127 (R u109 Z2420 109) 127),Z3760⟩,⟨⟨Z601,(R Z5717 u103 103),Z601,Z601⟩,⟨Z1822,Z7824,Z1822,Z1822⟩,(R u113 Z2720 113),(R (R Z4232 u15 15) u79 79)⟩,⟨⟨(R u29 Z1044 29),(R Z6847 u64 64),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2045,(R u127 Z3043 127),Z4829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4904 u15 15) u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1167,Z6918,Z1167,Z1167⟩,(R u109 Z2116 109),(R Z3208 u125 125)⟩,⟨⟨(R u65 Z227 65),(R Z5165 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u60 Z1417 60),Z7219,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R Z2291 u124 124),Z3569⟩,⟨⟨Z488,(R (R Z5292 u15 15) u79 79),Z488,Z488⟩,⟨(R u93 Z1580 93),(R Z7629 u64 64),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2508 113),Z3875⟩,⟨⟨(R Z720 u80 80),Z5845,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1868,(R u120 (R u88 Z2870 88) 120),Z4520⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4955,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u120 (R u88 Z1247 88) 120),(R Z6991 u64 64),(R u120 (R u88 Z1247 88) 120),(R u120 (R u88 Z1247 88) 120)⟩,Z2179,(R u120 Z3304 120)⟩,⟨⟨Z286,(R (R Z5223 u15 15) u79 79),Z286,Z286⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z7382 u64 64),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,(R u109 Z2322 109),Z3644⟩,⟨⟨Z512,Z5489,Z512,Z512⟩,⟨Z1712,Z7738,Z1712,Z1712⟩,(R u113 Z2551 113),Z4006⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6649 u64 64),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1946,(R u113 Z2927 113),(R Z4743 u103 103)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5037,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1343,Z7084,Z1343,Z1343⟩,Z2232,Z3376⟩,⟨⟨(R Z325 u15 15),(R (R Z5242 u15 15) u79 79),(R Z325 u15 15),(R Z325 u15 15)⟩,⟨(R u93 Z1487 93),Z7524,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u109 Z2359 109),Z3708⟩,⟨⟨(R u16 Z572 16),Z5608,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1788,(R (R Z7786 u52 52) u64 64),Z1788,Z1788⟩,(R u113 Z2613 113),(R (R Z4202 u15 15) u79 79)⟩,⟨⟨(R Z984 u84 84),Z6801,(R Z984 u84 84),(R Z984 u84 84)⟩,Z1996,Z2992,(R (R Z4778 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z5100,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1391,(R Z7136 u64 64),Z1391,Z1391⟩,(R u60 Z2258 60),Z3472⟩,⟨⟨(R u88 Z391 88),(R (R Z5266 u15 15) u79 79),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u29 Z1510 29),(R Z7554 u52 52),(R u29 Z1510 29),(R u29 Z1510 29)⟩,Z2466,Z3764⟩,⟨⟨Z611,Z5723,Z611,Z611⟩,⟨Z1829,(R Z7835 u52 52),Z1829,Z1829⟩,(R Z2757 u56 56),(R (R Z4248 u15 15) u79 79)⟩,⟨⟨Z1114,Z6853,Z1114,Z1114⟩,(R Z2054 u56 56),(R u60 Z3068 60),Z4844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4922 u15 15) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1177 88),Z6950,(R u88 Z1177 88),(R u88 Z1177 88)⟩,Z2151,(R u127 Z3254 127)⟩,⟨⟨Z261,Z5185,Z261,Z261⟩,⟨(R u60 Z1423 60),Z7307,(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u45 Z2299 45),Z3593⟩,⟨⟨Z496,(R (R Z5301 u15 15) u79 79),Z496,Z496⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z7699 u52 52),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u113 Z2512 113),Z3879⟩,⟨⟨(R u16 Z789 16),(R Z6099 u64 64),(R u16 Z789 16),(R u16 Z789 16)⟩,(R u109 Z1905 109),(R u120 Z2874 120),Z4530⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4961,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1286 93),(R Z7010 u52 52),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2185,Z3317⟩,⟨⟨Z291,(R (R (R Z5227 u15 15) u79 79) u103 103),Z291,Z291⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z7495 u52 52),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,(R u45 Z2331 45),Z3656⟩,⟨⟨Z541,Z5527,Z541,Z541⟩,⟨Z1749,Z7745,Z1749,Z1749⟩,(R u113 Z2555 113),Z4044⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6677,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1954,(R Z2942 u125 125),(R Z4760 u103 103)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5061 u15 15) u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1351,(R Z7089 u52 52),Z1351,Z1351⟩,Z2238,Z3386⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R Z5249 u15 15) u79 79),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨(R u93 Z1493 93),Z7534,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u109 Z2363 109),Z3716⟩,⟨⟨(R u16 Z582 16),Z5632,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1812 u103 103),(R Z7803 u52 52),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u113 Z2617 113),(R (R Z4216 u15 15) u79 79)⟩,⟨⟨(R u20 Z991 20),Z6832,(R u20 Z991 20),(R u20 Z991 20)⟩,Z2031,(R Z2996 u124 124),Z4800⟩⟩,⟨⟨⟨Z178,Z5116,Z178,Z178⟩,⟨Z1396,(R Z7151 u64 64),Z1396,Z1396⟩,Z2269,Z3512⟩,⟨⟨(R Z401 u80 80),(R (R Z5271 u15 15) u79 79),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1530 93),Z7561,(R u93 Z1530 93),(R u93 Z1530 93)⟩,Z2478,Z3823⟩,⟨⟨(R Z616 u80 80),Z5736,(R Z616 u80 80),(R Z616 u80 80)⟩,(R Z1839 u52 52),(R u120 Z2772 120),Z4336⟩,⟨⟨(R Z1119 u24 24),Z6860,(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z2069,(R (R u60 (R Z3077 u52 52) 60) u64 64),(R Z4860 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4926 u15 15) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1184 88),Z6955,(R u88 Z1184 88),(R u88 Z1184 88)⟩,Z2160,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z269,(R (R Z5212 u15 15) u79 79),Z269,Z269⟩,⟨(R u60 Z1429 60),Z7313,(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u45 Z2312 45),Z3616⟩,⟨⟨Z500,Z5441,Z500,Z500⟩,⟨Z1645,(R Z7717 u64 64),Z1645,Z1645⟩,(R u113 Z2516 113),Z3980⟩,⟨⟨(R u16 Z793 16),(R Z6426 u52 52),(R u16 Z793 16),(R u16 Z793 16)⟩,Z1924,(R u120 (R u88 Z2881 88) 120),Z4548⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5013 u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1304,(R Z7021 u64 64),Z1304,Z1304⟩,Z2189,Z3323⟩,⟨⟨Z296,(R (R Z5233 u15 15) u79 79),Z296,Z296⟩,⟨(R u29 Z1474 29),Z7515,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u45 Z2335 45),Z3677⟩,⟨⟨Z548,Z5567,Z548,Z548⟩,⟨Z1759,(R Z7754 u52 52),Z1759,Z1759⟩,(R u49 Z2587 49),(R (R Z4122 u15 15) u79 79)⟩,⟨⟨(R Z931 u84 84),Z6737,(R Z931 u84 84),(R Z931 u84 84)⟩,Z1971,(R u60 Z2959 60),(R (R Z4770 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5065 u15 15) u79 79) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1356,Z7093,Z1356,Z1356⟩,Z2243,Z3394⟩,⟨⟨(R u16 Z358 16),(R (R Z5253 u15 15) u79 79),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u29 Z1502 29),(R Z7540 u52 52),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u45 Z2384 45),Z3739⟩,⟨⟨Z593,Z5675,Z593,Z593⟩,⟨(R Z1817 u103 103),(R Z7814 u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2708 113),(R (R (R Z4224 u15 15) u79 79) u103 103)⟩,⟨⟨(R (R (R u20 Z1011 20) u24 24) u52 52),Z6840,(R (R (R u20 Z1011 20) u24 24) u52 52),(R (R (R u20 Z1011 20) u24 24) u52 52)⟩,Z2037,(R u60 Z3009 60),Z4817⟩⟩,⟨⟨⟨Z189,Z5143,Z189,Z189⟩,⟨Z1409,(R Z7169 u64 64),Z1409,Z1409⟩,Z2275,Z3530⟩,⟨⟨(R u65 Z441 65),(R (R Z5278 u15 15) u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1534 93),(R Z7582 u52 52),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R Z2485 u80 80),Z3859⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5756,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1854,Z2787,Z4378⟩,⟨⟨Z1127,(R (R Z6873 u52 52) u64 64),Z1127,Z1127⟩,(R u120 Z2073 120),(R Z3179 u64 64),Z4871⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4884,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1138,Z6893,Z1138,Z1138⟩,(R u45 Z2084 45),(R Z3205 u125 125)⟩,⟨⟨(R u1 Z195 1),Z5159,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1414,Z7206,Z1414,Z1414⟩,Z2286,Z3564⟩,⟨⟨Z475,(R (R (R Z5286 u15 15) u79 79) u103 103),Z475,Z475⟩,⟨(R u29 Z1554 29),Z7607,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2505 49),Z3868⟩,⟨⟨Z714,Z5800,Z714,Z714⟩,Z1865,(R u127 (R u120 Z2822 120) 127),Z4514⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4931 u15 15) u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u120 (R u88 Z1237 88) 120),(R Z6970 u64 64),(R u120 (R u88 Z1237 88) 120),(R u120 (R u88 Z1237 88) 120)⟩,Z2176,(R u127 (R u120 Z3298 120) 127)⟩,⟨⟨Z282,(R (R Z5217 u15 15) u79 79),Z282,Z282⟩,⟨Z1442,Z7318,Z1442,Z1442⟩,(R u109 Z2318 109),Z3633⟩,⟨⟨Z509,Z5479,Z509,Z509⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7733,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2528 49),Z3994⟩,⟨⟨(R u16 (R Z798 u15 15) 16),(R Z6625 u64 64),(R u16 (R Z798 u15 15) 16),(R u16 (R Z798 u15 15) 16)⟩,Z1940,(R u120 (R u88 Z2886 88) 120),Z4702⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5029 u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1330,Z7039,Z1330,Z1330⟩,Z2212,Z3372⟩,⟨⟨Z310,(R (R (R Z5239 u15 15) u79 79) u103 103),Z310,Z310⟩,⟨(R u93 Z1484 93),Z7520,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 Z2356 109),Z3694⟩,⟨⟨Z565,Z5601,Z565,Z565⟩,⟨Z1765,(R Z7775 u64 64),Z1765,Z1765⟩,(R u113 Z2604 113),Z4170⟩,⟨⟨Z962,Z6768,Z962,Z962⟩,Z1983,Z2989,(R (R Z4775 u15 15) u79 79)⟩⟩,⟨⟨⟨Z141,Z5091,Z141,Z141⟩,⟨Z1382,(R Z7127 u64 64),Z1382,Z1382⟩,Z2253,Z3456⟩,⟨⟨(R Z376 u24 24),(R (R Z5261 u15 15) u79 79),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u29 Z1507 29),(R Z7551 u64 64),(R u29 Z1507 29),(R u29 Z1507 29)⟩,Z2435,Z3761⟩,⟨⟨Z605,Z5718,Z605,Z605⟩,⟨Z1823,(R Z7829 u64 64),Z1823,Z1823⟩,(R Z2731 u125 125),(R (R Z4234 u15 15) u79 79)⟩,⟨⟨(R u93 Z1082 93),Z6848,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2048,(R u127 Z3044 127),Z4831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4906,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1169 u24 24),Z6946,(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R u109 Z2122 109),(R Z3209 u125 125)⟩,⟨⟨(R u65 Z232 65),(R Z5166 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u20 Z1418 20),Z7241,(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R Z2292 u124 124),Z3570⟩,⟨⟨Z489,(R (R Z5293 u15 15) u79 79),Z489,Z489⟩,⟨(R u93 Z1581 93),(R Z7691 u52 52),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2509 113),Z3876⟩,⟨⟨(R Z721 u80 80),(R Z6006 u52 52),(R Z721 u80 80),(R Z721 u80 80)⟩,Z1869,(R u120 Z2871 120),(R Z4522 u103 103)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4958 u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 (R Z1248 u84 84) 88),(R Z6995 u52 52),(R u88 (R Z1248 u84 84) 88),(R u88 (R Z1248 u84 84) 88)⟩,Z2182,(R u120 Z3305 120)⟩,⟨⟨Z287,(R (R Z5224 u15 15) u79 79),Z287,Z287⟩,⟨(R Z1462 u124 124),Z7491,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R (R u109 Z2328 109) u125 125),Z3645⟩,⟨⟨Z522,Z5497,Z522,Z522⟩,⟨Z1723,(R Z7740 u64 64),Z1723,Z1723⟩,(R u113 Z2552 113),Z4014⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6651 u64 64),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1947,(R u113 Z2928 113),Z4746⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5058 u15 15) u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1345,Z7085,Z1345,Z1345⟩,Z2235,Z3382⟩,⟨⟨Z329,(R (R Z5245 u15 15) u79 79),Z329,Z329⟩,⟨(R u93 Z1489 93),(R Z7525 u52 52),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2360 109),Z3710⟩,⟨⟨(R u16 Z576 16),(R Z5609 u103 103),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1789,(R Z7793 u64 64),Z1789,Z1789⟩,(R u113 Z2614 113),(R (R Z4210 u15 15) u79 79)⟩,⟨⟨(R Z985 u84 84),(R Z6805 u64 64),(R Z985 u84 84),(R Z985 u84 84)⟩,Z1999,(R Z2993 u124 124),(R (R Z4779 u15 15) u79 79)⟩⟩,⟨⟨⟨Z163,Z5103,Z163,Z163⟩,⟨Z1393,(R Z7139 u52 52),Z1393,Z1393⟩,(R u60 Z2259 60),Z3501⟩,⟨⟨Z392,(R (R Z5268 u15 15) u79 79),Z392,Z392⟩,⟨(R u93 Z1527 93),(R (R Z7556 u52 52) u64 64),(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z2467,Z3765⟩,⟨⟨(R Z612 u80 80),(R Z5727 u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1831,(R (R Z7836 u52 52) u64 64),Z1831,Z1831⟩,(R u120 Z2762 120),Z4314⟩,⟨⟨(R Z1116 u24 24),(R Z6855 u64 64),(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R Z2055 u56 56),(R (R u60 (R Z3074 u52 52) 60) u64 64),Z4850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4923 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1178 88),Z6952,(R u88 Z1178 88),(R u88 Z1178 88)⟩,Z2157,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z262,(R (R Z5208 u15 15) u79 79),Z262,Z262⟩,⟨(R u20 Z1424 20),Z7309,(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R u45 Z2302 45),Z3613⟩,⟨⟨Z497,(R (R Z5305 u15 15) u79 79),Z497,Z497⟩,⟨Z1606,(R Z7706 u52 52),Z1606,Z1606⟩,(R u113 Z2513 113),Z3881⟩,⟨⟨(R u16 Z790 16),Z6351,(R u16 Z790 16),(R u16 Z790 16)⟩,(R u109 Z1906 109),(R u120 (R u88 Z2875 88) 120),Z4532⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4986,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1287 93),Z7011,(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2186,Z3318⟩,⟨⟨Z293,(R (R Z5228 u15 15) u79 79),Z293,Z293⟩,⟨(R u29 Z1470 29),Z7498,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u45 Z2332 45),Z3672⟩,⟨⟨Z542,Z5537,Z542,Z542⟩,⟨Z1753,(R Z7747 u64 64),Z1753,Z1753⟩,(R u113 Z2556 113),Z4050⟩,⟨⟨Z883,(R Z6686 u64 64),Z883,Z883⟩,Z1960,Z2946,Z4763⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5062 u15 15) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1353,Z7090,Z1353,Z1353⟩,Z2239,Z3390⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R (R Z5250 u15 15) u79 79) u103 103),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨(R (R u93 Z1499 93) u125 125),Z7535,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u109 Z2364 109),Z3733⟩,⟨⟨(R u16 Z583 16),Z5633,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R Z1813 u103 103),(R (R Z7807 u52 52) u64 64),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u120 Z2660 120),(R (R Z4218 u15 15) u79 79)⟩,⟨⟨(R u20 Z992 20),(R Z6833 u52 52),(R u20 Z992 20),(R u20 Z992 20)⟩,Z2032,(R Z2998 u124 124),(R Z4805 u103 103)⟩⟩,⟨⟨⟨Z182,Z5117,Z182,Z182⟩,⟨Z1406,(R Z7152 u52 52),Z1406,Z1406⟩,Z2270,Z3515⟩,⟨⟨(R u1 Z408 1),(R (R Z5272 u15 15) u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1531 93),(R Z7563 u64 64),(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2482,Z3824⟩,⟨⟨(R Z617 u80 80),Z5738,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1847,(R u120 Z2774 120),(R Z4338 u103 103)⟩,⟨⟨Z1120,(R Z6862 u64 64),Z1120,Z1120⟩,(R u120 Z2070 120),(R (R u60 (R Z3078 u52 52) 60) u64 64),Z4863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4927 u15 15) u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1230 88),Z6956,(R u88 Z1230 88),(R u88 Z1230 88)⟩,Z2162,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z275,(R (R Z5213 u15 15) u79 79),Z275,Z275⟩,⟨(R u60 (R u20 Z1431 20) 60),(R Z7314 u52 52),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,(R u109 Z2313 109),Z3617⟩,⟨⟨Z501,Z5449,Z501,Z501⟩,⟨(R Z1655 u80 80),(R Z7720 u52 52),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2517 113),(R (R Z3982 u15 15) u79 79)⟩,⟨⟨(R u16 Z794 16),(R Z6529 u64 64),(R u16 Z794 16),(R u16 Z794 16)⟩,Z1925,(R u120 (R u88 Z2882 88) 120),(R Z4557 u103 103)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5015,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1307,(R Z7022 u52 52),Z1307,Z1307⟩,Z2197,Z3333⟩,⟨⟨Z297,(R (R Z5235 u15 15) u79 79),Z297,Z297⟩,⟨(R u29 Z1475 29),(R Z7516 u52 52),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u45 Z2336 45),Z3679⟩,⟨⟨(R Z560 u79 79),Z5579,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1760,(R (R Z7758 u52 52) u64 64),Z1760,Z1760⟩,(R u49 Z2589 49),(R (R Z4124 u15 15) u79 79)⟩,⟨⟨(R Z932 u84 84),(R Z6742 u52 52),(R Z932 u84 84),(R Z932 u84 84)⟩,Z1972,(R u60 Z2962 60),(R (R Z4771 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5066 u15 15) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1357,(R Z7094 u64 64),Z1357,Z1357⟩,(R u60 Z2245 60),Z3427⟩,⟨⟨(R u16 Z362 16),(R (R Z5256 u15 15) u79 79),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u29 Z1503 29),(R Z7545 u64 64),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u45 Z2393 45),Z3756⟩,⟨⟨Z595,Z5710,Z595,Z595⟩,⟨Z1818,(R Z7816 u64 64),Z1818,Z1818⟩,(R u113 Z2713 113),(R (R Z4226 u15 15) u79 79)⟩,⟨⟨(R (R (R u20 Z1014 20) u24 24) u52 52),Z6841,(R (R (R u20 Z1014 20) u24 24) u52 52),(R (R (R u20 Z1014 20) u24 24) u52 52)⟩,Z2039,(R u127 Z3037 127),(R Z4818 u103 103)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5149 u103 103),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1410,(R Z7171 u64 64),Z1410,Z1410⟩,Z2277,Z3531⟩,⟨⟨Z455,(R (R Z5279 u15 15) u79 79),Z455,Z455⟩,⟨(R u93 Z1535 93),(R Z7587 u64 64),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R Z2486 u80 80),Z3860⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5762 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1858,Z2806,(R Z4390 u103 103)⟩,⟨⟨Z1131,(R Z6880 u64 64),Z1131,Z1131⟩,(R u120 Z2075 120),(R Z3180 u64 64),Z4874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4887,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1146,Z6896,Z1146,Z1146⟩,(R u109 Z2110 109),(R Z3206 u125 125)⟩,⟨⟨(R u65 Z221 65),Z5160,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u20 Z1415 20),Z7208,(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R Z2289 u124 124),Z3566⟩,⟨⟨Z478,(R (R (R Z5287 u15 15) u79 79) u103 103),Z478,Z478⟩,⟨(R u29 Z1555 29),(R Z7611 u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2506 113),Z3873⟩,⟨⟨(R Z718 u80 80),Z5809,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1866,(R u120 Z2867 120),Z4516⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4932 u15 15) u79 79),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u120 (R u88 Z1242 88) 120),Z6982,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,Z2177,(R u127 (R u120 Z3299 120) 127)⟩,⟨⟨Z284,(R (R Z5220 u15 15) u79 79),Z284,Z284⟩,⟨Z1445,Z7325,Z1445,Z1445⟩,(R u109 Z2319 109),Z3635⟩,⟨⟨Z510,(R Z5483 u103 103),Z510,Z510⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7734,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2529 49),Z3998⟩,⟨⟨(R u16 (R Z799 u15 15) 16),(R Z6627 u64 64),(R u16 (R Z799 u15 15) 16),(R u16 (R Z799 u15 15) 16)⟩,Z1943,(R u120 Z2887 120),(R (R Z4734 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5031 u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1333,Z7054,Z1333,Z1333⟩,Z2223,Z3373⟩,⟨⟨(R Z322 u15 15),(R (R Z5240 u15 15) u79 79),(R Z322 u15 15),(R Z322 u15 15)⟩,⟨(R u93 Z1485 93),(R Z7521 u64 64),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2357 109),Z3696⟩,⟨⟨(R u16 Z566 16),Z5603,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1770,(R Z7776 u52 52),Z1770,Z1770⟩,(R u113 Z2605 113),(R (R Z4194 u15 15) u79 79)⟩,⟨⟨Z979,Z6795,Z979,Z979⟩,Z1984,Z2990,(R (R (R Z4776 u15 15) u79 79) u103 103)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z5096,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1388,(R Z7131 u52 52),Z1388,Z1388⟩,(R u60 Z2254 60),Z3458⟩,⟨⟨(R u88 Z382 88),(R (R Z5262 u15 15) u79 79),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u29 Z1508 29),(R Z7552 u52 52),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u16 Z2453 16),Z3762⟩,⟨⟨Z606,Z5719,Z606,Z606⟩,⟨Z1825,(R Z7831 u64 64),Z1825,Z1825⟩,Z2734,(R (R Z4236 u15 15) u79 79)⟩,⟨⟨Z1091,Z6849,Z1091,Z1091⟩,Z2052,(R Z3049 u124 124),Z4833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4912,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1170 u24 24),Z6948,(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z2133,(R u127 Z3242 127)⟩,⟨⟨Z244,(R Z5167 u103 103),Z244,Z244⟩,⟨(R u60 Z1420 60),Z7245,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R Z2293 u124 124),Z3572⟩,⟨⟨Z492,(R (R Z5296 u15 15) u79 79),Z492,Z492⟩,⟨(R u127 (R u93 Z1583 93) 127),Z7692,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u113 Z2510 113),Z3877⟩,⟨⟨Z722,Z6047,Z722,Z722⟩,Z1870,(R u120 Z2872 120),Z4526⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4959,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u29 Z1255 29),(R Z7000 u64 64),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2183,Z3306⟩,⟨⟨Z288,(R (R Z5225 u15 15) u79 79),Z288,Z288⟩,⟨(R (R Z1463 u84 84) u124 124),Z7492,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,Z2329,Z3647⟩,⟨⟨(R Z533 u15 15),Z5501,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1734,Z7741,Z1734,Z1734⟩,(R u113 Z2553 113),Z4016⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6654 u52 52),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1948,(R u113 Z2933 113),(R (R Z4751 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5059 u15 15) u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1348,Z7086,Z1348,Z1348⟩,Z2236,Z3384⟩,⟨⟨Z332,(R (R Z5247 u15 15) u79 79),Z332,Z332⟩,⟨(R u93 Z1490 93),Z7532,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 Z2361 109),Z3712⟩,⟨⟨(R u16 Z577 16),Z5620,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1791,(R Z7797 u52 52),Z1791,Z1791⟩,(R u113 Z2615 113),(R (R Z4212 u15 15) u79 79)⟩,⟨⟨(R Z986 u84 84),(R Z6812 u52 52),(R Z986 u84 84),(R Z986 u84 84)⟩,Z2002,(R Z2994 u124 124),(R (R Z4782 u15 15) u79 79)⟩⟩,⟨⟨⟨Z172,Z5110,Z172,Z172⟩,⟨Z1394,(R Z7144 u64 64),Z1394,Z1394⟩,(R u60 Z2261 60),Z3508⟩,⟨⟨(R u88 Z395 88),(R (R (R Z5269 u15 15) u79 79) u103 103),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R u93 Z1528 93),Z7557,(R u93 Z1528 93),(R u93 Z1528 93)⟩,Z2472,Z3810⟩,⟨⟨(R Z613 u80 80),Z5732,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1833,(R Z7848 u64 64),Z1833,Z1833⟩,(R u120 Z2763 120),Z4326⟩,⟨⟨(R Z1117 u24 24),Z6856,(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R Z2056 u56 56),(R (R u60 Z3075 60) u64 64),(R Z4851 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4924 u15 15) u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1180 88),(R Z6953 u52 52),(R u88 Z1180 88),(R u88 Z1180 88)⟩,Z2158,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z263,(R (R Z5209 u15 15) u79 79),Z263,Z263⟩,⟨(R u60 Z1426 60),Z7310,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u45 Z2303 45),Z3614⟩,⟨⟨Z498,Z5426,Z498,Z498⟩,⟨(R (R Z1628 u24 24) u64 64),Z7707,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u113 Z2514 113),Z3915⟩,⟨⟨(R u16 Z791 16),(R Z6378 u52 52),(R u16 Z791 16),(R u16 Z791 16)⟩,(R u109 Z1917 109),(R u120 (R u88 Z2876 88) 120),Z4534⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4997,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1292 93),Z7012,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2187,Z3319⟩,⟨⟨Z294,(R (R Z5229 u15 15) u79 79),Z294,Z294⟩,⟨(R u29 Z1471 29),(R Z7500 u64 64),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u45 Z2333 45),Z3674⟩,⟨⟨Z546,Z5554,Z546,Z546⟩,⟨Z1755,(R Z7748 u52 52),Z1755,Z1755⟩,(R u113 Z2557 113),(R (R Z4054 u15 15) u79 79)⟩,⟨⟨(R u20 Z894 20),(R Z6705 u64 64),(R u20 Z894 20),(R u20 Z894 20)⟩,Z1963,(R u60 Z2947 60),Z4766⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5063 u15 15) u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1354,Z7091,Z1354,Z1354⟩,Z2240,Z3392⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z5251 u15 15) u79 79),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1500,Z7536,Z1500,Z1500⟩,(R u109 Z2365 109),Z3735⟩,⟨⟨(R u16 Z584 16),Z5645,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R Z1814 u103 103),Z7808,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R (R Z2678 u84 84) u124 124),(R (R Z4220 u15 15) u79 79)⟩,⟨⟨(R u20 Z997 20),(R Z6838 u64 64),(R u20 Z997 20),(R u20 Z997 20)⟩,Z2034,Z2999,Z4808⟩⟩,⟨⟨⟨Z185,Z5122,Z185,Z185⟩,⟨Z1407,(R (R Z7162 u52 52) u64 64),Z1407,Z1407⟩,Z2272,Z3527⟩,⟨⟨(R u65 Z434 65),(R (R Z5275 u15 15) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1532 93),(R Z7565 u64 64),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R Z2483 u80 80),Z3830⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5745,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z1848,(R u120 Z2775 120),Z4350⟩,⟨⟨(R Z1121 u24 24),(R Z6863 u52 52),(R Z1121 u24 24),(R Z1121 u24 24)⟩,Z2071,(R u45 (R u29 Z3115 29) 45),(R Z4868 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4928 u15 15) u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u120 (R u88 Z1231 88) 120),(R Z6958 u64 64),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,Z2166,(R u127 (R u120 Z3292 120) 127)⟩,⟨⟨Z276,(R (R (R Z5214 u15 15) u79 79) u103 103),Z276,Z276⟩,⟨(R u60 Z1432 60),Z7315,(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u109 Z2314 109),Z3618⟩,⟨⟨Z504,Z5459,Z504,Z504⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7722 u52 52) u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2518 113),(R (R Z3984 u15 15) u79 79)⟩,⟨⟨(R u16 Z795 16),(R Z6531 u64 64),(R u16 Z795 16),(R u16 Z795 16)⟩,Z1930,(R u120 Z2883 120),(R Z4590 u103 103)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5016,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1323,(R (R Z7026 u52 52) u64 64),Z1323,Z1323⟩,Z2198,Z3337⟩,⟨⟨Z298,(R (R Z5236 u15 15) u79 79),Z298,Z298⟩,⟨(R u29 Z1477 29),Z7517,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u45 Z2337 45),Z3680⟩,⟨⟨(R Z561 u79 79),(R Z5590 u103 103),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1761,Z7769,Z1761,Z1761⟩,(R u49 Z2591 49),Z4134⟩,⟨⟨Z934,(R Z6747 u64 64),Z934,Z934⟩,Z1973,Z2965,(R (R Z4772 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5067 u15 15) u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1358,(R Z7101 u52 52),Z1358,Z1358⟩,(R u60 Z2248 60),Z3434⟩,⟨⟨Z366,(R (R Z5258 u15 15) u79 79),Z366,Z366⟩,⟨(R u29 Z1504 29),(R Z7546 u52 52),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u109 Z2409 109),Z3758⟩,⟨⟨Z599,Z5711,Z599,Z599⟩,⟨Z1819,(R Z7819 u52 52),Z1819,Z1819⟩,(R u113 Z2714 113),(R (R Z4228 u15 15) u79 79)⟩,⟨⟨(R (R (R u20 Z1015 20) u24 24) u52 52),(R Z6842 u52 52),(R (R (R u20 Z1015 20) u24 24) u52 52),(R (R (R u20 Z1015 20) u24 24) u52 52)⟩,Z2041,(R u127 Z3038 127),Z4824⟩⟩,⟨⟨⟨(R Z191 u84 84),Z5151,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1411,Z7174,Z1411,Z1411⟩,Z2279,Z3533⟩,⟨⟨Z459,(R (R Z5280 u15 15) u79 79),Z459,Z459⟩,⟨(R u93 Z1536 93),(R Z7599 u52 52),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R Z2487 u80 80),Z3861⟩,⟨⟨Z671,Z5769,Z671,Z671⟩,Z1859,(R Z2810 u56 56),Z4402⟩,⟨⟨(R u88 Z1133 88),(R Z6882 u64 64),(R u88 Z1133 88),(R u88 Z1133 88)⟩,(R u120 Z2076 120),(R Z3181 u64 64),(R Z4877 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4896,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1148,(R Z6900 u64 64),Z1148,Z1148⟩,(R u109 Z2115 109),(R Z3207 u125 125)⟩,⟨⟨(R u65 Z226 65),Z5163,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1416,(R Z7209 u52 52),Z1416,Z1416⟩,Z2290,Z3568⟩,⟨⟨Z486,(R (R (R Z5290 u15 15) u79 79) u103 103),Z486,Z486⟩,⟨(R u29 Z1564 29),(R (R Z7622 u52 52) u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2507 113),Z3874⟩,⟨⟨(R Z719 u80 80),(R Z5830 u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,Z1867,(R u120 Z2869 120),Z4518⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4935 u15 15) u79 79),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u120 (R u88 Z1243 88) 120),Z6987,(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,Z2178,(R u127 Z3300 127)⟩,⟨⟨Z285,(R (R Z5222 u15 15) u79 79),Z285,Z285⟩,⟨Z1451,Z7346,Z1451,Z1451⟩,(R u109 Z2321 109),Z3642⟩,⟨⟨Z511,Z5488,Z511,Z511⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7735 u52 52),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2550 113),Z4002⟩,⟨⟨Z830,(R Z6630 u52 52),Z830,Z830⟩,Z1945,(R u113 Z2921 113),Z4742⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5036,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1336,Z7082,Z1336,Z1336⟩,Z2229,Z3375⟩,⟨⟨Z323,(R (R Z5241 u15 15) u79 79),Z323,Z323⟩,⟨(R u93 Z1486 93),Z7522,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2358 109),Z3707⟩,⟨⟨(R u16 Z571 16),Z5606,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1787,(R Z7781 u64 64),Z1787,Z1787⟩,(R u113 Z2612 113),(R (R Z4198 u15 15) u79 79)⟩,⟨⟨(R Z983 u84 84),(R Z6800 u52 52),(R Z983 u84 84),(R Z983 u84 84)⟩,Z1987,Z2991,(R (R Z4777 u15 15) u79 79)⟩⟩,⟨⟨⟨Z159,Z5097,Z159,Z159⟩,⟨Z1390,Z7134,Z1390,Z1390⟩,(R u60 Z2256 60),Z3470⟩,⟨⟨(R u88 Z385 88),(R (R Z5263 u15 15) u79 79),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u29 Z1509 29),(R Z7553 u52 52),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R Z2456 u64 64),Z3763⟩,⟨⟨Z607,Z5720,Z607,Z607⟩,⟨Z1827,(R Z7834 u52 52),Z1827,Z1827⟩,Z2754,(R (R Z4246 u15 15) u79 79)⟩,⟨⟨Z1095,(R Z6850 u52 52),Z1095,Z1095⟩,(R Z2053 u56 56),(R u60 Z3062 60),Z4836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4916,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1172 u24 24),Z6949,(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z2136,(R u127 Z3243 127)⟩,⟨⟨Z247,Z5173,Z247,Z247⟩,⟨(R u60 (R u20 Z1422 20) 60),(R Z7251 u52 52),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,(R u45 Z2298 45),Z3589⟩,⟨⟨Z495,(R (R Z5298 u15 15) u79 79),Z495,Z495⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z7696 u64 64),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u113 Z2511 113),Z3878⟩,⟨⟨(R u16 Z788 16),(R Z6097 u64 64),(R u16 Z788 16),(R u16 Z788 16)⟩,(R u45 Z1873 45),(R u120 (R u88 Z2873 88) 120),Z4528⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4960,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1281 93),(R Z7008 u64 64),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2184,(R u120 Z3310 120)⟩,⟨⟨Z290,(R (R Z5226 u15 15) u79 79),Z290,Z290⟩,⟨(R (R Z1464 u84 84) u124 124),Z7494,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,(R u45 Z2330 45),Z3649⟩,⟨⟨Z536,Z5516,Z536,Z536⟩,⟨Z1735,(R Z7742 u52 52),Z1735,Z1735⟩,(R u113 Z2554 113),Z4030⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z6670 u52 52) u64 64),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1950,(R u113 Z2934 113),Z4758⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5060 u15 15) u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1349,Z7088,Z1349,Z1349⟩,Z2237,Z3385⟩,⟨⟨(R Z349 u103 103),(R (R Z5248 u15 15) u79 79),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1491 93),(R Z7533 u52 52),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u109 Z2362 109),Z3715⟩,⟨⟨(R u16 Z578 16),(R Z5627 u103 103),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1800,(R Z7802 u64 64),Z1800,Z1800⟩,(R u113 Z2616 113),(R (R Z4214 u15 15) u79 79)⟩,⟨⟨Z988,(R Z6817 u64 64),Z988,Z988⟩,Z2030,(R Z2995 u124 124),Z4799⟩⟩,⟨⟨⟨Z176,Z5113,Z176,Z176⟩,⟨Z1395,Z7147,Z1395,Z1395⟩,(R u60 Z2262 60),Z3509⟩,⟨⟨(R u88 Z398 88),(R (R Z5270 u15 15) u79 79),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R u93 Z1529 93),(R Z7560 u64 64),(R u93 Z1529 93),(R u93 Z1529 93)⟩,Z2473,Z3816⟩,⟨⟨(R Z614 u80 80),Z5733,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1836,(R u120 Z2771 120),Z4334⟩,⟨⟨(R Z1118 u24 24),(R Z6857 u52 52),(R Z1118 u24 24),(R Z1118 u24 24)⟩,(R u120 Z2068 120),(R u60 (R Z3076 u52 52) 60),Z4854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4925 u15 15) u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1181 88),Z6954,(R u88 Z1181 88),(R u88 Z1181 88)⟩,Z2159,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨Z267,(R (R Z5211 u15 15) u79 79),Z267,Z267⟩,⟨(R u60 (R u20 Z1428 20) 60),Z7311,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,(R u45 Z2306 45),Z3615⟩,⟨⟨Z499,Z5438,Z499,Z499⟩,⟨(R u88 Z1637 88),(R Z7711 u64 64),(R u88 Z1637 88),(R u88 Z1637 88)⟩,(R u113 Z2515 113),Z3978⟩,⟨⟨(R u16 Z792 16),Z6389,(R u16 Z792 16),(R u16 Z792 16)⟩,(R Z1920 u103 103),(R u120 (R u88 Z2879 88) 120),Z4546⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5007,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1293 93),(R Z7015 u64 64),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2188,Z3320⟩,⟨⟨Z295,(R (R Z5230 u15 15) u79 79),Z295,Z295⟩,⟨(R u29 Z1473 29),Z7513,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u45 Z2334 45),Z3675⟩,⟨⟨Z547,(R Z5561 u103 103),Z547,Z547⟩,⟨Z1756,(R Z7753 u64 64),Z1756,Z1756⟩,(R u113 Z2558 113),(R (R Z4056 u15 15) u79 79)⟩,⟨⟨(R Z930 u84 84),(R Z6730 u64 64),(R Z930 u84 84),(R Z930 u84 84)⟩,Z1969,(R u60 Z2958 60),(R (R Z4769 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5064 u15 15) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1355,Z7092,Z1355,Z1355⟩,Z2242,Z3393⟩,⟨⟨Z353,(R (R Z5252 u15 15) u79 79),Z353,Z353⟩,⟨(R u29 Z1501 29),(R Z7538 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u45 Z2383 45),Z3737⟩,⟨⟨Z589,Z5658,Z589,Z589⟩,⟨Z1815,Z7809,Z1815,Z1815⟩,(R u49 Z2682 49),(R (R (R Z4222 u15 15) u79 79) u103 103)⟩,⟨⟨(R u20 Z1003 20),Z6839,(R u20 Z1003 20),(R u20 Z1003 20)⟩,Z2035,(R u60 Z3007 60),Z4811⟩⟩,⟨⟨⟨(R Z188 u84 84),Z5133,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1408,(R Z7166 u64 64),Z1408,Z1408⟩,Z2273,Z3528⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5277 u15 15) u79 79) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1533 93),(R Z7566 u64 64),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R Z2484 u80 80),Z3854⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5753 u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,Z1853,Z2785,Z4362⟩,⟨⟨(R u88 Z1125 88),(R Z6868 u64 64),(R u88 Z1125 88),(R u88 Z1125 88)⟩,(R u120 Z2072 120),Z3158,Z4869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4929 u15 15) u79 79) u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1235 88),Z6960,(R u88 Z1235 88),(R u88 Z1235 88)⟩,Z2170,(R u127 Z3293 127)⟩,⟨⟨Z277,(R (R Z5215 u15 15) u79 79),Z277,Z277⟩,⟨(R u60 (R u20 Z1433 20) 60),Z7316,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,(R u109 Z2315 109),Z3619⟩,⟨⟨Z507,Z5475,Z507,Z507⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7726 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2519 113),Z3990⟩,⟨⟨(R u16 Z796 16),(R Z6546 u52 52),(R u16 Z796 16),(R u16 Z796 16)⟩,Z1936,(R u120 (R u88 Z2884 88) 120),Z4602⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5021 u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1328,(R Z7030 u64 64),Z1328,Z1328⟩,Z2209,Z3339⟩,⟨⟨Z299,(R (R Z5237 u15 15) u79 79),Z299,Z299⟩,⟨(R u29 Z1480 29),Z7518,(R u29 Z1480 29),(R u29 Z1480 29)⟩,(R u45 Z2338 45),Z3689⟩,⟨⟨(R Z563 u79 79),Z5593,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1762,(R Z7770 u52 52),Z1762,Z1762⟩,(R u113 Z2602 113),Z4146⟩,⟨⟨Z936,Z6753,Z936,Z936⟩,Z1974,Z2978,(R (R Z4773 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5068 u15 15) u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1359,(R Z7106 u64 64),Z1359,Z1359⟩,Z2249,Z3452⟩,⟨⟨(R u16 Z368 16),(R (R Z5259 u15 15) u79 79),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u29 Z1505 29),Z7548,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u127 (R u109 Z2411 109) 127),Z3759⟩,⟨⟨Z600,Z5712,Z600,Z600⟩,⟨Z1820,(R Z7820 u52 52),Z1820,Z1820⟩,(R u113 Z2719 113),(R (R Z4230 u15 15) u79 79)⟩,⟨⟨Z1042,Z6845,Z1042,Z1042⟩,Z2043,(R u127 Z3042 127),Z4827⟩⟩,⟨⟨⟨(R Z192 u84 84),Z5152,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1412,Z7202,Z1412,Z1412⟩,Z2281,Z3534⟩,⟨⟨Z471,(R (R Z5283 u15 15) u79 79),Z471,Z471⟩,⟨Z1552,(R Z7604 u64 64),Z1552,Z1552⟩,(R u49 Z2490 49),Z3864⟩,⟨⟨(R u16 Z682 16),Z5774,(R u16 Z682 16),(R u16 Z682 16)⟩,Z1860,(R u127 (R u120 Z2815 120) 127),Z4426⟩,⟨⟨(R u88 Z1134 88),(R Z6883 u64 64),(R u88 Z1134 88),(R u88 Z1134 88)⟩,(R Z2078 u103 103),(R Z3182 u64 64),(R Z4878 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20656 ok20656)
