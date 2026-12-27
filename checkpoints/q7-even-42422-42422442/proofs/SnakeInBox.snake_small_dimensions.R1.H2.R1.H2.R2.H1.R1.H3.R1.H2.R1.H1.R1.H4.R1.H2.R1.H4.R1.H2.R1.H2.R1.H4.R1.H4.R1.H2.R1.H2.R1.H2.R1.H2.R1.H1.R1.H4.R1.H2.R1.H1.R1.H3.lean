import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s32739 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 1153055657374416952) (lf 57349)) (node (lf 10847144912193109418018) (lf 1144026463994478608) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 4362543153) (lf 1130504670667014152) (lf 4362543153) (lf 4362543153)) (node (lf 132506789404873) (lf 8781388844198808289288) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 40133852209159) (lf 95668450738192) (lf 40133852209159) (lf 40133852209159)) (node (lf 97318390243469) (lf 105564793733166) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490495625) (lf 1130538755930636302) (lf 13490495625) (lf 13490495625)) (node (lf 16175194349) (lf 8707655913298387664908) (lf 16175194349) (lf 16175194349))) (node (node (lf 3288473613) (lf 878307491996762156) (lf 3288473613) (lf 3288473613)) (node (lf 16308920467) (lf 8264925065921484406828) (lf 16308920467) (lf 16308920467)) (node (lf 999917328870719638) (lf 891803996086911014) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 958569) (lf 1153052356020912142) (lf 958569) (lf 958569))) (node (node (lf 3825410057) (lf 900805692213133328) (lf 3825410057) (lf 3825410057)) (node (lf 106115288719513) (lf 1135006070466052148) (lf 106115288719513) (lf 106115288719513)) (node (lf 843877) (lf 1130533262130511942) (lf 843877) (lf 843877)) (node (lf 3547567) (lf 1153018272770555942) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3178857) (lf 8707908146763358076998) (lf 1597579)) (node (lf 12416589991) (lf 117657945423896) (lf 12416589991) (lf 12416589991)) (node (lf 1630403) (lf 140754333794312) (lf 1630403) (lf 1630403)) (node (lf 68727060930605) (lf 9076590792574226530312) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1138699) (lf 774708756306296856) (lf 1138699) (lf 1138699)) (node (lf 61026049810471) (lf 109963377180726) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886871693) (lf 1062934734143586324) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577896691) (lf 8781713105571002810380) (lf 16577896691) (lf 16577896691))) (node (node (lf 46732801187861) (lf 900827139535339566) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025317) (lf 8265006130714777223212) (lf 134702591025317) (lf 134702591025317)) (node (lf 794649) (lf 1130511270421233712) (lf 794649) (lf 794649)) (node (lf 14020088513050138345532) (lf 9076536757075279380502) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 221203) (lf 17046683664) (lf 221203) (lf 221203)) (node (lf 2056381) (lf 7896107289032050409536) (lf 2056381) (lf 2056381)) (node (lf 1990819) (lf 1130538761970434152) (lf 1990819) (lf 1990819)) (node (lf 3490077) (lf 8560118009296671146032) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074084997) (lf 3441009) (lf 9076897092324469669996) (lf 11074084997)) (node (lf 828759099600830600) (lf 94568469331996) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1026932878448541828) (lf 1130531059214909452) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9298240007368016167084) (lf 8707754990291166740488) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 95118293049483) (lf 89620667334684) (lf 95118293049483) (lf 95118293049483)) (node (lf 35737416622125) (lf 13422461000) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040681671) (lf 1062934734277804054) (lf 16040681671) (lf 16040681671)) (node (lf 139104664576181) (lf 1153011674090078222) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10256777027746147745798) (lf 963877534855512118) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 93696104730989123407855654) (lf 9372026947921477763116) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728715) (lf 1130511270958104632) (lf 1728715) (lf 1728715)) (node (lf 141304358953151) (lf 7305703376888051138596) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 6509797401) (lf 95663149137936) (lf 6509797401) (lf 6509797401)) (node (lf 4094074925) (lf 9298167925027583557696) (lf 4094074925) (lf 4094074925)) (node (lf 16443613413) (lf 140754334629998) (lf 16443613413) (lf 16443613413)) (node (lf 3391789) (lf 9002902917461288992816) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4764852231) (lf 3473789) (lf 4764852231) (lf 4764852231)) (node (lf 26941055131685) (lf 8264952078723155656732) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729259987013) (lf 747682759824424974) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943791) (lf 8559928838321111941132) (lf 16040943791) (lf 16040943791))) (node (node (lf 9961448974183116652550) (lf 688195) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 106114751783085) (lf 17046683732) (lf 106114751783085) (lf 106114751783085)) (node (lf 7852433477) (lf 1130531060825522212) (lf 7852433477) (lf 7852433477)) (node (lf 135805995245751) (lf 9002839848374808018958) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1253401) (lf 1135019267223158860) (lf 1253401) (lf 1253401)) (node (lf 9076626847213796245654) (lf 7896026217641687826484) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16980353229) (lf 1130512371275055172) (lf 16980353229) (lf 16980353229)) (node (lf 141303419248833) (lf 8560181053094384680996) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1351717) (lf 1135007169977434128) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 1135030259721961556) (lf 1564735) (lf 1564735)) (node (lf 6912794663) (lf 7231763262812585050120) (lf 6912794663) (lf 6912794663)) (node (lf 3359035) (lf 7305793459875714990136) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 9002902928456405270596) (lf 77978150488493595035746308)) (node (lf 11745419399) (lf 139646433132560) (lf 11745419399) (lf 11745419399)) (node (lf 141300197728441) (lf 1130512367248523272) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638241481) (lf 6789149491433807593480) (lf 15638241481) (lf 15638241481))) (node (node (lf 9740205138888510980100) (lf 105564055535632) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130303739076749) (lf 117659421818926) (lf 130303739076749) (lf 130303739076749)) (node (lf 7181279307) (lf 738675560972320788) (lf 7181279307) (lf 7181279307)) (node (lf 16175194289) (lf 7231952416195958210572) (lf 16175194289) (lf 16175194289))) (node (node (lf 10134659219) (lf 918841537910636588) (lf 10134659219) (lf 10134659219)) (node (lf 31339638579221) (lf 7527082324569524437036) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798001593970114710) (lf 1062940781927301158) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693418338862825528) (lf 6493992585651732906004) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 84122774184073) (lf 11543085072) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416622745) (lf 7379562420672666271798) (lf 12416622745) (lf 12416622745)) (node (lf 1925349) (lf 1130537660177088582) (lf 1925349) (lf 1925349)) (node (lf 3293449) (lf 1153029267886997542) (lf 3293449) (lf 3293449)))) (node (node (node (lf 872488965) (lf 3391851) (lf 9076861042636729712710) (lf 872488965)) (node (lf 15637880999) (lf 7527046284777389129752) (lf 15637880999) (lf 15637880999)) (node (lf 46734412161093) (lf 738675560435449868) (lf 46734412161093) (lf 46734412161093)) (node (lf 132507057873069) (lf 8707691939896383438856) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13624254603) (lf 1134996726496591896) (lf 13624254603) (lf 13624254603)) (node (lf 97318524477583) (lf 123157516910646) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906480269) (lf 738675561106538518) (lf 15906480269) (lf 15906480269)) (node (lf 16577880243) (lf 1153052355886694412) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516339626131) (lf 1008901984982138926) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424759972) (lf 900814489111822380) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 761931) (lf 1130531061630828592) (lf 761931) (lf 761931)) (node (lf 9445872513900345131228) (lf 9002803823975835500566) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1286173) (lf 900814488306286608) (lf 1286173) (lf 1286173)) (node (lf 2056383) (lf 9371846814931498893376) (lf 2056383) (lf 2056383)) (node (lf 7852597349) (lf 1099008061853302892) (lf 7852597349) (lf 7852597349)) (node (lf 3195173) (lf 9076626843361478115376) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221601413) (lf 3252619) (lf 1153055660998295662) (lf 13221601413)) (node (lf 1044936280432230536) (lf 10469670940) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 12027736542807803314182) (lf 1071941932861472780) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9298240007367613317292) (lf 1153030365385375752) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 112710479093893) (lf 13087637548) (lf 112710479093893) (lf 112710479093893)) (node (lf 62126769446959) (lf 138551887888456) (lf 62126769446959) (lf 62126769446959)) (node (lf 1843405) (lf 1130538756467507222) (lf 1843405) (lf 1843405)) (node (lf 138554908754100) (lf 1153012773601722382) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 118207768879251) (lf 918841539252813888) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107859607) (lf 7896026214343152943150) (lf 101717107859607) (lf 101717107859607)) (node (lf 1663131) (lf 1130531062167699512) (lf 1663131) (lf 1663131)) (node (lf 9445881521099733975230) (lf 9002803831672416895012) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 4362280977) (lf 864790088797028368) (lf 4362280977) (lf 4362280977)) (node (lf 8389107757) (lf 1008916274136907848) (lf 8389107757) (lf 8389107757)) (node (lf 16443547813) (lf 140753998405750) (lf 16443547813) (lf 16443547813)) (node (lf 3457327) (lf 8781695110963702595632) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9597689991) (lf 3383707) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416805) (lf 95669054717996) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259986953) (lf 882790748645785614) (lf 57729259986953) (lf 57729259986953)) (node (lf 9372026984762366017710) (lf 8707529812508821061644) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1215997189231337478) (lf 15033720928) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 132504104607919) (lf 139652339056726) (lf 132504104607919) (lf 132504104607919)) (node (lf 1761367) (lf 1130534359360454692) (lf 1761367) (lf 1761367)) (node (lf 1144050111280365782) (lf 8707745986390446866446) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1677910025) (lf 1135030262339436640) (lf 1677910025) (lf 1677910025)) (node (lf 35737953558581) (lf 864790090139303988) (lf 35737953558581) (lf 35737953558581)) (node (lf 8523620447) (lf 1130533261996294212) (lf 8523620447) (lf 8523620447)) (node (lf 1157564758318907584) (lf 1153030367264423972) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 10773348923200854310916) (lf 1008911876090232848) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4228309039) (lf 129752774959212) (lf 4228309039) (lf 4228309039)) (node (lf 15638257831) (lf 9002650693891923230728) (lf 15638257831) (lf 15638257831)) (node (lf 3350935) (lf 9076680890955053170744) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 1153049061109858372) (lf 1335429)) (node (lf 100617059360903) (lf 1135039055815114768) (lf 100617059360903) (lf 100617059360903)) (node (lf 9445602264933595545776) (lf 1130533257969762312) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7449976939) (lf 1153012773199069192) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268778631) (lf 112163272884240) (lf 10268778631) (lf 10268778631)) (node (lf 8707709976289488486540) (lf 100067638165556) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1663115) (lf 828747553519894548) (lf 1663115) (lf 1663115)) (node (lf 141303419347121) (lf 9002839847275296391180) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 7748434236364146507923) (lf 1080958479508570156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325255864341) (lf 9297969755648862617644) (lf 64325255864341) (lf 64325255864341)) (node (lf 712777) (lf 1098969578946330662) (lf 712777) (lf 712777)) (node (lf 2072827) (lf 9002803822876323872788) (lf 2072827) (lf 2072827))) (node (node (lf 828746454143238280) (lf 12885426192) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516139) (lf 8265042165009354391606) (lf 516139) (lf 516139)) (node (lf 1925351) (lf 140754334302278) (lf 1925351) (lf 1925351)) (node (lf 3244301) (lf 9003074048749571244070) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409392645) (lf 3309933) (lf 1153055658313941062) (lf 1409392645)) (node (lf 15637815461) (lf 6715425574329711493144) (lf 15637815461) (lf 15637815461)) (node (lf 97926681079912863791333380) (lf 792718755963994124) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132507057823917) (lf 7305793433487435923464) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1155085) (lf 878296495806578716) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 109964048269376) (lf 131403384938639) (lf 131403384938639)) (node (lf 1663175) (lf 1130500273559961622) (lf 1663175) (lf 1663175)) (node (lf 7852679253) (lf 6124994650483552600078) (lf 7852679253) (lf 7852679253))) (node (node (lf 6641530511650192507012) (lf 98966985932852) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857885867424645268) (lf 918828887621337132) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1827037) (lf 1098975076504469552) (lf 1827037) (lf 1827037)) (node (lf 9335178535360133824700) (lf 9076861016248450646038) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 121506572181645) (lf 1080958476085461008) (lf 121506572181645) (lf 121506572181645)) (node (lf 1400987) (lf 8855355995265201438784) (lf 1400987) (lf 1400987)) (node (lf 7315693605) (lf 1108015258960576620) (lf 7315693605) (lf 7315693605)) (node (lf 3326245) (lf 8707746005082144538672) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7231862348606289805445) (lf 3449251) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3154468875) (lf 138548935098396) (lf 3154468875) (lf 3154468875)) (node (lf 13490512007) (lf 1107970729880502284) (lf 13490512007) (lf 13490512007)) (node (lf 13503521126143666995246) (lf 1153051256106614792) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 918820095354028164) (lf 12886237248) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 62125695672337) (lf 123158993305676) (lf 62125695672337) (lf 62125695672337)) (node (lf 1974497) (lf 792723704772952100) (lf 1974497) (lf 1974497)) (node (lf 2023543) (lf 8781442890692871716878) (lf 2023543) (lf 2023543))) (node (node (lf 118209782145171) (lf 963880284506996808) (lf 118209782145171) (lf 118209782145171)) (node (lf 135801968418983) (lf 7379562416274619760686) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389402717) (lf 1130534360702631992) (lf 8389402717) (lf 8389402717)) (node (lf 141304359002337) (lf 9002839860469435924516) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1297071878934036496) (lf 1008905279020367888) (lf 1297071878934036496) (lf 1297071878934036496)) (node (lf 12953559197) (lf 9298167929425630068808) (lf 12953559197) (lf 12953559197)) (node (lf 7449944167) (lf 6789032397843495747592) (lf 7449944167) (lf 7449944167)) (node (lf 3309873) (lf 9003074054247129382960) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10134610055) (lf 3539327) (lf 10134610055) (lf 10134610055)) (node (lf 90671650296583557193433100) (lf 112161729380396) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7047028745) (lf 1044920335231418382) (lf 7047028745) (lf 7047028745)) (node (lf 62129856913457) (lf 7305649320498383061004) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9346855575561) (lf 16912769148) (lf 9346855575561) (lf 9346855575561)) (node (lf 16174817457) (lf 138554572243056) (lf 16174817457) (lf 16174817457)) (node (lf 65426780905495) (lf 1130538757407031332) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144050110474928310) (lf 8560181040999756775438) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1677910025) (lf 774702701744422928) (lf 1677910025) (lf 1677910025)) (node (lf 3825655833) (lf 9298023803242437673012) (lf 3825655833) (lf 3825655833)) (node (lf 17114603743) (lf 1130537660042870852) (lf 17114603743) (lf 17114603743)) (node (lf 3195139) (lf 1153052357497307172) (lf 3195139) (lf 3195139))) (node (node (lf 15369347237) (lf 918844280247222288) (lf 15369347237) (lf 15369347237)) (node (lf 12953575599) (lf 698140414741495816) (lf 12953575599) (lf 12953575599)) (node (lf 16577781959) (lf 8707529810309797806088) (lf 16577781959) (lf 16577781959)) (node (lf 3473729) (lf 9003056044246666379320) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335431) (lf 3162467) (lf 1153051260133146692) (lf 1335431)) (node (lf 11879637157) (lf 95667712540696) (lf 11879637157) (lf 11879637157)) (node (lf 1153027620096901296) (lf 1130537656016338952) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16040943787) (lf 8560081958509419560968) (lf 16040943787) (lf 16040943787))) (node (node (lf 110511187370117) (lf 139648916504592) (lf 110511187370117) (lf 110511187370117)) (node (lf 26941189349415) (lf 123157382692916) (lf 26941189349415) (lf 26941189349415)) (node (lf 12249124504285601153036) (lf 891797948303196180) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175145137) (lf 9002893890470824935436) (lf 16175145137) (lf 16175145137))) (node (node (lf 46731190509587) (lf 1144008874291871788) (lf 46731190509587) (lf 46731190509587)) (node (lf 93091568025198314593222676) (lf 8264961094718503436332) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6510256153) (lf 140754334040102) (lf 6510256153) (lf 6510256153)) (node (lf 2072701) (lf 9003074038853966594068) (lf 2072701) (lf 2072701))) (node (node (lf 101165338640520) (lf 14362001424) (lf 101165338640520) (lf 101165338640520)) (node (lf 1564861) (lf 8265105215404137693238) (lf 1564861) (lf 1564861)) (node (lf 1990891) (lf 1130534363923857512) (lf 1990891) (lf 1990891)) (node (lf 3277079) (lf 9076897053841562697766) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630683653) (lf 3309935) (lf 1153055660595642472) (lf 4630683653)) (node (lf 12416589961) (lf 900803493995544600) (lf 12416589961) (lf 12416589961)) (node (lf 1026932878649893058) (lf 1130511268005314572) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 139104127590605) (lf 9002893888271801679880) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 42334217805837) (lf 878307490923020316) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959783715651726) (lf 123158187999296) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1958087) (lf 891797948437413910) (lf 1958087) (lf 1958087)) (node (lf 8389566517) (lf 6493992582353198022670) (lf 8389566517) (lf 8389566517))) (node (node (lf 810733704834072708) (lf 1144013272338382900) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 65424767508519) (lf 1008900880974118956) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827027) (lf 1130538758212337712) (lf 1827027) (lf 1827027)) (node (lf 14093884496544902398014) (lf 7231871364596804927524) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 990895282651873420) (lf 819750793317302288) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548349) (lf 1135012667535818816) (lf 1548349) (lf 1548349)) (node (lf 15906709733) (lf 1130537662861443182) (lf 15906709733) (lf 15906709733)) (node (lf 3260711) (lf 1153029268558086192) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2617319431) (lf 3375485) (lf 2617319431) (lf 2617319431)) (node (lf 11745452171) (lf 7527046286976412385308) (lf 11745452171) (lf 11745452171)) (node (lf 14430036103) (lf 698139315632504846) (lf 14430036103) (lf 14430036103)) (node (lf 17114734831) (lf 1153055654153191432) (lf 17114734831) (lf 17114734831))) (node (node (lf 918828892453707908) (lf 13422362691) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11216124826914795126800) (lf 14362001492) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 131956429390024) (lf 1130511269615927332) (lf 131956429390024) (lf 131956429390024)) (node (lf 7986667575) (lf 7231952417295469838350) (lf 7986667575) (lf 7986667575))) (node (node (lf 963870386017198226) (lf 1135017068199903304) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 135801968320663) (lf 900815588623450158) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389369933) (lf 1130538758749208632) (lf 8389369933) (lf 8389369933)) (node (lf 141304358772929) (lf 8707745998485074772004) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1351843) (lf 864791188308672528) (lf 1351843) (lf 1351843)) (node (lf 16980091061) (lf 1135019264605585484) (lf 16980091061) (lf 16980091061)) (node (lf 7449927751) (lf 6051171642093026263048) (lf 7449927751) (lf 7449927751)) (node (lf 3359031) (lf 1153052358302613552) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355901063) (lf 1597456) (lf 13355901063) (lf 13355901063)) (node (lf 90673421238059478307602444) (lf 131952938975276) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15638012103) (lf 1130534357884059662) (lf 15638012103) (lf 15638012103)) (node (lf 1657386792662138928) (lf 1153012773467504652) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 26939175854089) (lf 810742501865848876) (lf 26939175854089) (lf 26939175854089)) (node (lf 12282405043) (lf 6715398563727063498796) (lf 12282405043) (lf 12282405043)) (node (lf 135804653068487) (lf 1130500274633703462) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986913337) (lf 9076842997451894620174) (lf 7986913337) (lf 7986913337))) (node (node (lf 204821) (lf 10469212176) (lf 204821) (lf 204821)) (node (lf 11511056563710617616408) (lf 7896125296833490157620) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1843297) (lf 140754334285892) (lf 1843297) (lf 1843297)) (node (lf 3416479) (lf 7305703377987562766374) (lf 3416479) (lf 3416479))) (node (node (lf 8412526040113556504708) (lf 112155823800336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325167) (lf 1130494775062216712) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 6493992579054663139336) (lf 1908841) (lf 1908841)) (node (lf 3195205) (lf 1153051259327840312) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 90117) (lf 3211591) (lf 1153056756886061112) (lf 90117)) (node (lf 10847144907794593103878) (lf 123151745450000) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 11806208975238779568176) (lf 882790748243132424) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16175145191) (lf 9002749773083725561864) (lf 16175145191) (lf 16175145191))) (node (node (lf 40133852274697) (lf 107214061027344) (lf 40133852274697) (lf 40133852274697)) (node (lf 130304007577765) (lf 109962840309806) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595131529) (lf 140747891392526) (lf 128106595131529) (lf 128106595131529)) (node (lf 141303419363561) (lf 9002803818478277361676) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3288473609) (lf 900814494413422636) (lf 3288473609) (lf 3288473609)) (node (lf 8929043885775664726162) (lf 8855220876281263800364) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108007568553951382) (lf 1130512369261789222) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7852597305) (lf 9076897040647423164430) (lf 7852597305) (lf 7852597305))) (node (node (lf 204809) (lf 918820090991050768) (lf 204809) (lf 204809)) (node (lf 12416639129) (lf 9298167918430513791028) (lf 12416639129) (lf 12416639129)) (node (lf 876645) (lf 1071965573368102982) (lf 876645) (lf 876645)) (node (lf 3178761) (lf 1153022670817132582) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335443) (lf 3211625) (lf 9003056051943247773766) (lf 1335443)) (node (lf 11879637129) (lf 123155503644696) (lf 11879637129) (lf 11879637129)) (node (lf 1663171) (lf 698136016963354636) (lf 1663171) (lf 1663171)) (node (lf 62129722466349) (lf 1153018270757289992) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1006739467) (lf 810737553325326360) (lf 1006739467) (lf 1006739467)) (node (lf 61026049777679) (lf 112162400469046) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906480325) (lf 1071941933398343700) (lf 15906480325) (lf 15906480325)) (node (lf 16443662547) (lf 9003074034455920082956) (lf 16443662547) (lf 16443662547))) (node (node (lf 83418980732527781374738436) (lf 918829992434565166) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702591025301) (lf 8855301941074556616748) (lf 134702591025301) (lf 134702591025301)) (node (lf 598041) (lf 891809493645049904) (lf 598041) (lf 598041)) (node (lf 114852565098911132447113276) (lf 6494001593950499291158) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1286299) (lf 783720896249823248) (lf 1286299) (lf 1286299)) (node (lf 1564851) (lf 8265042170506912530496) (lf 1564851) (lf 1564851)) (node (lf 8929278100447367282850) (lf 140754334580840) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211553) (lf 8707691961886615994416) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221568645) (lf 3457393) (lf 1153055660864077932) (lf 13221568645)) (node (lf 1044936280432230564) (lf 105563585773596) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1630279) (lf 1062926485121359884) (lf 1630279) (lf 1630279)) (node (lf 8855504637150434525356) (lf 8781541966586139164680) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112710479093899) (lf 1080953531236483100) (lf 112710479093899) (lf 112710479093899)) (node (lf 26941189365777) (lf 117661166649416) (lf 26941189365777) (lf 26941189365777)) (node (lf 16040648847) (lf 1130534358420930582) (lf 16040648847) (lf 16040648847)) (node (lf 139104664461493) (lf 6789149494732342476814) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 84023517546404981246148614) (lf 1144021519950659638) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855638) (lf 810743596075876398) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056403) (lf 891813891691561016) (lf 2056403) (lf 2056403)) (node (lf 141304358887647) (lf 8560081973902582349860) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 4362313745) (lf 1008901980485435408) (lf 4362313745) (lf 4362313745)) (node (lf 4094074909) (lf 9298239982621621616704) (lf 4094074909) (lf 4094074909)) (node (lf 15906676933) (lf 1130538762775740532) (lf 15906676933) (lf 15906676933)) (node (lf 3440941) (lf 9076689893756261417008) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2617434119) (lf 3506557) (lf 2617434119) (lf 2617434119)) (node (lf 26941055131661) (lf 900805693018800156) (lf 26941055131661) (lf 26941055131661)) (node (lf 40136939708425) (lf 1130494775464869902) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114718439) (lf 8707502790911056789516) (lf 17114718439) (lf 17114718439))) (node (node (lf 1215980696489771014) (lf 1597524) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 132503030849709) (lf 123159664394326) (lf 132503030849709) (lf 132503030849709)) (node (lf 5704818709) (lf 1062939682415673380) (lf 5704818709) (lf 5704818709)) (node (lf 140204310323415) (lf 9076626824669780443150) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1677910037) (lf 123158389325908) (lf 1677910037) (lf 1677910037)) (node (lf 9076653869361651826838) (lf 8264961099116549947444) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832738461) (lf 1044942876092203076) (lf 14832738461) (lf 14832738461)) (node (lf 1157564759124345056) (lf 8707755005684329529380) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 29140078338053) (lf 900825483422728208) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362592311) (lf 1135039055815114836) (lf 4362592311) (lf 4362592311)) (node (lf 16040927463) (lf 7305550239107557474312) (lf 16040927463) (lf 16040927463)) (node (lf 3391803) (lf 8560172056890246201400) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 1153030369411907652) (lf 1106053)) (node (lf 15503581351) (lf 1080981565829988368) (lf 15503581351) (lf 15503581351)) (node (lf 141300197728433) (lf 1044920334828765192) (lf 141300197728433) (lf 141300197728433)) (node (lf 16175145161) (lf 7231871349203642138632) (lf 16175145161) (lf 16175145161))) (node (node (lf 9740205143286557491204) (lf 107215269134352) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 6936768500368374268044) (lf 123156980039726) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1679563) (lf 747682760227078164) (lf 1679563) (lf 1679563)) (node (lf 141303419347177) (lf 7305739392490930634764) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12013707411) (lf 94568939421740) (lf 12013707411) (lf 12013707411)) (node (lf 29140480991253) (lf 810742496564248620) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510272597) (lf 1130533259983028262) (lf 6510272597) (lf 6510272597)) (node (lf 1024123) (lf 8707601874500905631764) (lf 1024123) (lf 1024123))) (node (node (lf 101715094462613) (lf 11677319184) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526425) (lf 864791189650931766) (lf 12953526425) (lf 12953526425)) (node (lf 1990885) (lf 1107994370387132486) (lf 1990885) (lf 1990885)) (node (lf 3326217) (lf 8560181054193896308774) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409359877) (lf 3178861) (lf 1153051260267364422) (lf 1409359877)) (node (lf 15637733513) (lf 8264916047727113371672) (lf 15637733513) (lf 15637733513)) (node (lf 42336097181701) (lf 1130493675819008012) (lf 42336097181701) (lf 42336097181701)) (node (lf 139104127639757) (lf 8781478916191355863048) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11476787339) (lf 10940022812) (lf 11476787339) (lf 11476787339)) (node (lf 96218744414351) (lf 131953610063926) (lf 96218744414351) (lf 96218744414351)) (node (lf 121509793800333) (lf 747682760361295894) (lf 121509793800333) (lf 121509793800333)) (node (lf 16309182643) (lf 9076897039547911536652) (lf 16309182643) (lf 16309182643))) (node (node (lf 86321931657349) (lf 1080971124630487086) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857885867424759956) (lf 7896107278036934131756) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 761883) (lf 1062946279485440048) (lf 761883) (lf 761883)) (node (lf 9445872513900345131196) (lf 9076590800270807924758) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1946329101) (lf 918828887084204048) (lf 1946329101) (lf 1946329101)) (node (lf 1466539) (lf 918839882737614912) (lf 1466539) (lf 1466539)) (node (lf 7047258181) (lf 1130537662727225452) (lf 7047258181) (lf 7047258181)) (node (lf 3227941) (lf 1153022671488221232) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074183301) (lf 3375481) (lf 1153056760509939822) (lf 11074183301)) (node (lf 1044936280432214152) (lf 117658213859356) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 98531217821732469624815622) (lf 1130534357749841932) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1957999) (lf 9003056017858387312648) (lf 1957999) (lf 1957999))) (node (node (lf 112711552835717) (lf 11678277678) (lf 112711552835717) (lf 112711552835717)) (node (lf 62125695688721) (lf 139651399532616) (lf 62125695688721) (lf 62125695688721)) (node (lf 1974477) (lf 140754333909014) (lf 1974477) (lf 1974477)) (node (lf 134706416615604) (lf 6789194530728616263694) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 100615582834823) (lf 107215269298240) (lf 100615582834823) (lf 100615582834823)) (node (lf 135802102669479) (lf 8264961095818015064110) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956932425629850) (lf 1062950677531951160) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445881521099197104318) (lf 9076590807967389319204) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 6509764625) (lf 900818886352863248) (lf 6509764625) (lf 6509764625)) (node (lf 8389107741) (lf 1135017065582329928) (lf 8389107741) (lf 8389107741)) (node (lf 15369543845) (lf 140754334695542) (lf 15369543845) (lf 15369543845)) (node (lf 3178801) (lf 9003056039848619868208) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10134560903) (lf 3408255) (lf 10134560903) (lf 10134560903)) (node (lf 33538393350157) (lf 98967589650476) (lf 33538393350157) (lf 33538393350157)) (node (lf 7047028805) (lf 1130511268139532302) (lf 7047028805) (lf 7047028805)) (node (lf 1974385) (lf 9002677717688710758412) (lf 1974385) (lf 1974385))) (node (node (lf 11745222795) (lf 15033172035) (lf 11745222795) (lf 11745222795)) (node (lf 12953460909) (lf 131956428636256) (lf 12953460909) (lf 12953460909)) (node (lf 7986667591) (lf 1098968479434702884) (lf 7986667591) (lf 7986667591)) (node (lf 1144050111280365750) (lf 8781532962685419290638) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 3825410071) (lf 1135039058432458864) (lf 3825410071) (lf 3825410071)) (node (lf 31339772813337) (lf 7896071253637961613364) (lf 31339772813337) (lf 31339772813337)) (node (lf 8523604055) (lf 1071964473856475204) (lf 8523604055) (lf 8523604055)) (node (lf 1157563658807279808) (lf 9003074047650059616292) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 10773348927598900822020) (lf 1080969471201902608) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8523341879) (lf 698134917183275016) (lf 8523341879) (lf 8523341879)) (node (lf 16577847527) (lf 1152999579059339272) (lf 16577847527) (lf 16577847527)) (node (lf 3375425) (lf 1153029269094957112) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597573) (lf 3211609) (lf 8781713136357328388164) (lf 1597573)) (node (lf 127005875364007) (lf 1144046255204073488) (lf 127005875364007) (lf 127005875364007)) (node (lf 1153027620231151800) (lf 1071941932593037320) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 109412288176133265261412394) (lf 6789194527430081380360) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 110511187370119) (lf 131952334995472) (lf 110511187370119) (lf 110511187370119)) (node (lf 8707709974640019669132) (lf 109963242962996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679437) (lf 1130504671472320532) (lf 1679437) (lf 1679437)) (node (lf 16175177905) (lf 1153022669072302092) (lf 16175177905) (lf 16175177905))) (node (node (lf 1220629) (lf 1080971124496269356) (lf 1220629) (lf 1220629)) (node (lf 64324987297813) (lf 9371756731943835041836) (lf 64324987297813) (lf 64324987297813)) (node (lf 712729) (lf 1130537658029604902) (lf 712729) (lf 712729)) (node (lf 2089211) (lf 8707691946493453205524) (lf 2089211) (lf 2089211))) (node (node (lf 84122707067016) (lf 13422362640) (lf 84122707067016) (lf 84122707067016)) (node (lf 417835) (lf 9371846809433940754486) (lf 417835) (lf 417835)) (node (lf 1990887) (lf 1062977065811017832) (lf 1990887) (lf 1990887)) (node (lf 3162383) (lf 9076861025044543668262) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483134469) (lf 3162479) (lf 9003074085033454960744) (lf 2483134469)) (node (lf 12416491657) (lf 7379508360984463310872) (lf 12416491657) (lf 12416491657)) (node (lf 97926681115941660810297348) (lf 828747552983023628) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 139104396091597) (lf 8560172030501967134728) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 24740957921293) (lf 783715955829489692) (lf 24740957921293) (lf 24740957921293)) (node (lf 7010555477762724118670) (lf 112163071557696) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1958091) (lf 1130504671606538262) (lf 1958091) (lf 1958091)) (node (lf 7852679221) (lf 6789077437138304417806) (lf 7852679221) (lf 7852679221))) (node (node (lf 702645114753925252) (lf 1008905283517022260) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1499191) (lf 8265060173910305767468) (lf 1499191) (lf 1499191)) (node (lf 1810643) (lf 1130537658700693552) (lf 1810643) (lf 1810643)) (node (lf 2089087) (lf 1153052356557783062) (lf 2089087) (lf 2089087))) (node (node (lf 846763051944411276) (lf 1135001672419213328) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 2056363) (lf 9298077853035035983936) (lf 2056363) (lf 2056363)) (node (lf 7852564549) (lf 1130538762238869612) (lf 7852564549) (lf 7852564549)) (node (lf 3162407) (lf 8781532981377116962864) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3539321) (lf 1105927) (lf 1105927)) (node (lf 11745468587) (lf 139648446742556) (lf 11745468587) (lf 11745468587)) (node (lf 127008023060679) (lf 1130538755796418572) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175194347) (lf 9003083039456151584776) (lf 16175194347) (lf 16175194347))) (node (node (lf 918828891447050372) (lf 13087801408) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 62126769446929) (lf 131955086458956) (lf 62126769446929) (lf 62126769446929)) (node (lf 15101173961) (lf 828752501791981604) (lf 15101173961) (lf 15101173961)) (node (lf 7986896951) (lf 9002803819577788989454) (lf 7986896951) (lf 7986896951))) (node (node (lf 118209782145159) (lf 1008916278633300040) (lf 118209782145159) (lf 118209782145159)) (node (lf 135801968418967) (lf 7896071250339426730030) (lf 135801968418967) (lf 135801968418967)) (node (lf 6241820749) (lf 1098979474550980664) (lf 6241820749) (lf 6241820749)) (node (lf 141304359002305) (lf 9076626836764408348708) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1297089473536032792) (lf 1080962874132037648) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 16980123837) (lf 9371954905720602493000) (lf 16980123837) (lf 16980123837)) (node (lf 7047274567) (lf 8707493781512778776584) (lf 7047274567) (lf 7047274567)) (node (lf 3375413) (lf 9076861030542101807152) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11208351879) (lf 89620398407696) (lf 11208351879) (lf 11208351879)) (node (lf 90673421238059478307651620) (lf 11543412780) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13490512069) (lf 1130531059349127182) (lf 13490512069) (lf 13490512069)) (node (lf 62129722695729) (lf 9002749775282748817420) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1140973581) (lf 17046986878) (lf 1140973581) (lf 1140973581)) (node (lf 1080969475564880044) (lf 139654083887216) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 135804116164807) (lf 140748495478820) (lf 135804116164807) (lf 135804116164807)) (node (lf 9372058511608756486326) (lf 9002902898769591320590) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 3825410071) (lf 819738698689216528) (lf 3825410071) (lf 3825410071)) (node (lf 4362543157) (lf 900818887158333492) (lf 4362543157) (lf 4362543157)) (node (lf 1827031) (lf 1107993270875504708) (lf 1827031) (lf 1827031)) (node (lf 3219847) (lf 1153055656032239652) (lf 3219847) (lf 3219847))) (node (node (lf 12148056197) (lf 109956800512016) (lf 12148056197) (lf 12148056197)) (node (lf 17114341567) (lf 738675560167014408) (lf 17114341567) (lf 17114341567)) (node (lf 16577781927) (lf 6124994647185017716744) (lf 16577781927) (lf 16577781927)) (node (lf 3522881) (lf 9076843020541638803512) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597575) (lf 3195235) (lf 1153052359644790852) (lf 1597575)) (node (lf 12416508069) (lf 105563317338136) (lf 12416508069) (lf 12416508069)) (node (lf 565315) (lf 1107970729612066824) (lf 565315) (lf 565315)) (node (lf 9224444023324234301610) (lf 8707655911099364409352) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13490004101) (lf 734172511369134104) (lf 13490004101) (lf 13490004101)) (node (lf 26941189316623) (lf 131953475846196) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249124504285601103884) (lf 1130512368053829652) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 17248952497) (lf 8560181039900245147660) (lf 17248952497) (lf 17248952497))) (node (node (lf 29139004497941) (lf 810743601377476654) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973740181) (lf 9297978762848117375020) (lf 101716973740181) (lf 101716973740181)) (node (lf 696393) (lf 828759098861748272) (lf 696393) (lf 696393)) (node (lf 14020088513050675347548) (lf 9076861015148939018260) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 101165338624136) (lf 15033171984) (lf 101165338624136) (lf 101165338624136)) (node (lf 1548467) (lf 8855401025763917086774) (lf 1548467) (lf 1548467)) (node (lf 1925315) (lf 1099005862830047336) (lf 1925315) (lf 1925315)) (node (lf 3375389) (lf 1153055656166457382) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630814725) (lf 3342703) (lf 9003083094431732973676) (lf 4630814725)) (node (lf 15637881009) (lf 8265042148516679974936) (lf 15637881009) (lf 15637881009)) (node (lf 918844288368394372) (lf 891797947766325260) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 139104127590573) (lf 9076680864566774104072) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 80999653353768227677749252) (lf 900809546141335580) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8781505959783715618958) (lf 131954281152576) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1630351) (lf 1130512368188047382) (lf 1630351) (lf 1630351)) (node (lf 7852564533) (lf 6789140487533087719438) (lf 7852564533) (lf 7852564533))) (node (node (lf 810733705035423876) (lf 900819991971561526) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 65424767508503) (lf 1080958476085788716) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827019) (lf 140749300785200) (lf 1827019) (lf 1827019)) (node (lf 14093884496544365527102) (lf 1153012775078117412) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8117414155484147122316) (lf 864786790262095888) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362575925) (lf 1144019866924777536) (lf 4362575925) (lf 4362575925)) (node (lf 16443580645) (lf 1108016360619688046) (lf 16443580645) (lf 16443580645)) (node (lf 3309863) (lf 8560181059691454447664) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764803079) (lf 3391869) (lf 4764803079) (lf 4764803079)) (node (lf 15772016811) (lf 9371720694350722990108) (lf 15772016811) (lf 15772016811)) (node (lf 8486466154191170060422) (lf 1130485979371716622) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 140203907735727) (lf 1153056753664835592) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1171471) (lf 13423370312) (lf 1171471) (lf 1171471)) (node (lf 11216124835161333678096) (lf 15033172052) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16309215443) (lf 891802896575283236) (lf 16309215443) (lf 16309215443)) (node (lf 69826975031351) (lf 7305739393590442262542) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7896026202252887867526) (lf 1144024267454660680) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7010591510958326464662) (lf 8855401021365870575662) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369885) (lf 140749837656120) (lf 8389369885) (lf 8389369885)) (node (lf 141304224686305) (lf 8781532974780047196196) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1368227) (lf 918834384642424848) (lf 1368227) (lf 1368227)) (node (lf 12684992669) (lf 1144026463994544204) (lf 12684992669) (lf 12684992669)) (node (lf 7449927719) (lf 6124958618387998687240) (lf 7449927719) (lf 7449927719)) (node (lf 3408183) (lf 9076897059339120836656) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13356032135) (lf 94568939094032) (lf 13356032135) (lf 13356032135)) (node (lf 97318390292621) (lf 138550008840236) (lf 97318390292621) (lf 97318390292621)) (node (lf 13490512009) (lf 1098963530759962638) (lf 13490512009) (lf 13490512009)) (node (lf 1657386792527921200) (lf 6789194529629104635916) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 3288473615) (lf 810742495423397932) (lf 3288473615) (lf 3288473615)) (node (lf 12148170899) (lf 7084333445201925619756) (lf 12148170899) (lf 12148170899)) (node (lf 122609976533143) (lf 1130504672680280102) (lf 122609976533143) (lf 122609976533143)) (node (lf 974953) (lf 9003074035555431710734) (lf 974953) (lf 974953))) (node (node (lf 31337759285257) (lf 774704900767711248) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288719541) (lf 8855355988668131672116) (lf 106115288719541) (lf 106115288719541)) (node (lf 17248821471) (lf 1044943975603830854) (lf 17248821471) (lf 17248821471)) (node (lf 3449251) (lf 8707655927592038826022) (lf 3449251) (lf 3449251))) (node (node (lf 1368103) (lf 1008918473160097808) (lf 1368103) (lf 1368103)) (node (lf 1144019871287656622) (lf 792718755695558664) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7584161893) (lf 6789140484234552836104) (lf 7584161893) (lf 7584161893)) (node (lf 3227973) (lf 9003083065844430651448) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 8560181070686570725444) (lf 155653)) (node (lf 10847144912192639614982) (lf 131948912214032) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 141300197744825) (lf 1130511267736879112) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638257865) (lf 1153011673687425032) (lf 15638257865) (lf 15638257865))) (node (node (lf 9739988966106397196292) (lf 98966985670672) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 103915728511117) (lf 112161863598126) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638012041) (lf 140754333843470) (lf 15638012041) (lf 15638012041)) (node (lf 16175194345) (lf 9076590794773249785868) (lf 16175194345) (lf 16175194345))) (node (node (lf 1204243) (lf 900827139401121836) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 7084360466799689891884) (lf 1482805) (lf 1482805)) (node (lf 1108003719927611542) (lf 1044926383417786406) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 958521) (lf 1153055654555844622) (lf 958521) (lf 958521))) (node (node (lf 466969) (lf 1008892084880637968) (lf 466969) (lf 466969)) (node (lf 12953526453) (lf 9298239976024551850036) (lf 12953526453) (lf 12953526453)) (node (lf 106994141370981130044981282) (lf 1130534361642156102) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211529) (lf 7305793449980110340134) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 1153049061244076102) (lf 7158066364012550996100)) (node (lf 15637815463) (lf 131951596797976) (lf 15637815463) (lf 15637815463)) (node (lf 1728707) (lf 698139315498287116) (lf 1728707) (lf 1728707)) (node (lf 68726792233005) (lf 7231952413996934955016) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9597722763) (lf 900809545872900120) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169894) (lf 12214501430) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13758931085) (lf 1098963531162615828) (lf 13758931085) (lf 13758931085)) (node (lf 16443662515) (lf 9076861010750892507148) (lf 16443662515) (lf 16443662515))) (node (node (lf 86321931657363) (lf 918841538044854318) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702322458773) (lf 9298023798844391161900) (lf 134702322458773) (lf 134702322458773)) (node (lf 12691792315561036808216) (lf 1130512369932877872) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 141304224719085) (lf 7305658333195195957270) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1269907) (lf 810742494416699408) (lf 1269907) (lf 1269907)) (node (lf 1564843) (lf 8855337980866691924032) (lf 1564843) (lf 1564843)) (node (lf 1876069) (lf 1071986464089030764) (lf 1876069) (lf 1876069)) (node (lf 3244321) (lf 8781478938181588418608) (lf 3244321) (lf 3244321)))) (node (node (node (lf 10000375941) (lf 3482023) (lf 1153056760375722092) (lf 10000375941)) (node (lf 1044931881714614408) (lf 109961632350236) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 12027736550504451858498) (lf 1062934733606715404) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 9298240007368015970476) (lf 9002902895471056437256) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 112711552835723) (lf 1134996726765027356) (lf 112711552835723) (lf 112711552835723)) (node (lf 62125695688749) (lf 123158724870216) (lf 62125695688749) (lf 62125695688749)) (node (lf 1071978770662473870) (lf 1098963531296833558) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 138554908754148) (lf 7231871352502177021966) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10256777044238889312262) (lf 900827140743299136) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 135802102669491) (lf 7084369475098456277038) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728667) (lf 1130512370469748792) (lf 1728667) (lf 1728667)) (node (lf 141304358887615) (lf 8707655926492527198244) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 6509797393) (lf 1080959575597105168) (lf 6509797393) (lf 6509797393)) (node (lf 8389107765) (lf 9372081002112122585152) (lf 8389107765) (lf 8389107765)) (node (lf 15906676901) (lf 140753864188020) (lf 15906676901) (lf 15906676901)) (node (lf 3457325) (lf 1153030368069730352) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4764917767) (lf 3539325) (lf 4764917767) (lf 4764917767)) (node (lf 59926403964965) (lf 8265060165114212745244) (lf 59926403964965) (lf 59926403964965)) (node (lf 7047028807) (lf 792718756098211854) (lf 7047028807) (lf 7047028807)) (node (lf 16040911023) (lf 9076437672385918910476) (lf 16040911023) (lf 16040911023))) (node (node (lf 9961448974183116652550) (lf 14362632278) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12953460911) (lf 131955757547606) (lf 12953460911) (lf 12953460911)) (node (lf 7852433429) (lf 1130533259848810532) (lf 7852433429) (lf 7852433429)) (node (lf 140204310192311) (lf 1153022669206519822) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 13745439023113) (lf 138549404860500) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 7379562419573154644020) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353181) (lf 1130531062973005892) (lf 16980353181) (lf 16980353181)) (node (lf 1157564759124345024) (lf 9002902910864219226148) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 10773132750418740527108) (lf 918839882200645648) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4362592303) (lf 9371954913417183887446) (lf 4362592303) (lf 4362592303)) (node (lf 16577798375) (lf 8707502788712033533960) (lf 16577798375) (lf 16577798375)) (node (lf 3473723) (lf 8781532985775163473976) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138821) (lf 3391821) (lf 8707908145663846449220) (lf 1138821)) (node (lf 12282290311) (lf 1080987063388209168) (lf 12282290311) (lf 12282290311)) (node (lf 141300197695665) (lf 1130531058946473992) (lf 141300197695665) (lf 141300197695665)) (node (lf 1080992019110461640) (lf 7305658325498614562824) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9740205143287027277830) (lf 109962102112272) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8707709976289488486564) (lf 131953073193006) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13758980235) (lf 1130494775867523092) (lf 13758980235) (lf 13758980235)) (node (lf 16175177961) (lf 8560117989505461846028) (lf 16175177961) (lf 16175177961))) (node (node (lf 14161191059) (lf 1008900885470511148) (lf 14161191059) (lf 14161191059)) (node (lf 31339638464533) (lf 8264952087519248678956) (lf 31339638464533) (lf 31339638464533)) (node (lf 712789) (lf 1071947981182058534) (lf 712789) (lf 712789)) (node (lf 1040507) (lf 9002749779680795328532) (lf 1040507) (lf 1040507))) (node (node (lf 101715094462601) (lf 12080021520) (lf 101715094462601) (lf 101715094462601)) (node (lf 499755) (lf 8265006136212335362102) (lf 499755) (lf 499755)) (node (lf 1876163) (lf 1130538759688732742) (lf 1876163) (lf 1876163)) (node (lf 3178765) (lf 1153030367398641702) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483101701) (lf 3195245) (lf 1153052359779008582) (lf 2483101701)) (node (lf 12416589989) (lf 6715398552731947221016) (lf 12416589989) (lf 12416589989)) (node (lf 97926681115943860034904130) (lf 747682759690207244) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 139104127639725) (lf 9002839845076273135624) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13624270987) (lf 13087506460) (lf 13624270987) (lf 13624270987)) (node (lf 131403384971431) (lf 138550679928886) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886822541) (lf 1130494776001740822) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224480056519836713138) (lf 1153055654421626892) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99516339658901) (lf 819754099167117364) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002839869819446395028) (lf 8265042159511796252716) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778315) (lf 1071953478740197424) (lf 778315) (lf 778315)) (node (lf 9445872513900345000124) (lf 9002902903167637831702) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 85837127663780156267462668) (lf 94563637493776) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1466523) (lf 7896125303430559924288) (lf 1466523) (lf 1466523)) (node (lf 7047258149) (lf 1108015258624950299) (lf 7047258149) (lf 7047258149)) (node (lf 3260709) (lf 7305793455477668479024) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221666949) (lf 3408249) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 123155772080156) (lf 1400875) (lf 1400875)) (node (lf 12027736550504384708614) (lf 1098963530625744908) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 69826572574767) (lf 9003074032256896827400) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 112711552966797) (lf 12080930868) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737416605713) (lf 13690896460) (lf 35737416605713) (lf 35737416605713)) (node (lf 1843401) (lf 747687708499165220) (lf 1843401) (lf 1843401)) (node (lf 1135041812513980596) (lf 7231916388498450808846) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 118207768879239) (lf 1008913531800387648) (lf 118207768879239) (lf 118207768879239)) (node (lf 135802102669463) (lf 8855256906177794457646) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321749) (lf 1130533261190987832) (lf 6510321749) (lf 6510321749)) (node (lf 9408965512754617893054) (lf 1153018272636338212) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6510092313) (lf 918833285130780688) (lf 6510092313) (lf 6510092313)) (node (lf 12953559221) (lf 1144024264971288648) (lf 12953559221) (lf 12953559221)) (node (lf 9003074085041038983332) (lf 5239505895649074839560) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211569) (lf 9076843016143592292400) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11208302727) (lf 3441023) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416781) (lf 105564659515436) (lf 59926672416781) (lf 59926672416781)) (node (lf 4899512329) (lf 891797947900542990) (lf 4899512329) (lf 4899512329)) (node (lf 62129856946281) (lf 6493992581253686394892) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745222791) (lf 15033983072) (lf 11745222791) (lf 11745222791)) (node (lf 16174686381) (lf 138553498501216) (lf 16174686381) (lf 16174686381)) (node (lf 5839052823) (lf 1130537657895387172) (lf 5839052823) (lf 5839052823)) (node (lf 1144050111280234678) (lf 9002893891570336563214) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 204823) (lf 702645106632753168) (lf 204823) (lf 204823)) (node (lf 3825655861) (lf 8265006135112823734324) (lf 3825655861) (lf 3825655861)) (node (lf 15101321431) (lf 1130534361507938372) (lf 15101321431) (lf 15101321431)) (node (lf 3162371) (lf 9076861023945032040484) (lf 3162371) (lf 3162371))) (node (node (lf 12148121765) (lf 1135012667535654928) (lf 12148121765) (lf 12148121765)) (node (lf 8523341871) (lf 698136016694919176) (lf 8523341871) (lf 8523341871)) (node (lf 16040911047) (lf 6789068426640514777096) (lf 16040911047) (lf 16040911047)) (node (lf 3408193) (lf 8560181064089500958776) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 9003074065242245660740) (lf 1138823)) (node (lf 127005338427527) (lf 85772107743256) (lf 127005338427527) (lf 127005338427527)) (node (lf 1153027620231151792) (lf 1130534357481406472) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16040960235) (lf 7231916385199915925512) (lf 16040960235) (lf 16040960235))) (node (node (lf 13490004103) (lf 131954482479120) (lf 13490004103) (lf 13490004103)) (node (lf 8707709976289488437388) (lf 12080283700) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928551661581) (lf 882790749048438804) (lf 59928551661581) (lf 59928551661581)) (node (lf 17248952553) (lf 7305793435686459179020) (lf 17248952553) (lf 17248952553))) (node (node (lf 15944596496403) (lf 1135001675037114412) (lf 15944596496403) (lf 15944596496403)) (node (lf 93091568025198314593337380) (lf 7084369473998944649260) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510256201) (lf 1130538757541249062) (lf 6510256201) (lf 6510256201)) (node (lf 2056435) (lf 9002893894868871446548) (lf 2056435) (lf 2056435))) (node (node (lf 101165338640532) (lf 13690830864) (lf 101165338640532) (lf 101165338640532)) (node (lf 417819) (lf 9298077847537477845046) (lf 417819) (lf 417819)) (node (lf 1892547) (lf 1130533264412213352) (lf 1892547) (lf 1892547)) (node (lf 3244303) (lf 1153051258119880742) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630618117) (lf 3244399) (lf 9076861061328427384936) (lf 4630618117)) (node (lf 15637880997) (lf 7896026202248525037592) (lf 15637880997) (lf 15637880997)) (node (lf 97926681115943859833552900) (lf 1130504670935449612) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 139104396091565) (lf 8707745983091911983112) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 42333143965709) (lf 878297595318222876) (lf 42333143965709) (lf 42333143965709)) (node (lf 8781505959783715651750) (lf 12885590080) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1663119) (lf 882790749182656534) (lf 1663119) (lf 1663119)) (node (lf 68727329415253) (lf 9076473702282449567758) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 810733705035423890) (lf 1080962877555081268) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 31339772796951) (lf 9298077842039919706156) (lf 31339772796951) (lf 31339772796951)) (node (lf 2056413) (lf 1107982273275625499) (lf 2056413) (lf 2056413)) (node (lf 14093884496544902529118) (lf 9076897045045469675542) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 990878240020267148) (lf 1144008871808172048) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 2056347) (lf 1008911876090396736) (lf 2056347) (lf 2056347)) (node (lf 7852564517) (lf 140754334613612) (lf 7852564517) (lf 7852564517)) (node (lf 3211559) (lf 9002893910262034235440) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1006706695) (lf 3187075) (lf 1006706695) (lf 1006706695)) (node (lf 11611234443) (lf 6641602571436743295004) (lf 11611234443) (lf 11611234443)) (node (lf 118210990497927) (lf 140747891376140) (lf 118210990497927) (lf 118210990497927)) (node (lf 16175194343) (lf 1153052355618258952) (lf 16175194343) (lf 16175194343))) (node (node (lf 918828892453707914) (lf 13422362659) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 11215908654132681342992) (lf 138552156323916) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16175079629) (lf 1130504672546062372) (lf 16175079629) (lf 16175079629)) (node (lf 8523800663) (lf 9076590795872761413646) (lf 8523800663) (lf 8523800663))) (node (node (lf 819738705199775878) (lf 1080973872671359048) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015642742935) (lf 8265006131814288850990) (lf 105015642742935) (lf 105015642742935)) (node (lf 8389369941) (lf 1130537659237564472) (lf 8389369941) (lf 8389369941)) (node (lf 141304358904033) (lf 1153022670682914852) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 303139) (lf 1135006070465789968) (lf 303139) (lf 303139)) (node (lf 12685058221) (lf 963882476215369804) (lf 12685058221) (lf 12685058221)) (node (lf 7047274535) (lf 9002641686692668473352) (lf 7047274535) (lf 7047274535)) (node (lf 3391797) (lf 1153051258790969392) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355835527) (lf 89620666875920) (lf 13355835527) (lf 13355835527)) (node (lf 90673421184014633310388236) (lf 117659287601196) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 128106595147973) (lf 1062934733740933134) (lf 128106595147973) (lf 128106595147973)) (node (lf 13577312605488510992432) (lf 1153011673955860492) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 26939175854093) (lf 783720904101576748) (lf 26939175854093) (lf 26939175854093)) (node (lf 1466419) (lf 139654889193596) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 140754334023716) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986913385) (lf 1153030365788028942) (lf 7986913385) (lf 7986913385))) (node (node (lf 1677893641) (lf 963853888912556048) (lf 1677893641) (lf 1677893641)) (node (lf 3825639449) (lf 8265042163909842763828) (lf 3825639449) (lf 3825639449)) (node (lf 17114587351) (lf 1130538759554515012) (lf 17114587351) (lf 17114587351)) (node (lf 3227907) (lf 6789194543922755797030) (lf 3227907) (lf 3227907))) (node (node (lf 15369412773) (lf 1008916274136809488) (lf 15369412773) (lf 15369412773)) (node (lf 12819292335) (lf 1130493675550572552) (lf 12819292335) (lf 12819292335)) (node (lf 15503777959) (lf 7231799291609604079624) (lf 15503777959) (lf 15503777959)) (node (lf 3547567) (lf 9003074058645175894072) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204363) (lf 3309923) (lf 1153055658179723332) (lf 1204363)) (node (lf 11208532105) (lf 109961363914776) (lf 11208532105) (lf 11208532105)) (node (lf 581699) (lf 1130538755527983112) (lf 581699) (lf 581699)) (node (lf 1941613) (lf 8781442887394336833544) (lf 1941613) (lf 1941613))) (node (node (lf 13490135177) (lf 10939990040) (lf 13490135177) (lf 13490135177)) (node (lf 61026184060967) (lf 138550545711156) (lf 61026184060967) (lf 61026184060967)) (node (lf 13758980237) (lf 1044920335634071572) (lf 13758980237) (lf 13758980237)) (node (lf 1990771) (lf 8707754992490189996044) (lf 1990771) (lf 1990771))) (node (node (lf 46731190542357) (lf 819750800632234030) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702322573461) (lf 7527136367765052981292) (lf 134702322573461) (lf 134702322573461)) (node (lf 696345) (lf 1130504673351368752) (lf 696345) (lf 696345)) (node (lf 14020088513050675347516) (lf 6493992586751244533782) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1269787) (lf 16107044880) (lf 1269787) (lf 1269787)) (node (lf 1548459) (lf 9371909859828724056118) (lf 1548459) (lf 1548459)) (node (lf 1925283) (lf 1130537662458789992) (lf 1925283) (lf 1925283)) (node (lf 3391773) (lf 7231952435987167510576) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9463472261) (lf 3375473) (lf 9076870070726705397868) (lf 9463472261)) (node (lf 15637815433) (lf 9298059816646293913624) (lf 15637815433) (lf 15637815433)) (node (lf 8412634141899923931268) (lf 1130512367516958732) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139104127393965) (lf 1153029265873731592) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 81000833945388945089052676) (lf 918823944650850332) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8781505959233624260750) (lf 138551351017536) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1826959) (lf 1044920335768289302) (lf 1826959) (lf 1826959)) (node (lf 7852433461) (lf 7231862345302922264590) (lf 7852433461) (lf 7852433461))) (node (node (lf 1237015) (lf 900827140072210486) (lf 1237015) (lf 1237015)) (node (lf 65424633258023) (lf 8855446056262632734764) (lf 65424633258023) (lf 65424633258023)) (node (lf 2056415) (lf 140754334122032) (lf 2056415) (lf 2056415)) (node (lf 115457101795695841518534718) (lf 6789194542823244169252) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1946361873) (lf 900815587817930768) (lf 1946361873) (lf 1946361873)) (node (lf 4362575917) (lf 8855401031261475225664) (lf 4362575917) (lf 4362575917)) (node (lf 15638241477) (lf 1130538762373087342) (lf 15638241477) (lf 15638241477)) (node (lf 3326247) (lf 8707755012281399296048) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1543626759) (lf 3416479) (lf 1543626759) (lf 1543626759)) (node (lf 8633859947400709554314) (lf 783712102706954268) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1646665) (lf 738675560569667598) (lf 1646665) (lf 1646665)) (node (lf 16175194287) (lf 6789041407241773760524) (lf 16175194287) (lf 16175194287))) (node (node (lf 25839664226315) (lf 13691543628) (lf 25839664226315) (lf 25839664226315)) (node (lf 11216124835161333661712) (lf 16107044948) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14430134419) (lf 1130512369127571492) (lf 14430134419) (lf 14430134419)) (node (lf 140204310421719) (lf 8560117990604973473806) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 963870386017198214) (lf 1144024269602144328) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9076653869361651925158) (lf 8855446057362144362542) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980386013) (lf 140754334187576) (lf 16980386013) (lf 16980386013)) (node (lf 141304224686273) (lf 9002893903664964468772) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1400995) (lf 100061195714576) (lf 1400995) (lf 1400995)) (node (lf 16980091053) (lf 8855446073854818779212) (lf 16980091053) (lf 16980091053)) (node (lf 7986798663) (lf 6493893499862860808200) (lf 7986798663) (lf 7986798663)) (node (lf 3424567) (lf 1153055656837546032) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7305658333200028598407) (lf 94562496643088) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 95119232770189) (lf 139649520484396) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595147913) (lf 1130537656418992142) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507192107241) (lf 7305703363693911605260) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1140957193) (lf 819749701120606252) (lf 1140957193) (lf 1140957193)) (node (lf 12282388627) (lf 7527055302971760164908) (lf 12282388627) (lf 12282388627)) (node (lf 135804116066455) (lf 882796796832153638) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986815033) (lf 9076861011850404134926) (lf 7986815033) (lf 7986815033))) (node (node (lf 1677893641) (lf 783712100156669968) (lf 1677893641) (lf 1677893641)) (node (lf 101717107974297) (lf 9298077846437966217268) (lf 101717107974297) (lf 101717107974297)) (node (lf 17248821469) (lf 1130531063107223622) (lf 17248821469) (lf 17248821469)) (node (lf 3482023) (lf 9002803832771928522790) (lf 3482023) (lf 3482023))) (node (node (lf 30239724199943) (lf 1080976068271767568) (lf 30239724199943) (lf 30239724199943)) (node (lf 1581121) (lf 1130500272620437512) (lf 1581121) (lf 1581121)) (node (lf 7584161865) (lf 7231862342004387381256) (lf 7584161865) (lf 7584161865)) (node (lf 3293509) (lf 1153052358839484472) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 90119) (lf 3260743) (lf 8707755023276515573828) (lf 90119)) (node (lf 12282355879) (lf 138546787287056) (lf 12282355879) (lf 12282355879)) (node (lf 141300197744817) (lf 891797947497889800) (lf 141300197744817) (lf 141300197744817)) (node (lf 16175145189) (lf 6494001586253917896712) (lf 16175145189) (lf 16175145189))) (node (node (lf 79791760533807327459983364) (lf 100066497314832) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130304007577741) (lf 11677630510) (lf 130304007577741) (lf 130304007577741)) (node (lf 1044945627757707400) (lf 698140415546802196) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 17248952559) (lf 1153018271025725452) (lf 17248952559) (lf 17248952559))) (node (node (lf 1543675923) (lf 918828892922937388) (lf 1543675923) (lf 1543675923)) (node (lf 31339638579237) (lf 7379508371979579588652) (lf 31339638579237) (lf 31339638579237)) (node (lf 1108007568553853078) (lf 1130531060959739942) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 860217) (lf 1153056754067488782) (lf 860217) (lf 860217))) (node (node (lf 3825410057) (lf 1144000075715018768) (lf 3825410057) (lf 3825410057)) (node (lf 106115288703129) (lf 9372080995515052818484) (lf 106115288703129) (lf 106115288703129)) (node (lf 1892581) (lf 1098987171132375110) (lf 1892581) (lf 1892581)) (node (lf 3227913) (lf 8707745999584586399782) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1089541) (lf 3342697) (lf 9003074066341757288518) (lf 1089541)) (node (lf 12416508041) (lf 7379472332187444281368) (lf 12416508041) (lf 12416508041)) (node (lf 1613893) (lf 698140415009931276) (lf 1613893) (lf 1613893)) (node (lf 110016382146554406048989228) (lf 7305739390291907379208) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11476770955) (lf 900827138058944536) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943850287122169870) (lf 117659958689846) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14832738445) (lf 1130538756333289492) (lf 14832738445) (lf 14832738445)) (node (lf 16577880275) (lf 1153051256375050252) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516071190675) (lf 95668451049518) (lf 99516071190675) (lf 99516071190675)) (node (lf 6936804533563976614036) (lf 7527172396562072010796) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 778333) (lf 1044931880975925296) (lf 778333) (lf 778333)) (node (lf 141304224719069) (lf 6789194535126662774806) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1269899) (lf 864785690750451728) (lf 1269899) (lf 1269899)) (node (lf 1564827) (lf 9298059838636526469184) (lf 1564827) (lf 1564827)) (node (lf 7315726437) (lf 1130534364192292972) (lf 7315726437) (lf 7315726437)) (node (lf 3178789) (lf 9002839867066505691184) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074117765) (lf 3539313) (lf 9076897093423981297774) (lf 11074117765)) (node (lf 1044936279761125512) (lf 112160655638556) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12027664485213765386246) (lf 1130533258238197772) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9298226494919463764140) (lf 9076689871766028861448) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 95118293049477) (lf 11544059948) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416622097) (lf 131954818023496) (lf 35737416622097) (lf 35737416622097)) (node (lf 1679561) (lf 1130537656955863062) (lf 1679561) (lf 1679561)) (node (lf 1135041812513980596) (lf 9076545759876487626766) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 100615582834835) (lf 918839888039215168) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802505339063) (lf 7379517380278345973806) (lf 135802505339063) (lf 135802505339063)) (node (lf 2056395) (lf 1044936279022436408) (lf 2056395) (lf 2056395)) (node (lf 9445881521099734106334) (lf 8781442902787499622436) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 6510092317) (lf 1144009971319816208) (lf 6510092317) (lf 6510092317)) (node (lf 4094009373) (lf 7896125307828606435400) (lf 4094009373) (lf 4094009373)) (node (lf 16443547845) (lf 140754334679156) (lf 16443547845) (lf 16443547845)) (node (lf 3359023) (lf 8707908134668730171440) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4765048839) (lf 3359103) (lf 4765048839) (lf 4765048839)) (node (lf 26941055082509) (lf 9371864809538799108124) (lf 26941055082509) (lf 26941055082509)) (node (lf 4899528713) (lf 1130504671069667342) (lf 4899528713) (lf 4899528713)) (node (lf 17114718383) (lf 6493920523659648335884) (lf 17114718383) (lf 17114718383))) (node (node (lf 1215997189231337482) (lf 15033172003) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 16174686383) (lf 138552827412566) (lf 16174686383) (lf 16174686383)) (node (lf 64327135043605) (lf 1071946881670430756) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805189939383) (lf 8560172033800502018062) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1677910037) (lf 139648916504660) (lf 1677910037) (lf 1677910037)) (node (lf 1515577) (lf 7527136372163099492404) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 1062957274601717828) (lf 1826911) (lf 1826911)) (node (lf 1157564759124213952) (lf 9076689887159191650340) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 10773348927599370608674) (lf 105558753935376) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8523358271) (lf 9298240000213807661152) (lf 8523358271) (lf 8523358271)) (node (lf 15638257863) (lf 8781289765007005958152) (lf 15638257863) (lf 15638257863)) (node (lf 3522875) (lf 9002893914660080746552) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 9003056050843736145988) (lf 1204357)) (node (lf 15503515783) (lf 1135030259721961488) (lf 15503515783) (lf 15503515783)) (node (lf 869299194305118384) (lf 1062934733338279944) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925227) (lf 8781397851398063046664) (lf 1925227) (lf 1925227))) (node (node (lf 9740205143287027277828) (lf 109964249595920) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 8707655931444491223180) (lf 138550143057966) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1925323) (lf 792718756500865044) (lf 1925323) (lf 1925323)) (node (lf 17248952557) (lf 8707691942095406694412) (lf 17248952557) (lf 17248952557))) (node (node (lf 12013723795) (lf 1008913530458210348) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864357) (lf 8855247897879028072492) (lf 64325255864357) (lf 64325255864357)) (node (lf 794711) (lf 1130534359494672422) (lf 794711) (lf 794711)) (node (lf 1007723) (lf 8707655917696434176020) (lf 1007723) (lf 1007723))) (node (node (lf 101715094446217) (lf 12214255632) (lf 101715094446217) (lf 101715094446217)) (node (lf 516147) (lf 7896107283534492270646) (lf 516147) (lf 516147)) (node (lf 1876131) (lf 140750777180230) (lf 1876131) (lf 1876131)) (node (lf 3195149) (lf 8781713119864653971494) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630585349) (lf 3244397) (lf 9076897071433748742214) (lf 4630585349)) (node (lf 11879620745) (lf 7084333434206809341976) (lf 11879620745) (lf 11879620745)) (node (lf 97926090784102505085681668) (lf 1130494775330652172) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130307900154029) (lf 1153022668803866632) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7453250302387237781643) (lf 774708756574732316) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131404458746023) (lf 139650191573046) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707854107422429315212) (lf 792718756635082774) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007157) (lf 9002677718788222386190) (lf 2007157) (lf 2007157))) (node (node (lf 99516339626117) (lf 864790095440904244) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857884217955877012) (lf 8855337969871575646252) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778267) (lf 1130534360165761072) (lf 778267) (lf 778267)) (node (lf 9445872513899808129212) (lf 1153030366324899862) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 103914386137229) (lf 1008900880973791248) (lf 103914386137229) (lf 103914386137229)) (node (lf 2056371) (lf 8265060184905422045248) (lf 2056371) (lf 2056371)) (node (lf 7315693637) (lf 1108015261108060268) (lf 7315693637) (lf 7315693637)) (node (lf 3309861) (lf 8560172052492199690288) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221798021) (lf 3424633) (lf 13221798021) (lf 13221798021)) (node (lf 3154485291) (lf 131951865233436) (lf 3154485291) (lf 3154485291)) (node (lf 14430052551) (lf 1130537656284774412) (lf 14430052551) (lf 14430052551)) (node (lf 69826438291503) (lf 9076861008551869251592) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 774704907278172292) (lf 12215148598) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 62126769446957) (lf 117661435084876) (lf 62126769446957) (lf 62126769446957)) (node (lf 1974473) (lf 1130494776941264932) (lf 1974473) (lf 1974473)) (node (lf 138554908639412) (lf 8560081961807954444302) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 118209782161559) (lf 1080969474624847936) (lf 118209782161559) (lf 118209782161559)) (node (lf 100617327796375) (lf 9371765740242601426990) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321741) (lf 1071957876786708536) (lf 6510321741) (lf 6510321741)) (node (lf 141304359002353) (lf 8707691955289546227748) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 6510092305) (lf 98961684070416) (lf 6510092305) (lf 6510092305)) (node (lf 12953559213) (lf 8855401035659521736776) (lf 12953559213) (lf 12953559213)) (node (lf 1892455) (lf 6493884492663606050824) (lf 1892455) (lf 1892455)) (node (lf 3244337) (lf 8781713125362212110384) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13355786375) (lf 3473791) (lf 13355786375) (lf 13355786375)) (node (lf 59926403915789) (lf 109962706092076) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259970569) (lf 1130512367651176462) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856946225) (lf 6789140486433576091660) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 95667109314694) (lf 16107462768) (lf 95667109314694) (lf 95667109314694)) (node (lf 132504104607917) (lf 139653010145376) (lf 132504104607917) (lf 132504104607917)) (node (lf 7986667543) (lf 1107975678689460260) (lf 7986667543) (lf 7986667543)) (node (lf 1112522164304265398) (lf 1153029266276384782) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 31337759301641) (lf 10200743952) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362543159) (lf 8855301945472603127860) (lf 4362543159) (lf 4362543159)) (node (lf 1843423) (lf 1098986071620747332) (lf 1843423) (lf 1843423)) (node (lf 3187075) (lf 1153051257985663012) (lf 3187075) (lf 3187075))) (node (node (lf 11611185285) (lf 1144019866924613648) (lf 11611185285) (lf 11611185285)) (node (lf 12953575607) (lf 698139315229851656) (lf 12953575607) (lf 12953575607)) (node (lf 16040911015) (lf 7231790284410349322248) (lf 16040911015) (lf 16040911015)) (node (lf 3440961) (lf 1153030368606601272) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 9076861041537218084932) (lf 1204359)) (node (lf 8486322024707295297670) (lf 94568200896536) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1153027620231119024) (lf 1098963530357309448) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906726059) (lf 7305703361494888349704) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268778629) (lf 138549404860432) (lf 10268778629) (lf 10268778629)) (node (lf 1433647) (lf 117659824472116) (lf 1433647) (lf 1433647)) (node (lf 12249124496039062568972) (lf 1130511268542185492) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 141303419314353) (lf 8560172032700990390284) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 29139004465171) (lf 1135014320024813612) (lf 29139004465171) (lf 29139004465171)) (node (lf 93091568025198314593337364) (lf 7527091331768779194412) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 794709) (lf 140748629696550) (lf 794709) (lf 794709)) (node (lf 2056427) (lf 8560181044298291658772) (lf 2056427) (lf 2056427))) (node (node (lf 828746454143238280) (lf 688144) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 94905178124558540946620442) (lf 1080963973643927606) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1892515) (lf 1071984265065775208) (lf 1892515) (lf 1892515)) (node (lf 3277077) (lf 1153052357631524902) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 9076897090125446414440) (lf 2483200005)) (node (lf 15637717129) (lf 7527172385566955733016) (lf 15637717129) (lf 15637717129)) (node (lf 125907571875973) (lf 882790748511567884) (lf 125907571875973) (lf 125907571875973)) (node (lf 132507057627309) (lf 8781532959386884407304) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 42334217707533) (lf 810737553593761820) (lf 42334217707533) (lf 42334217707533)) (node (lf 8781442908838841073806) (lf 117660629778496) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1827015) (lf 1130511268676403222) (lf 1827015) (lf 1827015)) (node (lf 8389566549) (lf 1153003977508569102) (lf 8389566549) (lf 8389566549))) (node (node (lf 810731505810817156) (lf 1135006073083625524) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339772698647) (lf 9371864818334892130348) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810587) (lf 1107982275759226928) (lf 1810587) (lf 1810587)) (node (lf 14093884496544902529086) (lf 6494001601647080685604) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 990895282651873428) (lf 810743593928343568) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 9224227824150015983770) (lf 1080969471202066496) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6778560549) (lf 1099009161364930670) (lf 6778560549) (lf 6778560549)) (node (lf 3227943) (lf 9076680886557006659632) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1543577607) (lf 3219847) (lf 1543577607) (lf 1543577607)) (node (lf 15772000427) (lf 7379472334386467536924) (lf 15772000427) (lf 15772000427)) (node (lf 15503909063) (lf 140754333827084) (lf 15503909063) (lf 15503909063)) (node (lf 132507192058031) (lf 9076897037348888281096) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7527046286980775231620) (lf 13423108168) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11216124835161333678124) (lf 139651667968076) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16175079625) (lf 882795697320525860) (lf 16175079625) (lf 16175079625)) (node (lf 8523800631) (lf 1153018271159943182) (lf 8523800631) (lf 8523800631))) (node (node (lf 963853893275631750) (lf 1080973874818842696) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 135802505322663) (lf 8855301942174068244526) (lf 135802505322663) (lf 135802505322663)) (node (lf 6241820701) (lf 1107986671322202139) (lf 6241820701) (lf 6241820701)) (node (lf 141304358904001) (lf 7305793448880598712356) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 319523) (lf 1144013269854748688) (lf 319523) (lf 319523)) (node (lf 12685058205) (lf 1080976068271833164) (lf 12685058205) (lf 12685058205)) (node (lf 7986864231) (lf 9076428662987640897544) (lf 7986864231) (lf 7986864231)) (node (lf 3424565) (lf 9076870037741356564528) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208417415) (lf 1335312) (lf 11208417415) (lf 11208417415)) (node (lf 90673421238059478307651596) (lf 123156845821996) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 110514274869385) (lf 1071941932995690510) (lf 110514274869385) (lf 110514274869385)) (node (lf 1657386792662171696) (lf 8707610877302113878028) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1140973577) (lf 878297596391964716) (lf 1140973577) (lf 1140973577)) (node (lf 3691421747) (lf 6641611587432091074604) (lf 3691421747) (lf 3691421747)) (node (lf 135804116164759) (lf 792724804284579878) (lf 135804116164759) (lf 135804116164759)) (node (lf 974965) (lf 9003056021156922195982) (lf 974965) (lf 974965))) (node (node (lf 3825410069) (lf 1008889885857349648) (lf 3825410069) (lf 3825410069)) (node (lf 4362543129) (lf 9298059832039456702516) (lf 4362543129) (lf 4362543129)) (node (lf 2089183) (lf 140750642962500) (lf 2089183) (lf 2089183)) (node (lf 3350935) (lf 7231916401692590342182) (lf 3350935) (lf 3350935))) (node (node (lf 125906229502117) (lf 1080973869248479248) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325175) (lf 747682759421771784) (lf 17114325175) (lf 17114325175)) (node (lf 9076870068535266164902) (lf 7305586267904576503816) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178821) (lf 9076861034940148318264) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335435) (lf 3342691) (lf 1153056757691367492) (lf 1335435)) (node (lf 15637733541) (lf 10201235480) (lf 15637733541) (lf 15637733541)) (node (lf 1614019) (lf 140747891343368) (lf 1614019) (lf 1614019)) (node (lf 68727060930637) (lf 9002803816279254106120) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 900803497552822404) (lf 13087473688) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 61026184060943) (lf 139650057355316) (lf 61026184060943) (lf 61026184060943)) (node (lf 112713566560397) (lf 1130531059751780372) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986913395) (lf 9003056020057410568204) (lf 7986913395) (lf 7986913395))) (node (node (lf 46732801155093) (lf 864786796906020910) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973625493) (lf 864785692092792876) (lf 101716973625493) (lf 101716973625493)) (node (lf 794697) (lf 882802294390292528) (lf 794697) (lf 794697)) (node (lf 14020088513050675216444) (lf 7305649325995941199894) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 237595) (lf 16912449552) (lf 237595) (lf 237595)) (node (lf 1548443) (lf 9371954895824997842998) (lf 1548443) (lf 1548443)) (node (lf 1990851) (lf 1108013062084804712) (lf 1990851) (lf 1990851)) (node (lf 3473693) (lf 7305739412282139934768) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10000343173) (lf 3408241) (lf 1153052362329145452) (lf 10000343173)) (node (lf 15637880969) (lf 1008889885857841176) (lf 15637880969) (lf 15637880969)) (node (lf 1026930679425286276) (lf 1044920335097200652) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9298240007368016167116) (lf 8560181037701221892104) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 81000834017446539126980612) (lf 918841536836894748) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 112163608428616) (lf 1450033) (lf 1450033)) (node (lf 1958031) (lf 1130531059885998102) (lf 1958031) (lf 1958031)) (node (lf 68727329169461) (lf 9002749776382260445198) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 47832447000599) (lf 100066497560630) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424633159703) (lf 9298167914032467279916) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826971) (lf 882806692436803640) (lf 1826971) (lf 1826971)) (node (lf 141304358953199) (lf 7231916400593078714404) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 4362313753) (lf 918829986595848208) (lf 4362313753) (lf 4362313753)) (node (lf 8389140541) (lf 8855446067257749012544) (lf 8389140541) (lf 8389140541)) (node (lf 15638241445) (lf 140753461534830) (lf 15638241445) (lf 15638241445)) (node (lf 3375405) (lf 8781541988576371720240) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2617368583) (lf 3441021) (lf 2617368583) (lf 2617368583)) (node (lf 1417261) (lf 7527082315773431414812) (lf 1417261) (lf 1417261)) (node (lf 4899528773) (lf 1130493675953225742) (lf 4899528773) (lf 4899528773)) (node (lf 17114718443) (lf 7231763265011608305676) (lf 17114718443) (lf 17114718443))) (node (node (lf 25839664226311) (lf 1335380) (lf 25839664226311) (lf 25839664226311)) (node (lf 11879702701) (lf 16912449620) (lf 11879702701) (lf 11879702701)) (node (lf 1089988771729391762) (lf 1044925283906158628) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 140204310421687) (lf 8781478919489890746382) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 963870385950048390) (lf 1080976071694614604) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651925142) (lf 9371954891426951331886) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101304989) (lf 891820488761327684) (lf 15101304989) (lf 15101304989)) (node (lf 141304224555201) (lf 1153029267752779812) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1466531) (lf 1080963973643681808) (lf 1466531) (lf 1466531)) (node (lf 16980091037) (lf 9298167931624653324364) (lf 16980091037) (lf 16980091037)) (node (lf 7986798631) (lf 6789041405042750504968) (lf 7986798631) (lf 7986798631)) (node (lf 3277113) (lf 1153056756349190192) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1122313) (lf 107213926793232) (lf 1122313) (lf 1122313)) (node (lf 130303739125901) (lf 100067235512366) (lf 130303739125901) (lf 130303739125901)) (node (lf 15638012101) (lf 1107970730014720014) (lf 15638012101) (lf 15638012101)) (node (lf 141303419363565) (lf 8560081960708442816524) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 26939175837705) (lf 864785697394393132) (lf 26939175837705) (lf 26939175837705)) (node (lf 16308953267) (lf 783720898799976492) (lf 16308953267) (lf 16308953267)) (node (lf 1108007568553951430) (lf 1130511269750145062) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 974905) (lf 1153051256509267982) (lf 974905) (lf 974905))) (node (node (lf 3825410069) (lf 810733698323546128) (lf 3825410069) (lf 3825410069)) (node (lf 12953526455) (lf 1008905279020630068) (lf 12953526455) (lf 12953526455)) (node (lf 140752589668572) (lf 1062958374113345606) (lf 140752589668572) (lf 140752589668572)) (node (lf 3514795) (lf 9076590809066900946982) (lf 3514795) (lf 3514795))) (node (node (lf 10846928735012479320070) (lf 1135019264605519888) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4362575921) (lf 828747552714588168) (lf 4362575921) (lf 4362575921)) (node (lf 13282160193960349040712) (lf 7305649318299359805448) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3342661) (lf 9076897063737167347768) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p32739 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x202c2244507884211dc88445058a0a14e428351898d42171c2d1518189c610ca838c41f20e1001602b8143000a022a403c33f2301050620e844b02820cc440351878bba13c4225478981160d8e40a878886c30d841d18362a30b00f48a4518380ba050206cc1d501b146060eb917881c3075c14d820301c245fe3db879590921e528bec00f001605528bdc1d70406446404551798baa018c1025177828645d63dc8331906e1e62196c33107360cb285fc573089e13fa367c3f9217d1b2623f85bd0c1905760ae8b7107922c120aec3bf07760ef4588415982ba005c0ac46498d9e162c36446458c92162432251738e16156405b872f0c4a09dc8b8c8610f8b21143e2516f8d721af45dc516d8b9607e28b5c6150cd145a605280cea2cf1a8436351618d42171c3634a25a2c228928b2c41f0b9607e40948025018611028b1c89d039223428b0c1c91575457e1fa835aa2bb16840125159a2ae45628adc5870b1219a28accedd0e023b828abc7070e0a3bda50cca1903962a2a835c2a70e1a41aa413c7e9104d455638387051d3d454e3b7882083d30754019826f03d145463509144a29f042409b514d814a03ba8a5c5730a95452605280d2a28f1c4c38887668de31a8436546ed8dda164c3785141944a072c575421783b617cc10b50f1949e06f45124871a1e245023fac2eb08291f9e43883970fea1f9a3eec8510fb945162f5873f0dd5450e20f85c708814506511913f837a293250dd13d227e073c50d513f944644f60e581c9157144ee37586e906b2140289cc34d0a0106e60d181b8a26f1d1489ac3f10cd1285689a81c90386285289aca1b037a290a899c0a501a143b60d381a301a143ae87590ec84ab077412a8024a263016c888512fa0b60e2c098512d86720812895c3f1081d44a602d802d222120063c1876f8ede200422451278032168a892c5e1089310742244439883e10e27ffc7010e0e3ffa891c41d00ce112a890c2f9076d447e1cf83b1051544760ed85ef0b45446e1029119a0da1e0a503ca0713aa1adc4e74a078d721af4503511781121ea63d4911590ae1e123e7c8490f9d444e2ff820320da20823e5c8550f95444620e8449221f0224886c80110aa1e0a885c2530565418e3859062a213010c21f51078b461c54353854aa20b0f94201484f8bfa3f323bdc77b109d10c620d8430888b107422251038f4e440642a8800a1ff07540f4471d8e161c7287ec06b013d1c6e385871aa1f71c2c1e2871ca1f3178c30646a38e2a1a8a87ac7910f551a8e351854a81b30c342d6803703d5035606a800d01b11cd638686d50e691cbe1e486250e4114a638983f30ae21d643a485eb07a6157439786150275126e2b890f4892f125c294849aa1ef156430f9062a1eb1c4c3ac90f387e61d2a878c1cb038a285220cc5610e5d04ee388872d0e5e1a842e085a2826b04d4007813a882f10641cc84168ee7013421d477180121dcc3b850ef81521274069509785c2425a876cfa10dfe3f32875c7070df63ea2874c3f90e99439e2de8438855716b40f440ab81560aac07750e58be21a841a686eea1c70bfc1db50e185f20d7286fc04d026d3be686f8ef90e0e3b8a86fc6ff0df63b723a6c7130e991f7e41b87dea1bb107c0ec804f004920ce42a8832a1b712c425bc4b709ea152a63ccc7918ee152a86cd0d51045435e2e5804f08791ff640a87fca1ab215c3d450d38d421bba868c10b076d1ec6084804b064a04da3bbc7770f6102be0d380aea19f07bc01250cd897612e415c50cb8e26085c2f785f30e9943260ed8216a18f04240aa47a18abe1e82862c5990d8d430e1c590c1879e0bac20750b3834642ca85fc7130aee199c3a550bd83b617d410b47fb8ff61e464248790a1770f4c20a50b1834642c23cbc8370f2d20be424882ea1731a8436250b78e221cba85ac8570ff11f0642e87c0a153068c85450b38ac642c61e881b8a15f1ff440a87aea15b158425748138ff2215c40950538ac6414a854c565215142ae3fc8857104542a61ef81b8a14f1ae41e2871ea14b1854320509585ca4252433c8670ced428e3eb885110bd428612982b4a13f1794306509d8b761b1c2c9860ca137161c375485b8bd61baa3bcc85b0c421de441f867a90cf219c434883c9087218433b877d8efa210a841c3c72105426682e8858a12f0f3c207508f8786423a84ac38b081d41661c39058a1270eac15e508183ba077c1db4b2f84a60a424fbd08113ee0b3459750918e220f7431e8730a0e71c2c839508f8e16156c35c871e8f3b21743ce507da0fa100a846c1ed07aa0a2a845c7ed0fab21743ea5089884610942a5488d911e2234012508785ee0c5a830d0610cf542163108276a107156c3108720a1030b3c16989a8a0ff1c2c1b986b908061c7483ed05f0fd941ee5228a1d152641e61eb812d036d41de0e18992a0eb0e0c0cc50738ab61c7a838c5c7087d41be3d3906d90aa1eca3f9c87108061e063c087f290331dbc40c8584a0d71cec43787c9908a1f22834c3f907e21d92833c2a7107a1f1e43487c6a0cb042401250638cee1c84830c83f20bf217442d505d90d2219a82dc38520b30f34207505787aa0a3282ac39104ed414e0d180cd0f430f6c0dc477f8efe1e82828c5990b120f7c2b281b70e6204b436541b7834606da827c09d0335413630d83b10a95) (ReplayFast.packedGroup 6 0xb54072825f0142034a92cc6191ecf029c12e4f1f9ece3c7a92bc7071e7949561f98414a4a71c047a447fb8b5e028c01a826d017e1fec21852518ac648f28c1c107230510be271842ea49f05b427689748e531574394524d8b8611028e8c06323a1491e9238f46a49705cc19d84ef146949268809124908b185442252478d424842922c5b30865490e1029195089549062d590caa47f010c2de843ca47b0f440db4f2189d63c8291dc4e3245548e6341860ca3bf17948ef52378ac606d2071c79301c548d68cc844a9ecf13b42778f66a46706d42b1843aa46301bc8bb522f8b7a20da246c48d015d48b666d8cdd0a9548ae91385ab0072208c85a8432a40b017c90252298baa080a913c5ab0bfd48962f6845aa44746548d451f180c246828f6d1872249476e3b08416a393157c0da51a5854645fe072917f0405468689285e123130a6c8c3c80b0f7a080a8bdc5f508b545de2f3845aa2e7019c8d2508d8b82423289dc5f3227505060328140a2cb017c070513f80b245ea889c1d922c943de38590f6a197175488950a78b4e47c2842c5d92341420e0339176a0a30f248b9504d83b6432a434c7172099217638b905090af0f248424855883e47b2428c0552409189e3378626909301648d34845883e4622414c0672391207e20e9186903b019c8ed42ab83aa0aaa40bc1cb227d1cbe385872e8a5314a424d47358ad61cd2391c70b0e45079e0ea81e683cb07540f241eb83aa07aa0d6c19f035910b620d842c885f106c2174435883610d20ffc1d703fd112e20e844a8407075c101420183ae080239bc70d0e6d1cf6386873c8e731c3439c48158e16420a408c70b214d1c7e385871e889b107422647218e161c8239dc70d0e75203e23592228fd3205c408478b8fd21e2a404c81510112036422880e8faf21443eb461390ba184a3bac85d0ee91f9642e880c8fb321a43ec47a590921e923c7c8570f1d1db642a876c8c2720a43094585903e16123f1c81d0b090e5e3f283968eeb1f8c1cb40098eea00223b6c76d001146fe03091bea353019c8d4435788ce0d5a8b6c1d922d907a62d881e8a24b019c89244198e2210623b9c41f0ee5425e1f89096a1e71c4c87950e7883e439a055c07301551e860d187a08223069408846ad8e2a1ab212ec1dd04b91d1e38987468e931c4c3a4474b8e261d2a0d9c1a3036506d60d181b48377068c0dd41f983b207e221dc41f0875110620f84408c371c5c30d472d8e221cb2395c7110e551ca6388872888b7108422d430383be0c0a26fc42509bd1cc63888730a0e70f2c839443d883e10f28f9c57723e547ae2f891eaa17b01ec85e50d7883e435a848c561212147b6252843ca32f0eac1d2835ca1cb13f487242958212465a147c28f073a0a52283c5c70a0d45e60898194a2eb018c0eb91ed22ea45e28c0c46b2301488e01c9180a443007406751c58b86471290fc305026d1ef63f487bca43b0ccc274815aa437028c07152118bd64842889c1d7053a19c488951098ba6442290cc5d322a546468c885fea42f15cc2815181883616ac8c05207883a481a869c5f30696434a90ac10d0a95484e0eb82a3040510ce20d8432840b075c10251d183ae17548e851a183ae46fc15191a0a4231cfc374520f81e2022288ac5c1222948360018088a41700ac8fe520981d60092903c4ed0895463e0eb918ea40b17548d352038b56174433885fea40303fc04451ff8d4246de2e391b6a3fb05d404551fb820602228fcc61523ef1c9431f48278f16209c2ff51f5904e1e2a8f9c66721d147c633985fea3df1fe404551ed820e059c0a151c3a232021227cc4f9238547ae210807909fa116a416c857105947a6072879390aa1e4a41ac8491069189e13685af092a189a8f3c7b305b145de19f84f122ee46a28f2c65110771ef43f4883a887f107c024843e8fc321a43f08396a363179c8d851e387e61d5c20a51a783ae469a8f0c1030119477e35086e8a3bb16e430a867d0c85111e20e8446a3b70cdc8d4519d80ce46748d451cf80ce473a8ced19d0f7947661e7828aa3af17948694837883e10fa402c4490f3303943ca8804828b20dc3cc81448f9715cc08685008f671f2c3d951d5873a0aca8e9c3ef06b60e6c20751d1866e08128e2c41f009247128e7c5dd232a44b28cfd19f011544b60eb912c8c4f18443134347864604d21a2c345068e0a128e6c4e90dd9472e2ca85970049472620e833f230e46a48cad1951011471e21085b9009211d48e2c4ad087946c62de91b0a38713cc2a551c18bb219428dfc5d9089146f602d844886af016c2ee435186a20d5c1db51bb8306023240dc857103616128dcc0a7035e0eda8dbc3230d9546d600e80d6a367075c02c912d8bbe44b2047c6150c8502360468001011d46c623a860ca31b106c0178432a11b46343928253211a19228d7c5e12261445635087250d891fe688a87f8a35b06bc09c51ab805e462a8d4c1d70bc2081288dc1d702de0cdc88d808ca34f0a6c10151a5883a075c2f082050896468e19984e90ddd468640491950405467e3c5919d8fd2202c892519b883a13b422345dd883a1774275844a850b0a1413d83b6a33342d44015109a2121ef28cbc323026d465640a87baa32716643345191a20220828c7c29d0405463639286410b321b128c5c41b0b66138421951098fd2)) (q (ReplayFast.packedGroup 6 0x49243c1521d8012393c01687bb06c6022c04290ab243a40a2855c0091c9e42ac2318049202d48760048e4f097603dc77e51918012060472751898546022488c8202a30700240be8e4ea2f347a43c14db1805203c46d850ab8012393c22e846310f936c602a91bf221a021a6d6c3ef20b528d68c8844892eb124c2249199086125ce21890ab0bfd1eb602f81228f2f100416e44fb897240a2260c03304ce43fa19ac1732089098e01c830d03d50516274844c8283018c19b82048247028c07a80e0820b0524088405da1aa208c2ff4009a4fe3f4c02e9029066a3db40048027008600fc01e90171e363a9422f84e304ce25c2004c00900ba40a419a8105206a048c22e845f245e405a091c00900ba40a419a8105206a3db409185b70b6a405c820848320e1048e08290351eda05140a08123202e042401d8f1b052a1ffc3bb81eb061a098a0a2c105206a3db493f8fd3060a05140c4818d1e360cb401b85bb03d61e9c3d7906d0ffa411414a9017090608ac0b98f93207a0b6e03385e1231d0a562718432828b01ac04f822b09063e4c80b803b03d649243d3412380d60a543da88030282405c01d81450ffe1ddc0f5812304563e4c03385e1235248742254123831206340914141a4fe3f4c24185bd0282272c0809284852b01ac85a90d5028a405c2418141013e07ac0c480371e35051601d843309c63c6c0c48136828301ac241809f047e0624091cff7061a3c6a082cf6d0246041490f4123a4fe3f4c0138043007e00f480b8f1b1d4a138c13380a0820b063423285d300d649fc7e9809f044e3e4c0338701208204142409016820b041427182951e35041601d85ad014210cc3fb90b520da208c10182c50bfd017693f8fd300ba009c0218041007e00f480b8f6d1e363a9414784e304ce25c493d8efd01ea26b2050c46b12e1017602e84bb1df90176004847b00d6027c0c68ff724f249fc7e9806b013e06347fb840101f6062478d8db31b5e08ac2f39177046e3e4c27a84fb1eda017c14d830d006e01748d385810bb607ac81e87a70f5613043c987cf0a96039405080a31d49028616a825f01ca028492d8563019d01763da87b721aa1f3c0f582db0b4a19ac3064009a4fe3f4c79880091d4a00f40828efd00ba0504814806f024640d423e822b22ee027c7c984e902c208fc14d8ff7066e07fc0a287b882471e5c2ea81228f2f05048148f31020a3bf402e87970f5a048e0918f928f5b13a40378efd24fe3f4c14d847b040648943db903d106a19c492e85830a22432a3cbc141205201bc79881051dfa01740048ea5007a49fc7e981231f260a6c10187b50f7242d4198847b013e05843cb901712ea063c8388ffe8f2f203c93741419e62041477e80091d4a1e5c0a084ed00ba00f493f8fd3053617843d69035231225ca4bad1831e3525ce276844b08be21f680b85bd10a91eb62f08465230e112a3cbcf3109da3bf402e927f1fa6117424290350ba6112c40587bd0f2e469c7c94797890a40d4091c227243d04167988105024605067c98227045649f2091c09d08ba21f403181fb066a3db493f8fd3146a08fc81a85ad219612fc81e41059e6200247528069007a027c0b081051fee089c11f818f1f2640d478d85d5020e12ec814846509da0502082c069007a027c0b080a51e6249fc7e987070e0a40d48209045045616ec7c98063066e048c3dc8331020a050e34a860c820b16542cb85e7004a40a408284ed028505ce2f19238824707fc8d4829d24da40a2004cf3100123bf40b98123066b08cc11b927c82470cd403480b124fe3f4c7b6828f0066099c4d4927b202e010c04f816112e63fdc11f818f206a3c6c15581ab0a36041c3d68797024525ce02190710e0a41024b8c5b721fe42bc2194335a4fe04047e94173a4fe3f4c080809d08ba3cc493f8fd3066a3e4c0b98ff7046608fc7b690350066099c15587a7249221f623d902882e70d9c0b9833706c225ca19ac0b124fe3f4c113821d1fee3db4147817304ce25c2004c009013a002493f8fd301ea3cc423d90290a0a493a004d27f1fa603d40588f3100120cd4282806f013e010401f8f6d051e3c6c133816712e10cd64c985230a2225d2131c23f1fed002693f8fd301ea02c40048f1b007e063c7fb840113262644131826b879e103c1d2829084c749fc7e980f51e6210044c8887d1eda36b46d8898904d6098c19a905922da08dc80b846b20690cd61f083f107de0fcc4c5898f13420a7c19a87e70e6d21f607a80b103c2099c1478988801349fc7e980f501463cc402e80b1020e00c48bc81ab04663db414781d504ce21f405d879100114a1e021843aa50b21547525283844a40d2940d0d503d528d609e84430a0a13b47c98ff706c205cc19b8a34a4ff08f411c927da43e40d2937d26f1e3549ee22f9270a4f31c1c81a5277825a0f5c93ac563036d49ce252843aa4e312ec814526f8e0e063c7fb526d898640f290fc7071fed1f6e01d921f03d50c2e3c2878321aa41b40f590ff040608141e0830b049e0fa43ba87db068549ae02c920aa4d31784033829d23d910be01c842ea4cf0ac42f790c89e4313b4790520780ca481a932c381081d498e1db827f84fe185e30b8f66872f1f141cb479980c246fc14f8798a4c30be4193525fa16a10c2074c25b0b45039e074800701cd497614f8650a4b7) (ReplayFast.packedGroup 6 0x40d41a780870f0e1e943c290d5216a10c424982951e36011410f8f6d21fe097c15791b502710d3e2dd845d0c190abe81e8fd30012393c92d903502c23bf407c81a903a210048c742ad82c2496c81a925d0012393c77e903d1fa603e407385ef00aa36cc6d7807704523fdc1a790c9043e0a5c15782ad1eda00b404287850f0e43543e7923920820d54182830d1e36042420082d504ce3a948d683b7251b1a941814619808a107c0128441018604e21aac0091c9e00b407c8055010a1e1486a9239208216ec3c1910103d616042db90170c1a0024727805506a90d3e0048e4f207a3f4c92d903502c2497477e80f901ce17bc1a791e90012393c02a802d010a1e143c190d5220207ac2c085a50b6e405c306835588ea1174946434f869e0d540048e4f207a3f4c92d903504523fdc0b0925d1dfa03e407385ef00aa36cc6d79299076e0ab410f8f6d005a0c3c04290410f0a1e0c90e90d52202117430c85810b6e112480b8475205118660048e4f005a039c30c90ff0982097c7b38ea4a53716dc8f45299873a0c140a3925b206a08a47fb80770012393c77e903d1fa603e40ed80552532405c20f85bd043e3db41868f1b009a46b4012848d08814a6618281470012393c1148ff702c200bc042878521aa087c7b6830d0b6e3c6c2608ea5235b01148d65289a51240a292dc0e724b613ea94bc0490875496e0048e4f24b6405c94b802d00523db475284a524e14a5e2e980091c9e11a481e8fd31dfa4a5607c9130a4b7174c0048e4f08d240f47e98efd01f2496a947c02b22614a2625c80e6a50716b426052718b96013c220525d81ce1a1c82251fd805244c281ed271250528d6017808a8b0716642c486ca81cf40f407390350b063a948fe92891eda4a4c7e98a3524ba3e4c94782211fed28d68fe85831d4a0024727882506c628d2949c5ad0ba219c402e84c0a4bb0024727903d00b247f42c18ea501ce40d49448f6d0b5a00a42e885ff0cd6411494987850f06435483682ab03d6097c92e528f81ce49e2907c02900aa483a944d2950f0641b481e80e7206a002472792891f2601643c6928ea513039c81a870725114a568fe85831d4a00247278a3581fa28d40465293a3fa002472785831d4a00a4948c0fd01114a3e7e98707045a3fda946c44920514a2e4138088a50b172c0278836a4e700242388e4ea3fb002472780e708e240d22c1c0e7206a0024727858308ba11bc80b91e1809249ca2c1d03d01ce40d42e880091c9e160c7b685ad146a47f402c8f93250a08847e986710bfe20941b191e0a50b002407385830496002472791fd00aa3bf405280591f26014c15480eea3fb28d407390350b063db42d691fd207a17440048e4f01161e143c1836321aa41b441282ab03d617fc12f866b0ce23f4c822925d1f2649c6110921ea4bb40f407390350ba248a4102829706da0bcc2068ff6946b00240c18e4e8b0747f40048e4f24e23c6c51a8efd00aa160c045808902f603e47fb822d1fa5160e51a8efd207a039c81a85d10f060d8c9428833104a3f4c33885ff0b064972944c21b1fed49c69448efd146b28d49385289808e47f494592891fa54a2e0048e4f00aa40f407390350ba219c414f80f901121e1c1b187cf104a0b6491385ff04be405c2d4916d064a4102944c0091c9e01548fe928501ee0222942c0091c9e01540739035207a1e0c83682191f2649fe1519228a3fb28d481480091c9e00b40178f6d202e172c855c473087d28d60048e4f00b640f407390350ba242ac0138049008e011480b8f6d1e3616ac8fe8a34a4fb059404551fd8012393c02d927d06c647f293ec0e7206a40f482286711fa619ac2d587bb0f5e098c1558ff704be10341798221052e48a47c950aba07a0024727805b01ce40d42e884490012393c02d880b0f1642ac93dc183011542ae0048e4f005a00bc7b690170b96129422040e78012393c8558fd30206039a937c5bd08fe10fa073c0091c9e039c8148467207a039c81490ab1fa649bc9348f92a4df40f407390290bb20024727821f22523db2936c04d20e1496e017913081cf12ec07351e9843e3db28c7c2291fed45e624990e690fb11d441b478d8bb6463a073d0ab1fa640f40048e4f1dfa039c7fb878d20da493c1148f928f1b039c7fb91790012393c8558fd301f201543c1878d0112021443e8ea5014647a48c18f1aa3d321f4752845d0012393c8f4846d202d47a68bc85bd009a08d421e8f6d0926099c05f487d88ba460c78d804510fa00242368e4ea2f30024727802d046a3db2073c0091c9e42ac7e980f9207a45e475280e7004e000c016802f1eda405c2df818723d21e0c046845d10a947a60048e4f01f20a7c02a91e8a49f176c4245239861e48e290ec5bb0c19039e8558fd3207a0a7c0048e4f01f201548d287830f26039a8bcc0091c9e42ac7e980f9207a0a7c02a8029014645e48d2c0091c9e44460c38084a15740f40048e4f243a42ac75282251f26176c888924f1dfa028c07891a4a49f49c400484671c9d444681e82251f26002472790ab1d4a00a490e91891dfa12ec81480fd207a176c00491111c9d46262ed802901e2462291cc5b503d548760048e4f00b208947c9519189c625c2855c23b1fee464481e82251f26176c0048e4f00b208c47b6802d243a080c1518efd097640a4855919ea44b))) (q (q (ReplayFast.packedGroup 6 0x3f64316863b064619a42c986caa3d32b1c55f855923d214b691886770a5a487c41f4499868a2b2c1e781b90162414c55f875f0ec22b248f4855909321c6c35b8ac0893315641e7885910c2417440684990a5a410455083ef05d64b4e1bf840e8a172b042858ac90aca4b4c28b8ac4a5a71d7c92d450b8716414c55f8ac10aa6235c46d92d315261afc1e7850b02260bac20783ef15424b5e17b836d25594b5632690f68a172b041e788db11ae066c0db81b3032a00f42af80c100d62b1401281490a162b0a969c3cf070e04b40cd81b3032a00f4060806b004a07b417d8326a5a315a482052cf85de478a95bc55d07ba15c43a883f7216e1d243a5862d256d4b361ee9242a59707b419352c98bd21832963c64d0e754b162e18836a58741f438f52c185ee1afc95652bd8abe4af295fc5710ea215fa95ec7a1036e0114060812500494aee17b92ad878a4ab295cc00b002e04e40c952438aba490a95bc5eb02754ad632e82b4a4871d6c92152b38daa1ce2958c85910214abe1759182868b0f3c8c181a31fee157c1a281b6a55b0c5c3eb885f0e3d4aae0a6838b01220662954c38b08254a9e1f983cf0ea61054952d0a90aca0a1c85b52a383da4a84392828ca54307b4194510d879e0b84886529f83da0a3294ec2ef25370e2c8ed529987164a22947c56d0afd4a26175841697971af45e552798716425a939c0730049497e3269230a4bb11640a68504a4b715bc2bf52458d6e1ae45b94345879e1c4c1f985710eb20a143a484130d52042c18d83450605490e31a90b6a47b1554408523190ce1cea90fc7e5093147be50e81c9132547a6563861f157d46ee1f68a82a36f1a8c36550a3a1460c5a8dac86b20be20428d2c3ab0519466e207918f874a0a328c1c3f30eb210528c0c5550d6e1c7a894c6b720e544361f88414a0e30fc415c50658abe48f2822c6db0e7141061f586d70e7140f617b87e0a06b0f042a980b9205304840d647e98fd2218a80bc20705653fde2af90b09e4b157c0dc4df787de0e042094df39e4a37dc03380651be537de7928e0d00c637da792c05700b2016c7924fd380b2119c2f0808b221a112a7c9c5b709813db623e92309e6316ec2de90149e37015407c80849dfb05ec13187a9011906c60228139034606c42a54ea580e24192727c5e1040536ce26080ff222d039e08583028013002425f80e690fb00b407f911725051d0e07e808c8d1317848944619a4be1e1227dc02f030e12ae8f7918a893f00ac90587f923010abe2739244855b13a4199924283a31f4c18b40878b321b2a004c0091c9e074480b802f093e3bf402a82ad01121e0c88080871f26039c25c82ae893f039c0048e4f03a2405c23184fa83a31a2475281d124de40d20e8c0091c9e3bf423880f703a200248dd8e4e83a3021c7c980091c9e3bf43c1906d093e40d442881d11fa6186490f449f8d1249bc75241d186c620943c1906d0d123a940e8804d010e3e4c0048e4f1dfa01540738daf0baa11c491485ff052e1c1c380866b1fee410482285c7236e11042c985990956127c33487430d451a260e8804d0d1240d443e90710e02410243ec0871f2600247278689206a175477e845d01e200a42398f308d133bf40048e4f01e200a40438f930d1240a42f087db88ce44c2344c1d10b7a013443e4355805611b414a41d18012393c77e80f70d123f4c78d83550012393c0e88ff702f600ac77e8055010a1f6c6d98f6c9e6344c48144db3846249e23edc78521aa0024727802b01ce0c3406c81eb206a16dc2f186c9202d1e9618681e48d133c6c0048e4f03a23fdc0bd80871f2600ac77e805501ce03e4042878320da469c2f084fa86ab039c34486851fa60d5481a41d183a23c6a156c2ad1df907460048e4f1dfa03dc0e89035010e3e4c2ea80091c9e49cc94792888c3316b41168f6c86ab021c7c980091c9e00ac77e805501f248143dd836302fa02120e8d18303a10cd634286c883a30024727802b1dfa01540e8808501f208ec7e941d1810e3e4c0048e4f046a3db407385e300563bf402a87850f0642d4836823b1fa603e48d381d10b02178482090290b760cd41a7c45d0d0a183219ac0091c9e00ac0738295202e11d419a42afa24a40a2156c00901ee393a043d25b206a021c8c741d18b6a0c4c04287a903d5021e043925b206a49740048e4f1dfa40f47e980f901ce17bc02a82ad1eda00b48d287870f4a0abc798816f06aa0c141868f1b03a204d2157c0091c9e060403b925b206a0024727903d1fa60ab47b6802d1dfa015407c91a50f0a435491c90410b76021c92e80e70bde076c1aa8305061a3c6c084860d055e3a9426085b708fe405a157c619008a405c2db87da855b496c10f9034810f496c81a925d1dfa40f47e980e70bde05841568f31010e405c1148ff723d2002472785bd01f201540168355061a469478d8783009a440441b845d08ea466c8144087a4b640d40048e4f1dfa40f47e980f900aa021c820918f0012393c01791a50f0a435491c91e8810f058492d903524ba3bf481e8fd301ce17bc1148ff7043e3db41aa80091c9e00bc77e8055207a3f4c07c816101ce17bc92e925b206a0d3c043878521aa087c7b685b709820abc75241d1835210040e842afa4b640d494d83050012393c0178efd00aa40f47e980f902c2039c2f7925d24b6) (ReplayFast.packedGroup 6 0x236c12888d5081e0fc41f988d684a3094456583191562236c08b8a6f0a162b241e88a45102a21843e288590f8e41741ce8399073618841e48a931542418c1ae86d115060ad432589930e6e0b44059905495072a0c8dd907b8c9a1cda831c1fb040e2a0c8dd824f058a4b8a801c20705692a4e1288acb06322ac446d811714de142c56483d1148a205442f877b0fae21643ec83cd15260f2417b83eb0d720db436b83150e120d040f085f903f6090a128c3191562236c20b83d1148a1d641284abf873a0e641cd8207056a1cfc1ae48db857e0c6455882e51506264c46d8a93157e235e46b8aca957f0c6455883f3022e29bc127850b159218841e48abf08260f445228815016621843e29034957f142c564811714de414455f83c906322ac43ac8ac50aa207144088a4510c242cc3e280b104ed236e08b8a6f1506093c2858ac906322ac418283cd11b6414455f88d715961d645628499038a29142b1907a91af045c5378a830a162b2431083c90c9a46ec46b48db822e29bc2858ac90c420f2418c8ab108260f841f98acb0c9a235e92f852720c5142e18c8ab1022e29bc46d88d707a6142c1e083c7152629142b2907b070a47bc96d82e51506264c0e58ac50a521d7c56590b708264ba41f78aa106e21b5c7fe90030c2a17ac33452db9582105c3af8519158947be3ae907785e2105a285c31915624b6c28548d5857e0b1420783f115051cbe2e485c50e61142e18c8ab107a641dc5628499143a142c56583f32551142e18c8ab107a6235483b8ac5093228746fb8aa10ac21cbc285907a8e5f0c6455883d307d60bdc397926515051cbe08b8a6f049e41dc56288d506322ac41e984190c662b1c30e85610e5a1c342b4864d0e7621ac39787750162067c8f7507791aa0c6455883d3083218cc2b0872d0d5e187446d88d70a524b9c563811714de2a0c1628acb25d2093c8dd831915624bb420983ef13262a8436b873710d621bc3e087c920ee03cc15352ed86322ac41b3838b070a0dfc50e8a9315421b5c17b873710d61f540bc8316a5cf2ac41e9926587e20b9420a48d586322afc46a886b24ca2b14558875f07a6235c46d852915964b9c56052eb87e20ba420a52e7a5ca2a8436b83eb25ce104c1f88a830e6e4ba632684d1158d4b9e1c5851d14394b961f7837f08254b8e32682a4a5c3110c26248d591aa0c6455892db8ebe2b14932c517158140d612782c504ed235618c8ab107a6235430e90b70aba15948f48ac491ab1f043ce811714de499418c8ab107a641dc46a872d0aba15945628a451582070481a8a1d070e2a4a46ac11714de0c6455883d30f82499483b838b143a23542ae8565158a070452248d5822e29bc932831915620f4c46a872f1589499605880b923df42a4522472f8d5e1f543e083191562045c537907706ce0e2c50e81c1148a06dc08983230e5e2a4a83bc41708260afc1f8926504ed23563af8ac10a1a15fc2b68ac28e5f235418b82bf05ee10541f78aa08633045c8f7899320ee05840e78a45158a157c83d8373063118c61ef90b68c531564397431994de264c1668631077a18a418c92db09922afa96ed18115810c6631880b104de42a48e48ac902260c6456087d710be4602314d2dd016242a431452dd8abe4adc08981b707be18a6564862921f54b6e2af92db15920f7c0db811315824b7496fc6bd256d4b7630e8623216e1d6c56352b7877a4ada96dc5591022189431452b791aa1fb42018391071e4ace13b83170fae1f0a46ac7c10faa2352957c403071e0c5a932c24f1505490e324900091ab09dc1c983168c631af45604629877a217c43088650fae1f143c0840307220e3c13b80b11e4a47241eb811315261ae418b4117822e47bc08b81610c52264c83b81cf148a2b141ed90530abe2afc56081b720f6154c08988d515921afc1b38631255923561dd899306ce490c46a8ac705a6100c3f686bd0faa0c5c318c2f707062a82314c62915920f7408b8631158e058446d88d7132641dc16981cf148a2b142af92bd158241ec0db83bb06e61af408988d508061fac3f6905d0f8e1f5418b839305ea0bdc55092b702962b2c90f8a830c9a0a9439b81fb0da20d8290fc21122bd235646d88d707ce0f8c56592b7154118c63188629159118c608b83dd24862b140e789928c53058408b88db11ae1c641df899320ee073c5228ac507b6414c2af92bd157e2b0483d81b70ab21adc18283731022044c3248865255a1e041c784030206024471645fb8c6218a42d143458ad64aca08bc345148a045c128c50b158907f61f79264822f487c5658345148a2ac41e792af15921d7c921855d158e1cb43578117154237dc50e81bd1325045e8868a830c9a46ec38688d911aa097c36b873710d621b43ee877b022e2a4c1c29288822f1f540cf83c305ee0db43ba8315062e0d043848251006e045c0fe85fb0eda1e9c87f52d9870a2a4a957d21f15960d145228ab1132606f450e92af25b24a6c56352d9879e0e2c84b840f150646ec1f7864d15421b5c39b886b20be44a456052af85d62ac290fcab1079e487c9578ac4a43f0d148f4ca450a1707144c943459562142c50e83450abe2b1424cc1cb13250d162858a1d1326072c56284d1068a1264565910d15062b1c32683cf13260b2c82991bb037202c40db91e915924a9485b872d082e)) (q (ReplayFast.packedGroup 6 0x69486e821b043e34fc6b1817b0ba211c485391f50e8520c613681a3092a16bc3138afd14b22c24418829d0ffa10c421a812119162fbc10f846f193922c633786110082069c0d290dd186e2fac2d788b1185a087c61f85d1261d22c614e85db00b222be8f2820291230e7c1d882910a9206941d38537034e22bc45881d903c243744488025095e1084464932304da4c5c6248c37187630b498a82b50cde0a7461f892b046e182c5f5846312414c8e21085370a9212bc1d881a3074e31146d28d671afe4c8c15a8d09053a249405c88b4a647176401a821d043e303c6c980ff08c6016c044867123ea489a464c39f07620a4445881a7034a076446448b1915e0e7c1d88291034a0e9c0d388b126224c8c15a81db119323240125323a6224c4c4848549034a14fc0d3932103b6009421084c4a6234c8c9888c44a647099c1368ce2a6434c8414f829b1a194c862a4853f0a6e15146308913853a31e2484c1a701dd22c6457839f07620a442a481a5074e14dc0d38d2b186234b466888b104de12bc20f802503b60ad467b9313054622fe0778c64915f0e7c1d882910a92069429b81a7115e34ac618889119a209bc45884af083e231c01248b199a209bc0d281a72642125468f841f004a076c2c7843d090211fc1224891986234ac1cf83b1052215240d281a30a6e069c0ec90dd004a12bc68f8495121222fc0598890915f0e7c1d882910a9206941d38537034e22c448984bf056622bc0ec90dd004a12bc2109323185a308c61b8c3b00be46842308463187e08dc5f5532384da4c9498948af874e0e7c1d88291116212fc15989130a92069429b81a7264609b44579313004a107c2579325a642125467e829b18d14c8e6168c2318520a6c1349312915f0e9c1cf83b1052222c425f82b3122609b498988af09964c92457c1a304da22bc9919320a64b2444165887a8edf11743b75321834a069c48389090049244e1cf83b1052206940d3891326420092991c0b510f54c8662281d919c6099c25f887b01ea31d298fd31f097235fa98fc5e100ce4c7a489c39f07620a444588d09188a107c2108d671afe00d42f080671226338c13385b721fe1e9c836931fa34e12fc63a49139a1210846bf85e1083e359c01a89131b2608dc60780ff263b118c89849139a1210846bf80670bc2107c6b3846112262024224491380ce17840d387bb240a080c63a829701dd22c62a481a50a6e069c0ed8025083e10842578913188a359c6bf80351162338c10e821f181e364c07f931b88de4c662e991309163068c13388b0922714dc2a4841f095e108498b82690b62242498c8c37187600ec4898c3f0ce6174c230891780ba0aaa489c5370a92107c257826912124c6461b803b084230ec2d885ef073e1a14489861f122e1cc4114921d186608ac22e90ff17d61ebc02d81870f114c6613485b10842107c2f7839f0a6e00cc24a8d5f2632358c34289130c3e245c398921d04561174601805b1b654c66134841f0ce6244c3438d76a62f108420f81a3262e09b4458c909116202d443f5317834a068c61b8c3b185216bc10d821d043e30cc5f58c3f005e11bc02d86730ba617fc4128363011605840bd813318494c566248c450b4e0e7c1d88291186206941d381a7185a0ad414e931304d230a40ec90dd004a30dc2108c3b00ce11848655313834a069c47b88f500494c461348c28a37b069c0d290dd186e17440ed930f004a108461d8461043a46f45f5530f834e069486e8c37004e01040258beb184a11bc2ff882506c64c3c0bd821b18654c3e0458f1b00b6308c986c4bb1875290e0e78a42a61707740ed82b2a61342a402292e2a60f0c9497b46c384b20ae2360c6c10d86168a982c5930b0e1b2a29dc5c724da20dc06481ba84f3150429d850284eb09e41c68274a6072644521c1c51485023e340808ea60308341b052ff87be1cb2318c5650c614b8e2b292e2a5fb0dcc95b52fb8aee1d2296fc37325bd4be6096832ca18b17048628640a5ef17240fc4bcf8aca2f3a97ac57308b2131215dc667056f0aec1d282b695930f5c56452f389a21d92978c75525d3196c97450638dca418a977c14d03314bb62df81f8a5d30fe43a552e78abe41e25e7c12d25c52f1e5958bcf0c462f1a971c3df036d4b7605881132391088615c822105792ac62ae8ab0a5b7192c0fd83f105692f2e35c8bcaa5b3093c16190508223049426e8110a3d30f4484ac3f12129210e16886b9108643ea8ddc20706c1464e1e9875f1bed431e1e990b6a10f0f341c38412a0ef0b141278623017209da831c14f06bd41562b8857e95970fcc3a98412815f12440574ac9825a06ca563c75f0e5a42dc562c5c1010f021c3214ab18ebe42da550c59323252a4e2ac872095071c3436b82f70fce1ce2522c10d0d4e137a51cc85722e21c8250ec5171471236e1a48077218d235e162925e8a170f34209449987de4b4a18cc57721e5094617891da822f094456383191562126450e84d1158a0e2c46b8757159615a408b885920ba410455083ef05e2103c1e891e8822f045c537850b15920f2496e48d786322ac424c8a1d04a22b1c1c5907689330944563849909a22b1246ac6590935094608b8a6f0a162b2418c8ab104a24b641b3862107921ae438e885f0fae0e2c1bf8a1d1542421c08f8ac084a3045c53783191562) (ReplayFast.packedGroup 6 0x9c25c80ff04da35ec33986190f0a1ed43e682d9052e193c0268c99097e31b49028f1b1a0205940bd85ef219232e41a48d428c9f152429b84af1062357a30cc5a70a92069429f85370a8a069c85a90d503d248b486e8d5f09cb12542378430869f1ebc1b18742800f18642d884c10f5e0d8c2eb8891004e12e40038db3241e016c25f8c6c800f001c233839f04da0ec41488d8703c20e7c1d6846d1abe01341978c990626139458540078b6213043d587910bc603fc13680270b76193c05f8007069e36ca327c0270c9e11fc8bc478f8bc60cd2327c4950b7616c42f186850c1a117423c8db300b6357a30cc5d701fe09b44488027073e0ec41488549034a14dc0d3864f0f1e437402585bf03e608d425787fb0c32125469f8cfd192a05ec02c80850f0641b489686f11ae518662f1839f0a6e2c2441590b70d06487422e882d1916325464880590b5e0dd430c8084905b068c4168a589057068c52c8b09105620b60908b3090572c241d383ad19221b1c1b686a106ba2c5a3fdc5370a9212bc1cf81a30e621fec5848a59166a2cc435f812119491fee24a8d3f1ade32543428311161e187c588478f84da009c1cf83b1052214dc66680590ff61cc4675878f0bc6152429b868510561b24257482b966a1adc59847fb81fe16ec3c785e30d0a1b243068cd708ba16bc21887f901111e3e2f18495066a335a327c7fb0bae178c07f826d1122009c10f84bf18ba028c342864f0f0a1e3c05f84950d92335a327c0270c9d1fee10f822919a51f4624a87fa8c4f313419784e706262c2a2ebc5d71122009c3e8862710d209a42d890ff0f4e20cc4158c13008635aa415c29707620e9c308866f0ca217644158043219a357a415c3b1074e43346034627873e0ec41488297105a0e9c15c85490a6e109c257882f10721844337897b17d6189c41590cd10664704603497b80820404614483998260104673482f8b5e009c0d1826921fe1e9c3d587af106620bc3fe88391892304c24a803f14b228a421a48398c2219bc32886270bb24c32416c027107219bc4168beb0086010461b9311185216bc16c90ff11f743543e6482d8cde09b416c87cd105a435431381e910d321a4027804317e521a6601804119ad20e62a485371892304c1368043095e35ac418c49513551f461d883a70bae0ad415c82971122009c3e89311106216c487f87a70f5620cc3e7883905b219bc62484bb1b06016c2338db290730ec41d3829701fe312486686110cde19442ec8c3a8fa30ec41d385d7056a0ae414b8891073e0a442a481a50a6e069c86e84af0fa203fc6248afd219a18443378c3b0bb2016c3288449101220e23e8c04b034e069486e8297004e21a447d866f12f62bf413682d90f9a1f4441683630c4e021464a816102ca05ec65a8d3f18f30d248be4afd986e118c986497b8cde069c0d290dd01121e0c3c391010f9e0b641368c370b5e46f410f8c3e91f731246b5826d092a07cc103821b16122c5c1b68d4e90d3069c0d290dd00b64c3498a866f04da0b643e6882d0c4e12ec6af4831804e152429f85370a8a4c446148ce701fe19bc16c87cd0fa220b41b1862719ae0134644879712f602123cbc1a502c205ec0b28cd319520d240aa45d791220e7c1d8829110624c4463c866f15fa175c4348bf301fe1e5c8fa8ccc8f2f20c457e88690bae2fcc07f839f07620a444488c790cde4c4401388fb21924c5c1148cd326461e1c3e78796a64703fc01385490a7e14dc2a281871e36021462e897b80b625ea98bc02717e603fc1258cdf069232a402b931701120214237816519ae013464453178ba2169c33785490a7e14dc2a2878706c61f3c412930f0bfe3174234897b897648b247dc5cf0bea17a466d8cdf00b6169c234928a90d3175c57e839f07620a44448883118f219bc98881a703d21eac3e7930f10d203bc5f648698bae0e7c1d88291112220c463c93110cde07a43d5882f0f9e4c3c31381a7262e03fc9888891009a069c077839f07620a440d18c590dbf06ac4bd45d795fa0e7c1d88291112220c463c93110a6e14fc2a4854510d2009c6148beb0b6243fc3d3906d0bae30b434ec0590f19175e308866f185216c401390ff21aa208c3d783630f4e07540088013073e0eb49918c3f0bd208a48648c330bae30dc20d86df10321a742d185bb0c0e3134194830f161d1b7e2ec8c3b0976308c327c1871e35175e6198c2903aa0044009839f075a01342de8c25064e168c186869d11f62bdc40c85d70c9e314436f8b12a647174423885fe95fb0e7c1d88291112220c463c931115fa2424611829f14d12bf629b85491122010c257839f07620a444188c790cde4c440d38afd03d21eac41787cf0c4e4c3c98bc0ef18d14c3e14f80f505b12bf602181a719ae125457e829f01de317263cd31119ce312401381e90f5e0d8c9878043009a304c65180ff0a9214fc29b854502ea3c6c0428c7900b64c5625d8d829163068c458530f9892152429b84af1ad612545384a29812e328c08e8a28919312ec63c483191220e7c1d882910a9206940d18537034e437402584af106235ac6248ca3092a09b4458c1ab14b120c629b8549034e069486e84af11220e7c1d882910cde012c02081a7034a437401381f3116209b44188c03192a03fc4648cfd23eb0a742ed805905b21ecc10148c9834e)))) (q (q (q (ReplayFast.packedGroup 6 0x170435091151b7e345c3d2c61522391dde6c58d8f222a361a3b6c41f0842121a378c1a5034604ca23ed2c51a3d02060408d27000e1bec69b870108f91b7e2e086f08c33128c21c45af8b5616b468f804f19a111f669891151a7510be0d281a70b3e4572043c4a30879020661881a7034a021c0408025083e347c01a84211a46166c2cf81e5000e16e41d8839f0d1a117c217828b19a2190c2db849308621fdc3ff906d22021e2c23e8bfb06ae11d469b8d1b045245cc67b447d890a045a23ac05b069d10be2108d23083e347c22f80350b3e18342428bfb00b608d410f8d1b19ee0d3c8e787831a6e41b48809172869f061c0454081986207646688033073e0ec4145859d010e079400385b90102182c321849308ba0764668847f08f2347c69185b7069e1fdc21840818b7202021a7c1db19ee019c2f081a520da4404903844b195e13a40af8333235107960d281a7239502862c88646810f028468f8027000e16e41d8839f010e19f430a81e517f6010401f828b19a2323c32185b709c6124c21a87ff0eee08fc1318d1a83cb021c2f180070b72004400986150b46028468f8c3108da12e46918291022b016c23687850f0642d488091ab0bba34c43508d36810f028468f81e517f611b401380070b7230c41d8839f0d1a0454025828b19a216dc1488785216a43548d5843103d634c42498305010d0a460c18742822b028468f81e517f611b4696802718620ec41d38c8f00a205f43a18785216a0d542c0821f19ee0ad489f81150546348c25d8c6483cb028468f8c3107620e7c020803f0516323c271822b1a5a0ec40d183a719ee0ad44848c6505462bfc52e80b31381045608a931c8143028400340818102183208ac1a701e222fa050c04d191e010c5fd802702fa02842f485e70bca33dc6918d3709d63f4a050c68d0d9102063458d3a800f22440038d2b1862020468f804d191e010c5fd804f19a2009c0be80a108ce348c25d8c6500aa03c40f480bb8f520212050c04317f60134647817d009e33441a781e88103001c6188d2b112216bc040826f19a201040258bfb191e11b40be83550ffe1e2c3a140818a6e152421384af000e30c4695849511220e7c1d882910102012c05081f3161102864168c8e810314dc2a48427095e001c6188d2b092a2244013839f07620a440408bfb19a212542d781e90f5e1ff423684308103068c52c803f0356323a003c891004e0e7c1d882910a9214dc0038c45017612bc6b38081181e010401f931119c6328408a81e5090a364c27180a083cb35fc0f28c750762068c1d38909097e0ad421789a914ae02d4593442f88c208ac6c941e5807e32840d180f50dbd045625c800711220204607804119c60e7c1d882910176359c6228f930f561e4401393111b4a04541d384bb219a31d414f862708522bfa08ad2931b2611f408b4081800e0e7c1d88291112202ec6b38c45004e03fc0408ce3009604546c9842f26360792217c007073e0ec414888910176359c0138c450102338c02581151b2611bc6508c7500aa127a08acd6708da359c0408ce3194211d43c28783216a44042178d7f224a0452217cca11ace068c21784e308f22ca405c8a62822b087c684408181fe3e4c3d78363010235fc02d84630111020608a8f930f5e0d8c3d387930102483c2ebc4bb18e9020607f8081097212ec6d28c75086f028c14f80e4822b3e4c3d783630e863c6c231843681773114013804f008601349888ce3181e328405d811508e9059602b8165010911d60be87431e36119c21bcc7503cb12ec6bf4115988a1e143c190d520da440487f92830f4a16042da8d931a9636a408a8d7f0452342402c91a70f1a31d42618da4822b016c233817d06ae112c5138daf070613a48eb40bb8086303c07f804f19c601346508027086e02ec3c2878321aa440487f81e5250616d41828d931b5211d46bf83570d961a846d740bb88ba01760be808c800f22441cf83b10522175c003805d013614dc021803f0a9212bc08a826d0176125445886190972326205dc043007e009c4348c9503aa09b425c8d5f03d210743d387ab0f2212fc63480a301ea018405d89ad02321db202ec39f07620a4444885d7000e045425c8c0700ba12544348c030b6207a486a88230f1e302c33985d308ca17fa02ec0070bae22441cf83b10522045402e84b9180e09b4013861910d207a43d587910c4e12fc5f64627814603d405f46198a9214dc213845f095e2c9a02ec8910bae001c1cf83b1052204542a4853700ba109c24a84af0c31017622e8869180616c423f84731816301c33985d300ba07a230cc8910bae001c1cf83b10522045413684bf17da03d44d54115804e2fac0218041007e30dc9888c29022a30fc30c85e3090a1a1490e4619984a30a461b839f075a189a08ac5af0ce60aac86a8823097230ec23085d30bfd001e2eb8007022a12e461d4115800e175c44884bf1846119c01380f90c9e30fc02d80890f0a1e0c86a906d022a087c61685e1234d045661485b1262243fc61440078bae2244013839f07620a4407f80070c32045432784bf18e1193e02d86730b4e11a42e9928a822b016c20e80ff04da009c051864f0f9a358c027804d19be32740ea81e90f4e1eac3d7876d0f220d8c05d811501091f3607f84630fa1193e33985a708d2174c413920e8c33) (ReplayFast.packedGroup 6 0x6942dc86430b36167401280270b22139c05f842701020ec41d385b3043e0ad4306845d08f2242441686b50ff21e143c190b5220228a48d587cc9453361c6db91bf18f51fe60448a5700b6350a35ac08d0f0a42d435a8c372356313235ac6b5235635ac6af8db118d11ad66c38db71b6231ea2d9c0070d1a0e7c30781a7034a16e4321859b0b3a009401384e7017e02040d183ad00a20ca42d9813502c2117435a8c2919ae33ac3a187f923551ad608184790d6a295c3c290d5247235bc7c98c4c8c1f069c0d280070d1a16e4321859b0b3a0094013864509ce02fc213808107620e9c39285b308ba11e43078909056a087c11486b514b2040c5148a5694b330a46738cdb01fe17648984a57830e0232514cc550f0a43547c98d768d6b30cc6a18d3f19a6016c2db8db28c1f16cc23c853f084e152426245b3800e1a342dc86430b221832273c68d0b72128c32185910d9102fe2138c1317d602041d883a7017e2fdc15a85db12121eb45f640bf8102109c00385b90d1a2fac27386450c82183c0d381a50b3a166c01285b3180602fc003908d183d02fe24980351212087c5f68bf3014603d413385b7098243d405f45b39806304c1d883a7145216cc5f682b9053e295a2d9c4930976301c2ec8229043e2ffc60b85b3006a106c1cf83ad17e60ca40ea8267061e130458887a70f5e20643fe86b50869295e60b839f075a087c1148bf317fe0ca4133830f15ed28a66018c170b66304c1d8839f074e0eb45fb82b5053a24245f6805f1452012c11a8bef06560c445ff4a2997ee2fcc260906f0f19139e60983b1074e28a410f82b5046a087c5fb829d183e1c945ff81d91806305c52b804b03e62fbc188c4e706222d0a52bc68d034a069c012931312560b444414a29945208a460f8bff0e4a1c1460b4a2997e6099c60983b1074e2fdc15a8777853a29a230cd06f0405109e0038681084e1ddc30c497b88ce11b46af48bf805a00a461447778b72023c2f184c70c19186600384270eee0d1c0408c3f1816358c014861919be3e4c2db87af06c622fc6d9920f00b625ea45fc463117d186634085c50c3217143e8808e92f735ec2618c7090fb012c98347d1898e045a213c007068e02041d8839f0516109c3e88c3f0d02171430c887c91b7121c08b48bf897235ea458c05b221e0d5a43ec4b91af603fc43e48918f9e0b5243ec02900b602243c18793097e486c63847d1884e0e7c1d8828b0fa212e42a2853f09fe069c0d281d903460e9c1d68235043e07bc0f6835d004a057c09c81970306227a434c3b1074e20c6334882f897e0aca3e8c5e3084e020400386150d020e7c1d8828b034e06940ec83a7046a087c0f78025097e20b415988950cd2220c39f82c90822222a213c081068e001c340839f07620a2c2e2861917d6302c25c8427043e2fda213cc070bc208d45ff91cf1836109c60f4619834e069486e845d0972186487c8c0a8c33117430c846321f235ea30cc45d21f2358a1a3c007076206941cf81a7068e18643e890dd05161dda3e8c4b9105e11bc23487d0905f301c2308c028c330d1c22e8081000e20bc418846f08d221a430c8c3690d320e443486191ad521a625d86190ce2335c6348267250623ec98748398c32357a418c82f068e1174040800717d6304c5f9867104ce4a0c3d587cf261e2fb425d8c0708c2300c30cc5c30c3120be1a38081076206941d381a721ba11c45f58c13180619c42308c0709762fb415c80f5053e27140d381a503b2108401281a3099625f44df81ef0172268a3bbc5c30eed20b607c80ff1845201603390ca8f33028c07a8798884f19fc30a85eb0e7e12fc3348bed052e028c07a806110090d1e0408007076206941cf81a7068e109c5f58c030b8643741458bf32526304c30a8701182e307c392867f0c811f4625c8d5e8f9b05840be882d19291dde251808e884f020400381a5034e1c1c38086fb084e43743e68777189a354c675887d2526016402a8db71a2231ec1a592668f9b3144677887d2526016c02a8dbb1b16130c63f4777834e069486e841f222a3154679887d252601643e644279ade35dc88a8d72868f001c38086fb068e305c60f911518350d1e00380810df61c04383802f0fa20d1c3fb90b520da440441192030eee489c4188427105e016c3fd8513011520be4178d869063016410182cb01111dde04080070e0e1f441a390b51046480c37d87010ba61dda417c53f0a8a360c6c58d8f1a021cfc350913a8eef001c21387768fa300bc37d87010b561e141b190b5104a10cc901850d106220bc2e985d50eee10843e8867f1b921f346e247d18b561ddc21087d0905f0d8c412920310621e0c88092270ff619ac4178776906336ec6df91151b6d20be2f6861508420d8c41292030f0641b43c290b50b561f44428805904060a5c261866919061cfc63f47fb80b6112a213c4b9097631249078c76868f00bc213880f23160d1c1488c32868f20c407f8743011205843fd8059034634441a38c8a8ff720c407f808900b61d0c0b88161034a069c0ed821b105e326402887fa905f068c4174831834630946268323026a05840c5808b00ae309a417c8db026a0c8c662482d834a068c0258132905712e46034827864a04e23fdc42100491f4601791ab0862124c3bb87d1097236da3e8c5c10f9a36ec8fc8dc88f9b)) (q (ReplayFast.packedGroup 6 0x1e32070c05101362fb40398bf717f602045f580e1053a12fc60940e197da01cc5fd8c0b01c20922091cbf117ee301c29f83a7075a151460d83650a1213c419f8b4881c32fb40398bf700a601d460385e104061edc3e78123181e1ed486a928317e617140388bf10016068c070825f03f20e2418f8bef0356058c4b640e197da01cc5fb805300ea301c2f082030f6e1f3c03881a305aa26240f68979037e4ae44b7409b80a2026c6038bfb00f62fdc14d83a701b60ec415980e0824709b433982d881c302044c5409b81020144070807701362fda070c4430a7e15145f8850109da266204dc05117f617845f580a30102014c070408180a2020461880fd01e62fec0348c648103040c08080fb17d601a46114051873e068c1d380510102027404d81230466103c50a412381360144040809d0346285404084c7000e0e7c1d384150d1e014482d8537010202741d8828b0136068c3228ac710e1026e0288081013606940d3887910ee0092040c00707620e7c091832f051607c40f7862f03b2079421785a310f2001c0288087073e0ec4197828b03de07940f881d9085e048c31785a3084208cc11b863701020e9c207882d12ae0b4c4a2432f800e01440438081034a0e9c0d3832f03b21714020823703f20094210887920b616cc416c101124516ce4a282cd12090cbe040832f020220b44c481170102099c2d988b500a116ce028808107620e9c48484bf09760ad457b822b0b6522d608081170a920ec429f83a70a6e1514235845f19be48b411590cd13e2262a416c0810202001c028808714c62622197c081022e20b44848c2301f60cba416c00700a2021c1d883a7116a0ae415a84bb105922d60038051010e0ec41d384bf09720acc416c22b12450cbe003805101020e7c1d389091846262c14f829b189230b43408227081e139a091c00700a202041d8839f0246010401f828b065e023c4168909116a3124611829f01f6262a45ac101116a099c4c448b58202068c6738c5d19120a7c0d5897c905b045c003839f07620144091804105160cbc047808701020e9c15c82b5097608ac49181011312298c1338af70b67118466f432f800e16cc340868f075a0e7c0288123008200fc2e0832f07620a2c04b808103460e9c2688415105a12ec86688b5185230946268c4918460c4c50a829f136d22d645a8924905b0e7c1d381a3012e10542a483b10a7e131448482b5044e20b450a8a33a60627a2492c1a3142a2622491cc37187e118461d45b3800e17042dc839f0762014409180410516021c04085370c8a1364396875f0b6630dc61f892188d6045a2d9c3b1074e16cc86681170f67248423587b29243357c2328d628f67117c6bd45b38202139a091c1a5034e048c2c6858f0049048e0038051076206941cf81a7124600942cd81230d1a08dc519412395fa069c0d28923004a166c003805101020e7c1d38123011e190c34785b3044e087420887b3116b099c67947b3905a24022d9c3b103460e9c15a8909264222d498980b91249048e57e81a7034a248c0128421000e014404380810a920ec41cf853f074e097c145821d046624843d98d5f19fa174c03385b3010e33f425f812318d124862108d051af617840338921097e048c6384921884215241d8853f074e16ca3d9c42107620e9c57f82b512124c8449084611a0231b46c192050ce21ecc9874aff88420ec41d38681097e0acc57f84611a0231b42ea87ac95ff0e7c1d3895712420b24207894495fb069c0d28923004a166c210800700a2021c1d8839f186e30ec57f828b046e2bf257fc087186e190c3468afd938a30fa491c00701020ec41cf81a3074e07640ed859d0516190c047868f056a242499093131166248c05c8c54810f170c0218481010d298e5318c3695ef152429f85370a8a30ec133922c93e3333414d8c5c935327c44c080b91351298e1338cd694bb0764020802494b30ec41d381a701de130c15a4a338516190a4e2c461022d26ee22e87da9347307c3928c168fb716e433e90f88f2b087c68046b5830e3242213c17b061a28ca1a3c68b183d039604491190f1902fe02c91c30f1901461a38081084e02fc61f8d9718161ad402887db1a0a01643c687b70f2a03923edc4211b2e06940d381db004a01340258d6319be3e4c3d3879301cb039421bc4bb18e1039607f8055086d014635a8347017e302c0408c3f01fe109c6cb83b1034a0e7c1d381a709760ae4638829f00a243741458cdf04ce268a028c081068e02fc60586b5084e12ec61f8c710146365c14f8055193a108407f8029034a069c3ed8d0503b60094028821b01ca351c3ca817b0f0e3c6a3edc0a300aa03fc2ed80e08d6b0d1c05f8d7b068e02fc60584271b2e17640408c3f01fe00a43ed40bf93760ec4213839f017e0a2c4e286b4945330b46868d010f3231824e2c1d9034a069c21090ce93770e7c1d880bf0516109c1d38909043e0ad23e6c029005e30da05fc427000e02fc263868d0b720ec41d387cd25920ad2416c4011ab51fe61cf83a7081d1f362138007017e131c34685b912121ad42f3860c8d6b152429f84c489cf139c30789a7058a27aa307c2c1059226c2273c9a309ce271205fc0070d1a16e42138549076214fc1d386430b2202fc306822908f216ce15a89090989139e16789ba817f001c346860f034e) (ReplayFast.packedGroup 6 0x1542eb40078066359c018845d02b201040258c0f194206746bf84791b2605f4407800702331ffc3c5808c800f05640208c0f0016011c0038c450066359c078811918e906760ac800b008e001c0188041088600cc118848682b300cc6b3803108ba05646c9848508f2303c6bf802f00b608d46a5821f030e022c9128d0882b305646078233017905660198d6703b200c422e81a50346069c01781591afe1084012805300f2127c6608ca102e2022c3c290b5235606720acc1590ba6016c0198d67005e00c422e82a90f064a42154c05b0066359c880896c82b300c40d181a7188a131c0684033806620b462240338062120460782a9194205f40198ce3034e069486e802908e635fc02d847f1b26174c22e808b0f0641b488087fb240e13a4660807100ee31d46849205235234ac199822d03360562154c03319c6013c018847f1b2606940d18701033b209c6d440338062120460780290066328402680310902303c014847f1b2606743808da8833b00cc650803108fe364c0d281a302720c8c05ec7071a9500ce0188481181e11fc6c985ad08e635fc02d85d308ba2fa40ce920b0f061c0438386fb220236a46a58daf0ff6481c274830b21a63422018c033001602f46b38117006231d403a80691afe303c234922f1b2500c608b8033006233040358079055100c605e8d670066002c1978031181e00b40148ce3188a172c42a403180660cbc05e8d67001620b4622809100620d1a197c0bd1ace0cbc05e8d670066014c4168c4501461bc40488c0f0b66038e07187828de302f46b3882d188a068c4bc81ab194200cc00586f08b6700cc029800b010a05940b083478de23282197c82d01e63112154c9051afd02f608b80bd08da303a05ec03300de117c6bf4033873e068c1d6832f1b2616cc62280070066359c05e811918ea045c2378c0f007e010411c8ca119c6352c19381ab01e60c344bf4119834e046205ec0331ace16cc003832f1b26069c05e8119897603bc6bf82a90ba611846848067135102f60198d670b6631141978d93076206941cf81a7022e11842378d7f181e108425c8025068e0a4c08c40338b6631141978d93076206941cf81a3034e107c86e82930066009405e8119097235fc232888d117602cc481411998ea076c68483b103460e9c6d282bd0546220445980b311e902f62d9800700660cbc6c981a7034a107c01281db1a12175425d8d7f00ce11944d440338b6631140d381a521ba338c0198043009a303c6508957092604646bf84bb18ea028c078805502ea06ac04280bd0f221e1a08cc32f1b2616cc622803303aa001c0d1841d0ba611a402d89a918ea028c078920f130227cc3c281190ee126a60d389ba92af069c0d290dd065e364c0218c0f076216cc1cf8293000e31140d189571afe174c234805b135203c463a89bb81de0a5c1548449230e34224abc043181e0ec42d9839f034e069486e8293188a0cbc6c981a3097631d407884711351248e4d280b9139916ce1978d93105a359c2d9803d181e11bc08b45b3865e364c4918d7f097236942e88421105a359c2d581a50346069c067862f004a12ec12f8d0903b231d4671805f054600ec2d94945a0de43fa491c32f1b26248c08b482d809220b2491c46908c2303c6b3803d105b1294876432f865e20b4607432f865e49bc6b3802f124634ac4a28ca112ae338c2db89bb1a1208a46a5817b04c61e9c3d7910106c63c6c63a84bb097e35fc6d2805b0bb225b24ddc32f12462514650895719c634ac02c89bb0fee41b43c6931f1b4926ee9378d670b6e0d524bec49301a925b6231844892af49bc6b3802f034a069c0ec8047043e08d40128d091a96108402c817b12ad2516491926f1ace00bc1d881a5073e068c0d38045128a0a340ec821f03da00946848131084201640b089579afe118c8cf49458346069c0674923a4de359c01782310476338c6a585b712461ebc3fe892505d60b7c8a68c7506aa328402290ed099203dc0df4925a4de359c2db81a3034e033c02283551941248e2db81a3034e43fc131825f19420114067432f988a001c4918d7f097612e463a8da5014620b460780f100aa08941978d089247045c416890588ce303a45ac463022d20b61d8839f0346069c11b823d00a20a3401e80ce8c5f06940d381db00f6009230cc5b70076445c87f45b38c3243fa217c05901110d1e0d281a714b90cbe15185db22fd0b662d385fe837f068c0df81a3146507962ad83cb0e4106fe4bc80e1838e266a04dc05117f6026c5f6807301c2014c0408c0f17d609b425f8bf717f6304c091c66f037d0386070805101362fb403a8c0700e62fdc2f0807117e22fec02983b1074e16e40f2866b05b2304c15a829d02461794306845d0f1a465490342d98c2a03842f181e50cd616e4028809b17da01c45f8807317ee01d4603801900360ec41cf8537065e08d414586410c1a11744148c1b05b204ea197c07117e201cc5fb8075180e2ffc19b89bb23390b6639f80ed0cd10796070805101362fb403a8c0700e62fdc0388bf117d62fec29f83a7075a15140f2826717e608d45ff835b066e0b6433e850109da2e6a16ccbf717f60ec41d38c13056a0a741a38b4c83cb0384028809b17da01c45f8807317ee01d46038bfb0102014c29f8545037e304c33e850109da282a0dfc29d23ce))) (q (q (ReplayFast.packedGroup 6 0x28e02e85e70146001a0cec5b704c503662f380a38b721a34046c4790c19017602e847100ba028c003845d238a06c202ec05d1a4e023468280d91af60a5408185e103390a5609980a281cb0764023802481b3028c046805d1a0a349c02c80d91ac600bc15480890f0641b43c684b91b2d023602e80a31a4e03646b180e5084218bc0228047193a337c2db82a91dfa0a546a38057197a31e40b0808d0f0a42d41aa42a981f210da14ac05d0146349c06c8d6301ca1084317804719be16dc01781a3011218643c2825f216a25f421840e5800e068c0d38d7b052a039466f429581b2358c0998045193a040c2db805b005e02243c290b50529036600380d78b8601242eb405d814601fc00380d708420174013802f005a00ac317832f0551017606b84b90146035c02e8421056218bc0248045008e347c6b5867101b203e425d8c688563028c06b805d063e001c1978cfd14b2016468f8c6901f20ac4044432f8b8642aa158cd1f26420ac218fc007001600c202ec05d014601fc099804704890ac63c1836320da2094914832e80bb035c21080a30c5e011402e831f01f20ac425d8c58863f12ec07b8c64856312e407c82b10ba219c491d4165991e03e462c405d8146035c210862f008e01142d5816500ba323c90184b91945017602e8785216a203a158c5490a7e14dc2a288c882cb002c4118825216a43541b184330112023402b816102ca321c63c86b482cb0ac43cb40d999ae32542d68d6b0ba217fc411882521aa0d8c06c808d02ca34fc0b08c7919690ac608f81ea8553335c64a85c5051207e418f824881af028c15485af0562009c017802d000e068c0d384a901ae0a249268cd685630ac409945d7895a1102158c007056212a42eb42b1808e002c2a4853f0a6e151412f82b121aa0aac916810326310ac6158878523f50ac60d3805b00b201546808c6d056203ba2ebc1a301a916be2d78d22841f068c0d3820e8b5f016c00381a3034e083c00380310ba6068c0238cd10bae012468f85af0ba625d2154c0a3000e0aa4691805b0062009c2e980070346011c66884a90baf035412f86f08553001c0d182a900b6174c2eb84a900620354013804704be339c378c2ab220611222ebc5d3000e068c33885d7095243b406a80270092011c12f8cd70b5a245a2ebc5d300b6454c90142a9800e068c6c184a9006220b406a8027008e357c12f8cdb2406436415540e38512038a107c027005e00b468f8cd1095a0a2406b419d804e44c2099c031000d0396144804701c712a406b40a3800e014404080530552028c03980710266175c07280e3185a340465580290ba602243c19101240d038e02880a300e604cc00382a90bae03940388053010217540ce87cd005200ac6188c3b184e038c6248c25100a446c2d48c3323fe31320cec5d500a2014c04080890f0641b4914819d053a44c4691419d8baa02048988d8281cb014402980811a4e30fc6828d9700520392099c4bf0145038e61f8c27185a3144234882881470aa402880530102001c10781331af631b461d80a3033a038c90746ad8c2a006400d839f0a6e1a26356868902751ab629f83a7075a151435687250e91067622e846f033a357a099c05100a6020437884690ba61e6403b91fd0ba611a4611880102651e66234805100a61e640148c311846468461647998ba611a404091308f2716ac21847878bc22122378cc71187e0144233808100a600a404487830f26486a344c6150e7e19fc334420f855201440298081000e22fc2eb80890f0a43541078d7b1a462bdc1558cda841f020445f80070552175c98c805100fe091410780770102014c45f80070552175c044878322021e1486a80191a4e337c61f8c71197a3e4c6d98799103e358c2da8d971b3e21146cd45d788ce11746bd846f107116ce62e91bf19cd0aa6028807f00f60aa4122449f88e64b121a3c5db0f1a080c1518c648553014403a807b00f2014c040800709720c2c1548d2d1a3e33dc6328d27186211bc8c442a985520d1c63b8c7118c24904634434782661e0c1b1906d104a0cbc428924f1b2d0cbe6828d0d240633f2185c47303390aa6003845d033a11c40d8c46d1ac504ce046920f0265067625190d682d328a467b4159881a1d92099c169184d02f60a781948067068c46981c3115900c625490ec800f00c40ac8c0f08f635fc2428d930ba611740d280070fee440490386fb198236bc383806b1a960d340c68154800f00c40ac8c0f090a364c0198d67000e338c2db803b08ba06940d18295194200fc099818f017905660ac8d7f00b600cc6b3800719c600ec018845d0a7e15140ce8cc10a0205c4045803100fe056401984871afe359c22e839f0a6e1e143c190b5220246ac1ab92071b5236bc2ec85bb0d42477c6d286c50e7e42da0cec03100fe056401984871afe016c6b3800719c600ec22e819d0d12022430c8d090f0a097c03b90b5044a2494028419d806201fc0ac8033090e03dc63a8071033a05646bf805b006211741128d090bc226a20cec00700620ec41cf81a3051a014426380d482b300cc6b3800719c600ec018845d02b249ec0ce8ca1000e338c01884791b2600cc6b385b7007611741da8549034a068c29f85450f0a42d486a843103d60aac18281b1188a02dc05c8978833b00c423c8d930066359c22e849f02b3) (ReplayFast.packedGroup 6 0x1724362487987ca2a2a434c2c705a62d721d8c3ab073a0ec4074485587560e7419448518c422cca30dc48f0c352126575865515a11a9e17d802489e71c4c874854b0be21a9c27986ee905b06dc41681b881d3420407483b6908b0f8c5544839858e0b34580482d808a034a415c1b9036e01148a4482783da091240fc58b0b0e1bba400d06f03d51fee16982cd16791f6e103809d04911f3630f90610cab187c54946538ca619542d14799825a0f5c0dd479787ae06da3cac25305191e261f688d6836311840d840d98bc2036216cc5d505b10d3e02c834e88eb119c23a476d88ce22c239dc04d22250d562e383548e1f0fb4963432f85c60cba047c5b5011d183e163860e8de30fdc83146b587ba4a92356c3d525411a26238926a8cfb016493f463980be469a309c70f0c250e7e1f5839e8c5f019c727462b8b723cc230cc3d315950abe23691aa807300e415745ef8aba4afa2ebc3bf20fd16ce37d8ffe837f17140df41a7863a069a0b2c5c702c916be210862e8b030f4c55845498aca4bfa241c483247d14fe03d917a8a77013c8b6449f8e22068c1ef87310c7218ac2a584db0b4511f610590a088a3435c8e2828a887306e498480d2886f081c8af439f8ad641121aac4390ac614ea1a3c5f109e6116a19ec3db25790cbe105865721410c7e3b586ce8627417439d87370a5e0cf43f043118eba42ea15cc3f5202d0ac61d5839b253d0aa615a82b9014a49ca14ac3d5234a0ca2144c3bf2301098e31e8418837f011c14481f8836300bc2d585d30362022c3c28783216a4404219850d0ff506c62e9802f0b56147428992350865069e085928c82fb01649144165809a1102099c03b0b6e10ca072c06b021206240ad40d9a40e46540a0409b834a069c072408f862607aa040c3050c9101d6251863e80a712e415e40318102014c03a83b1074e00c415c882b00a601d40478c0b01020e9c018930b0266026c221846501b2012446d40d9834a069c012876d022d023e003808107620e9c01882b90d021854159805300ea026c25485b9043e49bc25c91dd0c7e2fcc6018c0704be00ec22f897109c2268a018c08100a601d404d800701b2023c34685e9043e05940d8803082cb08a404d8bed17f6152429f8c13053e13145ff926f180617a41cf83ad084218bc23c8045243a2fbc1938311182d023e06c805300ea02045fd809b000e302c0478c130ce217440b28c07084218bc197804518062fbc0b4c46b247505962a4853f25c1023e029807518160364099809b000e12a429f83a70c2a17bc340866921921c0460b85c1011e18fc144872504960d2c3a440d980a601d40408bed17f6001c5fb805f01b2301c0b28c0b08ca46820b2c05300ea001c0408bed17ee017c06c8c0717f6026c9378c0308be468206ccbf701362fec19784b91806304c0b280d9181505962d5846b219504ce03a8053063e026a040c05300ea026c00381a3095200c425d882d01aa009c0228047180e300c12f8bef17e6117c8c8407582ca001c03a803100a101d604a813300a2020403a806f000e264c04387b280eb04cc02880070fb601bc03a413382ca04ca071c5b701c500ce019887882cb002c01e8050822b019c14a40e380760452051c0672109023601d85b721fd01d62a4853f00d2131202ec63701a1014e003816500a6028c02e81bf12f5014e003805d0b721a3402985e70119014e003805d02ca038c0b4807502660144040805301121e0c836817d00e634043c684bf1b0505f629f81690a6e15242a2800700ba05940df8d5f026630ec03a80e30102014402980890f0a43547c9922d0f0641b40be8d83068e1e520bec17d0fb505a6003805d02ca05a4071c02d005e068c0d381bf0f9a038c66b416982ca001c0188168841f006c8934169800e017408b8169097e05f602880190b72178c00d86150b4619f41d883a702fa0acc33484c70d5a18fa0bec21f223e131c8ee416980b602040448783220241b403a805d02fa05a489885810bb231246d9821f0b6505f6040805100e605f20b4c44302d24c84727417da35e44c42ec8d0c822b10c485790fe80eb001c0b280751a4605f402e81bf1a3e00c40178d2300b614fc2a28051010202244588783022a34dc83691010bca45cc67b820d00ee140437741bf88fe4b120bec45d08c611f203ac165000e01d4236849f1a3d01d60be807518ca10840b2862f19ee01640df8c31231212e469641bf82fa01e4657817108420594317807519ee016402e85e7000e083c8e3808b1a3e1e143c190b520da462c1a38d311a5a19f4228921c82fb0594099805082cb002c028804902ca347c236816502fa028c691417d801601440228165191e011c66880491a3e009c003805d00b605f468d822919ee06fc2f181b1052e0a520dfccf71a5a098c8428c6482fb06740bd87890f5d0596051805d02ca05f41cf83a7022e040c26681bf0452103a0bec00b00a201244bd416582ca028c003805d0552002c028804919fa340423180271a1a098c2ec929518c10596051800b00a2012402e800703f601644bd82a904c64c840b2878320da1e3410185e11b0505960058051008a009c044808b02fa0592154c68d0016014430a85e310d2199c0d842958bc247b2131c3b1074e0ad448441b18022004c2dc839f0a6e185433e85a30cd21a2431f80cb0c81)) (q (ReplayFast.packedGroup 6 0x21c431886b50c3a105454583ef17be2aa2139c1b515d60f4c4389265215202c497181130c6218742a486af097a2b2c5458a77153209cc1bf8aa8897b0f4c20b8413057e0fbc1f88a8b10e22aa432686310c3a219a139c2f7078240d43e18a230fae2efa0dacaed036a0d9c1398a1b14c62d741f383bf15d6322c20187ed20be21248298afc8627327495841b595da0c4c5758273036a298c82984bd16ba0b4c47488ed05be414c26c809d1c4603dc07e8ed71d0e031c45d8125209d12f655c83bf05a62b4496a8a8a836b0c4c57582730cea12f45ae8a77155218840da864506de3fe20dac8ed11d2298c93b8c3b03692d761398ab8897b298c3fd8ab907ce0efc53b8afd15a212f44244afd94ee49dc6528a98917f158c0958ca28f3f051c3cf44bd8f9a21842fc820709b21f1404e88bf17d106d66ae8ff9095206d474980f31dc906d62458563034612f4254854b036a043409588ba94c72ae40e18a4c8ceb09cc3fd82f314ee2d74545438d8fe60e7a189ca1b04e72bb41898273221a2bac1bf8afd0cea414c5458ad10c9a0b2c2ac861f0a5a43dc33b80f3071a419a33ac38b10e10c4e9448272860f04b45318ac884e70c4c1c58aed14ee09cc57583c9082e0afc1728c3684e70c4c1f7908715322bac3108417057e0b94545864d07da0c1c139886b107e1cdc37e867486272bac53b8aed05a232bc1e4887107a20dfc554831324ca2a2a657c3c910e20f44209841707de0fc415f8c3795520c4c545450b870a142a189c64d0e1a18841278313107a19da183cc37060e3fe23cdc14d00d20662184c19f0f360c240d64be78c422f9a655c2a31f0132a61dd8316994b18842eb4ca3819206d2650c049229132761e282a1a0ba0a8429790409933309c4d44c758be2441a616c38b23dd2f9e35c871c97bf1934165886790ce24125eec57318592efe1b583169543003400e81368eeb4b8c98481368c2b2a8436542738c420f2482f82730a561c82183d0a50c2a31d2139c24f07921c2c3e08775060e09ca428c85117be2cfc3118be690a32efc30f8850977f2f7459e426387ba098a065c1ef01952d561ee83b690d321a45df8b54992b171c3654c91803e006407747f5879e1fd21f4c3e920792f8635e8be096ff1adc5bf40cb81960a2a355c6ab09ba0c0a5b1cc9116c62db2648c37306da2e32647c2ff06b9322e55c82d315d50c5617b831499130b7c10383f521410c0638a8301076d321e00e800f01a1320e35f8555023e4ab2150c2f7054131fe1e2865498f707bc04b824a988b07640ed8242977f21a41658bbe87270e4c17a8c4498f300f40684c778c3e14b263ac5870cd131c617e835e98db175410242a18e1a1b5c1504c698bfa1c22632c6e523e531261218c49049131861b98ab898bb172402381f8922f1a8437546bb87ee245a359c3ef06fe10422c2c6b30d76161262cc12118ab1af418b4c518bce168a5b1c36f16c50e5e82e870e86130c34184839704e12d7e022922123591e6e1e0879a96971a8498286ea95fb2bf45a583eb16bd2afe55f840e886f10dc15c4c3b95320da45544437875610da3cfc2fd086d1e6e3cd879f0fc21f1461d4c4d9f4e43147d14c4980824bda622c35d187f07ec1524c3b87260c1c13847358c961cd261bc64d1ff930ce8479099068930c62df828e97cb0bdc435886d0faa1f7418b816706852e7e2dd86c693e7007c00880d08db31b644f98b9e8db31b5c36c8be486230fc41748310985b131422784d898530ef413b4c27802a002c0694c258042004c0674a3b9476148c28e8bc8947728fc28d8a3a984718942148497892e1fa43144bdd8c4a2f72132c2650e39307e25486448ff71fec59082d1177d306e09f8ae2982717043204c0f8be61bba605c1dd03b60ad2603c3c905a2188442b91710e39300e7d18f3d04de39ea5ffc5c50c812fee33086650b452fde248882c95972b2c2a44bf38d42426c3624bf189ba152a5f7c6210c9a369a5f6c3270b920caa5aec64d16ba456c7ec4b5d8c4219347ea90a51fb11c8e1e4827722e21c8a41cc83916ba2d525f5c3c923012fa605b862504e92e66121824b00da432230bc617076d2d7616382c316412d362e290a486270fb43e3831285430fa482e87d905421f8247ac3f311e92cd62f490c896530fcc3ab9086854f19341534b278bfa19ea57fc5f10dd52bf61f483ed173d2bde1f68aee91eb1d5c47a4acb86464b8a563c25305be0a32296c2cb07da19342964ab1a29a002c8994a938aca42a4143873094c70a041934a5d8296487a52cd18f082124161f4890494671d7420b4a299d860cec7584a0b84861a2c20b461b8bf6186c2d149f38daa2e624f8c4c30a0926ee02e828a825f0f5409780c7036526a601e809e9347044c19349938bca1baa4c0c5fd0cf1056e035815a92fb17ac55086ea92f700f4145429587e6104a0fbc1f7052925d62f1866892e30bac82d496d8496090c036821692af031c145492585f6042419349178dca1d32484c52f0e71241636b907a85430a8439b425b84b6186a481d089027523d632c874a91b718cc20c48d78852125a464c71704ae0eda189c313054909ce310824f04e522fe0f082468e9715dc3a542a187260a841a048bb81da4822458d14d00164522456c6c506512236362832a8fb704a4097802485cf182c17387da9103) (q (ReplayFast.packedGroup 6 0x352438b83b30a8e1c541da853d075214d41d781d90b9611dc63a85a31b420d742f68339056a366414e8b4699fb1c5c2a383b50a7a14d40ec8cfd0842345c2e58c751a11345e38b83b307521c4c68b8cfb1a82175490192271aa219ac2f690cd0cd1345e21087170a8e1c541da853d0a6a076468b8c750b4617b469186fd1ae9348e90186fd1b79345e2e285c91a2e175468fc7031a25345e85387031b5533f667e87071a8a33ec25f91f118cd34462e985d51a05343637e8d149a131c1c682c6fb1ab133f667e8d018e0e351267eccfd0e0e354267ed2690e0e33ea679cd7d1aca118c60645a98b5616a46b84cbda50a134c9384a118bc218e4837808c91f70f4c65e42d791f60b5a4ffc26921fd27f64ff8a110c4a27f24ffc6230c4227fa677c3d10365019603284f108990eb66778cf31c91000e0019164874f0eb41d3835a99ef3f1422f8fb899e711b48054cef88be119c71e4ceb80524802673c5e12245338e7f7845f1fd5337e80c845f2055336e01d923899af176440c4cd3a2021132668cf8d08be3e225ebcb3b0c4a2f5a666c1c5149d29661e78a58998b0f3461d841299833da422f8f5e8e570f4c3954cbd8ebe1cb265cc55f037532d61e9875f082932be17583cf03f9328e167840298170f4c3ae88da95270da4201465f86e6197a3f3c70d049e1f9c387479f87ba2a4a173c38305cd06c602d81b088eb00b423a466187061e7a047c037011d096e330825a893f159424f42a998160aa2541c3eb15050f561ea92a28603069418041f78b7607da0e6c1cd11390d7e1cc835e824f145c5244105824e041264ec5691341322e1fd83b68cc715cc28045398a72198a22dc07908b5186e2fa85a284af168c12b861a98c30f643984c3b87460e641944c37803a003c0694be183b22f8260dc5650e612fb61e6912a97d30f541778385081e0e9494f47db8fb606da5f0c1dd05192f7e30e8030820b13740824bd98aca42a40528438977f16ec2df832892df15e4438896f038225e25bfc50f16bb145c56c451992de14644cb4a8183b22a025a6c0b5148110f621e80110b452bf62c7859d0c8d041617d81048143161c050400d801a002c0774a8183b60902536c5c70d8922364468a6c838f290c4c881c712f11a9e1eb81a321021a9c1db4a6d94da2a0416189908b27164c2c386c4915b07640ef88ac95431484537c517143d240e28b8ade915b16842c788ac8e47093c35b86250e4522364468a69058e2622446c2c1059a262a434c517132d2126537851b14e51fce96c8a6c8dbf146c58f454f8aa2153c2a68bd88d6b15e450d896f039a2642331c54109890cae19586a117da223232fc3e70fe60d122cfc59f0b1a1b2a1cbd035072e1efa2a9c70f21321952285c1b513350c1e0a5821106c109ce0d18306836b09cc15f8553036a1b3c43483d124a909ce285855304e6286c5e7855304e6152431885c1034606d42bb87130aca422436f87470cbe198c47485a309661a8a139c2730aa61ad41eb86168d6b09cc2858a1b036a15dc2a986b50e921d1c1d18617071204b419381ed169a49dc4288fd48d6b09cc2858a1b0aa61ad476b861701ee49dc71186ef813a136235ac2730a16286c0da86cf0aa6185c1c4812d0dde06cc93b88b08c2f19244ab8fdc8a632124554450b84e6154c1e8925503690c1e2b2890284e70c1c2a98273036a1ad436782f2860f154c13985490c620f7c0da871307e6104c17282eb07be068c1bf92e32152069c30b42738aa606d41398aa107ae142c50d838920f214c43a483a307f20c1c179450b87e6142a550c1b50d9e09cc2a981b515420bcc8298aeb15da2a642bb83c50e8e192c87b8ad0954309cc0da83f325f509ce13986cf03690a562fe8116850f1724363427384e60a5411d823907120e2c1438aed15321ae432480f71cb10a1e324828712ae3c1425f9048850f192417989571cb240e407e8aeb1d5a19b4143904292af255c5f08b8292af1ae45bf429584e6154c0da829505e61bbc5768a990d72318492146ef87b604b40f688ed03664be4193812f01821a8436281df05f20bec2c380250dde0c66048814d032109ce50d81b505d6255c1bf8385063215d4879864b14ee450454c827315d90c660da83f30aa60f443898319034617ac37785990d520edc92c825d154206ca18cc3190369255e0da8553052b0f4414a47fb99221fec2d148499836288a3fac1ef12ad0d4e063812b0365043e1a9810e8aa7298c2a981b507e61fd2421c01d002e03ba3fdc20f004203ba3e1c577097243ca2a9c55314c51d2e1218241013a18322abc30f061a3c422a9c553036a21c41c58618821f043c18145538aa6298a181c6a90605154e43881b507e6421c54c8aed14ee06d41f98aeb04e6192c3a542738c42210a0dacaef036a21243e185570a9218c498492e32152187409280b104e6098c35a80c122862bac1698fb911d223b456d8ad1004a10a42a981170a5a024c5458e23117603dc76b4273836a155c85480b10f864b8c08986310c3a15243578bcf109209cc3fd8a771532318495b486781da0ada20cc3c3083121261398ab88f8709cc50d455784e6298a20cc557205109ce1399299036a0f4c1398aeb212a0f4c53b84191bee2aa45ef8a8a8ceb193443344bd833e293220cc61d0c461064568427395d606d41e98273221a) (ReplayFast.packedGroup 6 0x1bac6644005866e05bc002881d23a235f2002c7150e261ee43dd833106c6001404584e9005e1bcc6ba40398e2a1c4c01c4157800237cc0328231075e0ea41ad87130b9e055c6838bf9195a340c68a846918a61e0c88091cd0895314e0b784690e86022c617802b0502323443e8d1e82af00046f980650462055c2f58da1183a33246c6846923a205bc3dd836317371d0c045870318a600ac6e1828110fa329a0abc0011be6019411883af07520d6c2fb8157066e32fc2c387150e221c0c3628cc682af173c1188001040a1ee43dd833106c620240ab84e9173635f465d8c0902de00145cec45d08de4a146b04b9b8002112c22e86db08d228be9428cf28db711740008c0d08c24a146024065875e0ea41ad80010a7a150c12480350db6173c30185e30bce14240328b471b9501966f983a9075e0d6c517806507660ea415a87131a4a340c6c28339053a2d3a032c3b307520ad43898065195a343c19d84f1169e2e743268b9a80cb1c4c89683390f7620240328cc3169e0a746584b4f96921b545a74a2f87660ea415a83af06b6347467d8cb31a8a354419f84f1145d25066bc846318411b6e0ec83af07520d6c00082490b7e00d438b8715085a168c124853d0a86108428483af07520d6c62d86db1902250460e8d8d08c635d24a0c71312820ce419f8cb299032fe4681846319fd316e21083af07520d6c22e860b10522d1c68c853d0a86108428487131b960ce44a0c9430daa25025a3c3a107521c443898951881e1d92414ccfb196635144148d588db714f42a184210a120ebc1d4835b0e2624f44a8895d0db6356468a833719911fde3fb8c0508ce35823fbc45f08da302201ac7150e26264a000c71507521c4c1d7821d046600041ad803515fe0ebc1d4835b0a7a1c4c2a185010dd900d63fb8034968b1c0c6e14a2f853a2d22440c1c714c6266a222cd5d0dfa372a000c4450002117411991eb1a1200d2222c2330002111401a447788ca11ac6b0444588ca34020abc7130dd900d60008233045e087411b87131a92341c69480351afa019c2f0844506660ce46d081570bd636643c687bb1012051437644459a921c54388871308ee111442d8da10df222046ce44459a52341c1d983a9056a366414e844488ef341c6be83b307520ebc1ae81570dce17ac15a8d991a520a746a483a10752103c200851116a5055e216845f1ac900d611782371a520874683823302ae00d46838d49197e0cdc1d783a906b60ecc23b84c3056a111223bcd071a9232fc19b83af07520d6c1d98a2e82af08dc10e8d0704663524000845d045e0ecc1d483af23d636841ae833902ae11dc517c2b3088b34a46a483a10752111223bc157046e087468382331a92000422e91eb1b420ce41d783a906ba08bc69483b30742130c15a8445881e10045a24157845e08dc694821d1a0e00d614e8156800308dc0008035088a35f201ac001046e00d410e92491a0d11160008237006a41b41198d49043a341c1178d29088a32fc38a8713097631cc14d805f0c7207fc89685cf066632046d0444580c6207419b878d1afa07fc0abcb471b31000601a910120da08cc117821d07520ebc23b800106b6055c2ea9205088a018c0a0878d18ce354490384c31a89111638a853d0e26150c6598c5b088a332425d8cbb0a02019c379878d0bd6330a222c339239e080465d829d0986330a0abc21d000200d48808cad02ae34449038d0282af000410e8cad046633ec1d783a906b614f42a181570be2345428184ef0676492c04e8b8e82af108438b871503b2168c2e48d1e80731bac68a4001843a08bc119847719fa208c85a80010b9e175401c8d10800308bc119803508ee41b40008157240a28bc2224c8189fa1bca517d10120da1e3410283330e0e1c543898d510bd61bcc27484fd08963512222c03520da1e34119844518ce354426192491a89111601a906d0f1a44048968c811b7a130c8928d8c82af000410e80352202055c2248d0282af08741198cfb02ae343201cc21d0842010438b871503b210b42d18cff0b9207d46898039191a06248a740018fee00040abc47b23d500063fb8001043a08bc119803508ee33f441190b520da055c0338d23088a28bc14e84bf1b0928be51683a10752103c2008185145d11161d983a9056a17ac2168d61101e462c64d8d8903121ec20abc21d045e00d488083b30752340c0308c6302ae12fc15a41579a06349c0308c6300d6210c22281569a4f027408b4a2f96a202745174d23a40a019c637444589d211125acc6fd1b1928b66a2806719f51fde1198d0888ef1c1c68e4035846608bc11b8711006a34a468e87031a66172437e90b91a7100d641087f7046608bc10e823719fa352468380351afa473c11b821d045e08cc4108cfd0fee00d46be8477022a341a23bc2371b4200d46be821d1a0e1c54389829d1b324674199885a885b1c5c38a81d9083e172c2d14035846e08746838233045e1c5c1d98547076a14f41d4853503b2108423b8d65145a368463a85a50b9207c46ce84e1231610b401a84931882461423d82b318e60a6c5ac4a2d846e087411782330842352438b871507520ebc0ec86d106ba28b42d18d178b921be46ce4b478536130c6394a2d9a0e0ce41d983a90bda0ad46cc829d168e114c04e8b49145a13bc0bf8cbf01ca327a23bc4211a0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x184c4358905178a0e145c34283828a1c0469941458e2a1c440514075809e001411680750e0234cc2e587150e220c84366407580b21e340279205085a01d4410882506c633ac0a285ed050612fc6374283809e016490c8074828b172c62590ab2492361203ac0590f1a10b42e5804f000a08d411680010e2e1c54388823100ea17ac6d384a30c8e1c0441382871b7101d611880590f1a481421685cb0e2e1c4414185ed028a00243408074850710b42fb830b1b4d08c633982d8828b1bd421687150e2217dc25f8c7d01470c84143404f8146001411a8001181a341c1168d2900b2013c6be84b90976366463985db0f1a03e43dd916506c64832027d26923e2013c6cc40a3800a08d40008c0d0de600e2027c4bf18e500161188291009e001438b87150e26076405181450842168c2e48d9d050613f437442838df236820a2c2310522028c2168d07009e00046be8cf3055a368468b82828147051414882311a0e01640008249009e001438985cf0b2a161c14185f10bd635f46cc86030dda0ccc10287bb06c6028c620802901fa181600080890503117451740a39b3235f40008047050207e43028c730146117421f8cf28c0b0a0402383a10a6a076403880a50fb645a2301c4e9030e119c7e980a3004e00bc014802b18e635946208c9f00e20a0439d916885070a44118804f1b421c543888b9a8463013c000853d07520ebc2a181d9046216fc27282830c061794302835d0cfa13fc1d083a90e262d1c20886db17262e3c3efc6d51b951b6e389836f17521b5c6e5467d83b216fc2729285168e25046c8428383b216fc2728231028a013c00287170e2a10b42d182831ac200bc33e845d0c1a1a546c8467d8e2a1c4c33e86e90dd6053c0c3889e8cfb340c6c68463a3661eec1b1834e85070ea41d7867d005e118c36d835d05060ebc1d4835d0e261f7c403860b12ba1b5c49e4807968e34623efc33912861b5434442839a7234542f087df0c160a0c9348dbc8fbf183449e8371227e372c14e86831b791b6e33e84630e2a0e841d487110e261ba437584e9029e0ccc3448187114e182c4a88d188d13488c673467d9af2169e34a8b46828b0a44027800103b2303411885bf09ca30240a2842d0b4d05165fc85e100ce2ff41d983a90e260ebc2f285e306ba307415a8c15225a0ce414e87bb169e20240a245a789ca30245fc85a7183a1fdc156c5e100ce1c5438986e9055a1baa2d3cc0917f20ce48ce845d0c1a1a5461044e58e2e1c542108c5085231c1c02741578b961c5438886c480cb1c0c60c404f800a00046008cfb00ca350421684e51a8a179c2f682491a9235442d3842d0bda35442f38d4900f2013c20f81d902ae2084412906d06c619f463384710d12324c0848025014a0a4461a469f8e221bd42c98d5482af10b42f38d490de6055a272c0651a8210b42728d490462180c348cb471ab913960328d41085a00046008cfb00b217e4234824909ca48640abc2d91a9a055c3488d5c89cb19ac0ab8d4d0cda35442f58d0480cb01946a284e51a9200040d88c0089cb000460080651a8a118c67d82311a3a13942f1869e89cb347467d84e50d3f49a46a844e585061a0c6ae42838e2e1c4c33482970229019638b871503b210840328d490b7e3142032ccfb000a000460080651ab2177c21085f908de092414185ed1aa2139491385a78cd619b40ab8d4c89cb2084836867d0976319a141c7170e2a07642d181f50b4d019638a871309fa17c4374400580020ea41d7835b00ca08c40028c0119f6352465980590baa0a0c6ac869f0db63504272882506c605c425544e58e2a1c4c913866b02ae216c2728d4c8db708c46a487150e221c046aa86db03da0a1a36dc53b07421c441d7887d06551a7e23784691a8235142f8842c850700040028c0119f6016465980650462352440387bb06c60a0c34f845d08de4a146a0469f8dea355443e8c93005649f22d3c7150e221bd41438d548507019411880051a9233ec65988070f6a42d40008c0105060a046a68c3506f2350437985a719f632cc403906d10421b442ea88290bfe12e4272c66d1aa10de601485a709c90016032823100021c5c38a81d9000a1b4436d8a351a0e32fc02c91b302de1ed43dd836317fe359420d802f01160214679842106f20c143ef869f03e22d142d1469f8bbe075c97b81f91b3a16942e2869f1b2a206c30884b91b311f7e0238c4101e21ee625d8c7286f346cc3dc87df06721c44389837907fa368c34d876497ff08c438a87110b962e6e37c86c51b392d161188d0700b20a046208029010a03c463984bb097e17da51ac6fd0009055e38b871102ad1b6e11880010dfa30320abc28317fd00160328231075e0ea41ad80010e2a1c4c002815715fe30720abc4210e2e151c1da853d0a6a07640ab8d07195a345402b816f0be231d421685c919fe344c36d84aa82af01640ab85f11b4233248e8816f0f760d8c2558d7517361bce22e9284895711bc51a415780b2108438b87150e26076421685a30b92055c5a286f30e2a14f438985430dd6140a0abc157197e35946ce816f005e12aa36dc785216a0aba0abc471007311b46b2400580ca08c41d783a906b600040ab842d000a33cc01c833188d211bc6b0403980021b6c60440059be61c5438980050dd63072002c331000a00e2198c7150e26) (ReplayFast.packedGroup 6 0x107c3d9845d002600843029021092a3a6c06982ed0bd9181622e86930b35167e01d85b7084211ac91c81eb20460c142cf4425a3b61832019c61308ca00cc33e8421083e18143d98d650849181622e86050cf9184e20f8033084219f46af8d61084b1184211c51f0a36258a019c03308d6117c33e83fd075a1174210841f047a1ecc6be869b08c2136421184250ed21dac2bb85610a9500ce1fe80330d62004c22e801b075a027c235845f0cfa1084309861b1afa063c2308f1709c6147c4b146b18cfa117c235845d0b2a1634210840102863eea34fc23f075919f61d6867d047e1a4620f86908cfb0eb4210841f0cfa100467b823d0d231a4422f846520211a46210841f201611ac812467d8842107c671464f8abe15fa30dc41f0c36117c2328fe28c37108420f8fed08d63f82309c45d0c0b16542c681428c0709a404645f784d228422d4c4cb01a5166e2cd858d0c7e1c442d445ed89b211842f645a989b211842d445c5879e4b3a1d6c41f084217142e7845d0b2a1634306841f084217142e786950759173e233847108da40122e2c5c50bee1a542e745f7883e10841d645f58aea152a2e7c421083e173c2f9c45f08ca38ca2e2c58d0b2a117421085f308be17122f9c41f084211742ca858d1c6211943068e328bdb004c010925b0abe03422e7ce310b9711ac71f45c588d6183471f45a98b36163492d855d0c7d12262b7854a88c3108c212857b0afa152a219d06f247110be2c385910c8510b619c829d0401106e07880848697015c1a543b58b5a17fa1a5c02d02de022a198c3d125d50c861e486210aa21c82185c5c10e4a459a16cc4a920410a462d889fe850f105c20783d30ec50a0e2ae88fa850313b466542359aba08c63838da2845b14f42a184ff17f23074604833909d62e3a10fcd8509d636f210ccd2509d634e20fac059024507ce388871302b31a6c0ac41d78dea36220dfc5e5055906c638a87130be60d2c375417d9b561bdc004417b8e2e1c44346863e82330cc46048461180903fe38887130ec50226438896f133501d6347841480cb1ad450d899a800b1bd460c40018002001410f806500ea17d4216808908d611b46064089980a11c46b2407580ca01d4002821f000230245ce8d7c80cb01d4002821b043e04646a28d7d00ca07d40bd4065836205f40448005043e01d408c8d7d0432349410d8d4500ca06fc6c280ff240506fe38b8715223a22543438d90836305f403a8119000a0864692821f1afa1c5c38a87110cd619cc3388d811b0a171431f87a5098e223a0bec11900ea001410c8d25020601920bdc7150e221c0c1438d8882330194002821b0432087c0ec80f90b9204640bd81031a5105ee0818d1d0e0634ca08cc005043e086c03281d901f217240448157005e35246ce81870232462a0abc7070e023552044c15700ea001410d821f03b235846a08d6501f21724044415780ea001410d821f03b2172c21680f90be635145ac8d7c828b28f451b8625144d03fe412836314ad03e638b87150842186a044c7031ae1019603a80050436087c00087170e2a07646068c01181210842fa80650b4501d603a8001000a087c606821b18021c5438880890e061b1460c4089800a087c0008075181a086c60080658b92019203ac443000a087c00080750502001410f807504363524044842d0be6028637f8da08113001410f807500b6110c6b2802f0112001410c821f1a52040c302408980b61e0c88080890bba3682044c05b009e13a42234075800a01d421685f301121c0c37e81571b8502260028075085a17cc10d869f1ab101d623485d300b6001410d82190142051468e8d411aaa05ec0f981ed011201d49134089805e208c41290b506c61e4c044849301fe03e461a914918cd05160d8814482f71c543888286828b02846b8814502c205ec0b78c970f6232da0a2c0a11ae2001410c8d2108d2174c02d8449101620243c5882501161d0c853802b187235a464b8325037d0286002821b01421c0c6a040a1800a086c23485d300b608648a980a0809f1c54389804e8143174c913870300eb19ac348404f8be61ba2002c001009e01d45fc800519fe02840d88d028143108438b8547076a14f429a81d90df6345463a85c902f9001603a8005009e0284681853d083e07642e585350e2e151c1da8c751a2a051437a8d12814301d4027800117f20284014802b185e3234252816502fb1c0468940a180ea00141168cf900022fe40818075000a013c1168cf900022fe421682350e2a1c443278d0b09461c040508d13104e0a1a051c7150e262bfa03ac00100ea013c05187011831028e0a2800480eb013c03a80a308d2016488440a380ea41b441087bb06c61ed485a804f000a08b405181450b5201640be802f08de10cc28e84aa82fb1c046b840a38e2a1c4405181d7250a05f42398d2483af0c2c3808d8882fb4a1422e84730462360203ac04f08e2001438a871101460014116804f00ea0a0c0be882506c6075c02c8005045a013c03a828310421e349028d6d18d6130c9248d6083af00bc081842e82fb16a402c878d240a17541028333046217fc16c86f5064200bc20d817d05960b2414c80590f1a175410281d7085e1e141b190b50f260a448c643218e2a1c4c6ba885b1ad90b666dc84bf18f90a4638887130d7a1adc35887e30912)) (q (ReplayFast.packedGroup 6 0x5ec6e0823510161ef41148d1900ce1e3411d8d3c846b339c118c2291a3105ee06c8da300f2364403685e30e2e1c4c1148d190bc2019c673880b0f7a080c14b86850cd1036619a80791b221194036871303623464156858701b21bb4199834d05021a2206cc0791b2205ec6e08465000233d42d688051a7a174c03684e919ce08e406c802d184105ee03c8d910e2a14f4389854302f6346489d833482f70cd423287b281b3000467a87170e22200c40490d5104a0aac1da825f0cd619b43208db480f303646e5853d07520ebc2a182311af201e4665850309de14fc68c8365067e2e3c235846d1b463db46104079846235e406c8dcb00da1bec6d1807908da05c611f8c2080f3004c03c80d91b961bec6d191770bce01b438b8715046a168c0b8823b099234f425c84d102f637044aa866f1b6908d62dd86f71b8d08c606c82310bce08d219ac6fb1b9508d611a8dca846303646e58231046b1bec6d1423180261c5c38a85bd087a132c8d841718e26256c4a986d70a4224ec0a788a481b3045c00980d91b4617c438b871502e230842368d790b7a1b24265843c82e301b406c823f1b4503668f58ccb00da036461082271a321754031811708d635e425c8087097637046da8c850c2219b415188ae81b347ac665806d000233d4016805702e211c4045878320da06c40518d19066631b2036c06d1aba036401a8dcb0df210446e340d99aba1c443898da30e0611145f98dc680db08d406c81db0462364407c8d5d000233d40368c21005a16ec2de8dc71af248e43d787fd055d08c600980d903b601b46ae800119ea1c5c1d9871507420ebc1188da30bd2168c2dd85bd0b722efc1128dc7128236d469e828d061e09a458342319aba000467a806d184200b423485ad0462332c1a5878521aa0cd40f5423181b20d6422240d9866635740008cf500da30841d483af1a320d741ad91eb1b2246a43dd836308e901b66ae83b30a7a0ea41d78543046234f406c806900da01bc0358c85056634646c88ccb06b60a6c19b87e71b9614242788b4888231c5438885bb0d890cd60008cf50e220c1418786491b8d036606c8d19045608d206ccd5d04620cd466584111b22207406c87b521aa201a208c3a9075e07ec1ad80a303f6000429e85430a0645dc12143359aba0cd48f585ea866b35741188d3d085a1ed486a81fb07420ea420883b31b221f8c19a8dc1056a0a74403840116a1201e0008cf508ca117c6d18d7924de021c62b81e91b691f9e00087150e26264c4b647e39aba17ae37f8dca866b17ac15685eb08ca117c6d183351af110b62168d910bc2019c31c878d190a12fc6e0442da3d6372c2ef842d0c7237042618c848463357411e82308fbf00fc0358189013d1f6e2c386e88f6717ac15647b1979649145bb47a581ae3254398409b8026026c02847958d42323a0e0ca410382285a3c9c12d25951d1e2b887468f230b2c1f6925e8f130dec870473b8ad21c3a390ced719563f6237ec3f105c2428237ad0471f320a747ed46f39efe0a8c7eb46b385e21aca36dc3ed0fcd0ba61f882e9081d1b361e881fc8d63188c3c446138c26045a30dc3b30c351a7e84c86288d2716ac01d89728d230e2c2d4467d85d616a233bd2490f4e180a319c3cf2305189e16886768c3700041464613823233ca302c00107660e84170828c8bdb0b841764013802623b428b88e28b530f44207459f877e19522cdc6330c61104e1bd84128b2b0f44969458d8dae002228ac6c70d72410a260c56507be18c446d8635087111863ae84258c6a431a211c2670359108631a879483770f7c0dd441f8ed206d21d6c3bf25850b761e2907d24790ac615886ac85b30be41bd83ef06b50b5e37487de845f08bc07e81031d0108be70d81011ba503d607980f71ba502ae6f280fd1cc5004e2668013022d00ce2b685008027108c16c83ad08ba16542c68013047a1a7c21240138026117c20f84650846359421087b308c21a42010cfbd1e8209bc73e401b879e466a009c3ad002611742c68595045608dc30686850d1a1a54335801b047a00cc210841f198233dc66f902d19a209a4301829d05ad006e009845d0b2a1634210841f0c1a1a5480540138066107c21087b300423584009851f129a118480540138042108420f801308ba006c1d6809f200a0e2c383861a80430eb422e801b0026027c210846b01563d842358033075a16342108013043a08bc16e81f901ea222c480802124ee309445c80b31d350086480888b0842004c010894901a602dc74d40f588423eec7c583cd212a108400d8013004203bc778829b11ee220c16880f5125616a474d42dd884211ac7dd8f8b05b20b74778829b05da03ec44142ed87e2442a16ec01b004203bc25f83f121410b6601988d2815700cc469842108d60eb42cf8fed05da3e2c00982231f7600ec2db841f0f66008405582dd04be09a416c80d285bb004c111803b0b6e10842358d7d004202343d787fd082e118416e890f01a61454249843485bb165400d9097195e4322055c421075a11741118fbb03c2107c3d980331d36099c26087ab0f221f3c2f6887f05ba0a3c1e7866b0516166c05584930c4e3bc22f6c421044604047dd459f88d60eb4210818f1e2e138c019838b12950bb60fd803b0b6e07841b3859f0f5e1ff428d84350486124c210846b1afa) (ReplayFast.packedGroup 6 0xb402d84750f0a1e0c86a91012472177468981bf1b850236208800e810f003c0408005044a000438a83a10e220ebc04387f724de02349368327173d023601684671b1235146818c3d2472061c02c80fd0175021e007808100da0014112869700021c5c1d983a107521c4438983af0bce48741948765236205141728087097611b46b88d6d19fe31ac18780f7054626da043cd4108da3002040c00f00da00142d3406f8e221c4c34a876480c716e401c405795aa0f2453840398d161902007c00500da003c1d083a9081e0a02007c001000a003c1238117181a018c037803903b603e46a48cbf02de015c0008ce1005a171c6ce92390f5e0d8c08c808480c7352403191eb0141018e0008ce1181a00b46a487111afa016c037806302c2022c3c290d5247236740438d650b6e0202043c0010e2a0e8438883af24da171c19386c680c701bc60680630c2501be6be84671819018e00083a1075e01bc031926d0652437a031c00119c235241d083af064e018a037c00119c235241d089250212018e2138c9e801f00140378063044600046708d491a0e43f4007803f0086327c6b2819d0f4e41b4880808702b6028427491eb1afa117c67340879a0e0ea41d7833306ba46a48f58d7c80c7000467080051a920e841d483af197e021c1828329064e49b46b282230b6e00ec1ad8d0700c607ac3d3906d225a20746d080a31af9021e037800119c200146a48087061a327c01f809f007e005c09b408780de00141118cbf1a920ea41d7835b1a0e0cdc0b58a3080df01b4002800119c235241d083af0d3601bc25c8d99011a021c194832724da06241118d65197e341c2db803b0bb620040a0408d897236640008ce11a921c5c1d48711075e0c3c1868d9d193e49b40c48d65044632fc1ad8d07066e176c0a087b521aa023412f8c131b2a2aac3108aac810f0e8429a80d90312327c0db80871aca138c54a40d99a920ea41d78cbf04460d6c6838337152101be6be800119c235241d08535075e01bc0c48327193e06dc18680871aca117c2718b72810f327c0008ce107660e840218087087636542528c41052606ac1378a5480df35f40008ce11a920e8429e83a9075e150c65f8501032a045c276845f044635941ad8d0724da0cdc1948d9d061e2d82002c06d0e221c4c06c800502f605646be806f181a14f438985431a5205f40d88161031a063c65f8501193e041c1138d070706420c3768da0836301a40008ce11352027c1138c410086341c1338d6500ce02343d3906d0f1a12fc6cc417d9a5205f4639806f181a0ecc1d482271a0e0acc14d898a82fb03ec639417b800a0364036806f181a12ec639817b047203ec694417b80da1c443898159000a0364036806f181a12ec63984b91b320ecc1d487131a52075c15a82191a0e05ec10f89c71372028c36b8da082f734a42ed87ad188101be388871300de0564694411981ee1ee2037c2bf00de06c46d081d71afa0004670802d02061db2037c07f02f9001608c80d903e600140be811700da07cc25c820300de0e2c140406f80de0afc00083b3074214d4388871313520a2c0dc81c1055628543b2868f02f62622155c76121e226720e0c3b3057e0e84000828b0e221c4c3b181c10d1e05ea0e0c1c114ed087e03783831351080e33886731b4e11ac0438d6c823301b40f982bf022e046400286fb08ca1c5429e87130a863634101885b22724842101c2031a060afc1d983a9056a1ddc6c2420380023374388826904ce360461e868f183d04661018476800b07cc15f81b1044e075c08c8c1d000a045a08cc1f3057e075c11381b10232045a0ebc1b1076614f41d485430a7e433485e83490a05046623481191b1a087c0eb40058232087c00241f380da07cc08b82810e22119423586fb0e0234946908d391a66028c1bd916085031c4438992f3228d08d61c2864883e707cc036421f8e2a1c445364219853e318c2a3853d0a6a150c14d891282f7000410c817b19c908661348267188d080e00083b307420a2c8e2861a82fb0afc0008244810302040f540d9845203620bdc26d1855036603680010e2e0ecc1d083a90e221c4c06c85e7028a1a5425d86c90eca183415e840d047e16e4146817b0406045c236800119fe33646b6817d1ad1080e0008bf917ea3054608817d853a19bc1348b0282f734845fe817188da045a0a2c5e709861a0c334876505ca0aca06cc06d0e2e0ecc1d487130476036434185e31061036600083b300da03640bd823b07421c4c388853d0e2e05c4146823f0a8613fc38a82030d2a1d8c3b284c9070a0e2c5cf90e70fee05f40a2821f178e49a410c421f83062fe2101c00107660e8414685430a7a13fc6978c15043e080c2338b2a8407000467482691b4d05ee06c8d031b1a177c0008cdd0e2e0ecc1d087110e2608fc11d8c091a4a00b402c81711b0216c413490ff0f4e41b4101878d052e3614341897482e316e434586410c7e12a414540d98a7a150c01a9139046901e666987a680db05ec06c8da300f23644036846702e108d638a871304631794374417b81b2368c0368231002601b403c8d9101b2368c0bd87170e2a1c4c11a8dc10bc608ec69e82810b46256c27487150e260b5a140c00119ea16f42dc8d790cee36d211ac0d91b4601e46c8806d047649a469e417b81b2368c03c8d9100da))) (q (q (ReplayFast.packedGroup 6 0x44c08d92e311550aa6386905d0fb21f841a0852f0579058e1f788cf06d60fcc479870d05ee0f842cb85a10dd61b5c69a8f2b0fc2058c0e842a78b2e163c0ed81d9071647bc3a542618c961c8414f829d1d91018e03188f90d7a242a031c22d0b4200dc1f983ef0b2e1bac357828307e20fbc1f988e904c215241538569119a0f0435e88c1124e24fc0cf8062854f24e435e896684c30fcc1f783f10d5e0a0c47483e10b3a165c3ae8405226e23cc467856903b21b5c968886f0f920a9c1b68d5704c10a9e0ed891b126a093c16286f3054d098636b83c106da2a0c7d482611ea5018e1278a82806f163c2d080370e261c441d0905b0d8e0aa41d884150ec619ac116800508ba1c442ce81db03b233b46898d3304ce09a46278dab15fa018c24984ad1b3a35c42ea8692876300dc1d084150552416c2c780370e2216743b08641082213241d844118b1e168438886c7045a36aa154d05b0b1e168401b87110d8e167448a82a91b8e10443b08641122236ac30f84c9120d104682d858f0b4200dc38886c70552245438989191b8e001447c890d0ec615442b4860b1022311442c837f20ba410447e43b9870a3112028c3b1122a244430f8906806f00dc1e98051070a103a028c03703ba077c1e983b70a6e00c430e87310b1e168436540378b1e168401b88c700a20f341e886c70022076400f822d019e050a028c1dd03be01441db43b1876225ac311896087631894310895e86cb12143064143828609bc1368f48828739cc1348e8280733f741348f72806f00c484083cd07a200dc1dc80390b1e004401185a103b2007c0678875110a21ec1c5912f10e61b1c1ac811b1cd63c341338f108073004400f8417019e21d444b81e510c61dfc2ad887b110a16742c785a103b2311401c8b9f043e0d640a1421f9e9e3e8c1338e8e82873f447b5830d0845027e7898f19061e3c2a01bc03121020f44008801f019e0f340ed8019004607641b28411045e3a047a28f7b08363ec42db81431f8e1754622838b225e027c10f8f0f0762117401b41438b2e163c242823f0286105a20dc59700220064240809f0716105c62286950d9110462ce858f08350d960189081079a0f441b28011003e033c2ce858f0822106e32084cb15f9104607d81011cc612fc0ed81011cee077415a8ea1053a24a40e288b286cb004400f80cf0b1e168436383b1083610440808ea309a20d9220dc59d0b1e134432044118762163c2d086c70022007c0678e811fa20d9415480b70166135445e43b18b1e16843638011003e033c2ce866b0c820ec47408fd1055202cc45b86b911890ec62ce858f0cd619042d086c702020b441548ea280a3004400c801f0346033c02843af83ba077c1e78be117be0eda1b2c9350d7225aa1aec9330d7225a21acc8970d7222121aac179030606146f6434f879e00440ee81d9003e0bbc4dd8be08697218443287c50f0230a41c8840286770cec46843498b3a163c82983db0c7e2f8219ec2cd05a6244219dc1c311550cd647880f58c42231a055c0f501550c9e25c850485af3c8478f42bd853a1cf2156c2e308410aae0d1871107be420212bc011003e033c93a80d2845b095c116893684af1ae412b42a991f21ae448a429391461ae445442818272064212bc6bd12c909561cc835a845b1adc498421f913602cc45042198cb61d32101c0b7016a296a0f9c6ff0dee3fd20f5c9fd135626c430f89b283af18f43b141198be638c200ac0010766186c145867f0231002e00a800b01a107061dd865e837f0fc4172905a83631b8c36e8080819b122c1ef863d212203342638355215906ae227866281d7094c06080eb015d06762b8875907e61d220c3c55f20a905f60168059128a08120bdc05501ee44420b7c33b066e3dfa04ccf2b06723c8a049c0990126009206bc0a5008a004a01bc0370bfe48ac411811f250100a602a80290835012602480d70882171c398401380263a920b5c01304ad056e00986a682b3004c5fd41578026194a0a2c013117503a600980e88277004c1d8411980260aa2083c013067903e600985fa81b3004c24f40a380261b02050c01304a902360098528810f004c09d40818026168a012c013004900d620e8cd6801f1d8c0da4005801e001401a8707010200041d783a1064e1c443244081a4da24846a04035800a055c007c00f010208f401a406d80da021c584861f161d021e312862116f501b65be8b110c462e1201ac00f00da0204002803518021a5c000871507420ea438883af044a021c60c8b9f243a0c9c2f285e724da0d743fb822c810f1c146004035801e020400282250002021c01a808d014233b201ac001199e33541d983a9075e11b42338cd919ba12ec25c85bd006a139462f82bd19d20d7467882a306722472050c001199e016466a85470a7a14d42a184fb19b216f4050922d239e06fc67840a18002333c66a83a9075e00d4272835d19e20ce449d4087801e02040368005044a00b4043808d014200d407c80d91ab2028c68a40d98142179c37f80d881f3355468984631b8500d61d483af23d60d6c01a40d9805a1a5c6aa8cfb00b203643c2927a81b3004c2da87170e2a1c4485a90d5231643fc6a0825f0b7a018c2d18d4d12aa18844ac40a1805a02846a28cfb145a060c8cf40a1805a02846c48d03014748e43d4834e8143) (ReplayFast.packedGroup 6 0xc406887670abe05540db818f0d2a09120aac399006203441c18389002205bc34385a10b1e1b1c2cb85a10dd600440ed88f3119e233446f8155119500c601b8030819f03d401b80d10eca033a079c0f311a101462648050819f163c2ce801101ea0c240688641006e033c7ea805109920e82067c01101ea0c2403180378b1e004401b80d10b420c240ad83850d8e0e2c12f8015019e08b47ee40cf8b1e16843638011006e1d8420280cf1a660a4c1ae81cb06b1056e0088037079e2f840ed81d9141503d61558011006e0f3c0ec81dd051a03d425489f281eb00440ee81d923b200da079c1cd11d103a63118008819f068c1ed90808023033c1788010819f0e8400888d10652157c06780e911bd033e2b680ce81d3143447240cf8d3615fa008c8ef0022034447840118022033c43b82bf01d2070c455905307420b7c0e188ab22c62374973833d0c3e175c46640e9819e2342008c0cf10ee0344079801101d223fc310858f0b3a19042d080f50a2a24ba07ac25722c503a607a858f0b3a19042d081c901d21b1c116904281d3095c44e4011819e03443b58011118d007e42f88650fae1e04957401986e60efc2eb90fb071e428a008c335077e03cc06782f301a2163c2ce864110ee0afc00881dd0032168400f86210eca41a4389815b0d8e03a40ef822d0e3a03f44308e4d0efa08e433d87071fe9077e2c785a10d8e08b475140e98b1e033c07983350b4203440ee801f05e641a400c80110eca1c4c0ad86c703be165c0d180e90c42167432082bf016206bc11683bf03b23dac38e8f1906960c34466433581e6033c17980d10b1e1674320876511fe188443b80d10b1e00440ee80190b42007c38983f902b61b1c49786b9066a3a8c26480d2866b02dc264894681e70aac067c0d1075e0f3c1e8840b10ee0b942c7859d0c82004400f80cf0b2e16843fd83351dfe03cc75343af81a216742cb858f075e0b9421083fb210219a41758641119623cc5f788c6884303442ce858f0842001c175864088430bac07a43af8b1e16741f883f3075e101c06882eb0c8223cc46588c70c9a188481f425787ae04b412b8ac887630f5c1d8441d86e60eb20f8c1f1158d106e10488668823158439840418492010412143ff8b32190a1d9c625092d0e4e1718b2e869f0f7c60d4349835e2d7a184c0d106910bb623385f284330fe410c42e187de1e22011c3a500450b261e38308854f0db45f242738e2209ca0fbc38f072505ae0ab816a82770f045f340e3859e329203ac5b903ed01765218a6280470ecc09d401581a201d446381db03ba0afc071801507320f3c1ed92b5054d00560088023057e005446582c92219005646580150063458c43b401587420afc5f0861d00ba163c2d0855f25ce06dc363822d022623c400a83f5119e233446883ff0e3a217c3eb8364802b2f8430e80310022008c84080151b8d01760ee81d90516004400f805d17c10b261f8801505c1038e03a88c7057e0d2415588cb0692038a153c329123d01d64638075054e13441d042a7852e0b244a782a711110aae19488d080eb0afc1e78be105560a5c0ed82bf00ea3244176868b080a3112176c68104c101d615f807485570f3c15f8be10c3a00c41fd80d106920d3c17681e510b2417420884990555104616588ee8557224c155889884c30afc1308f0105363e5a1fdc1dd03be1c4c1f983b6869f0d3c44b82cb12d50bb643a834f0596230a164c2c70592224a08ac71116a9038e14b81db002207740ec86fd05c20f3c1768605000a0a2c899845d092612b426181db03b20fec08a8ccf01c633fa1fdccdd01c635821dcc3f9076d0ec61c488ac875f16742cb83f322690aae482888681a321dc15580d107410d961b482f719510ab61ee82ac8557034400f82ab06ca1d7460583d30aca109441642ab81a20ec415588e907e20fcc1f0856507a6163c2d081cb11e6232c477889d0ad219341658bcf24621874365873085c30fc417083ae876303441b2c8e9038a22aa19dc5690f210a9e16982cb123d034600f855d01a20f7c15392cd0eb6236c21c42a787620a9c1fe916282ab1af40aa42a781a24b9c46683b101a20cec153836505560ff41fd859d0b2e19a41b988ef119623cc46f864d0d7a0e0c7fd436581a20aac1fa80d125ce233446f83b101a24b9c1b285a107be0cec15385970dd61574398861d25c6044c85480b10d7a23bc46788f305a61b5c7ed92b70f3e231a1d8c3b10ebe23421d8c55d24b50cee2c785a125ce1b2a068c33b09a2132406883b10b3a163c2c082eb0c850ec60ee81d907a60a2c01b40d18022007c26480d08743234443b81cf11d10d961b9836f12590ca619488aa867b0f944654329838621da15ec57125e10aa617b8c82854f1d442a441bb9e12399c1378f0e82df076c0ee92b482c715940dd406380c60cf443d82cf1125018e444894f05a223fa01bc063070a00da04cc16302de0264793416f867e05bc7ba41639f5205bc795403783b200dc1cc806303be0ca42c785a10d8a2a0403183b90b2e163c8f7836482ab1b5c37a406382aa1c64031803707e20fbc1f988c71196058c46788f30b2e163c2d086eb0d8e1b5c7ed4163858621da0aac063006e0fc41f783f307c2006401188c711e2233447988cf1196093c17b83c1054e055444e836b02c61b5c15487d3062e)) (q (ReplayFast.packedGroup 6 0xbbe06083fa820f0f6c29984dd020e06dc063813685332ecc5d5923d16cd067e2a4834f0c6a1da209ec25305c60a2a093c2ef146504162bc8105110202241c58579020a220409383f32181049e2bc8105110202241e790950af2041404488810716049c2bc8105110202244bc8509133e04f44c682eb20b64a641d183a507a904f64d08469133a262c39d886d0fba19341f68c9d033e0f0c65782eb131e1b5c54182f706da0d0c1a0813d03f60a6404c897d1f4914264d08579110202244bc83cf05d61422234c3cf0b8a0bbc4d0850908d2267a284c1fd131e4b44435905f2252265a093c105024d11a63ae9298824f07140934461841202342f6410588c2041428c446188d2041643483db020a4254230449f88b2141206cc1f101b10c660a48024820b04144344157829204940ca41058936055c0828aa0825f0fcc4b84105825e04b41c381051592072e06083190049055e0e5815714dd11a60e58a6e82af126c234815721520304971812506774aac01241578936127c481905302ae145c56641578676055c27fc517150d0cee28b8ae082af126c19d851715ba2a540ab82ef0d9a2a92049c02501264bba24dc46110d111d61c1900088c3073c28b8ab485530dac154442187b61e4a20ec0e30872108461680e30846152421c8565218e108483c84fb083a1324562441d8872038c4cc842108460f4c6fb856520f24a9c886841c84630bfc118442381c610e43af84fa87ff20b405383b7034e039c1a7858b07fd10761c582eb0dda108c553841d152e0db47d444398a122b64266822c87f7031c012419d816e188c13b40e381c60afc210899909f606741fd929b1332038c0ce8ae505a229d2128c38b04a10fee55b82cd14e90f961fa9002833b10840ce83cf212a13ec0718421033a266494e8422833b26640ce83e5156d06761fd84fb08720674210443981c6266455b82d315c90fee07189990a520fea211ca8905962b921a8c3510d52303a1fdc3fb16a60b4c5ad43fb858e0b2c5de419d8cba108a071cae701c60fec1f8819d0842266421c82e520b213fc8398a75152e2b6443180b30efe106221cc0e307f649e421043fb8a6a13ec21080e307f61d8421c8461079e0bbc6fb86ed083a3f7a230c475133110e61fd84fb11aa038a1fdc19d01c613ec21c83fb15c910e624d864b07962b3c87b8ae487f70f2c5748a8925aa2b3a0ceca4b01c6145427d84c909f6038c0ce8a4b09f6038c4cc8ff70162134421c43b18bfa1f320cec19d1495038e4cc8ab703862adc21084fb01c60fec525846125ce0ec229ac4c909f5108e02882df08350fee4cc8ab703860af42648a4b07f6192c57283bf21ee2b3a1fdd2e715ca0fec1c88423159e41446448a7487f70fec30f85d7152d0fee1fd85550ab22f52071c0e30a53134427d40e381c62adc4cc83e58386292a071c42109f64b9c29a852907ca2b9454b80e314e914a626485288a6b4b9c829852907ca0ec656c83b1152d14a69738bbd16d62eb41e287cd0bfa13345d04515a3d21082284cae3156e073c4cc43fb87f62de21a9c3db06a513fe54b86bf15b113ee5bf8ae289e32054272d17110ad130e06490b2895b17e41c58246893f0fcc24bc38b0cf90cee30f833a88ef426491e441d883a2ba223aca89159e4b6453a44698256031c67744638e2a438a230c3e715d107760ee8584888b077440c444183ba1dc21f2c3e5151110862108a20887b093c1618276884310842668523158510e65748ae5159e2a24216c55918ed109e94b8773239110961758a5888470f8c553442195c626640e58a20883b1b5c55343fb8d7210721d8c37305b90676832855f03461c4c2b8849b033a12cc522854a875f1afc2aa92d687434b8c00890a88363021c0d843938aca11821c7c3ef0b290df68c0909925a10d7682f813a86631d8419842ab87ee1b9415542b98ed606d2155c577055507760ee82b911d50d6604b86610122009219ed08b06c90136252804c866b04ac0124329829a42a4064c0c301920092184c5bb0b720d3a17ec4590cc50ae628b88e0802b093c00a42ab8e921d3432c876a809b0f7c2b2804902c601340b284410b860d3a149c56f0aba1d7c2bf4273800a152a12bc773252e32e20ffc55d03fd08b628d811683ff1d6c2bf41df858e1ae41b985590759077626688d90a3623820edc2f906fa1bc20ecc2c72209073630f81e483730f3489041b184a60e6c17e828d0726011c012416f8aba1cc2099c06708be17748cc813282d70b7c15c415b8d1a427a0acc3bd1945055e2a891b525a105562b48ae0828b0f7c5ec410787b606e207cc3a3212503d601e8069226601444d440d78536017c0ff40118022035a049c011012503ce00881b08027004400940d9802205aa068c01104e5033e0088158814700440ab408d80220512043c01101f1020600880d880c7004405140518022041a01cc011011900de00880868063004404040258022009200ac3ed20d5004607a803101ea00e400a80110eaa00dc1d04011806e00442c785a1061203443b583b10d8e08b4031858f0b3a190400880511fa100e607a80cf02aa03cc00ac58f01a216841d886c7002216740ec822d1ee63f7400a825f0072099c8218ead0952191a079c03709a203ca0aac0cf0022076c0ec81550d2a090a0aac0f5006e033c00881db03b2) (ReplayFast.packedGroup 6 0x2dfa272c3d303f912b638885f28853122c8a54213859a2d0204dc3db034603ac32e808785c6094c1fa84630852084c04d80870519126e4f0859f13b5013e04691f30cce013a0a5c2cd05a629e20a3c147140a0b3459d414785a60b3c4d640f98706051c177814b2601013e02780f887f715cc1fd8665039911362f4836088530b8c850411186320444012435f87360d7a1a8c429022d0ba682f879d079607940d6861d016209aa10ac4dd089907162aa92c0809f013c0e241f389ca2baa0f0c521147504f61ed813c838b0eac1a8401f8776007a004c1f30011055608c811680af183c02b81e102aa126c0e283d10a2e2a542a6850310b241741748aa5042a0bc48f141e182aa30b424d415590d2126c0e283d10a2e055456e8adf05a2078428785fd25b22b042638acc82ab071424d92e3024a42a402b804710d20f4428b8a95078247a4543851f049e2b74168815515c20fb4387864d0a5a21bc56687c90efa03241528679012207ec256453389222f7228fc3f30ea64aa2008c0110335143e84a8a868a03143455a44ff8c4a17ea209c2ab0ecd0f360a79074867b0cf41e643e38c4619021e6c3e315250e362868ae0848f0e0c123437d891616d21b4c14f0b09069609c81a524290c861018a0085db0eec1764315870646ea176c3690719015e24d81bf0a1e015a0e2c517132e071452442e985e21b3210ad2d115c108261e682e8839f15cc2458532823304642e782ed0b95008e15b82b30bc6008a04ac657042901f6104809500f907362c78500838f14344cb41b3879a104a02bcb5d036613fc02b81c7020a183c27f81cd12064b6443441cd95420e1c8f741c795420e1c08281c709ca0c5430c81cf064207340e2886113121f14323431589ca0c540e28c9d13121ac44d041c795422b240588bcf020a240c30781c725b22672190c97914824b6452843159482294c52783ed0629015e0d984ff00ae2a820f0c7790641015e0828387079a147c4ca8a71038a0b0c1278a47179e04b45648ad500ae2b340589181038e218456987c5165209c456b81e106fa4984551451f898e147c08b44e5999a26720e7c99f038a2942008c0110331071e12782c509ca0c820d9c4390cee19cc27f81cf0cfa071c2a7857911022a844ca810507ae04b40d980b1111a265c39189888cfb071c0e7899e8cef19cc55984ff038e2af408287f31321071e0e38bcf154115464588bdc8a9b15442a68ade8ce71ad493b81c68ce3164c90e46638b0e432232fc0b501662c222b4c23d082d0c5616285690c9a188c918403d807a45a2132c2f707821fb413287d50629099638587eb0fda1f8482f8264828f051c638465985ba2ce20bace2902ea3c4a329c957200109561cd82548c9f146c5d142a7854e1ce2323c3c720ed07de386905d0f8e1f840fb8736891b15cc246404787be15943978046871b0f9c1c643c387863162321c24d187e465a320c2cf25bd0c4e1b683128c7f133431dc511022d18b63af862c868b1a7c1a24115822a288a230c5590d6e235c3f4871a822b133408b851b143d006635c801925ba0d2a085c25307e20454854930925c6042c23082ee8c6f0e7412c882c8a5b02dc311852d072d18b62b7864e8c371e44296c5270a590f761ee863b0b761cc2309c3dd0c7607c208cc5cf0231139e70c846d1f5d061e3ac818683ef1b440fb416382c6139a307c51714e50ef61de83bb162518160f689a28b2f4c242cb45fb8c462f0a2fac3bd0776269208fc37107820bdc08f8c548be712343ba45ed94f218945784247840e091a2f5cc37026d085610a82b68137000404d4539949e187c5284457964e045a051d2e30e220f440d183ef037214fc3ba40638e2215cc2da86a30a96018c05184570a7117763ae83d30d65175e178838e8bab02dc5a645c78c3e188c53d45c58c3e188c58d45c397ee2f72101c203130e02e44da45218a42147c50e419d85a2067207ac0f52309058e0b185c288430e24210432982920ca20dcc3ef0371056e2dc815a82d7094c0b5434b877a0d2a068c3df01a1018e1ec80630e59170e2e18b5705a22bea2e1c2cb05862c8a0b1c2d30c1e0b34581404783f2012c02381628b6b15cc8db409b84a6026a29bc5370b5911462c9868b1731104e1f78412865f0bac1e784988603435c228828c84370c24306413d865e094c10d8209027a2b1c1778301010d098613087208b1f163c282444d863206aa17fc5e1089908461f7846281e33b3c70c80f11cfd06c61c58248813708440d8809b076d075e31b81d683630bfc10981b08b5b1c4c2fa45a7829e0c9a2d1c5b91861114e22985e50a0916862c5909a8b3b011409c4597a29e4b8a2cac1ef12f5163e26d86ea8b0b15cc35d86e513e10c9e2b986bb0dca0c9a2a2c249048216fc0b9450390222b7a181c3b70a6e0c0c28145358a8a14d22a3c5450a6d150e18c81988a7f0694868453d8966152a006c843001a04da29bc5430d560eda29ac4db0d5623240184533891a0232294c0ad0a9514661f383e3155d14562f385048a131b941b0448d834a2fc216fc2df018a00921dcc71304a60ee20a9c62d0b060d3a0a8c15302a20092234d16f16e21adc5b442df85be0092107c6e70dc2083a16fc0a109190a3e12982df08d1031e06381ef051d11a61ed87f487f714e4331434389b642fa18cc14d0631)))) (q (q (q (ReplayFast.packedGroup 6 0x9f60c7844f009b0134243427980ae193c5da4257861215241ef8565003210740d193050b0600dc13c85b4842b015c5868659167d03b602b8ba3165a2dd44fa8bd117222114076420f9f9611c470f41df9d3e11c46ea41d980ae2c845da8ba31782308c5d741c78436427c28a419f80ae1924329416b8e860d8c41285b30e7e3fec2e883b5244e3d4429d8fe682a71b2c26d86a1242d052617990ea80fb01f402b883881b330dc06980a7060501f602b89e9135e0b044e1405180ae27441b989e88093012400c841d00fa4aac02840c7a046117c807409b824a05240c9409587b60284177828a803b007410a407d8092006420e849707164a6417592ab07e6055c17790a904d61a3c3b1407b8d1e09aa027c10301f637a2024c09b00a20d4c00b8049011a0124129809b003210742b6855f0afe01440a683db018e01f400280d9057a0b8c3438095009e0adc03d81cc81b3006420e814d002e068c3b2906901b20c0a03ec14d08aa01f2063c0490136006420e8051029a034422c816b07f5012604d84d10091021e38087051f41012604d80490abe006420e856d0afe01443b280c701b215b42af857f0eca1ccc1ed8649036e044c3d08051029a414c266925d05fa095c36887410dc61cfc2a085470a6a4bd413f827d0f3617341b385f9010e03ac54a8153033e1adc384419f9702146c5bb4153909a214c82f8781153a0efc14481d9168503ae075813d8d7a03e635c8ade81d70eec384884d10a61f543c0836503b229fa043c08716ca146c5b4408788d2414c384884d20be021c5d3851b0a1d03660a68326818f026c00c841d0ada157c2bf80490eca0f6c32481b7022601440a690530f42133492e82fd0b4e095c36887410dc61cfc2a085470a6a4bd413f827d0f3617341b385f9018e071c5038709109a1f5482f83650936277a063c9c913da279c0e289d88093006420e809b00a205341ed855f036e1e840d1871101a2054c92e82fd09b601242908b4b04fe05ba024c019083a01440a6855f07b6414c96687a100920bf42a0845924ba1334107830922b64bd403481548137015c06380d90ece03e41298019083a03ac2c2821305c6026c32e8b6312ae1924800828f083604441d1813d0569036606380f907b6006420e86cf063e47cc37186dd0d1e0362063c58500ae03e400c841d01d6077c20f819f05c618d4156865d018e172420d86cb0d4a04420efc019083a03e42b2825307b6068c1fc83b918ca47cc29b86a90dc6123c309803081f303e42c2851720a6077a07cc58501f2015c20f84cf0463045c28d8ada81f3015c54580570b0a145c16392e3022642a42bc80f915b608c455440f98032107437283f701f1077e02b887903bd091e02b861683bf2a645458aed03be2b42118c3bb0d7a0cf200cc01925ce14b2109c0570571071e3d080b113aa27344e989cf0b3e187c430880d099a235c4e541c1816e11820aec15d13922dc45b38b6f160a2d9416883b0803300642e540c185a6084a043c299247a31fc5db401f97862c943118bb2803300648f4835c80331404274835d0a5a006415e801f0dda030438c86b9010e070436a8649038e040408180fb1d56395c78184d709aa03d2043c01906ba021c29640ed859a0992060c52d0182070428681c7059a2b7c9668a7281830d7415e89a1057a2bd415e92cd14fa2abc16680ec803f006400f835c810f0af41c6401f8a22007a027c1a307b61e840608086803f0b9c08b40198a02007c00c804f038e03b4169858e81db0bb41c6404f9556263c0768aae808f2aac58a82d10c4204ec430877d0cf617f42668b88803f140400c801f0e3219243b283730d7211d200fc04f003214b400f804714f6267c2a98af481db0b4c0e0404f809e00642968abd008f42a4023835d09d219841c180ed0192024452e83070462091a076c35d0cc20f7c38883f50abe13a40d18637105a118c05484df0911013e296801f86ba0144076816a80331404167801f0a5a0d74027858f06e60b4c1a58621003204ea1a5c50d14e50b3e29680d10a99007e29683ad13220ffc4ce898906e61ae409d82cf0c420d2c96e801e87ff14b4068899e875b14b41ae804f89d2068c1ed805106a60ee400b804e81ff03fc3b183ff25c509961e28403075a14ac13245e980ae2b422f1c2cd0c4a02dc1a586288b9f015c53b451f8ed6147a1aec52d06ba4b9c2e5c50d1529170602b8ada8af3015c54c4553859a07022a7cbd70c42187c59842a186da0a82045c45d01150ffe85483df0aca068c1ff435d8c7e015c1ae854f10f22a2c4cd82c706e60b7456d435d8a5a13441ae447780ae1b621aec57908ee14b4280858f0aa6061c2a7838d0ad61c3c286886b06ba29ca2a9c5530b1f143456e4553a0a6153c1e2858f0ad6154c2868acc8b1f0f1428682cb030e2f6c3e685fd099a2f3223bc52d0a9e26444c5899d030e265c4d0856b08ee1c3a2c2c0571335153e2a6854f0af3143454340d18ea203422b8c0571515153e2a78571038e0b1c0e045718a5a0c142b880d1071915c63a8838c8a9f1404296862d0a9b143456f452d80ae143456d452181ce322a285c0570a1503462a486310b8215940d18571260a160c36580d10d4612cc3a3451f80ae06d44f4451780ae2ae2287c057176a2ee42f78bba8a07015c576410595de015e5508057020a) (ReplayFast.packedGroup 6 0x1d941fc816305e603a200fc01f008e0ebc2a740938152043a040c64902c60bcc03180f10e0201f670f80f71da5018e3248645140e07ac7e8404d806e132401b92e3009a063c0c4806307be42a42af8019083a068c2b6871100924c24877854b09b61e940ff80d10afe051441680a700fa148404e83fb09f242a497180b1022602a4040810f0e4a03cc049811702222aac16980c082230dbc36b8fe908d63fca060c0a90a36212454a8acd0c464bf2049c0c10125043e2d98ff10dfe40da079c155022e044428d8b8b0b1a03b658f8623175502060548991022e03cc04040a98d5e1bdc2d987051fe502062fa80ed0a3626b44e792fd135a188c4fc407d8092006420e80370ada07fc971804d0312063c0a290a926121c441ef80d10abe068c877854b09b61e9403180a902de1334040861d0162044c03e81170da213e4262864b021e051c54d8a7925be2b720a3cb27107a41740a383e70e6d051e53e8ae10c822a7a087cabb0bfa2c9c063883f156a1f940a340a98092006420e80370ada07fc971804d0312063c0a290a926121c4406880630abe133404086af034643bc03e86d109f21314325816b01520f9c39b886f0efa045c4c0818c81532bcc08b85fd130221043bd870906e6146c54a4081857e10dc0b1407d862a0522026c019083a068c01b856d0abe1c4402490a9261243bc2a584db03fe0f7c02683090d9605bc254842f099a086a026c081018600dc1ef80490032107403e816f0ada07fc30e804d06ce03441c1810f0a32067c22b88470f02056420183bb14d5020604080c3006e42a41ef80490032107403e816f095215b40ff81450c3a02c40a980a9022e0b4436f40a9822e2c9c2fe883f0fca02a455a81478d7a235c5b340a99c9603dc77b40818186006420e80370ada07fc1ef807d02de012485484a90c3a01341b380b125c6044c06880a90bea02041f3810f08061fc43be8117164e146c50240a993c6146c4f3407d806e4b8c026818b0abe006420e856d0092044c0ff80d10afe1abc3929305018601f41c181cd097612e40548117020603ec28d8de51bce051c3378bb6815305ac08b851b10922a540548aa481270ef404940e981d2067e08b818d8a362b720b5c1170a362ad20aacbbb0a362ea20a9cba50223146c5db407d818600dc9828019083a15b42af857f0e4a1abc971804d03160d9c1ef90a903461c44024930921de152c26d811303fe03441c186eb099202c406c807d07c217d4040810f080603b43f7877b022e17f4384851b0dae2772087c9f701e7146c0a340ed95560cf44e940e9822e17f427340c3899a00da054c3c10679024e557833d153d02064da8a011426275c1f18a0880fb269c4f589e501d227bc36b89d8809b00dc1ef90a90abe006420e81a30ada1c44024930921de152c26d87a50332013427a8154806f012400c841d018600dc0318081047e015c3248957033e08f45b180511fba053c03e810106b210dc0528eac8103030c01b808100c7006420e92e30312095c18480630d16054c1a74063861202740e34037818600dc031809300ae142c32489571cb2045c054851b140502a60818699048d024e01b80c301031a543b5406380c6030c305850a80c700dc061860b0ed500de0618049003210740d1856521520c2401b80810a924c142c180630435020601b80c321520124040834f0d16086c254842e8103030c01b93050d2a086a01bc0c306120f7c2b28019083a02042a493050b0600da040c019083a030c18480810ed21a2c300885d069e00c426d86a1217d020600c841d25c6030c18490a9009215d43a780ed069e024c0c5845301520d3c250808081530d3c1ef8565028a47742e14093803210749718125261242a40cc809306520e8405491dd17b903b62c186cb01e60d0a061c057021e030c0c7827d06ce08c4024864912ae03b4088903904f205ac5968b7513ea2f445e48bd3059a0f9c16e416b88d640748f08043246504460768231021e030c0248019083a15d428592e900fa08e412340ed821e030c0c7818d04fa0d9c1188049003210743b587670826025c0488239044e03b403e865b07f20ad41d58259022103b602b89570c923c447e58f291efa09e48ba88450af208541328aec8187015c061827d021e08c4024864912ae0d9c1c18e59207203b42c2846f01fa40748f08eac8187015c00c841d04621d9c2ba876b04fa043c1b380490c92255c1c180ed0b0a1a1c34d820f00fa0fe410c81df0186044c0b582cd161a2c6459f81c51671030e45f8193246e030c18c41df841e006420e809b0836077c25d84fd0d860cd40c941df82324a5c08081de84fb09f4267850a84fb08c4267876a82d7015c5b68bb5178207145c6410f80ae043c118864912ae067c3839038821f015c1188019083a1d9c087809d0ed601243248957012e0aac5b180ed1fe211ac7f384cb0875043e02b810f0032107411880490c92255c2098b6301da38b42388ff0821f015c00c841d04621d9c3b5866b228e01240d1816108ba06640ab819b029a053c095802516c619244ab8e2d1fe205ac2d98e910e82043c8dc423184fa015c11840638b3613040a280a900c50a260cc827f822e436c08c4037806e0d0c365427d8032107497190a904fa006420e809d009b42a498492e3024a024c05485650e22068c0cc84b70099)) (q (ReplayFast.packedGroup 6 0x248a01bc38b071200da0cbc25f0c420b44626413d8b9e005c04440ed811a10642e04017802e1612057c6d707d61c341b682f720ba1f6415087e10e6e0d042b8818d049a4b6a043c0ed153501360e680570a06021c05783890716013402e40af8a06021c07891ef015d03862e782c30ae1030e19f8eb2815f065c02e4087810e073407880c3185a02ba061c1cd015e065c06180e1027907362c281cd227902e62ea80b901b1073607881cd0eba140a0e6c503039a03c205bc0b70bd107362c281cd02c2074c1e992eb181606f42e7808d0af203cc2f48571049e0b0c05b83c10c62152497182f706d618743578113256507362c281bd0399074e1c98088839b023456591ee818f031c02e813c818f04f40e68017039a031c05885630a3e133c0ec41cd943604f20e5c1850151049e2c587da81db1ae435e8be281d703ac07640a98152300a075c0eb0c422a6a063cac9003d02e606381270172030a063c0b70166031a0bac25f02ea0c820e3c5db2425065e5e7801e8233138c08c40438ee610ec0218196838b1ae47e841c18aba0f720dac4dd026d008e1158022833f016c042419387a610420c6c2e5031a15c2064d0a9261243bc97181250aa24aac064418d852606341728a8e831b0bac172818d14d105fe734817f1d1d06360c682e5057e064c4e08beb10c21df43108b27099a26f20c9c3c9031a0b9415f84c9150a02dc3e683b3099a24820c7c5991ece08420c6c2f105ca2a320bbd05107220d120bac2030166299a0b9c5c714e2188456a41458bda2b4a074c1eb0b02049c0748623028905ae3b092ea81a30b2c16180d0818b05d40c081771be1014628b805106de03ca028c16b00a2286c05740518a2e05cc028803703860dcc062417386ce220417c8019025a0f5c5e7841d24c20cac0a78361043a06420b5c377227a04f208cc46b101e204c08c4115869e0f7c93190a880af015c08a400f80ae003a0aec0570a61056602b81b482af015c4ab415580ae12f20a9c05710a1053602b8af68297015c511414980ae28aa0a3c0571601051602b8a0c827b015c4f4412780ae27ea08cc0570a49044602b8a3e821f015c0e940f980ae239a079c057155103c602b8aea81db015c58640eb80ae2e0a074c057135d036602b8b3281a3015c59e40cb80ae2ce2063c05714c9031602b8a608187015c4c240af80ae25da043c057141d01f62d0909e80f71d94832876280c7157c83c801e802f030c175838b218632bc94c83f324f20e8c1d2801703da0f5461d9057008f11443b14017802e49e486183a9074a0fcc94c8caf05d60f3c3b1804700c601ec2ca809d0122453426c849d094e123416f407b879e0bac65790c307e649e41d2801725321d8c023806301820e2c03d8c870b3a066a03dd0c3074a0e2c17583cf019603142a14063818207cc2b882cb08ee1bb4031863d051a01ec71080f71daa12ec2528fc31f6e131c45a407b813a08dc427811680c707cc2b882cb15623b5407b86ef1c41011e060929921860fcc00b876303e649e42b882cb074a32bc1c582eb079e09ac145872503ae07bc02384770dda3f6c7d48e850e0603f47e682371c41011e1c5804709b202740578542808f210c09c904f09b1005e94c838b05d601ec06082eb195e430c1f9927907c20e2c093806301a231ec00b80c7229a01f404e811701261684023808701f6455c21f8edd08d63b62023c0d901f610fc02340d9a2ae3b8203ec05712ae013e027807c81a31a5494c40178716005c048814d0501031e1c581270c91018e02b80e3149a015c0318a9881870174060c04900320e24210812d083a0bec5648353039502a615f821f04d209b4737408d80ae2932031caef00ae30cc576401f806e134400f40479f9611ac7da401f806e13240268037003210742b6855f0afe1d9406180470092068c21385a7015208dc11e823f012e02440ab802500c602340b1809b009a012432286491fa23e9c060801e811b0fe4333808c803f0134024815d006e006420e856d0abe15fc3b285a70c92007c7a4830d1f4d018e32286490eca07ac031800902c61cfc3a0808d811a1b0a054c09b015219240688117029603642fe8fcb018e0bcc25c84b109e503665558ad315e229e41b785e281a3191408b80d10bfa40cc28d80ec81a32ec45db8bc3164613fc0e040a98c8a192450381eb2066248480a4047806e134401b84c9008d026e09e8a950d6e2a72023c0d10032107401b8047018601342b6855f0afe1d941b48649000a026c02481a31056109c3228399097e12d425d874d0b5a1b4427b8193033202a4089812b06ce02340b182f3003e01bc3d88119045e17e4075806c80df01bc08b401f809a01243228649006e11a40ae801f1fa1034601b80c3009a19240248a070992109c32281eb202a05c47264047806e1324023406f9f6a11b470f4047809a00dc00c841d0ada157c2bf8049008e1a543b280c3213a01bc114823b0576058c031807d0f62146c07c8a9480df006420e8695079a01bc0d181990336053486d812b06321244262874502e6199c2df82f3209a0902060c37300d902067d386ff1fb5011e01b84d1006e030c00c841d084e01342b6855f0afe001402481a30eca169c1448047010209fc054c019083a15b40248193025602a2040cf2501020e7433382208153068c0d780d8808f) (ReplayFast.packedGroup 6 0x77c7a5408b81163d041088f43041a3cfc24184cb01163d041088f43022208fc79e411181163d041088f43041a3cfc2de909f0dfe3d2a045c08b099213449438f3f12423d0c2f3860d011613249438f3f12423d0c2dd81ac8117022c0888f43028a132c90e81ad847e3d243828f3c828b04447a1813109b104464908f3f0a0e494a045c5e70be23d0c37d8f4a80ff18ec289807f0116027402b407f8c7618fc24285130a1a04440458df900fe18ea045c4e91e861bec38087071e963d2479e90d3048900ae015821880ff00ac23c8f408057076479f805b088601fc0b0847f1e86087c2e98221028a3c2401581ad011508860ec8f3f08fe494c7a1421f83b23cfc2c280fd01ee39b475c84a5002e32820ecc02f00b605840ec87ff0f16022a0efc34d1e3907661578f49005e016c0b0808b0f0644041ab8f4b1e9a088410f85d909d2491a0ebc37f0ed106b63b7878282631a547a640d987fa291c03180570392265204ac0d913560ff40e481c300ae018c520406b807e04240358189012a04c20cbc24703ad05ae2af816a830f19246ea40b58abe076405a416b803202d6947841c807300e4539825f156a17040b58adf259a02d456e416b84be2ad401c8a730b820bac3198ae1079e126455286d70e32061c0b591db25362a1c1c28a1f152a026c1e281df0625061e12f8ab5007229cc2e082eb0c660f3c24c8aa515c22b740c38a1f0716030484a90c314922a1c1d1855b120a0c4c4358a950c0a0ba20c3cadd04be2ad401c8a7305d60f3c24c8aa5132e0dc4131825f156a00e453985c105d61c641e78499154a41940c3905302262a1c56681bf0ab22a5404d92ba8073265c2e0819700722b7c96c84c9159900e612f8ab50b82160430e803915c21d7c1e98997032e0b0c13292e515ba19d4552419784be2ad42e08a87031a0fc40cb8cb515bd065e12f8ab5031a2a1c4cb85c1032e2b741988a49037a4a6c50f41978e32097c55a8a8707e206344cb85c105a2065c52490651fee0f4402280b10b52416c84a8235013604dc6998c07049a14fa0cbc621132e0b4433583c90e32097c55a8a8707e206342ad8815016606f44308863143e1f143bf9059071609d40d68a9501360c340cb425f87fa265c2e081c31492018c12f4263837a29220c3c9970b82061c7fb905315c202c42168acc816b265c2e0855d007216043af826315c218748868acd150e186c05880b521622922132c4d10b81097e0e48a1e84bb0f2c1e48a4084a7094c4cb4259932a070c5594257845a2922129c1c31569091e27684eb1e6908e600f8880846f11742ff423188ba10c2117c45d0895088622e8448843f117422341178a46045a10dc42b022d086623381168423119408b420d88be045a101c471022d05d6101817481d3187407441f78f3208420e3c05f038d076614b835c823b047463041b787da07da085c1a30215030e0db80c31d6a0cdc77140c38672030a0dbca291d8d06c654d82b1164506762118439218e038a094c1c30a72291a01bc57901e6041409480170b9e0f04104803682531da43b3866b025100de079857906da0bdc3e98859006e06c429581551022140c1ef8565036e17040898c54806f216442587bf01e6041436b857906da149c408804d0b0a005c2e78037033a17a42e084c70d7a31a408b40378af221642938811009a19ac3b480170b9e1f4c079836d05ee093c2b8818d07e217041e1808d006e16a20d8c85901e615e41b682f7020a0fac36b8a830e7221b43ee834103f607640a581b1230217020d8c24d109620f4079857906da041436b804d0cd61da42c280170b9e0b441278571031a0fc415a864b1302045c10687090bf202740d841d981e6041436b81d9041b1af42e0420987d61b5c82e8909015d07be0ec85270a5e1c7c057885883af40bc796850509de10e414180e282cb094c1e783f1076d051624384d302c9020e0418116818f05cc0a240518b9e01441c381d7022a17a4281820f01e2082496c857080a3075c0968797022a031c28185e90b9e01442f141d78b9e045410d805d0a0617a496c81ee83a73e7407d8ed8839b015c8a480c1226505d60ba8b36836707340e9415183360d5402b411d8aba045208dc11b023a2c2a010c02102a239c41348e9c82a3099c1368f6282531c6402641158b0a04a40d98065011206fc97181a30e32013433581590e220544202831b0229054638c804d041e4b8c1ec815107460c743cf840e82a342a438c804d0cd605643a9871102a20a1c1d283d5041d05460d1866b02b2101c142820e825306cc1ec871105f2019404483ef1b5a0dec30c81a325c642a498483b7031a04a414280a7052e009412e818f041a164416c82e102a21ba208ac323022906ce0ff8585179e1c64440813d070e07bc30c82c3020a06cc079804d0cd619340ac842303ae0e7a0d9cbcf110207fc0d9852d084507fe2c28bcf0432086c2b888810c3204140ff814f1b5a0b6411183cc83ff04f4161871901e60134326890503af21bc3be898103ae07fa10dc38700b9086614b8881042b0e1c0f74211a162007a107c20f037e15c2107c5cf049e0b142e0858503e6083c28183c90c42155451c420f8b822f3c28e814a83ff1f442f441f3816242cc05b41ef831a2fb42b841df8a4e07661f582a683af188c31341d392fe175452f41cd8cbe))) (q (q (ReplayFast.packedGroup 6 0x1c618285cf05a219ac0ac840506fe00f42f480d50c4603fc3a98503046a071201ec38b02960dfc079866b02b210241e082d1007a08d43a98071020900f620885030c420712011c5cf05a215c41f8818d060a00f47d1836d01e616a406a80231fa21ae40c98502807b15c41f8818d0b9e188428183d3081d008e62e83f1040e1e5462482410b76008c2d4803c80ef42cc0464073822a15e41e0807184121f4c08f803880d33ee47e288b51c45012e0598041849e0b14278401387324752000c001013a0242000c04100d20afc01a838b0ff2105c08081030332066c120801100e2012c08480011ba2004c0af857b0afa02b42a584f70dfe375a020c069008200d415f838b082e1d7c0808103045601cc0088b35037e026c0c34069808200d415f838b082e040407d810300d201f41158199033601dc0848045166a0fc40df85a9027101f60208035057e0e2c20b875904a203ec04983d120ca4b9c0958049212a4bb4120809d031201f40618aab05a20b2c57c4093806a0afc08180fb02020e2c20b804100d2024c04e904f03320904025810909a6038406a4093808200d407d82bf0716105c128875900fa1d7c31d80e30126028437f86f71dc1028678187051dc5024e1c5841704a21d7c84e81bf01410246116803880d31d641c582511b9a397404e807d0dfe3992020c03500820afc1c584170ff202940688249012202741e780c121860e9408080690992000415f830101f604040498c790af615f4248854b01ca3b9c1068ef1068e3be2072c2bf12421c1c0e940939cbe24847304069879e01a426483010976024c74d820d1d2d024e10889211d29010615f80d100820fc484a839d105e0ad2020c38b057e03441248091014a000401a84170ebe1d643fc80fb0082065404985c901ca2fcc77c40e581de02b42b786c50afa1a8a049c09322b21bb427b857b0afa14a4077404187160afc0688249013a029401a810101f621f40208cbd22b201a425d91551d163a244e28e8c8083029443e838b057e03440208035082e1d6497381f90b42024a068c0a5071600d410e8199033601dc02580d107a24b9c02490950cc607e2068c38b014a08740cc819b0212012c06880e183da04e2068c38b006a029410e819900ee066c02582bf082e1d6443e80930b42085c0df81f8814b00d415f838b082e1d7c3ac81010496090c04b809d014a0fc40df9095041616a41ce80d10b42245c41b809b01c201a474f89211d31038607d82bf20e212e407040d1806a02941c582bf01a2024a070cef31dee271477640d9861e065a068c1bf0716105c3af8648814b00d415f838b082e1d7c4b68b990b260e2c04940a18716105c3af8251255619242c98671219202748278325048100d600b80e1014a00d400f82bf0141029601a80a5003e005c15f838101c2425420b820705ce0e748e983e50312151201ac01f002e0afc078803505a20fc41c585a902790296052801f057e15c41f88311071642540df8503082e16a41ce85790eae02348478105006e216405e83e520ba1cd407140a5802e0a5c07040a1837e0e2c20b8757006d006600c841c80d301a401e9279229900960128aba803f0174060801f010f49dc028407981420a3202dc25901b22aca01ac0f101a20b440a3402b810e0b4c23440258386293a010c01d03aa009411f822900b600d410c81711f8600ac7bc8fad0b76177c937878f1f8a39f47df8695243a164403c8fbd004216c40f4861102fa1e9c3698444806b08b47038e171c4204cc37b8e151c46387c2de926f0f1e1a5490e8dcf1c3a164401a8e1b00f3128c8fb40358bc2019c0ea85b103d218443d3906d006a1b4c102405b8c7600740ad805b1c0e385c70d80670bc2083470a926f1b9e01e40f4405b8bca08640b88fad0d921a547e2402b9f821bdc7e140258bce007411f8229004a381c0158e15007616dc25d8ddd00b618342dc85bb1c36387c03f84b91c3901fe0ea85db038e18443da87bd03ba4a0202dc23f0d2a388a015d1b124de12ec3c7868d1b9e377470e8e1b03d241bc0e34025845205c4012805b00563dda02dc229004a05c400e81d50056179c34a921d1f6a1bdc7db860d0b723ec42c584bb045208b408b80571d9a0e241c191451f660adc2ed81c7054618443de81dd168500ae34a91b0804b05c408b801d1f723e048d8926f09761e3c3468e87004a3b5a014c1c70bb60a8c8f2402580521e143c190d520da07a40e38fce803b022c6fc801d040608640b88f431e823cfc2f381310d910076012808b1bf2060c00e4025811637e402a805b1d7212ec7a0401d811637e4015801d08f23d0a00ec7011e921bec7a587071e7a02948728f1d1e9a01fc0458df900ae11cc79f802f0b5600942558f090f0a0c8c85a830b04623d1424983790c9239b4393804501ca16140ce80f708aa007475c40e5808a160400f8c87027102960458df900573d040158056804b059c08c401d814a0074012408b811612147a192570116027402b82271e6e039409f8f09011612147a181110e021bec7a68f491e9645441918f47061619b47a2413f811602740bc80568223022c23d8f4102220ccc2428f430ba6089c79b8067244608ba072c08b08f63d0403384851e86120479f85ab0ba608dc0b488211e1241b488091a9045e0ccc09f84e901ca3c72088c4eb09da) (ReplayFast.packedGroup 6 0x3aba070c37306da2edc8e98b96819f2a6c05fc11d1876416c3b240bb9fde3e0c7aa85f71dc901662dc85bb204e18ac45a8e4c805f00bc7f58f5f201600b491c818102221eba017c085005e22d402c8fef1ed248e40c080ba80ab015472c40b3805e22d477a8fef1ed248e43d4817a811f39640b8901c810b3e3445a8e1080bf3b4c776823d02e237a202ad01d116a40c2015ce2f1caa396471e8e05038e00ec2194027804e38e41068e44804f08640b8900880433e741068f9e8007008401580fb00aa00ac0138021045216e425c8003053e0a6c7c74003804e12ec114823b09720adc001860900be0d444e0405f8b0a13244df40558c12000c0b8802100aa180c3d787fd0f561f3c134803b005603ec0138229047e16ec30385a5097226743378e531c1e138414d843505aa0ff40674055804200ac0018027047e16fc303860901f605c425c8e010cde2672015c003005618240b8402b8006009c25d8021045208fc2df85b91bb637646f286030f4e20cc25c80df1bcd000e010805f0206017c01384bb004208a42df85bd0b72000c75e8ee91d8a09a40fa84b91dd5000e02f8027004208a42df85bd0b72000c7ac8f87005a060c05f802a8007017c02a8027004208a42df85bd0306021479c84b91eb6176c00180be810b00b405d829080bf009c25d8021045208fc2df85bd0b7237f47058e351bc209a402f80fb024612e471b402b8972404a013c0270b7a038411f8e310c1216e42df802101f2401c7ab802d05221ebc1b18059047e38c408181830109009e30485bb0b7216f42df802101c203e411f85a5022637f471c8e3504d200ac05987b521aa023c87f81e71bde009c182914f1bea05b402b40b38bc2019c3c686391c6e12fc6f0402b821e039401085b90b7a08fc07081131c6a16fc6fe82690b7638e42c586090c0e03e4033838b07120e0c08c91450b4238dc059802b0245039601085b90b7a08fc07081131c6a16ec71c810f0b16181c078866f1c6e039408cc6f71c75044e3048218821f038411f85bd1c7a402c2dc85bd01c2043c80c411186c6067a087c0e10b7e16f47af86090b7a008407080f9005a0a443d3906d0d3a1e1c77784bf203503e61148f85047e086470540ef9ed2180c81540e5a28a1cfc0eb40e18c1205c40108229047e16fc2dc858b01ca37fc7068e4101c2180a072c6090419038e02284c90bd503863d3906d1066037c72184bf1bc6035c31c83330bbe391c8a28e4881bf19bc308829d0bb6194206ec06705fd034620884d8804316fc11d86090041033e30386090926136430480cf0c120d4406140cf80c6032608b80568187094c52440c18056281a05bc57d04e502ce3a88728812b025458e40af9ca240ac45a9018815b2aac2e28b950c422c5a052c0a51c82083471a40a582e2086480340a18126403204ec11b1481026e12b822d04a5024e490820d204100c62b88031031a024c1ef849881270d3c318809307e20454318834f0ea62d2c07885650e22068c2c292e301fe1dd42cb810d01360b44214847702ba3caa04dc0cb0a3a0522049c3f10ea6045436680190b524b8c5a580ff0316049424f84c280630454018804900c900c608a80490b0a28641a783df0346096c388818d07e2059435281f1019e11f401840718dae1ae41e281ee807b0f4400a85cf0586093c01e80f10bae478c079804d020a0f24038905124a217a2038c11300e215e4096814b0a3a00e2038c2f705421ae41b681d0807b173c12782c300fa0f4400a866b041e05642bc83c10046187413b87bf0f8a218404d85030ea60414150849901e500562e783fd01f20afc178818d012603c40ac8297049e01f430e86210c46101c205840d00e2140c2f481150ea610442bc81050d5e0f04326803d0352068c9718113013a005438780df01ba21ac3e087d5014209c41ca81a103c60c5c22083750f46043a050c1050e1e21bc3e4864d0b9e04542bc83c1029a1584388824f052e1b6c54182f501e60edc0c78f670c8616242c8837d0dd1027624584110ac204542b3856b033a12b498285830cd2032201ec5cf0c9a1c341e0824f02aa131c14a8679107a0fa401e409385e2056420684070b9e01f40c680f1057e02740aa8092813b173c127820f0af20f0413b87bf0f8a218404d85030ea604143268397054214bc01e409b841e15e409d85ce80e301f40c680711886024c85990a90bd24b64281409385e20564206840700fa063412780f1057e0234044804b078e140c13b81150ea61efc08280370c9a06da038c2f102b21034203818d049e03c415f86210c46140c2f481150ea642a42bc810502aa0f0432684c7052a19e441e80af007b06dc07940238b9e0b44011807100fa3a04311803d0bd101f605981f30119008e2e782d10126140c31081c50b9e024c281862107821abc38e88610f8a01f4058843d004501f62e782d10126140c310807d1d0201de0598076812701f42e782d107a6104404983050916131c856926d0a7606ec054830d0039024e33581590ea6041403e83d30822173c18282d10162008c14b824f029a1934049870f10de1f243be82a503f631242fc86788127122c082870d0ac20c14293856b033a024c2da81a31a360b2404640938cd6456c2dd84c7052a3f2203ec5cf05a219ac0ac85e9016e188c74080230c364b6408287530a05)) (q (ReplayFast.packedGroup 6 0x8625d84b9004208ac382808e80430adc130802500423cec7c08f9b1f2e0c3c134866f16060ac454d4021805600b42ed81c7004208048f583391e0d00b67ec90491e021be406b904b066e47ac799402b8f6a1edc86a88350052180c06f8f708053007466d8fdc804b3e247dc8eef2036037c41d81c68017004c00080030b7e16f42dd86070c1208f4112800b1c7a40747c48f5f005a48e43d3906d220246cc80f8023201612ec25c91eb0042406a011c5870b1646a48d180dc801716e42dd850b0e5216fc2de8023010a01540058e051c9200ec91c80670049002e28584c9001600ba013d02d116a3952012c7a720da440489691a901ba396c19984e9103d008e2dd85bf0b7a12ec25c81711bd600ac70840218bb6071c0a08eb68027182400080030b7e16f42dc85bb0b4a40047aa8feb1ff200ec0098fab047a08947178f83116a3fbc25d84b91dca01fc7fe40139eaa180c3d38833002608ac0b88e2e80273e0c06f8ffd097212fc05d4009865a0302000c00100121824009401b880206c2009c759022e015c008c0630135002e005806300ae28940e48abd0c3e2aca005c12900b6009430f8abc8013161400185bf0b7216ec303860909b20024848801b04250026303860909b2161400085bf0b7216ec0058561094e084c1f9800920b6055c0088fd1028608b406540098c0e161430484d90016158400482128017181c30484d90b0a000400185bf0b7a16e42dd800b0ed60c2402e400b87e6122c25785850aee001400580450012416c2d481a480171d4c19681570022002c11e9251033621c2008c03503c1002e196801d1fa23e9c2ab80ea801300542c24007802a008c2bc4001809e004c2dd856f0b7200040038609000616fc2de858b099200448328ff707a2011400590ef01a6309c05b80a70042009c24c8008804f001c002823d080e02941db917701ce0f340da4021802616e42df80030002001c30480050b760082008c0130b7200040038609000a000c2df85bb0022008602f80088023004c00080030b7216ec00883ef0011004626480130b760a0c00080030b7e16f42dc86070c1217e4008800b081e035415f823d014a12ec055899d0cf620fc82f899f04ba079432a89828023132400985bb0b72000400185bf0736102c1e78021004e0044004c5a10011009e00185b90b76161c2c586e90011008606a8057039604d406a817f013a027c0d940138002000c2dc85bb0c0e18243b4876502de0e6c1cc8009024e16840648011879a053c115835a80170bac8cd40018b7216ec3038029009e1324000811d061205bc0e0875f01aa002c0d98013047a00440b187051d05004e264800b036603542de85bb0c121c1474c81711ba9004611e822b0021002e1ce83990b7a16ec3038609001608f411282f30042009c25d80528017181c2dd85bf073a0e642de86090016004c0b190cd004e008635e80c280270074187806e8017181c2dd85bf0006002c1cc839b0c1208ac3ef835b0b4200440b1808b061e0202008c39d07320042005c39d0732054411e822b0016058c008c0130569002e2ab808a8003013c2648029000616fc2dc85bb0c0e1d94000832d02a201ec010823d002200cc06a800b190e0f3c03c40338b46031a008c09706ea015a000c607009e0044000804500661d94175803e8067168c01f40018c0e1d9402784c90ade00a430480030b7e16e42dd85870b16020c3fc80bf004200040868109016e12c401984230dd2036416b4001800616fc2c38139026e3fdc0d7838f0092309c84a90c900020902041c2eb018d017e42a81b8809f16e42dd86070c12013a014c5b90b76181c3048029009f1d8c3b483d301a100a600880030b7e16e4303857d00521d9400d80290c0e013a000c22b047a181c07480030c1241947fb838f0fbe32642d080ad0002026201fc4c902e500a626480030b7e16f42dc85bb0c0e1824184816f0526070406a8029007e017c03681711ba101b624a826f0129017e0b88dfa807f38947f381830432015c7f0863b0dee06640ce84fd1fd100a61ce8399099208f411580a9012a00a47ce866f02c63f94009c4bf002500a624a805f1cf60acc0b140218eca01b400dc2eb0035004601f8607133a181c30480030b7e16f42dd8011047a08ac07884c915a600a424a821b00be020c2d2808b00423e9c7ba8ecb097201fc7d2408381f63b0c75d820d0c063b6c3d384b91066037c76f405f897603d41068e8a8053074c7ce80f502023a22008c0291c4a020c07e80f700ae3a240088ed8805305c41068e27097612e46ef8e2b01f6184470982250052382201fc607000616fc2de85bb0c12161c01f82bf047a267406780f1000a15f4070808300be015c25d8011004e0c3c07e82191ce10386078856f01c20c3c0138c17096206142a58057033213d422d40e18e0a380a02fc05f061e03dc0b88ebc80bf03dc02f40cf8c0e000c2df85b90b762a6c08e8c3b0eca25c4078804f8992031a01fc607000616fc2dc85bb019e182430385bb0b7a267401f8705004e12ec027403f8e0a181c30485bb0b7a16fc4ce803f003a3d7407d820d1d7e12ec7b2403f8456181c07886090b7616f4001899d09920c340708fb51e2a03ec0808185007e3bb40e68e9881c303c42648ad306a2125418680f1133a13242dd80e10fbe155c73580fb01ea) (q (ReplayFast.packedGroup 6 0x74079838107de006200ec00f00220c140ac8333006d004e00581590ea6004c0468011060a03cc28185c100420eba009c00f00160e041f981590ea6023400b80f10026005455f85708033002c0078017002a0a1a007c00f00ad004e00b85cf0a06007402040118022004c38c851f001e015c2bc801301e2005c043808d042a012c2e740138af20454281401187fa002a004c00920b5003e078913d0022045440b800f025e083a008d13d02c202240048011071e03ca008d13d0a1600443a985030af20aa401c401182c20224006c50b0ed2000c3b14009801200040644009899a0022000c00920ca3fdc02283d10346004c0b592e70032049487784cd0ada101c05b80010a8e029c19d4007a4ee005c0284005802e47a401e85708007000c00282f10c5a142a002c56507a2000c38c841507de496c285866b0099000e003810b000e000c2b2871107a24c244158005039e0062003c75f0eba03c40088725022a001c3af800d000500463af800307a21594398800d000615941e890a9095220aa006d2e3022a012400640038e22068c008834f00460094001840725c642a4142827b0146069a001c75f0eba00440188027022a15e43a980f1052e0094001834f020a144c27d80cd0c9a0dd416580291f4a2f742a080f709b24b8c70e823300d606aa014c11522b61852013c75f0ea604543ae80f1002200c414b802500060d3c165856503460414326851309f6009c768915b096616d2013c75f0ea604543ae80f1002200c40118025000615e4082851309f615cc32683750aca1c440d1840d020e14f476f40258ebe1d7400880f1022a001a011c75f022a1d4c01140118ebe04543a9875d0aca004400c801703ee12a401283d1085e20b407f853307e245aa012c01f0031008e00b80150d9a00da008c61d0ebe1d740788753000a033408290a9021617a4058861b1431001602b875f0ea604142e78015071e01cc07940038092015a000c01f029e0e0c1e680bd012e0044012857d000a00040fe86cd1b5a0d7c09c80230f9500060a78383003e0f3404b8011004a00142be84d10992464c19786450002010c11183610046031c00140259bee105c11182548023004400f4023896213e42d783a6803f007c00540218af2048401c401f8b0a008400f86cd011a005c01285030b9e15e42ad807d1022218c3bf80ec804300940108383029e002c17880230a1500960ff8239004a1394005402180160e041f7802107a6103c00580258b0a005c00a40218b0a002c01081db003e0bc400740218b0a002c00b801502ae19242c2803500160e041f7814f1c3e06440ab86490b0a00d400b840f069203f4741400187060004010402385e21d8c111850880430084226860c8043000484f401f9b5a002a00ec585016201da00dc5d701e5004e97380488017161400f806480130bac00a4003812602841089006800316e42df80030002002421285b90016006c0098607000216ec2df80030012142c26485890b0e105c662823d031a0b94334801d00ae031409a80e31fed007628580b501aa00740ba8ea6803b035400e8a9b03661934750401d9ff20c3c7b7400b8c0e00042dd80030012142c26485b90e56002a00dc0010006002420b8607001216ec00085b90e56142c26480830026181c00085bb000600242dc86090b12161c20b823d044a063417280591f2219a425d903b05463bea009c00100121f0c30385bb000616f42dc8609002615a405740138e56142c264800b8106105a004c0130c1200042df85bd0b7216ec004901920863dbc01d92390f4e41b40058eff097612fc057902b207e08f41158fd505b63e52005d01900163f5400d80af205608ac7ca85e10c71006e25c903f038e3e5411581711ca1002e11e8225015e3e5425c81c7207d00260098001000616fc2de85b90b76181c304800b0042009400d800900523f1403487a700c208ac83691011f0244b40118fde8013006c06d80250c0e0004009850b099216e42dd87290c1216f42df800300160084004805501663814187840101f6272403a81ea8013006c01286070002004c28584c90b7216ec39486090b7a16fc001800b004208ac00e829b00123da4317840101f61edc4fe88908013180c2fb87a7206241b406b83371e5e1f7c004401d8e523cec7cd830f080203ec0f582b11391006e01286070002004c28584c90c1216ec2dc85bd0b7e000c0058021003a009c5698495005e1e9c8368833005612fc00d822b01ea39e406f8ea880371824000800b0c0e16ec2dc85bd0b7e000c00980210a161324012801d004e2b4c24a802f0f4e41b4015802d04d20154187801a805b3da473a88b5005900be0778603116a3b0473a802d81ea3812013c6090002002c30385bb0b7216f42df80030026008428584c9004a007433780270f6a43543018ec1097e3dc200ec5bf0b7a007476b806901ea168c0368e86804f009430380010026142c26486090b7616e42de85bf0006002c010866f005612fc0138f7101ea168c0368ea8805700042df86091dea3b0445a86031bd61e9c11591011d92019c89680231e0d009630380010a1616ec2dc85bd0b7e000c0058fb91ebe09a4012866f203600ac25f8eee80573ee480e8729099200ac15880c0805703ec0f54025802600042de85bb203a16fc7af830f1f72000c2dc86070035) (ReplayFast.packedGroup 3 0x4884cd0b0a000400588f500060234005813d00fa00040de814b020a132c0058017006a0004178805101aa17a400280371d0d001601a800b0002177400f850302ee13ea001c00b000a052c003800100160bc41e891e3000615e4082850300e2006a003c00100160bc41e891e3000636b4004800707460fc41c28a19082e00f40f68be9008e1ab2000c00b001e0044000800d07e61a42008c00b001e005c00a800f0022002c27280128023002c007815900261d4c0088305006d004e005800f002e004c06a80b9006a19140a980151d01004e005800f0026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32739 : (runProg 6 (evenMask 217) (s32739,get4 s32739 0) p32739).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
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
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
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
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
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
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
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
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h44 h60 h64 h72 h79 h80 h84 h103 h104 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32739 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,(R Z7731 u64 64),(R u1 Z3 1)⟩,⟨(R Z958 u20 20),(R Z4875 u72 72),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u16 Z1623 16),Z5988,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2660,Z6802,Z2660,Z2660⟩⟩,⟨⟨Z150,(R Z3994 u72 72),Z150,Z150⟩,⟨Z1133,(R (R Z5224 u15 15) u79 79),Z1133,Z1133⟩,⟨(R u104 Z1857 104),Z6164,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u104 Z2869 104),Z6977,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R u16 Z367 16),Z4328,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u93 Z1299 93),Z5426,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2237 u108 108),Z6414,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u60 (R u44 Z3066 44) 60),(R Z7169 u64 64),(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4758 u72 72),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1445,(R Z5636 u106 106),Z1445,Z1445⟩,⟨(R u49 Z2490 49),Z6584,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3339,(R Z7577 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3793,Z7782,(R u65 Z30 65)⟩,⟨(R u84 Z1020 84),(R (R Z4931 u15 15) u79 79),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6028 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2749,Z6827,Z2749,Z2749⟩⟩,⟨⟨Z194,Z4062,Z194,Z194⟩,⟨Z1161,(R (R Z5248 u15 15) u79 79),Z1161,Z1161⟩,⟨Z1960,Z6214,Z1960,Z1960⟩,⟨(R u113 Z2921 113),Z7027,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z478,Z4384,Z478,Z478⟩,⟨Z1348,Z5459,Z1348,Z1348⟩,⟨(R u60 (R u44 Z2261 44) 60),Z6456,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨(R Z3182 u64 64),Z7318,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R (R Z4783 u15 15) u72 72) u79 79),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1488 93),Z5711,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2519 113),Z6668,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3456,Z7637,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3828,Z7846,(R u65 Z64 65)⟩,⟨(R u84 Z1036 84),(R (R Z5058 u15 15) u79 79),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1763 u106 106),Z6080,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2782,Z6851,Z2782,Z2782⟩⟩,⟨⟨Z281,(R Z4162 u106 106),Z281,Z281⟩,⟨Z1203,(R (R (R Z5270 u15 15) u79 79) u106 106),Z1203,Z1203⟩,⟨(R u103 Z2015 103),Z6274,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2979,(R Z7094 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R Z534 u15 15),Z4492,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨Z1382,Z5505,Z1382,Z1382⟩,⟨(R u109 Z2322 109),Z6496,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3244,Z7503,Z3244,Z3244⟩⟩,⟨⟨(R u16 Z790 16),(R (R Z4819 u72 72) u106 106),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1505 29),Z5745,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2553 113),(R Z6700 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3528,Z7657,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3877,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1096,Z5122,Z1096,Z1096⟩,⟨Z1821,Z6118,Z1821,Z1821⟩,⟨(R u103 Z2829 103),Z6895,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z321 u15 15),(R (R (R Z4227 u15 15) u79 79) u106 106),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1229,(R (R (R Z5297 u15 15) u79 79) u106 106),Z1229,Z1229⟩,⟨(R u44 Z2150 44),Z6380,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3041,Z7125,Z3041,Z3041⟩⟩,⟨⟨Z565,Z4614,Z565,Z565⟩,⟨Z1410,Z5592,Z1410,Z1410⟩,⟨(R u109 Z2363 109),Z6536,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3310,Z7533,Z3310,Z3310⟩⟩,⟨⟨Z883,(R Z4847 u72 72),Z883,Z883⟩,⟨Z1553,(R Z5845 u106 106),Z1553,Z1553⟩,⟨(R u49 Z2591 49),Z6738,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3589,Z7688,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,Z7738,(R u1 Z18 1)⟩,⟨(R u84 Z968 84),(R (R Z4888 u72 72) u106 106),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1645,Z5996,Z1645,Z1645⟩,⟨(R u84 Z2670 84),Z6807,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R Z164 u20 20),(R Z4006 u72 72),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1140,(R (R Z5229 u15 15) u79 79),Z1140,Z1140⟩,⟨(R u45 Z1879 45),Z6178,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u104 Z2876 104),Z6982,(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨(R u65 Z434 65),Z4336,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1310,Z5434,Z1310,Z1310⟩,⟨Z2241,Z6430,Z2241,Z2241⟩,⟨(R (R u60 Z3074 60) u64 64),Z7203,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z593,(R (R (R Z4769 u15 15) u72 72) u79 79),Z593,Z593⟩,⟨(R u84 Z1453 84),Z5653,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u113 Z2507 113),Z6592,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3357,(R Z7596 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3803,Z7789,(R u1 Z36 1)⟩,⟨(R u84 Z1024 84),Z4957,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1723,Z6046,Z1723,Z1723⟩,⟨Z2764,Z6834,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z227 65),Z4114,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1180,(R (R Z5253 u15 15) u79 79),Z1180,Z1180⟩,⟨(R u104 Z1966 104),Z6238,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u113 Z2934 113),(R Z7033 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z491,Z4402,Z491,Z491⟩,⟨Z1355,(R Z5466 u106 106),Z1355,Z1355⟩,⟨(R u45 Z2299 45),Z6472,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3205,Z7340,Z3205,Z3205⟩⟩,⟨⟨Z671,(R Z4803 u72 72),Z671,Z671⟩,⟨(R u93 Z1492 93),Z5716,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2524 49),Z6678,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3489,Z7641,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R Z7850 u64 64),(R u65 Z68 65)⟩,⟨(R u84 Z1040 84),(R (R (R Z5066 u15 15) u79 79) u106 106),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1788 u39 39),Z6086,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2786,(R Z6855 u64 64),Z2786,Z2786⟩⟩,⟨⟨Z291,(R (R Z4196 u15 15) u79 79),Z291,Z291⟩,⟨Z1210,(R (R Z5275 u15 15) u79 79),Z1210,Z1210⟩,⟨(R u104 (R u103 Z2058 103) 104),Z6288,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R (R Z2995 u106 106) u124 124),(R Z7106 u64 64),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z542,Z4520,Z542,Z542⟩,⟨Z1394,Z5526,Z1394,Z1394⟩,⟨(R u109 Z2326 109),Z6512,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3260,Z7509,Z3260,Z3260⟩⟩,⟨⟨(R u16 Z794 16),(R Z4827 u72 72),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u29 Z1509 29),(R Z5769 u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2557 113),(R Z6710 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3540,Z7674,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1108,(R (R Z5208 u15 15) u79 79),Z1108,Z1108⟩,⟨Z1828,Z6130,Z1828,Z1828⟩,⟨Z2835,Z6912,Z2835,Z2835⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),(R (R Z4234 u15 15) u79 79),(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨Z1236,(R (R Z5302 u15 15) u79 79),Z1236,Z1236⟩,⟨Z2189,Z6388,Z2189,Z2189⟩,⟨(R Z3046 u124 124),Z7132,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u16 Z570 16),Z4702,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1414,(R Z5601 u106 106),Z1414,Z1414⟩,⟨(R u45 Z2385 45),Z6552,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3315 u124 124),(R Z7538 u64 64),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R Z906 u20 20),(R Z4854 u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1564 29),Z5935,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2605 113),Z6745,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3613,Z7695,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,(R Z7758 u64 64),(R u65 Z22 65)⟩,⟨Z979,(R Z4899 u72 72),Z979,Z979⟩,⟨Z1654,Z6012,Z1654,Z1654⟩,⟨(R u49 Z2682 49),(R Z6817 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u84 Z175 84),(R Z4016 u72 72),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1145,(R (R Z5235 u15 15) u79 79),Z1145,Z1145⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6190,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2881,Z6989,Z2881,Z2881⟩⟩,⟨⟨Z455,Z4354,Z455,Z455⟩,⟨Z1323,Z5441,Z1323,Z1323⟩,⟨(R u60 (R u44 Z2250 44) 60),Z6438,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7235,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z612 u80 80),(R (R (R Z4773 u15 15) u72 72) u79 79),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1474 29),Z5667,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2511 113),(R Z6600 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3375,Z7624,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3816,(R Z7795 u64 64),(R u1 Z40 1)⟩,⟨(R u84 Z1028 84),Z4979,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1735,Z6054,Z1735,Z1735⟩,⟨Z2773,Z6839,Z2773,Z2773⟩⟩,⟨⟨Z247,Z4132,Z247,Z247⟩,⟨Z1193,(R (R Z5258 u15 15) u79 79),Z1193,Z1193⟩,⟨(R u104 (R u103 Z2004 103) 104),Z6248,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R u60 Z2949 60),Z7055,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z506,(R Z4442 u106 106),Z506,Z506⟩,⟨Z1359,(R Z5474 u106 106),Z1359,Z1359⟩,⟨(R u109 Z2313 109),Z6482,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3209,Z7390,Z3209,Z3209⟩⟩,⟨⟨Z715,(R Z4809 u72 72),Z715,Z715⟩,⟨(R u93 Z1496 93),Z5721,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2529 49),Z6683,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3496,Z7647,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z87,Z3861,Z87,Z87⟩,⟨(R u29 Z1056 29),(R (R Z5071 u15 15) u79 79),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u103 Z1798 103),Z6094,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R Z2810 u39 39),(R Z6877 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4210 u15 15) u79 79),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1217,(R (R Z5280 u15 15) u79 79),Z1217,Z1217⟩,⟨(R u104 (R u103 Z2064 103) 104),Z6354,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨Z2999,Z7114,Z2999,Z2999⟩⟩,⟨⟨Z554,Z4568,Z554,Z554⟩,⟨Z1401,Z5532,Z1401,Z1401⟩,⟨(R u45 Z2332 45),Z6520,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3293,Z7519,Z3293,Z3293⟩⟩,⟨⟨(R u16 (R Z798 u15 15) 16),(R Z4833 u72 72),(R u16 (R Z798 u15 15) 16),(R u16 (R Z798 u15 15) 16)⟩,⟨(R u93 Z1529 93),Z5781,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2576 49),Z6720,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3550,Z7679,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3886,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1116,(R (R Z5213 u15 15) u79 79),Z1116,Z1116⟩,⟨(R u44 Z1838 44),Z6146,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2847,Z6950,Z2847,Z2847⟩⟩,⟨⟨Z354,(R (R Z4246 u15 15) u79 79),Z354,Z354⟩,⟨(R u84 Z1245 84),(R (R Z5308 u15 15) u79 79),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2209,Z6396,Z2209,Z2209⟩,⟨(R Z3050 u124 124),Z7139,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4736 u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u60 Z1423 60),Z5606,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2411 109),Z6560,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3319,(R Z7563 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u84 Z922 84),(R Z4859 u72 72),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1581 93),Z5966,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2615 113),Z6759,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3617,Z7720,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3765,(R Z7762 u64 64),(R u65 Z26 65)⟩,⟨(R u84 Z1016 84),(R (R Z4923 u15 15) u79 79),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1658 u80 80),Z6020,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2720 113),Z6823,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z182,(R Z4046 u72 72),Z182,Z182⟩,⟨Z1149,(R (R Z5242 u15 15) u79 79),Z1149,Z1149⟩,⟨(R Z1948 u40 40),Z6198,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u104 Z2885 104),Z6998,(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨Z466,Z4366,Z466,Z466⟩,⟨Z1333,Z5449,Z1333,Z1333⟩,⟨(R u44 Z2255 44),(R Z6448 u64 64),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3158,Z7284,Z3158,Z3158⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R (R Z4778 u15 15) u72 72) u79 79),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1484 93),Z5693,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2515 113),Z6660,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3427,Z7630,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3824,(R Z7841 u64 64),(R u1 Z44 1)⟩,⟨(R u84 Z1032 84),(R Z5014 u106 106),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1759 u106 106),Z6064,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2777,Z6845,Z2777,Z2777⟩⟩,⟨⟨Z267,Z4148,Z267,Z267⟩,⟨Z1198,(R (R Z5263 u15 15) u79 79),Z1198,Z1198⟩,⟨(R u104 (R u103 Z2009 103) 104),Z6258,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u60 Z2959 60),Z7083,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z510 u106 106),Z4466,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1369,(R Z5489 u106 106),Z1369,Z1369⟩,⟨(R u109 Z2318 109),Z6488,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3234 u64 64),Z7491,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4814 u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1500,(R Z5736 u106 106),Z1500,Z1500⟩,⟨(R u113 Z2549 113),Z6692,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3503,(R Z7651 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1082 93),Z5093,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1809 103),Z6102,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u103 Z2821 103),(R Z6882 u64 64),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4215 u15 15) u79 79),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R Z1224 u20 20),(R (R (R Z5292 u15 15) u79 79) u106 106),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u104 (R Z2082 u72 72) 104),Z6364,(R u104 (R Z2082 u72 72) 104),(R u104 (R Z2082 u72 72) 104)⟩,⟨(R u60 Z3009 60),Z7118,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z561 u79 79),Z4582,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1406,(R Z5544 u106 106),Z1406,Z1406⟩,⟨(R u45 Z2337 45),Z6528,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3300,Z7526,Z3300,Z3300⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4838 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1533 93),(R Z5800 u106 106),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2587 49),Z6734,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3572,(R Z7684 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z3984 u15 15) u72 72) u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1121,(R (R Z5218 u15 15) u79 79),Z1121,Z1121⟩,⟨(R u104 Z1850 104),Z6156,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z6970 u64 64),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z359,Z4318,Z359,Z359⟩,⟨(R u93 Z1281 93),Z5419,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2232,Z6404,Z2232,Z2232⟩,⟨(R u60 Z3056 60),Z7161,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),(R (R (R Z4751 u15 15) u72 72) u79 79),(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨(R Z1434 u20 20),Z5619,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2435,(R Z6568 u64 64),Z2435,Z2435⟩,⟨Z3331,Z7569,Z3331,Z3331⟩⟩,⟨⟨Z934,(R (R Z4869 u72 72) u106 106),Z934,Z934⟩,⟨(R u93 Z1594 93),Z5980,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2628,Z6794,Z2628,Z2628⟩,⟨Z3633,(R Z7726 u64 64),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,(R Z7732 u64 64),(R u1 Z4 1)⟩,⟨(R Z959 u20 20),(R (R Z4884 u72 72) u106 106),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1628 u64 64),Z5990,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u84 Z2661 84),Z6803,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z159,(R Z3996 u72 72),Z159,Z159⟩,⟨Z1134,(R (R Z5225 u15 15) u79 79),Z1134,Z1134⟩,⟨Z1860,(R Z6166 u64 64),Z1860,Z1860⟩,⟨Z2871,Z6979,Z2871,Z2871⟩⟩,⟨⟨(R u16 Z370 16),Z4330,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1304,Z5427,Z1304,Z1304⟩,⟨(R Z2238 u108 108),Z6416,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u60 Z3067 60),Z7170,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),(R Z4759 u72 72),(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨(R u84 Z1447 84),Z5645,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u49 Z2491 49),Z6586,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3351,(R Z7587 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3794,Z7784,(R u65 Z31 65)⟩,⟨(R u84 Z1021 84),(R (R Z4932 u15 15) u79 79),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6030,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2750,(R Z6828 u64 64),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z195 1),Z4070,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1167,(R (R Z5249 u15 15) u79 79),Z1167,Z1167⟩,⟨(R u104 Z1962 104),Z6218,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u113 Z2927 113),Z7028,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z481,Z4386,Z481,Z481⟩,⟨Z1349,Z5460,Z1349,Z1349⟩,⟨(R u60 (R u44 Z2262 44) 60),Z6458,(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,⟨Z3183,Z7320,Z3183,Z3183⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4799 u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1489 93),Z5712,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2521 113),(R Z6672 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3470,Z7638,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3829,(R Z7847 u64 64),(R u65 Z65 65)⟩,⟨(R u84 Z1037 84),(R (R Z5062 u15 15) u79 79),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1765,Z6081,Z1765,Z1765⟩,⟨Z2783,Z6852,Z2783,Z2783⟩⟩,⟨⟨Z282,Z4174,Z282,Z282⟩,⟨Z1204,(R (R Z5271 u15 15) u79 79),Z1204,Z1204⟩,⟨(R u103 Z2022 103),Z6280,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2990,Z7096,Z2990,Z2990⟩⟩,⟨⟨Z536,Z4512,Z536,Z536⟩,⟨Z1383,(R Z5514 u106 106),Z1383,Z1383⟩,⟨(R u109 Z2323 109),Z6498,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3245,Z7506,Z3245,Z3245⟩⟩,⟨⟨(R u16 Z791 16),(R Z4821 u72 72),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u29 Z1506 29),Z5748,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2554 113),Z6704,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3530,Z7658,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3878,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1098,(R Z5150 u106 106),Z1098,Z1098⟩,⟨Z1822,Z6120,Z1822,Z1822⟩,⟨(R u103 Z2830 103),Z6896,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),(R (R (R Z4228 u15 15) u79 79) u106 106),(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨Z1231,(R (R Z5298 u15 15) u79 79),Z1231,Z1231⟩,⟨(R u44 Z2151 44),Z6382,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3042,Z7126,Z3042,Z3042⟩⟩,⟨⟨(R u16 Z566 16),(R Z4656 u106 106),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1411,Z5593,Z1411,Z1411⟩,⟨(R u109 Z2364 109),Z6546,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3311 u124 124),Z7534,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨Z900,(R Z4849 u72 72),Z900,Z900⟩,⟨(R u29 Z1554 29),(R Z5848 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2602 113),Z6739,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3591,Z7691,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,(R Z7740 u64 64),(R u65 Z19 65)⟩,⟨(R u84 Z969 84),(R Z4890 u72 72),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1647,Z6006,Z1647,Z1647⟩,⟨(R u84 Z2673 84),Z6808,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R Z165 u20 20),(R Z4008 u72 72),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1142,(R (R Z5230 u15 15) u79 79),Z1142,Z1142⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6182,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2877,Z6983,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z440 65),(R Z4342 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1315,(R Z5436 u106 106),Z1315,Z1315⟩,⟨(R u44 Z2243 44),Z6432,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7210,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z594,(R (R (R Z4770 u15 15) u72 72) u79 79),Z594,Z594⟩,⟨(R u84 Z1456 84),(R Z5656 u106 106),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u113 Z2508 113),Z6594,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3359,Z7599,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3810,(R Z7790 u64 64),(R u1 Z37 1)⟩,⟨(R u84 Z1025 84),Z4961,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1725,Z6048,Z1725,Z1725⟩,⟨Z2768,Z6835,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4122 u15 15) u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1186,(R (R Z5254 u15 15) u79 79),Z1186,Z1186⟩,⟨Z1968,Z6242,Z1968,Z1968⟩,⟨(R u113 Z2939 113),Z7034,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z496,Z4408,Z496,Z496⟩,⟨Z1356,Z5467,Z1356,Z1356⟩,⟨(R u45 Z2301 45),Z6474,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3206,Z7341,Z3206,Z3206⟩⟩,⟨⟨(R u16 Z682 16),(R Z4804 u72 72),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1493 93),(R Z5718 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2525 49),Z6680,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3491,(R Z7642 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3858,(R Z7851 u64 64),(R u65 Z69 65)⟩,⟨(R u84 Z1041 84),(R (R Z5067 u15 15) u79 79),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1789,Z6088,Z1789,Z1789⟩,⟨Z2787,Z6871,Z2787,Z2787⟩⟩,⟨⟨Z292,(R (R Z4198 u15 15) u79 79),Z292,Z292⟩,⟨Z1211,(R (R Z5276 u15 15) u79 79),Z1211,Z1211⟩,⟨(R u104 (R u103 Z2059 103) 104),(R Z6292 u64 64),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨(R (R Z2996 u106 106) u124 124),Z7107,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z546,(R Z4528 u106 106),Z546,Z546⟩,⟨Z1395,Z5527,Z1395,Z1395⟩,⟨(R u109 Z2328 109),Z6514,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3261,Z7510,Z3261,Z3261⟩⟩,⟨⟨(R u16 Z795 16),(R Z4828 u72 72),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u29 Z1510 29),(R Z5772 u106 106),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2558 113),(R Z6712 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3545,Z7675,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1109,(R (R Z5209 u15 15) u79 79),Z1109,Z1109⟩,⟨(R u44 Z1832 44),Z6132,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2840,Z6914,Z2840,Z2840⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4235 u15 15) u79 79),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u84 Z1238 84),(R (R Z5303 u15 15) u79 79),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u44 Z2197 44),Z6390,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z3047 u124 124),Z7133,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u16 Z571 16),Z4714,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1416,Z5602,Z1416,Z1416⟩,⟨(R u45 Z2394 45),Z6554,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3316 u124 124),Z7558,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R Z907 u20 20),(R Z4855 u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1566 29),Z5954,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2612 113),(R Z6747 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3614,(R Z7696 u64 64),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3726,Z7759,(R u65 Z23 65)⟩,⟨Z980,(R Z4900 u72 72),Z980,Z980⟩,⟨(R Z1655 u80 80),Z6014,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2705,Z6818,Z2705,Z2705⟩⟩,⟨⟨Z176,(R Z4034 u72 72),Z176,Z176⟩,⟨Z1146,(R (R Z5237 u15 15) u79 79),Z1146,Z1146⟩,⟨Z1924,Z6192,Z1924,Z1924⟩,⟨(R u104 Z2882 104),(R Z6991 u64 64),(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨Z459,Z4356,Z459,Z459⟩,⟨Z1327,Z5442,Z1327,Z1327⟩,⟨(R u60 (R u44 Z2252 44) 60),Z6440,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7243,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R (R Z4774 u15 15) u72 72) u79 79),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1477 29),Z5671,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2512 113),Z6654,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3382,Z7625,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3818,Z7834,(R u1 Z41 1)⟩,⟨(R u84 Z1029 84),Z4981,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1736,Z6058,Z1736,Z1736⟩,⟨Z2774,Z6842,Z2774,Z2774⟩⟩,⟨⟨Z261,Z4134,Z261,Z261⟩,⟨Z1195,(R (R Z5259 u15 15) u79 79),Z1195,Z1195⟩,⟨(R u104 (R u103 Z2006 103) 104),Z6252,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R u60 Z2950 60),Z7057,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z507 u106 106),Z4450,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1360,Z5476,Z1360,Z1360⟩,⟨(R u109 Z2314 109),Z6484,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3211,(R Z7394 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R Z718 u80 80),(R Z4811 u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1497 93),Z5723,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2530 49),Z6684,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3498,Z7648,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3864,Z88,Z88⟩,⟨(R u93 Z1070 93),(R (R Z5072 u15 15) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1799,Z6096,Z1799,Z1799⟩,⟨(R u103 Z2816 103),Z6878,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4212 u15 15) u79 79),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1221,(R (R Z5281 u15 15) u79 79),Z1221,Z1221⟩,⟨(R u104 Z2067 104),Z6358,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u60 Z3003 60),Z7115,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z558,Z4570,Z558,Z558⟩,⟨Z1402,Z5536,Z1402,Z1402⟩,⟨(R u45 Z2334 45),Z6522,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3294,Z7520,Z3294,Z3294⟩⟩,⟨⟨(R u16 (R Z800 u15 15) 16),(R Z4834 u72 72),(R u16 (R Z800 u15 15) 16),(R u16 (R Z800 u15 15) 16)⟩,⟨(R u93 Z1530 93),Z5782,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2578 49),Z6726,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3563,Z7680,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3974 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1117,(R (R (R Z5215 u15 15) u79 79) u106 106),Z1117,Z1117⟩,⟨(R u104 Z1845 104),Z6148,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2853,Z6956,Z2853,Z2853⟩⟩,⟨⟨(R u16 Z355 16),(R (R Z4250 u15 15) u79 79),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R Z1251 u72 72),(R (R Z5309 u15 15) u79 79),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2229,(R Z6398 u64 64),Z2229,Z2229⟩,⟨Z3051,Z7142,Z3051,Z3051⟩⟩,⟨⟨(R u44 Z575 44),(R Z4739 u72 72),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u60 Z1426 60),(R Z5610 u106 106),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6562,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3320,(R Z7565 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4861 u72 72) u106 106),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1583 93),Z5974,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2616 113),Z6766,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3619,Z7721,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3767,(R Z7765 u64 64),(R u65 Z27 65)⟩,⟨(R u84 Z1017 84),(R (R Z4926 u15 15) u79 79),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6022,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2731,Z6824,Z2731,Z2731⟩⟩,⟨⟨(R u84 Z183 84),Z4050,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1154,(R (R Z5243 u15 15) u79 79),Z1154,Z1154⟩,⟨(R Z1950 u40 40),Z6200,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u104 Z2886 104),Z7003,(R u104 Z2886 104),(R u104 Z2886 104)⟩⟩,⟨⟨Z471,Z4370,Z471,Z471⟩,⟨Z1336,Z5452,Z1336,Z1336⟩,⟨(R u60 (R u44 Z2256 44) 60),Z6450,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨(R Z3179 u64 64),Z7285,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R (R Z4779 u15 15) u72 72) u79 79),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1485 93),Z5694,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2516 113),Z6662,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3451,(R Z7631 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3825,Z7843,(R u1 Z45 1)⟩,⟨(R u84 Z1033 84),Z5016,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R Z1760 u106 106),Z6066,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2778,Z6846,Z2778,Z2778⟩⟩,⟨⟨Z268,Z4150,Z268,Z268⟩,⟨Z1199,(R (R Z5264 u15 15) u79 79),Z1199,Z1199⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6260,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u60 Z2961 60),Z7084,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R Z511 u106 106),Z4474,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1370,(R Z5490 u106 106),Z1370,Z1370⟩,⟨(R u109 Z2319 109),(R Z6490 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3235 u64 64),(R Z7500 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z722,(R Z4815 u72 72),Z722,Z722⟩,⟨(R u29 Z1501 29),(R Z5737 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2550 113),Z6694,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3505,Z7654,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1083 93),Z5101,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1815,Z6108,Z1815,Z1815⟩,⟨Z2822,(R Z6883 u64 64),Z2822,Z2822⟩⟩,⟨⟨Z300,(R (R Z4216 u15 15) u79 79),Z300,Z300⟩,⟨(R Z1226 u20 20),(R (R (R Z5293 u15 15) u79 79) u106 106),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u109 Z2121 109),Z6366,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3018,Z7119,Z3018,Z3018⟩⟩,⟨⟨Z562,Z4586,Z562,Z562⟩,⟨Z1407,Z5573,Z1407,Z1407⟩,⟨(R u45 Z2339 45),(R Z6530 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3304,Z7527,Z3304,Z3304⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4840 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1534 93),(R Z5801 u106 106),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2588 49),Z6735,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3574,Z7685,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3990 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1124,(R (R Z5220 u15 15) u79 79),Z1124,Z1124⟩,⟨(R u104 Z1851 104),Z6158,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2866 u40 40) u64 64),Z6971,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u16 Z361 16),Z4319,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u93 Z1286 93),Z5420,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2233,Z6408,Z2233,Z2233⟩,⟨(R u60 (R u44 Z3060 44) 60),Z7164,(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨Z579,(R Z4753 u72 72),Z579,Z579⟩,⟨Z1440,Z5621,Z1440,Z1440⟩,⟨(R u104 Z2469 104),Z6578,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3333,Z7573,Z3333,Z3333⟩⟩,⟨⟨Z936,(R Z4871 u72 72),Z936,Z936⟩,⟨(R Z1604 u79 79),Z5982,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u60 Z2639 60),Z6795,(R u60 Z2639 60),(R u60 Z2639 60)⟩,⟨Z3635,Z7727,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,Z7735,(R u1 Z5 1)⟩,⟨(R Z960 u20 20),(R (R Z4885 u72 72) u106 106),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1639,Z5992,Z1639,Z1639⟩,⟨(R u84 Z2664 84),(R Z6805 u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R Z162 u20 20),(R Z3998 u72 72),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1135,(R (R Z5226 u15 15) u79 79),Z1135,Z1135⟩,⟨(R u104 Z1863 104),(R Z6168 u64 64),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u104 Z2872 104),Z6980,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨Z406,Z4332,Z406,Z406⟩,⟨Z1307,Z5432,Z1307,Z1307⟩,⟨(R Z2239 u108 108),Z6426,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u60 (R u44 Z3068 44) 60),(R Z7171 u64 64),(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),(R Z4763 u72 72),(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u84 Z1450 84),Z5648,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u49 Z2505 49),Z6588,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3352,Z7588,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,(R Z7786 u64 64),(R u65 Z34 65)⟩,⟨(R u84 Z1022 84),(R (R Z4933 u15 15) u79 79),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6034,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2754,Z6829,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z221 65),Z4082,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1170,(R (R (R Z5251 u15 15) u79 79) u106 106),Z1170,Z1170⟩,⟨(R u104 Z1963 104),Z6222,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u113 Z2928 113),Z7029,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z486,Z4388,Z486,Z486⟩,⟨Z1353,Z5462,Z1353,Z1353⟩,⟨(R u44 Z2264 44),Z6460,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3195,Z7323,Z3195,Z3195⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4800 u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1490 93),Z5713,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2522,Z6674,Z2522,Z2522⟩,⟨Z3471,Z7639,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,(R Z7848 u64 64),(R u65 Z66 65)⟩,⟨(R u84 Z1038 84),(R (R Z5063 u15 15) u79 79),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1786 u39 39),Z6082,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2784,Z6853,Z2784,Z2784⟩⟩,⟨⟨Z283,Z4182,Z283,Z283⟩,⟨Z1205,(R (R Z5272 u15 15) u79 79),Z1205,Z1205⟩,⟨(R u103 Z2029 103),Z6282,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R Z2993 u106 106) u124 124),Z7097,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R Z537 u15 15),Z4516,(R Z537 u15 15),(R Z537 u15 15)⟩,⟨Z1390,Z5521,Z1390,Z1390⟩,⟨(R u109 Z2324 109),Z6500,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3246,Z7507,Z3246,Z3246⟩⟩,⟨⟨(R u16 Z792 16),(R Z4822 u72 72),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u29 Z1507 29),Z5752,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2555 113),(R Z6706 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3531,(R Z7659 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3879,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1102,Z5160,Z1102,Z1102⟩,⟨(R u44 Z1826 44),Z6122,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u103 Z2832 103),Z6899,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4230 u15 15) u79 79),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u84 Z1232 84),(R (R Z5299 u15 15) u79 79),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u44 Z2152 44),Z6384,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3044,(R Z7127 u64 64),Z3044,Z3044⟩⟩,⟨⟨Z567,(R Z4666 u106 106),Z567,Z567⟩,⟨Z1412,Z5598,Z1412,Z1412⟩,⟨(R u109 Z2365 109),Z6548,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3312 u124 124),Z7536,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R Z904 u20 20),(R Z4850 u72 72),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1555 29),Z5856,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2603 113),Z6743,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3594,Z7693,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3672,Z7754,(R u65 Z20 65)⟩,⟨(R u84 Z970 84),(R Z4894 u72 72),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1650,Z6008,Z1650,Z1650⟩,⟨(R Z2675 u124 124),Z6809,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z166 u20 20),(R Z4010 u72 72),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1143,(R (R Z5231 u15 15) u79 79),Z1143,Z1143⟩,⟨(R u109 Z1906 109),Z6184,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u104 Z2878 104),Z6986,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R u65 Z441 65),Z4350,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1321,Z5438,Z1321,Z1321⟩,⟨(R u60 (R u44 Z2245 44) 60),Z6434,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7212,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z599,(R (R (R Z4771 u15 15) u72 72) u79 79),Z599,Z599⟩,⟨(R u29 Z1470 29),Z5658,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2509 113),Z6596,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3372,(R Z7604 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3811,(R Z7793 u64 64),(R u1 Z38 1)⟩,⟨(R u84 Z1026 84),Z4967,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1733,Z6050,Z1733,Z1733⟩,⟨Z2769,Z6836,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4124 u15 15) u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1187,(R (R Z5256 u15 15) u79 79),Z1187,Z1187⟩,⟨Z1969,Z6244,Z1969,Z1969⟩,⟨Z2942,(R Z7035 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z497,Z4422,Z497,Z497⟩,⟨Z1357,Z5468,Z1357,Z1357⟩,⟨(R u45 Z2303 45),Z6478,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3207,Z7367,Z3207,Z3207⟩⟩,⟨⟨Z696,(R (R Z4806 u72 72) u106 106),Z696,Z696⟩,⟨(R u93 Z1494 93),Z5719,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2526 49),Z6681,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3493,Z7643,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3859,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1042,(R (R Z5068 u15 15) u79 79),Z1042,Z1042⟩,⟨(R Z1791 u39 39),Z6090,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2796,Z6875,Z2796,Z2796⟩⟩,⟨⟨Z293,(R (R Z4202 u15 15) u79 79),Z293,Z293⟩,⟨Z1215,(R (R (R Z5278 u15 15) u79 79) u106 106),Z1215,Z1215⟩,⟨(R u104 (R u103 Z2061 103) 104),Z6350,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R Z2997 u106 106),Z7108,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z547,Z4536,Z547,Z547⟩,⟨Z1396,Z5528,Z1396,Z1396⟩,⟨(R u45 Z2330 45),Z6516,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3263,(R Z7511 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u16 Z796 16),(R Z4829 u72 72),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1527 93),(R Z5773 u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2574,Z6713,Z2574,Z2574⟩,⟨Z3546,Z7676,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1111,(R (R Z5211 u15 15) u79 79),Z1111,Z1111⟩,⟨(R u44 Z1833 44),Z6134,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2841,Z6947,Z2841,Z2841⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4236 u15 15) u79 79),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u84 Z1240 84),(R (R Z5305 u15 15) u79 79),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u44 Z2198 44),Z6392,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z3048 u124 124),Z7134,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),(R Z4733 u72 72),(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨(R u60 Z1417 60),Z5603,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2409 109),Z6556,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3317,Z7559,Z3317,Z3317⟩⟩,⟨⟨(R u84 Z920 84),(R Z4857 u72 72),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1568 29),Z5958,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2613 113),Z6753,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3615,Z7699,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,Z7760,(R u65 Z24 65)⟩,⟨Z981,(R (R Z4904 u15 15) u79 79),Z981,Z981⟩,⟨(R Z1656 u80 80),Z6016,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2708 113),Z6819,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u84 Z177 84),(R Z4036 u72 72),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1147,(R (R (R Z5240 u15 15) u79 79) u106 106),Z1147,Z1147⟩,⟨Z1943,Z6194,Z1943,Z1943⟩,⟨(R u104 Z2883 104),Z6992,(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨Z460,Z4362,Z460,Z460⟩,⟨Z1329,Z5443,Z1329,Z1329⟩,⟨(R u44 Z2253 44),Z6444,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7254,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R (R Z4775 u15 15) u72 72) u79 79),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1478 29),Z5678,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u113 Z2513 113),Z6656,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3385,(R Z7626 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3821,Z7835,(R u1 Z42 1)⟩,⟨(R u84 Z1030 84),Z4996,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1737,Z6060,Z1737,Z1737⟩,⟨Z2775,Z6843,Z2775,Z2775⟩⟩,⟨⟨Z262,Z4136,Z262,Z262⟩,⟨Z1196,(R (R (R Z5261 u15 15) u79 79) u106 106),Z1196,Z1196⟩,⟨(R u104 (R u103 Z2007 103) 104),Z6254,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z2952,Z7066,Z2952,Z2952⟩⟩,⟨⟨(R Z508 u106 106),Z4454,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1363,Z5479,Z1363,Z1363⟩,⟨(R u109 Z2316 109),Z6485,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3232 u64 64),Z7395,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4812 u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1498 93),(R Z5733 u106 106),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2531 49),(R Z6688 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3500,Z7649,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3866,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1076 93),Z5089,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1800,(R Z6098 u64 64),Z1800,Z1800⟩,⟨(R u103 Z2819 103),(R Z6880 u64 64),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4213 u15 15) u79 79),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1222 u20 20),(R (R Z5283 u15 15) u79 79),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u104 Z2070 104),Z6360,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u60 Z3005 60),Z7116,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R Z559 u79 79),Z4574,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1403,Z5537,Z1403,Z1403⟩,⟨(R u45 Z2335 45),Z6524,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3298,(R Z7521 u64 64),Z3298,Z3298⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4836 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1531 93),(R Z5796 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2579 49),Z6728,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3564,(R Z7681 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3978 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1118,(R (R Z5216 u15 15) u79 79),Z1118,Z1118⟩,⟨Z1847,Z6150,Z1847,Z1847⟩,⟨(R Z2862 u64 64),(R Z6958 u64 64),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z356,Z4314,Z356,Z356⟩,⟨Z1254,(R (R Z5312 u15 15) u79 79),Z1254,Z1254⟩,⟨Z2230,(R Z6400 u64 64),Z2230,Z2230⟩,⟨(R u60 Z3054 60),(R Z7144 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4745 u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u60 Z1429 60),Z5612,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2420 109),Z6564,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3321,Z7567,Z3321,Z3321⟩⟩,⟨⟨(R u84 Z924 84),(R Z4863 u72 72),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1590 93),Z5976,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2617 113),Z6769,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3620,Z7724,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3773,(R Z7767 u64 64),(R u65 Z28 65)⟩,⟨(R u84 Z1018 84),(R (R Z4927 u15 15) u79 79),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6024,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2734,Z6825,Z2734,Z2734⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z4054 u15 15) u79 79),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1155,(R (R Z5245 u15 15) u79 79),Z1155,Z1155⟩,⟨(R u104 Z1954 104),Z6210,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2893,Z7004,Z2893,Z2893⟩⟩,⟨⟨Z472,Z4374,Z472,Z472⟩,⟨Z1343,Z5455,Z1343,Z1343⟩,⟨(R u60 (R u44 Z2258 44) 60),Z6452,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,⟨(R Z3180 u64 64),Z7308,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z618,(R (R (R Z4780 u15 15) u72 72) u79 79),Z618,Z618⟩,⟨(R u93 Z1486 93),Z5697,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2517 113),Z6664,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3452,Z7633,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3826,Z7844,(R u65 Z62 65)⟩,⟨(R u84 Z1034 84),Z5019,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1761,Z6068,Z1761,Z1761⟩,⟨Z2780,(R Z6847 u64 64),Z2780,Z2780⟩⟩,⟨⟨Z269,Z4154,Z269,Z269⟩,⟨Z1200,(R (R Z5266 u15 15) u79 79),Z1200,Z1200⟩,⟨(R u104 (R u103 Z2012 103) 104),Z6270,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨(R u60 Z2962 60),Z7085,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z512,Z4476,Z512,Z512⟩,⟨Z1375,Z5499,Z1375,Z1375⟩,⟨(R u109 Z2320 109),(R Z6492 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3237,Z7501,Z3237,Z3237⟩⟩,⟨⟨(R u16 Z788 16),(R Z4816 u72 72),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u29 Z1502 29),Z5739,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2551 113),Z6696,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3506,Z7655,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3875,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1091,(R Z5108 u106 106),Z1091,Z1091⟩,⟨Z1818,Z6114,Z1818,Z1818⟩,⟨(R u103 Z2823 103),Z6890,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z303,(R (R Z4218 u15 15) u79 79),Z303,Z303⟩,⟨(R Z1227 u20 20),(R (R (R Z5294 u15 15) u79 79) u106 106),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u109 Z2122 109),Z6368,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3037,Z7122,Z3037,Z3037⟩⟩,⟨⟨(R Z563 u79 79),Z4588,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1408,Z5577,Z1408,Z1408⟩,⟨(R u109 Z2358 109),(R Z6532 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3305,Z7528,Z3305,Z3305⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4842 u72 72) u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1535 93),Z5807,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2589 49),Z6736,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3575,(R Z7686 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z139,(R Z3991 u72 72),Z139,Z139⟩,⟨Z1127,(R (R Z5221 u15 15) u79 79),Z1127,Z1127⟩,⟨Z1854,Z6160,Z1854,Z1854⟩,⟨Z2867,Z6973,Z2867,Z2867⟩⟩,⟨⟨(R u16 Z364 16),Z4322,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u93 Z1292 93),Z5422,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2235,Z6410,Z2235,Z2235⟩,⟨(R u60 Z3061 60),Z7165,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4754 u72 72),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1442,Z5623,Z1442,Z1442⟩,⟨(R u104 Z2475 104),Z6580,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3335,Z7575,Z3335,Z3335⟩⟩,⟨⟨Z953,(R Z4872 u72 72),Z953,Z953⟩,⟨Z1606,Z5984,Z1606,Z1606⟩,⟨(R u60 Z2645 60),Z6796,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3639,(R Z7729 u64 64),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3647,Z7736,(R u1 Z8 1)⟩,⟨(R u84 Z967 84),(R (R Z4887 u72 72) u106 106),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1641,Z5994,Z1641,Z1641⟩,⟨(R u84 Z2667 84),Z6806,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z163,(R Z4002 u72 72),Z163,Z163⟩,⟨Z1137,(R (R (R Z5228 u15 15) u79 79) u106 106),Z1137,Z1137⟩,⟨(R Z1868 u108 108),Z6170,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u104 Z2874 104),(R Z6981 u64 64),(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨(R u1 Z408 1),Z4334,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1309,Z5433,Z1309,Z1309⟩,⟨(R Z2240 u108 108),Z6428,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u60 (R u44 Z3072 44) 60),(R Z7172 u64 64),(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4767 u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1451,Z5652,Z1451,Z1451⟩,⟨(R u113 Z2506 113),Z6590,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3353,Z7592,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z35,Z3800,Z7788,Z35⟩,⟨(R u84 Z1023 84),Z4956,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1712,Z6038,Z1712,Z1712⟩,⟨Z2757,Z6830,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z226 65),Z4084,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1172,(R (R Z5252 u15 15) u79 79),Z1172,Z1172⟩,⟨(R u104 Z1965 104),Z6228,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u113 Z2933 113),(R Z7030 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z488,(R Z4394 u106 106),Z488,Z488⟩,⟨Z1354,Z5464,Z1354,Z1354⟩,⟨(R u45 Z2297 45),Z6470,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3196,Z7332,Z3196,Z3196⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4802 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1491 93),Z5715,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2523 49),Z6676,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3488,Z7640,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3832,Z7849,(R u65 Z67 65)⟩,⟨(R u84 Z1039 84),(R (R Z5064 u15 15) u79 79),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1787 u39 39),Z6084,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2785,Z6854,Z2785,Z2785⟩⟩,⟨⟨Z290,(R (R Z4194 u15 15) u79 79),Z290,Z290⟩,⟨Z1209,(R (R Z5273 u15 15) u79 79),Z1209,Z1209⟩,⟨(R u104 (R u103 Z2057 103) 104),Z6284,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R Z2994 u124 124),Z7105,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z541,Z4518,Z541,Z541⟩,⟨Z1393,Z5522,Z1393,Z1393⟩,⟨(R u109 Z2325 109),Z6510,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3258,Z7508,Z3258,Z3258⟩⟩,⟨⟨(R u16 Z793 16),(R Z4825 u72 72),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1508 29),Z5755,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2556 113),(R Z6708 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3536,Z7673,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1107,Z5164,Z1107,Z1107⟩,⟨(R u44 Z1827 44),Z6128,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u103 Z2833 103),Z6905,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R (R Z324 u15 15) u39 39),(R (R Z4233 u15 15) u79 79),(R (R Z324 u15 15) u39 39),(R (R Z324 u15 15) u39 39)⟩,⟨(R u84 Z1234 84),(R (R Z5301 u15 15) u79 79),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2156,Z6386,Z2156,Z2156⟩,⟨Z3045,Z7131,Z3045,Z3045⟩⟩,⟨⟨(R u44 Z569 44),(R Z4670 u106 106),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1413,Z5599,Z1413,Z1413⟩,⟨Z2382,Z6550,Z2382,Z2382⟩,⟨(R Z3313 u124 124),Z7537,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z4852 u72 72) u106 106),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1557 29),Z5864,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2604 113),Z6744,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3596,Z7694,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,Z7756,(R u65 Z21 65)⟩,⟨(R u84 Z972 84),(R Z4896 u72 72),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1653 u80 80),Z6010,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2681,Z6814,Z2681,Z2681⟩⟩,⟨⟨(R Z167 u20 20),(R Z4012 u72 72),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1144,(R (R Z5233 u15 15) u79 79),Z1144,Z1144⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6186,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u104 Z2880 104),Z6987,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨(R u65 Z446 65),Z4352,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1322,Z5439,Z1322,Z1322⟩,⟨(R u60 (R u44 Z2248 44) 60),Z6436,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7233,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z605,(R (R (R Z4772 u15 15) u72 72) u79 79),Z605,Z605⟩,⟨(R u29 Z1473 29),Z5666,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2510 113),(R Z6598 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3373,Z7623,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3813,Z7794,(R u1 Z39 1)⟩,⟨(R u84 Z1027 84),Z4968,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1734,Z6052,Z1734,Z1734⟩,⟨Z2770,(R Z6838 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z244,Z4130,Z244,Z244⟩,⟨Z1192,(R (R Z5257 u15 15) u79 79),Z1192,Z1192⟩,⟨Z1975,Z6246,Z1975,Z1975⟩,⟨Z2946,Z7050,Z2946,Z2946⟩⟩,⟨⟨Z502,Z4426,Z502,Z502⟩,⟨Z1358,Z5469,Z1358,Z1358⟩,⟨(R u45 Z2305 45),Z6480,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3208,(R Z7369 u64 64),Z3208,Z3208⟩⟩,⟨⟨Z714,(R Z4808 u72 72),Z714,Z714⟩,⟨(R u93 Z1495 93),Z5720,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2528 49),Z6682,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3495,Z7646,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1044 29),(R (R Z5069 u15 15) u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1796 103),Z6092,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2805,Z6876,Z2805,Z2805⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4206 u15 15) u79 79),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1216,(R (R Z5279 u15 15) u79 79),Z1216,Z1216⟩,⟨(R u104 (R u103 Z2062 103) 104),Z6352,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R (R Z2998 u106 106) u124 124),Z7112,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z548,Z4538,Z548,Z548⟩,⟨Z1400,Z5531,Z1400,Z1400⟩,⟨(R u45 Z2331 45),Z6518,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3292,Z7517,Z3292,Z3292⟩⟩,⟨⟨(R u16 Z797 16),(R (R Z4831 u72 72) u106 106),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1528 93),Z5775,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2575,Z6719,Z2575,Z2575⟩,⟨Z3547,Z7678,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3884,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1114,(R (R Z5212 u15 15) u79 79),Z1114,Z1114⟩,⟨Z1834,Z6136,Z1834,Z1834⟩,⟨Z2844,Z6948,Z2844,Z2844⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z4238 u15 15) u79 79),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1242,(R (R Z5306 u15 15) u79 79),Z1242,Z1242⟩,⟨(R u44 Z2199 44),Z6394,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R Z3049 u124 124),(R Z7136 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z573,(R (R (R Z4734 u15 15) u72 72) u79 79),Z573,Z573⟩,⟨(R u60 Z1420 60),Z5604,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6558,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3318,(R Z7560 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u84 Z921 84),(R Z4858 u72 72),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1580 93),Z5962,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2614 113),Z6754,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3616,(R Z7704 u64 64),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,Z7761,(R u65 Z25 65)⟩,⟨Z988,(R (R Z4922 u15 15) u79 79),Z988,Z988⟩,⟨(R Z1657 u80 80),Z6018,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2714 113),Z6820,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4042 u72 72),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1148,(R (R Z5241 u15 15) u79 79),Z1148,Z1148⟩,⟨(R Z1947 u40 40),Z6196,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2884,Z6995,Z2884,Z2884⟩⟩,⟨⟨Z465,Z4364,Z465,Z465⟩,⟨Z1330,Z5445,Z1330,Z1330⟩,⟨(R u60 (R u44 Z2254 44) 60),(R Z6446 u64 64),(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7259,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z615 u108 108),(R (R (R (R Z4777 u15 15) u72 72) u79 79) u106 106),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1483 29),(R Z5689 u106 106),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2514 113),Z6658,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3417,(R Z7629 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,Z7840,(R u1 Z43 1)⟩,⟨(R u84 Z1031 84),Z5012,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1754,Z6062,Z1754,Z1754⟩,⟨Z2776,Z6844,Z2776,Z2776⟩⟩,⟨⟨Z263,Z4138,Z263,Z263⟩,⟨Z1197,(R (R Z5262 u15 15) u79 79),Z1197,Z1197⟩,⟨(R u104 (R u103 Z2008 103) 104),Z6256,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u60 Z2958 60),(R Z7067 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z509 u106 106),Z4462,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1368,Z5480,Z1368,Z1368⟩,⟨(R u109 Z2317 109),Z6486,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3233 u64 64),Z7489,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4813 u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1499 93),(R Z5734 u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2532 49),Z6690,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3501,Z7650,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3868,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1077 93),Z5092,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z1808 103),(R Z6100 u64 64),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2820,Z6881,Z2820,Z2820⟩⟩,⟨⟨Z298,(R (R Z4214 u15 15) u79 79),Z298,Z298⟩,⟨(R Z1223 u20 20),(R (R Z5284 u15 15) u79 79),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u104 Z2073 104),Z6362,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u60 Z3006 60),(R Z7117 u64 64),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R Z560 u79 79),Z4576,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1404,Z5538,Z1404,Z1404⟩,⟨(R u45 Z2336 45),Z6525,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3299,Z7522,Z3299,Z3299⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4837 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1532 93),(R Z5798 u106 106),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2586 49),Z6729,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3566,Z7683,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z3982 u15 15) u72 72) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1119,(R (R Z5217 u15 15) u79 79),Z1119,Z1119⟩,⟨Z1848,Z6154,Z1848,Z1848⟩,⟨(R (R Z2864 u40 40) u64 64),Z6966,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u16 Z358 16),Z4316,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u29 Z1255 29),Z5418,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2231,Z6402,Z2231,Z2231⟩,⟨(R u60 (R u44 Z3055 44) 60),Z7160,(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4746 u72 72),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u60 Z1432 60),Z5615,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6566 u64 64),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3328,Z7568,Z3328,Z3328⟩⟩,⟨⟨Z927,(R Z4864 u72 72),Z927,Z927⟩,⟨(R u93 Z1592 93),Z5978,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2626,Z6770,Z2626,Z2626⟩,⟨Z3632,Z7725,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3774,(R Z7768 u64 64),(R u65 Z29 65)⟩,⟨(R u84 Z1019 84),(R (R (R Z4930 u15 15) u79 79) u106 106),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6026 u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2748,Z6826,Z2748,Z2748⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z4056 u15 15) u79 79),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1158,(R (R Z5246 u15 15) u79 79),Z1158,Z1158⟩,⟨Z1957,Z6212,Z1957,Z1957⟩,⟨(R u49 Z2895 49),Z7024,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z475,Z4378,Z475,Z475⟩,⟨Z1347,(R Z5457 u106 106),Z1347,Z1347⟩,⟨(R u60 (R u44 Z2259 44) 60),Z6454,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨(R Z3181 u64 64),Z7311,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4782 u15 15) u72 72) u79 79),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1487 93),Z5701,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2518 113),Z6666,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3455,Z7634,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3827,(R Z7845 u64 64),(R u65 Z63 65)⟩,⟨(R u84 Z1035 84),(R Z5037 u106 106),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1762 u106 106),Z6078,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2781,Z6850,Z2781,Z2781⟩⟩,⟨⟨Z270,Z4156,Z270,Z270⟩,⟨Z1201,(R (R Z5268 u15 15) u79 79),Z1201,Z1201⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6272,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z2965,Z7092,Z2965,Z2965⟩⟩,⟨⟨Z522,(R Z4486 u106 106),Z522,Z522⟩,⟨Z1380,Z5501,Z1380,Z1380⟩,⟨(R u109 Z2321 109),Z6494,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3242,Z7502,Z3242,Z3242⟩⟩,⟨⟨(R u16 Z789 16),(R Z4817 u72 72),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1504 29),Z5743,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2552 113),(R Z6698 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3527,Z7656,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3876,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1095,Z5118,Z1095,Z1095⟩,⟨(R u44 Z1820 44),Z6116,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u103 Z2827 103),Z6891,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z306,(R (R (R Z4226 u15 15) u79 79) u106 106),Z306,Z306⟩,⟨(R u84 Z1228 84),(R (R (R Z5296 u15 15) u79 79) u106 106),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R Z2133 u106 106),Z6378,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3038,Z7124,Z3038,Z3038⟩⟩,⟨⟨(R Z564 u79 79),Z4606,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1409,Z5580,Z1409,Z1409⟩,⟨(R u109 Z2359 109),Z6534,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3306,(R Z7530 u64 64),Z3306,Z3306⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4845 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1536 93),Z5809,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2590 49),Z6737,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3585,(R Z7687 u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z141,(R Z3992 u72 72),Z141,Z141⟩,⟨Z1131,(R (R Z5223 u15 15) u79 79),Z1131,Z1131⟩,⟨(R u104 Z1856 104),Z6162,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2868,Z6976,Z2868,Z2868⟩⟩,⟨⟨Z365,Z4326,Z365,Z365⟩,⟨(R u93 Z1293 93),(R Z5424 u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2236 u108 108),Z6412,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u60 (R u44 Z3062 44) 60),(R Z7166 u64 64),(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4755 u72 72),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u84 Z1444 84),(R Z5633 u106 106),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6582,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3337,Z7576,Z3337,Z3337⟩⟩,⟨⟨(R Z957 u20 20),(R Z4874 u72 72),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u16 Z1620 16),Z5986,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R Z2651 u20 20),Z6797,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3641,Z7730,Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32739 ok32739)
