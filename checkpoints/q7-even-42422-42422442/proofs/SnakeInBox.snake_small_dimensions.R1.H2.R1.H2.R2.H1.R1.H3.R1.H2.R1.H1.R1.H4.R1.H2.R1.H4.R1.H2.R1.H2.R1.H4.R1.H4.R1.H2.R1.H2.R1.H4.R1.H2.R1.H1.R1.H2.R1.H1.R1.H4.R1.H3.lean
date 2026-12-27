import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s23044 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8855355988668131672116) (lf 57349) (lf 57349)) (node (lf 3691421747) (lf 1153003977374351372) (lf 3691421747) (lf 3691421747)) (node (lf 1108003719927611542) (lf 1153055657374416952) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 208915598835820)) (node (node (lf 13490004103) (lf 16913465468) (lf 13490004103) (lf 13490004103)) (node (lf 16711622837) (lf 8560172033800502018062) (lf 16711622837) (lf 16711622837)) (lf 7047274535) (lf 3195173)) (node (node (lf 14765490316) (lf 1130531060825522212) (lf 14765490316) (lf 14765490316)) (node (lf 117111747289221) (lf 8560181045397803286550) (lf 117111747289221) (lf 117111747289221)) (lf 139104127590605) (lf 3285391)) (node (node (lf 3154485291) (lf 138005084799064) (lf 3154485291) (lf 3154485291)) (node (lf 114912724082885) (lf 140748629147686) (lf 114912724082885) (lf 114912724082885)) (lf 13724936101521842143284) (lf 16912769148))) (node (node (node (lf 1597579) (lf 116560447045686) (lf 1597579) (lf 1597579)) (node (lf 64324987297813) (lf 747675606019375118) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810637) (lf 8560226107782356140102) (lf 1810637) (lf 1810637)) (lf 1153061709118619886)) (node (node (lf 81000834017446539126980612) (lf 1130534357481406472) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 2056363) (lf 1153051256509267982) (lf 2056363) (lf 2056363)) (lf 15503777959) (lf 3457327)) (node (node (lf 15369347237) (lf 1130538757541249062) (lf 15369347237) (lf 15369347237)) (node (lf 14430036103) (lf 7674674287159932289060) (lf 14430036103) (lf 14430036103)) (lf 16175194343) (lf 3473789)) (node (node (lf 11068532857727317475340) (lf 140754334679156) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040730827) (lf 936857585956028486) (lf 16040730827) (lf 16040730827)) (lf 9298276040563618513076) (lf 13690830864))) (node (node (node (lf 13221798021) (lf 16107044928) (lf 13221798021) (lf 13221798021)) (node (lf 65424767508519) (lf 7305649321597894688782) (lf 65424767508519) (lf 65424767508519)) (node (lf 1892547) (lf 1098992666073038928) (lf 1892547) (lf 1892547)) (lf 3187075)) (node (node (lf 44531361882121) (lf 137999715434516) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362592303) (lf 891820483057057812) (lf 4362592303) (lf 4362592303)) (lf 16712016101) (lf 3440961)) (node (node (lf 15503515783) (lf 138001058037816) (lf 15503515783) (lf 15503515783)) (node (lf 57730333745221) (lf 9076734923155465437220) (lf 57730333745221) (lf 57730333745221)) (lf 1657386792527921232) (lf 12080930868)) (node (node (lf 8707709974640019669132) (lf 828759097586679816) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388905489) (lf 134152230699096) (lf 44535388905489) (lf 44535388905489)) (lf 136905775440055) (lf 1117002670293975084))) (node (node (node (lf 13355786375) (lf 14362968140) (lf 13355786375) (lf 13355786375)) (node (lf 9076653869361651925158) (lf 882802293517877262) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6778560549) (lf 1153056760375722092) (lf 6778560549) (lf 6778560549)) (lf 3244301)) (node (node (lf 1252030384766599174) (lf 1130504671606538262) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 1614019) (lf 140753863868436) (lf 1614019) (lf 1614019)) (lf 68727060930637) (lf 3211609)) (node (node (lf 11879620745) (lf 1130517868967493702) (lf 11879620745) (lf 11879620745)) (node (lf 936859236700815496) (lf 1153029267886997542) (lf 936859236700815496) (lf 936859236700815496)) (lf 9445818464107210014928) (lf 136352864952392)) (node (node (lf 131403519221903) (lf 1153029265873731592) (lf 131403519221903) (lf 131403519221903)) (node (lf 48933972254741) (lf 8781541992974418231352) (lf 48933972254741) (lf 48933972254741)) (lf 136905775554745) (lf 131953073193006)))) (node (node (node (node (lf 548871) (lf 131953475846196) (lf 548871) (lf 548871)) (node (lf 12282388627) (lf 96766419206156) (lf 12282388627) (lf 12282388627)) (node (lf 189121973354568) (lf 8781541999571487998020) (lf 189121973354568) (lf 189121973354568)) (lf 1711436585663037500)) (node (node (lf 1138699) (lf 137997836255240) (lf 1138699) (lf 1138699)) (node (lf 516139) (lf 8560181040999756775438) (lf 516139) (lf 516139)) (lf 7986798663) (lf 3326245)) (node (node (lf 1351843) (lf 1130538757407031332) (lf 1351843) (lf 1351843)) (node (lf 8412670170696942895236) (lf 8560226081394077073430) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 8855504637150434525356) (lf 3195253)) (node (node (lf 11611234443) (lf 1130534363923857512) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323589) (lf 891813893100847160) (lf 130306155323589) (lf 130306155323589)) (lf 139104664576213) (lf 2080835))) (node (node (node (lf 1409359877) (lf 16644489270) (lf 1409359877) (lf 1409359877)) (node (lf 134702859460773) (lf 936826793187508238) (lf 134702859460773) (lf 134702859460773)) (node (lf 827459) (lf 1044943972181147718) (lf 827459) (lf 827459)) (lf 1148555360443678910)) (node (node (lf 11610988677) (lf 137998104690700) (lf 11610988677) (lf 11610988677)) (node (lf 8389140541) (lf 891802890870751252) (lf 8389140541) (lf 8389140541)) (lf 1621357445551800420) (lf 3424567)) (node (node (lf 8412526040113556504708) (lf 138001998282822) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964805) (lf 1153029267752779812) (lf 48933166964805) (lf 48933166964805)) (lf 16175194287) (lf 1335312)) (node (node (lf 95119232770189) (lf 1152999579059339272) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040730767) (lf 1071965574777389126) (lf 16040730767) (lf 16040730767)) (lf 9298276040562678857908) (lf 2031632))) (node (node (node (lf 1543577607) (lf 112163608428616) (lf 1543577607) (lf 1543577607)) (node (lf 93694038668630720082395158) (lf 6789149494732342476814) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1990819) (lf 9003056057440805912656) (lf 1990819) (lf 1990819)) (lf 3293443)) (node (node (lf 1225023080250834952) (lf 138001863180308) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 12819292335) (lf 1071965570347876372) (lf 12819292335) (lf 12819292335)) (lf 16175145161) (lf 3547567)) (node (node (lf 8486322024707295297670) (lf 1130537659237564472) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852041) (lf 1153052357497307172) (lf 48933703852041) (lf 48933703852041)) (lf 141303419363505) (lf 900819991971561526)) (node (node (lf 61026049810471) (lf 1062946278210371592) (lf 61026049810471) (lf 61026049810471)) (node (lf 16174948557) (lf 1108015262517346412) (lf 16174948557) (lf 16174948557)) (lf 135805995245751) (lf 131952938975276))) (node (node (node (lf 11208417415) (lf 17047322700) (lf 11208417415) (lf 11208417415)) (node (lf 9076653868811560468630) (lf 1044931880103510030) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15638241445) (lf 3457297)) (node (node (lf 14429642887) (lf 1130531059885998102) (lf 14429642887) (lf 14429642887)) (node (lf 1613893) (lf 7305658333195195957270) (lf 1613893) (lf 1613893)) (lf 139104396091627) (lf 3318163)) (node (node (lf 15637717129) (lf 1130534361642156102) (lf 15637717129) (lf 15637717129)) (node (lf 1679563) (lf 8707755006783841157158) (lf 1679563) (lf 1679563)) (lf 16577896691) (lf 13691805772)) (node (node (lf 131403384938639) (lf 1153030365385375752) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269653364932) (lf 8707800052675719594040) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 141303956283577) (lf 7379517383576880857140)))) (node (node (node (node (lf 1138821) (lf 9298239976024551850036) (lf 1138821) (lf 1138821)) (node (lf 1482805) (lf 8707745985290935238668) (lf 1482805) (lf 1482805)) (node (lf 1728715) (lf 8707800059272789360708) (lf 1728715) (lf 1728715)) (lf 9445872513900345131196)) (node (node (lf 13624254603) (lf 138000521560072) (lf 13624254603) (lf 13624254603)) (node (lf 1548467) (lf 1153030365788028942) (lf 1548467) (lf 1548467)) (lf 16577798375) (lf 3260711)) (node (node (lf 1351717) (lf 1130511269750145062) (lf 1351717) (lf 1351717)) (node (lf 12027736542807803314182) (lf 9076861016248450646038) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1957999) (lf 3277175)) (node (node (lf 8633859947400709554314) (lf 1130534364192292972) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306960629957) (lf 1098979475960266808) (lf 130306960629957) (lf 130306960629957)) (lf 139104933028021) (lf 11677319184))) (node (node (node (lf 2483200005) (lf 1135043457754038326) (lf 2483200005) (lf 2483200005)) (node (lf 1098979476296319140) (lf 6789077437138304417806) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 106994141370981130044981282) (lf 9076843028238220197958) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141304224751857)) (node (node (lf 1171471) (lf 137998238908430) (lf 1171471) (lf 1171471)) (node (lf 12685058221) (lf 936839987327189012) (lf 12685058221) (lf 12685058221)) (lf 1621357445551784008) (lf 3309881)) (node (node (lf 10846928735012479320070) (lf 138004548419692) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874311) (lf 8781541981979301953572) (lf 57729796874311) (lf 57729796874311)) (lf 16040911023) (lf 11543273516)) (node (node (lf 130304812916909) (lf 1153003977105915912) (lf 130304812916909) (lf 130304812916909)) (node (lf 16040648847) (lf 1044949474571255888) (lf 16040648847) (lf 16040648847)) (lf 1684411689229664310) (lf 7379508371979579588652))) (node (node (node (lf 2617368583) (lf 136353804779592) (lf 2617368583) (lf 2617368583)) (node (lf 135802102669479) (lf 747675609374965774) (lf 135802102669479) (lf 135802102669479)) (node (lf 7852597349) (lf 1153056758496673872) (lf 7852597349) (lf 7852597349)) (lf 3514795)) (node (node (lf 14161207443) (lf 138004279394324) (lf 14161207443) (lf 14161207443)) (node (lf 1441187619047702584) (lf 1044949469739221012) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16040960235) (lf 3342661)) (node (node (lf 15637733541) (lf 1130517868833275972) (lf 15637733541) (lf 15637733541)) (node (lf 128106595147973) (lf 936845490657034278) (lf 128106595147973) (lf 128106595147973)) (lf 132507057856689) (lf 136352529563702)) (node (node (lf 11142328850567594852366) (lf 9002839845076273135624) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14430150867) (lf 140753998577782) (lf 14430150867) (lf 14430150867)) (lf 9372063017957968363734) (lf 98967723868206))) (node (node (node (lf 1122313) (lf 17047388244) (lf 1122313) (lf 1122313)) (node (lf 171528109367348) (lf 1107982274886811662) (lf 171528109367348) (lf 171528109367348)) (lf 16443547845) (lf 3277077)) (node (node (lf 1237129) (lf 140754333909014) (lf 1237129) (lf 1237129)) (node (lf 97926681079912863791333380) (lf 936845489583292438) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 139104127639725) (lf 3309923)) (node (node (lf 15637880969) (lf 138002668650576) (lf 15637880969) (lf 15637880969)) (node (lf 1663115) (lf 1153030367398641702) (lf 1663115) (lf 1663115)) (lf 16577880243) (lf 1753155)) (node (node (lf 8781505959783715618958) (lf 1153035862943596552) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 135804116164807) (lf 1044936275599753272) (lf 135804116164807) (lf 135804116164807)) (lf 1121531563521933496) (lf 918833285130879028)))) (node (node (node (node (lf 1335431) (lf 109963377180726) (lf 1335431) (lf 1335431)) (node (lf 64324987412517) (lf 9076861010750892507148) (lf 64324987412517) (lf 64324987412517)) (node (lf 14832804045) (lf 140750642413636) (lf 14832804045) (lf 14832804045)) (lf 141304358953199)) (node (node (lf 1155085) (lf 1130517864806744072) (lf 1155085) (lf 1155085)) (node (lf 1564843) (lf 9076734911060837531662) (lf 1564843) (lf 1564843)) (lf 16040911047) (lf 3391789)) (node (node (lf 10773348927598900822020) (lf 1130531060959739942) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15503794375) (lf 1153012775078117412) (lf 15503794375) (lf 15503794375)) (lf 140203907735787) (lf 3219847)) (node (node (lf 33538124849165) (lf 1130537662861443182) (lf 33538124849165) (lf 33538124849165)) (node (lf 8117504253868195217548) (lf 936856486444400708) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139104664461525) (lf 109955995140112))) (node (node (node (lf 11074084997) (lf 1135019264605519936) (lf 11074084997) (lf 11074084997)) (node (lf 31339772796967) (lf 8781325797102559870990) (lf 31339772796967) (lf 31339772796967)) (node (lf 1876163) (lf 1153055658313941062) (lf 1876163) (lf 1876163)) (lf 141304291885296)) (node (node (lf 11745222791) (lf 1130511268139532302) (lf 11745222791) (lf 11745222791)) (node (lf 16980091053) (lf 17181310996) (lf 16980091053) (lf 16980091053)) (lf 16712016103) (lf 3522875)) (node (node (lf 11745419399) (lf 17181925552) (lf 11745419399) (lf 11745419399)) (node (lf 57729259986953) (lf 8560226089090658467876) (lf 57729259986953) (lf 57729259986953)) (lf 62129856946281) (lf 11677491246)) (node (node (lf 6936768500368374268044) (lf 1153011673687425032) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130855843971214) (lf 1107999869354557520) (lf 130855843971214) (lf 130855843971214)) (lf 140204444672231) (lf 9297969755648862617644))) (node (node (node (lf 4765048839) (lf 17047289928) (lf 4765048839) (lf 4765048839)) (node (lf 105015642742935) (lf 9002758783581515202574) (lf 105015642742935) (lf 105015642742935)) (node (lf 7315693637) (lf 9076861061328427384936) (lf 7315693637) (lf 7315693637)) (lf 3260681)) (node (node (lf 10182981059645083369476) (lf 138005219033108) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 175926223028280) (lf 140751447654420) (lf 175926223028280) (lf 175926223028280)) (lf 16040943787) (lf 3342663)) (node (node (lf 12416508041) (lf 1130534361507938372) (lf 12416508041) (lf 12416508041)) (node (lf 128106595147913) (lf 7674674288259443916838) (lf 128106595147913) (lf 128106595147913)) (lf 141303419314385) (lf 1597504)) (node (node (lf 105015240155303) (lf 882780299661443080) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430134419) (lf 9002893914660080746552) (lf 14430134419) (lf 14430134419)) (lf 9372063017957162926262) (lf 109962840309806))) (node (node (node (lf 1188989884648439812) (lf 2080982) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 16711622839) (lf 7674674275065304383502) (lf 16711622839) (lf 16711622839)) (lf 1892455) (lf 3359007)) (node (node (lf 12349259912) (lf 1130511269615927332) (lf 12349259912) (lf 12349259912)) (node (lf 125907840344261) (lf 1153022669743390742) (lf 125907840344261) (lf 125907840344261)) (lf 132507057823917) (lf 3260777)) (node (node (lf 1044936279761125512) (lf 140754334384208) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 59928551661581) (lf 8781587019075087368230) (lf 59928551661581) (lf 59928551661581)) (lf 68727329415221) (lf 16107724912)) (node (node (lf 16174686383) (lf 9003056017858387312648) (lf 16174686383) (lf 16174686383)) (node (lf 135254360342726) (lf 1153049060304551992) (lf 135254360342726) (lf 135254360342726)) (lf 2089211) (lf 109963242962996))))) (node (node (node (node (node (lf 155653) (lf 9298077846437966217268) (lf 155653) (lf 155653)) (node (lf 12282405043) (lf 7674584201973245181964) (lf 12282405043) (lf 12282405043)) (node (lf 189121973354568) (lf 7674737355146901635140) (lf 189121973354568) (lf 189121973354568)) (lf 1711436585663037500)) (node (node (lf 13490004103) (lf 2081016) (lf 13490004103) (lf 13490004103)) (node (lf 2039993) (lf 8781532962685419290638) (lf 2039993) (lf 2039993)) (lf 7986864231) (lf 3227941)) (node (node (lf 157234323701774) (lf 1130533259848810532) (lf 157234323701774) (lf 157234323701774)) (node (lf 8412670172896167502018) (lf 8707754997987748134934) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 139104127590573) (lf 3408241)) (node (node (lf 3154468875) (lf 138005219033176) (lf 3154468875) (lf 3154468875)) (node (lf 114912724082829) (lf 9076861025044543668262) (lf 114912724082829) (lf 114912724082829)) (lf 139104933028083) (lf 16912449603))) (node (node (node (lf 7158066364012550996100) (lf 14362787894) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 93091568025198314593337380) (lf 96766552866830) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 2072797) (lf 8781587036667273412678) (lf 2072797) (lf 2072797)) (lf 9445881521099734106302)) (node (node (lf 9887797121270128132100) (lf 1130537656016338952) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1126004373065187498) (lf 1153052356020912142) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 9076870068535266164902) (lf 3506479)) (node (node (lf 12148056197) (lf 140754334040102) (lf 12148056197) (lf 12148056197)) (node (lf 8486466154191170060422) (lf 1153022670682914852) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 132507192058031) (lf 3506557)) (node (node (lf 11068532865973856059404) (lf 140754334695542) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14027415695) (lf 108863463030854) (lf 14027415695) (lf 14027415695)) (lf 9298276040563618382004) (lf 14227767312))) (node (node (node (lf 882795696314450053) (lf 2031680) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 65424767508503) (lf 7674584203072756809742) (lf 65424767508503) (lf 65424767508503)) (node (lf 1892515) (lf 140751447720016) (lf 1892515) (lf 1892515)) (lf 3195139)) (node (node (lf 1224988445433233416) (lf 137999849668628) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 532543) (lf 936856480001851412) (lf 532543) (lf 532543)) (lf 15638241481) (lf 3473729)) (node (node (lf 100617059360903) (lf 1130531062167699512) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166948361) (lf 1153035864822644772) (lf 48933166948361) (lf 48933166948361)) (lf 141303419363561) (lf 12080144436)) (node (node (lf 8707709976289488437388) (lf 882802293115224072) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843418129) (lf 17181311064) (lf 62127843418129) (lf 62127843418129)) (lf 136905775308983) (lf 112161729380396))) (node (node (node (lf 10134610055) (lf 131955086458956) (lf 10134610055) (lf 10134610055)) (node (lf 9076653869361651925142) (lf 891809492772634638) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15906709733) (lf 3244303)) (node (node (lf 12282159251) (lf 1130511268676403222) (lf 12282159251) (lf 12282159251)) (node (lf 1630403) (lf 7305649325995941199894) (lf 1630403) (lf 1630403)) (lf 68727060930605) (lf 3277145)) (node (node (lf 15637815461) (lf 138001997561926) (lf 15637815461) (lf 15637815461)) (node (lf 1044945627757707400) (lf 7674737338654227218470) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 8892402629997261095088) (lf 1135017068199903304)) (node (node (lf 96218744414351) (lf 7674737322161552801800) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327403610133) (lf 9076689898154307928120) (lf 64327403610133) (lf 64327403610133)) (lf 141303956300009) (lf 16644423726)))) (node (node (node (node (lf 155659) (lf 16644472884) (lf 155659) (lf 155659)) (node (lf 16308953267) (lf 140749300662284) (lf 16308953267) (lf 16308953267)) (node (lf 1810643) (lf 1153030369411907652) (lf 1810643) (lf 1810643)) (lf 141304224719085)) (node (node (lf 1006739467) (lf 1130485978969063432) (lf 1006739467) (lf 1006739467)) (node (lf 417835) (lf 8707754993589701623822) (lf 417835) (lf 417835)) (lf 7986798631) (lf 3162407)) (node (node (lf 1368227) (lf 140754334023716) (lf 1368227) (lf 1368227)) (node (lf 8412670172895966150788) (lf 8781587010278994346006) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9298240007368015970476) (lf 3277173)) (node (node (lf 15772000427) (lf 1130537662458789992) (lf 15772000427) (lf 15772000427)) (node (lf 114912724033677) (lf 936849889374634040) (lf 114912724033677) (lf 114912724033677)) (lf 139104664576181) (lf 2080963))) (node (node (node (lf 2483101701) (lf 138550679928886) (lf 2483101701) (lf 2483101701)) (node (lf 846777897163571364) (lf 6051207674188580175886) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 827427) (lf 1071965570348023878) (lf 827427) (lf 827427)) (lf 141304359002361)) (node (node (lf 13758472325) (lf 1130494775330652172) (lf 13758472325) (lf 13758472325)) (node (lf 4094074925) (lf 936838887815544852) (lf 4094074925) (lf 4094074925)) (lf 13282160193960349040712) (lf 3178809)) (node (node (lf 1368103) (lf 138002669371472) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 7674737337554715590692) (lf 57729259987013) (lf 57729259987013)) (lf 17114718443) (lf 548880)) (node (node (lf 103915728511141) (lf 140746615324680) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040681671) (lf 1098987172541661254) (lf 16040681671) (lf 16040681671)) (lf 2023543) (lf 16912449552))) (node (node (node (lf 2617319431) (lf 9298077857433082495048) (lf 2617319431) (lf 2617319431)) (node (lf 93696104730989123407855654) (lf 7231871352502177021966) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8929278100447367282850) (lf 9076861048134287851600) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3318163)) (node (node (lf 1204243) (lf 138001997414420) (lf 1204243) (lf 1204243)) (node (lf 17114325175) (lf 1098987168514752532) (lf 17114325175) (lf 17114325175)) (lf 16712016073) (lf 3195205)) (node (node (lf 11879637157) (lf 1130538758749208632) (lf 11879637157) (lf 11879637157)) (node (lf 57729796874249) (lf 1153055656032239652) (lf 57729796874249) (lf 57729796874249)) (lf 132507191877809) (lf 117660831891510)) (node (node (lf 61027123585063) (lf 1098975075229401096) (lf 61027123585063) (lf 61027123585063)) (node (lf 16174948553) (lf 140753327489132) (lf 16174948553) (lf 16174948553)) (lf 140204310323415) (lf 16644407340))) (node (node (node (lf 13355901063) (lf 14363033684) (lf 13355901063) (lf 13355901063)) (node (lf 1515577) (lf 1062946278613024782) (lf 1515577) (lf 1515577)) (lf 16443613413) (lf 3490065)) (node (node (lf 14429905047) (lf 1130534358420930582) (lf 14429905047) (lf 14429905047)) (node (lf 46734412161093) (lf 7674593214670058078230) (lf 46734412161093) (lf 46734412161093)) (lf 132507057873101) (lf 3514795)) (node (node (lf 12416589961) (lf 1130537660177088582) (lf 12416589961) (lf 12416589961)) (node (lf 15772262603) (lf 8781541983078813581350) (lf 15772262603) (lf 15772262603)) (lf 16443662547) (lf 14228414548)) (node (node (lf 8781505959783715651750) (lf 936823495189987336) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 120960574963908) (lf 8781587028970692018232) (lf 120960574963908) (lf 120960574963908)) (lf 136905641238713) (lf 963870387895451700)))) (node (node (node (node (lf 1204357) (lf 12214337590) (lf 1204357) (lf 1204357)) (node (lf 31339638579237) (lf 1153030365653811212) (lf 31339638579237) (lf 31339638579237)) (node (lf 2056403) (lf 9002947964452679057476) (lf 2056403) (lf 2056403)) (lf 9445872513900345000124)) (node (node (lf 11476787339) (lf 1130504670667014152) (lf 11476787339) (lf 11476787339)) (node (lf 1548459) (lf 936826793724870670) (lf 1548459) (lf 1548459)) (lf 15638257863) (lf 3309863)) (node (node (lf 10773132750418740527108) (lf 1130512369261789222) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12027736542807803314182) (lf 1153055655092715542) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 13503521126143666995246) (lf 3342711)) (node (node (lf 1417261) (lf 1130537662727225452) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 1107986675215024184) (lf 121509793800333) (lf 121509793800333)) (lf 136905641205973) (lf 12080021520))) (node (node (node (lf 4630683653) (lf 13422362688) (lf 4630683653) (lf 4630683653)) (node (lf 1098981675319574692) (lf 7305586271203111387150) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1892581) (lf 1153049061244076102) (lf 1892581) (lf 1892581)) (lf 1157564759124410608)) (node (node (lf 3154255887) (lf 1130493675953225742) (lf 3154255887) (lf 3154255887)) (node (lf 1548469) (lf 101166881374228) (lf 1548469) (lf 1548469)) (lf 136905372803303) (lf 3359035)) (node (node (lf 10847144907794593103878) (lf 138004682637422) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453641) (lf 9076689887159191650340) (lf 44535120453641) (lf 44535120453641)) (lf 17114718383) (lf 13087637548)) (node (node (lf 130304007577741) (lf 7231862342004387381256) (lf 130304007577741) (lf 130304007577741)) (node (lf 130855844004038) (lf 1062963873080770640) (lf 130855844004038) (lf 130855844004038)) (lf 140204444672243) (lf 7527082324569524437036))) (node (node (node (lf 4764852231) (lf 1135024767264325704) (lf 4764852231) (lf 4764852231)) (node (lf 100617327796375) (lf 8560036925811680657422) (lf 100617327796375) (lf 100617327796375)) (node (lf 7047258181) (lf 1099005860212703320) (lf 7047258181) (lf 7047258181)) (lf 3547567)) (node (node (lf 115460667523219) (lf 138004547862548) (lf 115460667523219) (lf 115460667523219)) (node (lf 1441187619047702584) (lf 1062963868517138452) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15906726091) (lf 3162439)) (node (node (lf 12416589991) (lf 138001863344196) (lf 12416589991) (lf 12416589991)) (node (lf 110514274869385) (lf 1107982276497424422) (lf 110514274869385) (lf 110514274869385)) (lf 141303419347153) (lf 524323)) (node (node (lf 11142328850567594819598) (lf 1153022668803866632) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16309199059) (lf 7305793459875714990136) (lf 16309199059) (lf 16309199059)) (lf 9372063017957968363702) (lf 963870387492798510))) (node (node (node (lf 40133315338247) (lf 16107880560) (lf 40133315338247) (lf 40133315338247)) (node (lf 12416639157) (lf 140749300678670) (lf 12416639157) (lf 12416639157)) (lf 16443547813) (lf 3293461)) (node (node (lf 1515671) (lf 1130494776941264932) (lf 1515671) (lf 1515671)) (node (lf 97926681115941660810297348) (lf 1107982275423682582) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 130307900154029) (lf 3342691)) (node (node (lf 828759099600830600) (lf 1130531063778312272) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1679437) (lf 936839987864404006) (lf 1679437) (lf 1679437)) (lf 16309182643) (lf 1753283)) (node (node (lf 8781505959233624260750) (lf 1044909887320686600) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 118211661586583) (lf 1098979471933505592) (lf 118211661586583) (lf 118211661586583)) (lf 1153058410315186360) (lf 12080119860)))) (node (node (node (node (lf 1597575) (lf 1117002670965063734) (lf 1597575) (lf 1597575)) (node (lf 31339638464533) (lf 1153051256375050252) (lf 31339638464533) (lf 31339638464533)) (node (lf 16980353237) (lf 9076861041537218084932) (lf 16980353237) (lf 16980353237)) (lf 141304358953151)) (node (node (lf 42332338626571) (lf 137997836812296) (lf 42332338626571) (lf 42332338626571)) (node (lf 2056383) (lf 140747018534926) (lf 2056383) (lf 2056383)) (lf 16040911015) (lf 3457325)) (node (node (lf 88255274414894044026257412) (lf 1130533259983028262) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127008023060679) (lf 891809494249029668) (lf 127008023060679) (lf 127008023060679)) (lf 16175194347) (lf 3375485)) (node (node (lf 59926403915789) (lf 1130538762373087342) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898132620) (lf 107763951403076) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104664461493) (lf 524304))) (node (node (node (lf 13221568645) (lf 14227767360) (lf 13221568645) (lf 13221568645)) (node (lf 31339772796951) (lf 1153003977508569102) (lf 31339772796951) (lf 31339772796951)) (node (lf 1876131) (lf 1044949469739286608) (lf 1876131) (lf 1876131)) (lf 141304291852528)) (node (node (lf 95667109314694) (lf 1130531059349127182) (lf 95667109314694) (lf 95667109314694)) (node (lf 2072765) (lf 936849882931986452) (lf 2072765) (lf 2072765)) (lf 15638257865) (lf 3350935)) (node (node (lf 15503581351) (lf 1130511270958104632) (lf 15503581351) (lf 15503581351)) (node (lf 48933703852101) (lf 8707800041680603316260) (lf 48933703852101) (lf 48933703852101)) (lf 62129856913489) (lf 13087653934)) (node (node (lf 8707709976289488486564) (lf 7231871349203642138632) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130855441318030) (lf 140751448440912) (lf 130855441318030) (lf 130855441318030)) (lf 140204444672215) (lf 1116992774689177644))) (node (node (node (lf 9597689991) (lf 1117024662405906504) (lf 9597689991) (lf 9597689991)) (node (lf 135802505322663) (lf 9076545759876487626766) (lf 135802505322663) (lf 135802505322663)) (node (lf 7315693605) (lf 1153055660595642472) (lf 7315693605) (lf 7315693605)) (lf 3293449)) (node (node (lf 1237015) (lf 17181925396) (lf 1237015) (lf 1237015)) (node (lf 175926223011896) (lf 17180590100) (lf 175926223011896) (lf 175926223011896)) (lf 9224444023324234301610) (lf 3391821)) (node (node (lf 15637880999) (lf 1130537660042870852) (lf 15637880999) (lf 15637880999)) (node (lf 128107132035269) (lf 1153022670817132582) (lf 128107132035269) (lf 128107132035269)) (lf 141303419314353) (lf 117661167542344)) (node (node (lf 97318524477583) (lf 8560172030501967134728) (lf 97318524477583) (lf 97318524477583)) (node (lf 8929188018558074372242) (lf 1153029269094957112) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 9372058511608756486326) (lf 112161863598126))) (node (node (node (lf 1188989885118226438) (lf 16644964464) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 16711622839) (lf 9076626824669780443150) (lf 16711622839) (lf 16711622839)) (lf 7449944167) (lf 3408159)) (node (node (lf 1548429) (lf 1130512369127571492) (lf 1548429) (lf 1548429)) (node (lf 112713432342661) (lf 7305793441184017317910) (lf 112713432342661) (lf 112713432342661)) (lf 139104396091597) (lf 3309929)) (node (node (lf 1044936280432230536) (lf 138004279394392) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1495254455284244548) (lf 9002947947960004640806) (lf 1495254455284244548) (lf 1495254455284244548)) (lf 68727329169461) (lf 2031779)) (node (node (lf 16174686381) (lf 9076861008551869251592) (lf 16174686381) (lf 16174686381)) (node (lf 118211594469526) (lf 9076861034940148318264) (lf 118211594469526) (lf 118211594469526)) (lf 2056435) (lf 1117002670830846004))))) (node (node (node (node (node (lf 155655) (lf 116560312827956) (lf 155655) (lf 155655)) (node (lf 12148170899) (lf 1153011673955860492) (lf 12148170899) (lf 12148170899)) (node (lf 189121973354568) (lf 891820484265033796) (lf 189121973354568) (lf 189121973354568)) (lf 208915598835772)) (node (node (lf 1122437) (lf 17047715964) (lf 1122437) (lf 1122437)) (node (lf 516157) (lf 7674737325460087685134) (lf 516157) (lf 516157)) (lf 7449927751) (lf 3260709)) (node (node (lf 303139) (lf 1130534359360454692) (lf 303139) (lf 303139)) (node (lf 7822338331541218279556) (lf 8781541974282720559126) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 9298240007368016167116) (lf 3457393)) (node (node (lf 7181033515) (lf 17181925464) (lf 7181033515) (lf 7181033515)) (node (lf 112713566560397) (lf 1153055656166457382) (lf 112713566560397) (lf 112713566560397)) (lf 136905641320661) (lf 16913031292))) (node (node (node (lf 1089541) (lf 139652339515446) (lf 1089541) (lf 1089541)) (node (lf 134702322573477) (lf 882783596853755918) (lf 134702322573477) (lf 134702322573477)) (node (lf 843877) (lf 9076734941847163109446) (lf 843877) (lf 843877)) (lf 1153061709118619838)) (node (node (lf 11610988683) (lf 1130538755527983112) (lf 11610988683) (lf 11610988683)) (node (lf 4362575925) (lf 1153056754067488782) (lf 4362575925) (lf 4362575925)) (lf 1908841) (lf 3391797)) (node (node (lf 15369412773) (lf 138001058758712) (lf 15369412773) (lf 15369412773)) (node (lf 1646665) (lf 7305793448880598712356) (lf 1646665) (lf 1646665)) (lf 17114734831) (lf 3539325)) (node (node (lf 11068532865973856010252) (lf 1152998479547695112) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 16040730823) (lf 1044943977013116998) (lf 16040730823) (lf 16040730823)) (lf 9150688575524852891828) (lf 1753104))) (node (node (node (lf 1105927) (lf 16912449600) (lf 1105927) (lf 1105927)) (node (lf 30239992635415) (lf 1153011674090078222) (lf 30239992635415) (lf 30239992635415)) (node (lf 1990891) (lf 8707908152260916215888) (lf 1990891) (lf 1990891)) (lf 3219847)) (node (node (lf 1225023080250851340) (lf 16845766676) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 4228309039) (lf 936857579513495572) (lf 4228309039) (lf 4228309039)) (lf 136905372803273) (lf 3506497)) (node (node (lf 127005875364007) (lf 1130533261190987832) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259970569) (lf 140748494929956) (lf 57729259970569) (lf 57729259970569)) (lf 132507192074417) (lf 136351522775092)) (node (node (lf 1433647) (lf 96766150770696) (lf 1433647) (lf 1433647)) (node (lf 62127843385361) (lf 1062977067220303976) (lf 62127843385361) (lf 62127843385361)) (lf 140204310421719) (lf 116559775957036))) (node (node (node (lf 11208351879) (lf 16644669516) (lf 11208351879) (lf 11208351879)) (node (lf 9076626847213796245654) (lf 936845489046421518) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16443580645) (lf 3375377)) (node (node (lf 14429642899) (lf 1130512368188047382) (lf 14429642899) (lf 14429642899)) (node (lf 1663171) (lf 7674584207470803320854) (lf 1663171) (lf 1663171)) (lf 62129722466349) (lf 3293529)) (node (node (lf 12416491657) (lf 1130531063107223622) (lf 12416491657) (lf 12416491657)) (node (lf 1044949476249747592) (lf 891803991590617126) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1990771) (lf 139651400097864)) (node (node (lf 131403384971407) (lf 891787498916200456) (lf 131403384971407) (lf 131403384971407)) (node (lf 134704470319301) (lf 1153030368606601272) (lf 134704470319301) (lf 134704470319301)) (lf 136905775456441) (lf 138550143057966)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138550545711156) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16308920467) (lf 9002839847275296391180) (lf 16308920467) (lf 16308920467)) (node (lf 1810635) (lf 936856480538820676) (lf 1810635) (lf 1810635)) (lf 139104664527037)) (node (node (lf 9597722763) (lf 1130493675550572552) (lf 9597722763) (lf 9597722763)) (node (lf 1414164371881738282) (lf 8781541969884674048014) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 6912794663) (lf 3211559)) (node (node (lf 1400995) (lf 138000521805862) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 1153035863883120662) (lf 1630279) (lf 1630279)) (lf 9298226494919463764140) (lf 3342709)) (node (node (lf 11745452171) (lf 1130538761970434152) (lf 11745452171) (lf 11745452171)) (node (lf 130306960662733) (lf 101166881636408) (lf 130306960662733) (lf 130306960662733)) (lf 139104933028069) (lf 17047683267))) (node (node (node (lf 4630585349) (lf 17047142454) (lf 4630585349) (lf 4630585349)) (node (lf 9002857885867424759972) (lf 6124994650483552600078) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 942183) (lf 140750776631366) (lf 942183) (lf 942183)) (lf 141304359002353)) (node (node (lf 13758734477) (lf 1130531059214909452) (lf 13758734477) (lf 13758734477)) (node (lf 8389107765) (lf 140748494503956) (lf 8389107765) (lf 8389107765)) (lf 1621353597059760200) (lf 3211577)) (node (node (lf 30239724199943) (lf 16845766744) (lf 30239724199943) (lf 30239724199943)) (node (lf 40136939708425) (lf 891802892078989348) (lf 40136939708425) (lf 40136939708425)) (lf 16040943791) (lf 783720904101576748)) (node (node (lf 97318390243469) (lf 6124994647185017716744) (lf 97318390243469) (lf 97318390243469)) (node (lf 13624729743) (lf 140750777352262) (lf 13624729743) (lf 13624729743)) (lf 205616661282918) (lf 2080784))) (node (node (node (lf 4764803079) (lf 116561655005256) (lf 4764803079) (lf 4764803079)) (node (lf 93696104730989123407855638) (lf 7305658328797149446158) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1876069) (lf 9076870055333542608976) (lf 1876069) (lf 1876069)) (lf 3350935)) (node (node (lf 1543675923) (lf 138002668584980) (lf 1543675923) (lf 1543675923)) (node (lf 17114325167) (lf 1107994367903711252) (lf 17114325167) (lf 17114325167)) (lf 9150666052579048063176) (lf 3260741)) (node (node (lf 12416508069) (lf 140754334187576) (lf 12416508069) (lf 12416508069)) (node (lf 57730333745161) (lf 828759099599945766) (lf 57730333745161) (lf 57730333745161)) (lf 141303419347177) (lf 12215148598)) (node (node (lf 61026049777679) (lf 140749300629512) (lf 61026049777679) (lf 61026049777679)) (node (lf 132505178579145) (lf 140753461706862) (lf 132505178579145) (lf 132505178579145)) (lf 140204310323383) (lf 138550008840236))) (node (node (node (lf 13356032135) (lf 131955623329876) (lf 13356032135) (lf 13356032135)) (node (lf 35737953558581) (lf 1071953477867782158) (lf 35737953558581) (lf 35737953558581)) (lf 15906676933) (lf 3178773)) (node (node (lf 118209782145171) (lf 1130537656955863062) (lf 118209782145171) (lf 118209782145171)) (node (lf 97926681115943860034904130) (lf 828759098526203926) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 132507057873069) (lf 3162467)) (node (node (lf 15637881009) (lf 1130538759688732742) (lf 15637881009) (lf 15637881009)) (node (lf 13758980235) (lf 9002902911963730853926) (lf 13758980235) (lf 13758980235)) (lf 16443662515) (lf 14227767363)) (node (node (lf 8781442908838841073806) (lf 8560226073697495678984) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 134155184283858) (lf 9002947957855609290808) (lf 134155184283858) (lf 134155184283858)) (lf 141303956185273) (lf 100067638165556)))) (node (node (node (node (lf 1335429) (lf 7822320307239519846454) (lf 1335429) (lf 1335429)) (node (lf 31339638579221) (lf 140746884317196) (lf 31339638579221) (lf 31339638579221)) (node (lf 2056395) (lf 1153035866970128452) (lf 2056395) (lf 2056395)) (lf 9445872513899808129212)) (node (node (lf 13624270987) (lf 1130511267736879112) (lf 13624270987) (lf 13624270987)) (node (lf 2056381) (lf 8560226076996030562318) (lf 2056381) (lf 2056381)) (lf 15638257831) (lf 3326247)) (node (node (lf 10773348927599370608674) (lf 1130517866820010022) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1468229558381068294) (lf 7305658340891777351716) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 13503521126143666995246) (lf 3449251)) (node (node (lf 24741897609229) (lf 1130538762238869612) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886822541) (lf 140749837828152) (lf 130305886822541) (lf 130305886822541)) (lf 136905641205941) (lf 12214255632))) (node (node (node (lf 4630814725) (lf 954875276826345536) (lf 4630814725) (lf 4630814725)) (node (lf 1098981675520925860) (lf 7674521152677973508110) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1925349) (lf 9076861042636729712710) (lf 1925349) (lf 1925349)) (lf 1157564759124410608)) (node (node (lf 9961448974183116652550) (lf 1130494775464869902) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16980091061) (lf 108863462883348) (lf 16980091061) (lf 16980091061)) (lf 132506789404873) (lf 3391803)) (node (node (lf 10847144912192639614982) (lf 138005085290612) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57730333745223) (lf 1153030367264423972) (lf 57730333745223) (lf 57730333745223)) (lf 9372026984762366017710) (lf 819750800632234030)) (node (node (lf 130304812884133) (lf 7305649318299359805448) (lf 130304812884133) (lf 130304812884133)) (node (lf 114362766901390) (lf 1071971072335528016) (lf 114362766901390) (lf 114362766901390)) (lf 136905775538391) (lf 98967589650476))) (node (node (node (lf 2617434119) (lf 16644636744) (lf 2617434119) (lf 2617434119)) (node (lf 135801968418983) (lf 8707610878401625505806) (lf 135801968418983) (lf 135801968418983)) (node (lf 7047258149) (lf 1108015258624950360) (lf 7047258149) (lf 7047258149)) (lf 3178761)) (node (node (lf 1243022085866012676) (lf 138004682096660) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1441187619047702584) (lf 1071971067906097172) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15906726059) (lf 3260743)) (node (node (lf 11879637129) (lf 1130531062973005892) (lf 11879637129) (lf 11879637129)) (node (lf 128107132035271) (lf 140749300875302) (lf 128107132035271) (lf 128107132035271)) (lf 141303419347121) (lf 1335360)) (node (node (lf 97318524510375) (lf 7305793433487435923464) (lf 97318524510375) (lf 97318524510375)) (node (lf 14295916691) (lf 7674728341350577111096) (lf 14295916691) (lf 14295916691)) (lf 9372063017957968232630) (lf 100067235512366))) (node (node (node (lf 1188959098322862084) (lf 2031830) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 136901614297269) (lf 7231952417295469838350) (lf 136901614297269) (lf 136901614297269)) (lf 15369543845) (lf 3162391)) (node (node (lf 12416376969) (lf 138000521789476) (lf 12416376969) (lf 12416376969)) (node (lf 97926681115943859833552900) (lf 140749300744214) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 139104396091621) (lf 3178857)) (node (node (lf 1044936280432230564) (lf 1130533262801600592) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 59928820162629) (lf 8560226090190170095654) (lf 59928820162629) (lf 59928820162629)) (lf 9224480056519836713138) (lf 16107462768)) (node (node (lf 11879702701) (lf 1098953083654438920) (lf 11879702701) (lf 11879702701)) (node (lf 135804116164759) (lf 140749837107256) (lf 135804116164759) (lf 135804116164759)) (lf 1153058410180968632) (lf 7822320306140008218676)))) (node (node (node (node (lf 1204363) (lf 1144024268729286710) (lf 1204363) (lf 1204363)) (node (lf 64325255864357) (lf 1153055654421626892) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810645) (lf 1153055658179723332) (lf 1810645) (lf 1810645)) (lf 141304358887615)) (node (node (lf 42334217707533) (lf 1130531058946473992) (lf 42334217707533) (lf 42334217707533)) (node (lf 1466539) (lf 1153049057485979662) (lf 1466539) (lf 1466539)) (lf 16577781959) (lf 3359023)) (node (node (lf 12148121765) (lf 1130534359494672422) (lf 12148121765) (lf 12148121765)) (node (lf 118210990497927) (lf 936845490522816548) (lf 118210990497927) (lf 118210990497927)) (lf 132507192090799) (lf 3391869)) (node (node (lf 11068316684945203691532) (lf 140754334629998) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8707854107422429315212) (lf 1044942877501489220) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104664330421) (lf 13422362640))) (node (node (node (lf 11074117765) (lf 1080980466318344256) (lf 11074117765) (lf 11074117765)) (node (lf 34638441930791) (lf 792723703900438542) (lf 34638441930791) (lf 34638441930791)) (node (lf 1925351) (lf 1062963868517204048) (lf 1925351) (lf 1925351)) (lf 141304157634800)) (node (node (lf 9346855575561) (lf 1130533258372415502) (lf 9346855575561) (lf 9346855575561)) (node (lf 1564735) (lf 1098979471933243412) (lf 1564735) (lf 1564735)) (lf 16175145189) (lf 3375425)) (node (node (lf 12282290311) (lf 1130512370469748792) (lf 12282290311) (lf 12282290311)) (node (lf 57729796874309) (lf 8781587017975575740452) (lf 57729796874309) (lf 57729796874309)) (lf 62129722695761) (lf 819754099167117364)) (node (node (lf 8707655931444491223180) (lf 7305658325498614562824) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1712209) (lf 127555160834136) (lf 1712209) (lf 1712209)) (lf 140204444672183) (lf 11543248940))) (node (node (node (lf 10134560903) (lf 9298239987019668127816) (lf 10134560903) (lf 10134560903)) (node (lf 135801968320663) (lf 1153012773601722382) (lf 135801968320663) (lf 135801968320663)) (node (lf 7852564549) (lf 9076870070726705397868) (lf 7852564549) (lf 7852564549)) (lf 3326217)) (node (node (lf 3691175955) (lf 1130494776001740822) (lf 3691175955) (lf 3691175955)) (node (lf 565315) (lf 1108015258624950292) (lf 565315) (lf 565315)) (lf 1941613) (lf 3457357)) (node (node (lf 15637733513) (lf 1130538759554515012) (lf 15637733513) (lf 15637733513)) (node (lf 114912455598217) (lf 7305793449980110340134) (lf 114912455598217) (lf 114912455598217)) (lf 132506789224625) (lf 13423370312)) (node (node (lf 131403519221927) (lf 9002893888271801679880) (lf 131403519221927) (lf 131403519221927)) (node (lf 1744981) (lf 7674737348549831868472) (lf 1744981) (lf 1744981)) (lf 141303956300021) (lf 116559910174766))) (node (node (node (lf 1188989885118226436) (lf 138554572243056) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1515701) (lf 1153022669206519822) (lf 1515701) (lf 1515701)) (lf 7986815079) (lf 3490079)) (node (node (lf 1810573) (lf 1130517866685792292) (lf 1810573) (lf 1810573)) (node (lf 125907571875973) (lf 1153029266813255702) (lf 125907571875973) (lf 125907571875973)) (lf 139104396091565) (lf 3342697)) (node (node (lf 1044936280432214152) (lf 138004547862616) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 12249124497688531337228) (lf 9076734924254977064998) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 13724936101522781667380) (lf 2031683)) (node (node (lf 131953275027628) (lf 1153051256106614792) (lf 131953275027628) (lf 131953275027628)) (node (lf 135254360342678) (lf 1153051259327840312) (lf 135254360342678) (lf 135254360342678)) (lf 2056427) (lf 1144024268595068980))))) (node (node (node (node (node (lf 286727) (lf 14362771508) (lf 286727) (lf 286727)) (node (lf 16308936883) (lf 1153012773467504652) (lf 16308936883) (lf 16308936883)) (node (lf 23086178376) (lf 8560181070686570725444) (lf 23086178376) (lf 23086178376)) (lf 208915598770236)) (node (node (lf 1646729) (lf 1130480481410842632) (lf 1646729) (lf 1646729)) (node (lf 499755) (lf 891790797451083790) (lf 499755) (lf 499755)) (lf 7449927719) (lf 3309861)) (node (node (lf 319523) (lf 1130537657895387172) (lf 319523) (lf 319523)) (node (lf 8412634141899923931268) (lf 1153030366324899862) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9298240007368016167084) (lf 3482023)) (node (node (lf 11745468587) (lf 1130533264412213352) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301381) (lf 882806693846089784) (lf 121510062301381) (lf 121510062301381)) (lf 136905641320629) (lf 2080931))) (node (node (node (lf 872488965) (lf 131953610063926) (lf 872488965) (lf 872488965)) (node (lf 134702591025317) (lf 891790796242714638) (lf 134702591025317) (lf 134702591025317)) (node (lf 942181) (lf 1153035867104346182) (lf 942181) (lf 942181)) (lf 1153061709118554302)) (node (node (lf 13758472331) (lf 140754333794312) (lf 13758472331) (lf 13758472331)) (node (lf 4362575917) (lf 936831191234035732) (lf 4362575917) (lf 4362575917)) (lf 13282160193960349040712) (lf 3359031)) (node (node (lf 125906229502117) (lf 138001864065092) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453701) (lf 7674728330355460833316) (lf 44535120453701) (lf 44535120453701)) (lf 140203907735727) (lf 3383707)) (node (node (lf 130304007577771) (lf 792711608869699592) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027382927) (lf 1062958375522631750) (lf 14027382927) (lf 14027382927)) (lf 9298262528114529304756) (lf 16107044880))) (node (node (node (lf 1006706695) (lf 2080832) (lf 1006706695) (lf 1006706695)) (node (lf 65424633159703) (lf 792724803412082702) (lf 65424633159703) (lf 65424633159703)) (node (lf 1925283) (lf 8781695128555888640080) (lf 1925283) (lf 1925283)) (lf 3285391)) (node (node (lf 1225023080250851336) (lf 138001057775636) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 516143) (lf 1044943972181000212) (lf 516143) (lf 516143)) (lf 16712081641) (lf 3522881)) (node (node (lf 127005338427527) (lf 1130534360702631992) (lf 127005338427527) (lf 127005338427527)) (node (lf 57730333810761) (lf 9076861023945032040484) (lf 57730333810761) (lf 57730333810761)) (lf 141303419363537) (lf 136351521988660)) (node (node (lf 25841409253391) (lf 1044931879700856840) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027432137) (lf 1099005864239333480) (lf 14027432137) (lf 14027432137)) (lf 140204310421687) (lf 14362705964))) (node (node (node (lf 13355835527) (lf 138552156323916) (lf 13355835527) (lf 13355835527)) (node (lf 9076653869361651826838) (lf 96766553423886) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15638241477) (lf 3408145)) (node (node (lf 12282159239) (lf 137998776336406) (lf 12282159239) (lf 12282159239)) (node (lf 1728707) (lf 792724803948953622) (lf 1728707) (lf 1728707)) (lf 68726792233005) (lf 3342681)) (node (node (lf 15637880997) (lf 1130533262130511942) (lf 15637880997) (lf 15637880997)) (node (lf 1044949476249731208) (lf 8560181054193896308774) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 7986913395) (lf 13691543628)) (node (node (lf 105015105872015) (lf 8560181037701221892104) (lf 105015105872015) (lf 105015105872015)) (node (lf 134705007206597) (lf 8560226100085774745656) (lf 134705007206597) (lf 134705007206597)) (lf 141303956283625) (lf 17047076910)))) (node (node (node (node (lf 1106053) (lf 17047126068) (lf 1106053) (lf 1106053)) (node (lf 8929043885775664726162) (lf 1153022669072302092) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2056413) (lf 8560226106682844512324) (lf 2056413) (lf 2056413)) (lf 9445872513900345131228)) (node (node (lf 11476770955) (lf 1130494775062216712) (lf 11476770955) (lf 11476770955)) (node (lf 1564861) (lf 9076689875064563744782) (lf 1564861) (lf 1564861)) (lf 16040927463) (lf 3227943)) (node (node (lf 1466531) (lf 1130504672680280102) (lf 1466531) (lf 1466531)) (node (lf 1468229558448218178) (lf 140747555405846) (lf 1468229558448218178) (lf 1468229558448218178)) (lf 9298240007367613317292) (lf 3252619)) (node (node (lf 15772016811) (lf 140754334580840) (lf 15772016811) (lf 15772016811)) (node (lf 130306155323533) (lf 1044936280431722552) (lf 130306155323533) (lf 130306155323533)) (lf 139104933028053) (lf 11543085072))) (node (node (node (lf 2483134469) (lf 1144046258962169910) (lf 2483134469) (lf 2483134469)) (node (lf 1098981675520925874) (lf 792716007318929422) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 843843) (lf 8781695123058330501190) (lf 843843) (lf 843843)) (lf 141304358969585)) (node (node (lf 918828891447050372) (lf 1130533258238197772) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8389107757) (lf 891803990382395412) (lf 8389107757) (lf 8389107757)) (lf 1621357445551800392) (lf 3277113)) (node (node (lf 56628540203047) (lf 138004279984232) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933703852103) (lf 8560181053094384680996) (lf 48933703852103) (lf 48933703852103)) (lf 17114718439) (lf 11544059948)) (node (node (lf 130304007577765) (lf 7305586267904576503816) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040681615) (lf 114361021169744) (lf 16040681615) (lf 16040681615)) (lf 1684411689229664310) (lf 95669054717996))) (node (node (node (lf 1543626759) (lf 1117009269242888264) (lf 1543626759) (lf 1543626759)) (node (lf 101717107859607) (lf 7674593210272011567118) (lf 101717107859607) (lf 101717107859607)) (node (lf 7315726437) (lf 1153055658985029712) (lf 7315726437) (lf 7315726437)) (lf 3482023)) (node (node (lf 12013723795) (lf 16845045780) (lf 12013723795) (lf 12013723795)) (node (lf 139650796011694) (lf 140750776483860) (lf 139650796011694) (lf 139650796011694)) (lf 7449976939) (lf 3293509)) (node (node (lf 11208532105) (lf 1130512371275055172) (lf 11208532105) (lf 11208532105)) (node (lf 114912455614661) (lf 891809494383247398) (lf 114912455614661) (lf 114912455614661)) (lf 132507057856721) (lf 13087719478)) (node (node (lf 11142112669538808283150) (lf 7231952413996934955016) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 131955422757064) (lf 140753864360052) (lf 131955422757064) (lf 131955422757064)) (lf 140204310192311) (lf 17047060524))) (node (node (node (lf 7305658333200028598407) (lf 16644735060) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 171527639580724) (lf 1098975075632054286) (lf 171527639580724) (lf 171527639580724)) (lf 15906676901) (lf 3195157)) (node (node (lf 963870385950048390) (lf 1130538756467507222) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 97926090784102505085681668) (lf 891809493309505558) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 139104127639757) (lf 3195235)) (node (node (lf 15637815433) (lf 140754334302278) (lf 15637815433) (lf 15637815433)) (node (lf 1925323) (lf 9076689888258703278118) (lf 1925323) (lf 1925323)) (lf 16577880275) (lf 1753251)) (node (node (lf 8781505959783715651726) (lf 9002947931467330224136) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 134155184283844) (lf 1153035866164822072) (lf 134155184283844) (lf 134155184283844)) (lf 1153058410315284664) (lf 1116992775226048564)))) (node (node (node (node (lf 1204359) (lf 963880283634466870) (lf 1204359) (lf 1204359)) (node (lf 64325255864371) (lf 9003074034455920082956) (lf 64325255864371) (lf 64325255864371)) (node (lf 137453719142602) (lf 1044942872669519940) (lf 137453719142602) (lf 137453719142602)) (lf 9335178535360133824700)) (node (node (lf 909820592747806859) (lf 1130512367248523272) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1564851) (lf 8781587005880947834894) (lf 1564851) (lf 1564851)) (lf 16577847527) (lf 3375405)) (node (node (lf 10773348923200854310916) (lf 137999850078246) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14430052551) (lf 7674593222366639472676) (lf 14430052551) (lf 14430052551)) (lf 1648378493627318318) (lf 3187075)) (node (node (lf 59926403964965) (lf 140754334613612) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854109071898132676) (lf 891820490170613828) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 136905641074869) (lf 136351656099856))) (node (node (node (lf 9463472261) (lf 13690830912) (lf 9463472261) (lf 9463472261)) (node (lf 1499191) (lf 8559964868217642598414) (lf 1499191) (lf 1499191)) (node (lf 1990885) (lf 9076870049835984470086) (lf 1990885) (lf 1990885)) (lf 141304291885304)) (node (node (lf 11745222795) (lf 138000521609230) (lf 11745222795) (lf 11745222795)) (node (lf 1548461) (lf 114361021104148) (lf 1548461) (lf 1548461)) (lf 16175145191) (lf 3473723)) (node (node (lf 12282355879) (lf 138005219508342) (lf 12282355879) (lf 12282355879)) (node (lf 48933166964745) (lf 936838888352776228) (lf 48933166964745) (lf 48933166964745)) (lf 1974385) (lf 11678277678)) (node (node (lf 130303739076749) (lf 7674584199774221926408) (lf 130303739076749) (lf 130303739076749)) (node (lf 130855844003982) (lf 1098992670099800144) (lf 130855844003982) (lf 130855844003982)) (lf 136905775538359) (lf 8855247897879028072492))) (node (node (node (lf 4764917767) (lf 138551887888456) (lf 4764917767) (lf 4764917767)) (node (lf 135801968418967) (lf 8781397854696597929998) (lf 135801968418967) (lf 135801968418967)) (node (lf 7852630117) (lf 140753863868504) (lf 7852630117) (lf 7852630117)) (lf 3211529)) (node (node (lf 1243039678052057092) (lf 138005084798996) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 175926223028284) (lf 1098992666072973332) (lf 175926223028284) (lf 175926223028284)) (lf 16040943819) (lf 3293511)) (node (node (lf 15637815463) (lf 1130533261996294212) (lf 15637815463) (lf 15637815463)) (node (lf 114912455614601) (lf 7305739406784581795878) (lf 114912455614601) (lf 114912455614601)) (lf 132507057660081) (lf 548928)) (node (node (lf 97318524510351) (lf 7674728314962298044424) (lf 97318524510351) (lf 97318524510351)) (node (lf 16309215443) (lf 882806687940509752) (lf 16309215443) (lf 16309215443)) (lf 9150697582724241866934) (lf 11677466670))) (node (node (node (lf 9740205138888510980100) (lf 16913186940) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1515703) (lf 7305739393590442262542) (lf 1515703) (lf 1515703)) (lf 9003074085041038983332) (lf 3277079)) (node (node (lf 1515657) (lf 1130504672546062372) (lf 1515657) (lf 1515657)) (node (lf 117111747322053) (lf 7674674279463350894614) (lf 117111747322053) (lf 117111747322053)) (lf 132507057823949) (lf 3211625)) (node (node (lf 1044931881714614408) (lf 1130537660848177232) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 44535388872717) (lf 8707800042780114944038) (lf 44535388872717) (lf 44535388872717)) (lf 2007157) (lf 16107044931)) (node (node (lf 132503030849709) (lf 140746615881736) (lf 132503030849709) (lf 132503030849709)) (node (lf 135804116066455) (lf 9003056044246666379320) (lf 135804116066455) (lf 135804116066455)) (lf 2072827) (lf 963880283500249140)))) (node (node (node (node (lf 1335435) (lf 112162400469046) (lf 1335435) (lf 1335435)) (node (lf 64325255864341) (lf 675618010907705358) (lf 64325255864341) (lf 64325255864341)) (node (lf 16980353229) (lf 936857580050448454) (lf 16980353229) (lf 16980353229)) (lf 140204310388927)) (node (node (lf 9887652990688889487364) (lf 1130533257969762312) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 2056371) (lf 9076861011850404134926) (lf 2056371) (lf 2056371)) (lf 16577781927) (lf 3408175)) (node (node (lf 11611185285) (lf 1130537658029604902) (lf 11611185285) (lf 11611185285)) (node (lf 15503909063) (lf 140749300858916) (lf 15503909063) (lf 15503909063)) (lf 140203907735783) (lf 3416479)) (node (node (lf 11068532865973856059428) (lf 1130538762775740532) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14027415751) (lf 140750643134532) (lf 14027415751) (lf 14027415751)) (lf 9298276040563618513108) (lf 1135017065582231568))) (node (node (node (lf 13221601413) (lf 1753152) (lf 13221601413) (lf 13221601413)) (node (lf 31339772698647) (lf 7231862345302922264590) (lf 31339772698647) (lf 31339772698647)) (node (lf 1990887) (lf 1071971067906162768) (lf 1990887) (lf 1990887)) (lf 3162371)) (node (node (lf 44531361898505) (lf 140754333843470) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362592311) (lf 140749836845076) (lf 4362592311) (lf 4362592311)) (lf 136904835899593) (lf 3408193)) (node (node (lf 15503646887) (lf 1130517868027969592) (lf 15503646887) (lf 15503646887)) (node (lf 44535120437257) (lf 9002947946860493013028) (lf 44535120437257) (lf 44535120437257)) (lf 1657386792662171728) (lf 900818892459933748)) (node (node (lf 8707709976289488486540) (lf 1153012773199069192) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843418185) (lf 129754184122456) (lf 62127843418185) (lf 62127843418185)) (lf 136905775440087) (lf 109962706092076))) (node (node (node (lf 11208302727) (lf 139654621364296) (lf 11208302727) (lf 11208302727)) (node (lf 7010591510958326464662) (lf 828759097989333006) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7852564517) (lf 9076897092324469669996) (lf 7852564517) (lf 7852564517)) (lf 3195149)) (node (node (lf 3691175943) (lf 138000521674774) (lf 3691175943) (lf 3691175943)) (node (lf 581699) (lf 140753461166100) (lf 581699) (lf 581699)) (lf 68726792478765) (lf 3490125)) (node (node (lf 12416589989) (lf 140754334285892) (lf 12416589989) (lf 12416589989)) (node (lf 128106595131529) (lf 7674728331454972461094) (lf 128106595131529) (lf 128106595131529)) (lf 141303419117745) (lf 1080973872671359048)) (node (node (lf 105015240155279) (lf 9076680864566774104072) (lf 105015240155279) (lf 105015240155279)) (node (lf 64327403610181) (lf 8560181064089500958776) (lf 64327403610181) (lf 64327403610181)) (lf 136905775554793) (lf 14362722350))) (node (node (node (lf 1122439) (lf 17047617648) (lf 1122439) (lf 1122439)) (node (lf 16711622837) (lf 7305793436785970806798) (lf 16711622837) (lf 16711622837)) (lf 7047274567) (lf 3178789)) (node (node (lf 1810621) (lf 137999715860516) (lf 1810621) (lf 1810621)) (node (lf 125908377247941) (lf 7674737329858134196246) (lf 125908377247941) (lf 125908377247941)) (lf 132507057627309) (lf 3162479)) (node (node (lf 1400875) (lf 138004682096728) (lf 1400875) (lf 1400875)) (node (lf 1495254455284244492) (lf 1153035864956862502) (lf 1495254455284244492) (lf 1495254455284244492)) (lf 13724904574675183108148) (lf 2031811)) (node (node (lf 1466419) (lf 1153055654153191432) (lf 1466419) (lf 1466419)) (node (lf 135254360244374) (lf 9076897063737167347768) (lf 135254360244374) (lf 135254360244374)) (lf 2072701) (lf 112162266251316))))))
set_option maxRecDepth 524288 in
private def p23044 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22e45a88a4f122a077c0eb83ad1976012c06080470f621a2445c8a4f00e607145af8ab101e62d645b98b5103c22de41d6891505c60fdc1f9831716fa105c52a8c8316ee144c5ba8467198310841814c8388da0e441814a5b88da0e441854a5587ba0f9c642821f16f522e60e282e300e6012c023804519060e9c525834f073e0e9452b88b9064612742498a5b14a6144c52a83890aae0f3a45cc34f116a0fcc20b81f919791f0620c84168f631a240608073008e01c4003800101e622e43d88a65145229e40ee815702962a5c54a8a4308f632da3d8c04502161284171809903b6078c0f48b99156e2e2c5d7892b19822ec41a8846702a20c8c58e83ad07e6086c20b8c8507ba0f8c1818bb707222ecc26d81bd0336112c3e085870f61321600280011909330e38c866e9983076c49581e703c6011408582e3094a32560be8041075a02dc65c802298571c5c37f48b9808e02643448c2b0942011403886cd05c6330419146cd873e076c171834f11721b3406780d1192a0762660c39f03f2076c04c83f3062e329465fcc8d197b0e1c1e74cb788aa086c65ac4ad0232322659686f6985703cc02284a105c6011c03883a714c222dc1a78323073e0fcc20b8387079e2a4c0be855914e52a4e23a8041060d29a633780d48a27120c2278539099e12b437a86410dfe144a367c6e90d9d1a2654982370d120304039804b009a01146158ba116c6307c0858149093612540a58c2314d23082615c0c100e6012c0228c9b16e62cbc5584689952608dc0398049009601340228a8718562bbc574810b0292126c24a814b160a2c043448ae2985708dc5498a870092012c0238045193628b61d38a2c950f01cc025804d008a03cc65a8c89150e02ec00f83a9158e2d945978aae97bf108c20b4b2f87c200140008cb6958f01140028001029212540a58c2b18522f7c5638b2f07c2086c642c0d9190a1012615c0070002114c5548b3118562b245f0821b07c2101408c86e1165b1c643404aa994d21a245964a6994d21a241f08aa8950f01cc025804d008e01145268a87144e042c0a483e1093612545468a6915113226039804b008e011464d83a7074a29445108a5707c229a4529855d06aa322265ac04b009a011c0228c8714c62d3c55a8ba30752042c0a483e1175212545348ba4990f326c641c3a7148d2a4e11b80c100e60124025804d008e321c3388cb1196a0e9c1d28a2d1472055c0a58a3714561a2623d8453000e000464184ad013a1bf408b864d8c9a1a22338cc870ce20304039804b008e00140008a9315622dcc1f08cb6952707740ed8a9714522a4c1f0815714d22a5265dc0ef1973033c0688caf8546325607f84168ce3321c0398099009601340238671195632bc5268aaf16ca07841f08b6b14d22d9c2ae8009000a00041e78373192932be039804d008e07740ed8a8d144e2a1c1f08a6902ae2a22655c2e900e6012c0238071008a0e7c1d383a5194a28845288a5707c229a4529855d19133224654c373079d3296171810b03aa1284191814b01ca010c04b80228ce319c464346cd8216075404b814b0086008a338c2e900e60264025804d00e200240028001194a0d8c0ab8aaf16ca0f8406b86710c8e1b341798461195d3296039804b008e01141cf83a7074a0c5c1aa80ef019e0344646840f01fe07645108a5114a6295c64bc3e114d107660ec81d50545321e0608049009a011c65480c100e603cc6438a6b809601340238009000a00045328ba116a22adc5c58baf07620f845da8a69176205445358b1c990f03cc039804b009a011c0048005000232942a78a63169e2e2455a8ba307520f845d48a69174a054458d8a6b88c2086c64b82f294d300240008cb88a9f01cc02383a714ce288c1f08c8906e60de41e78a6b190e153c5344ca580e601340238a6d19563292536c00900020e9c1d2835514ce288c5348a6d07c232e6229847b095a31fc1794cb7880a1b8438c866f01ad32d651981db15d132ce38086e2995702746554c8788a600240008c8705e5323620b8295020119e66468678996328d40ed8aea994b00240028001156a32945d14caf86aa32b60b18b1499470e9c6514cab85d2012c0268071000e00140008b4f156a0d8c5d183e101ae05443388b1b0c8e1184342811699532bc4653caef074e28ba652c3e1192b035c64a82ee99470e940f74ca18216052264fc41907d532762fc85330c4d326e08584a10291326636587190d5919863878660990711ec64143ef883a0fba64bc0d9192b1b34649c7010ce13216642866e992317dc30a4c8f8e321b2a34cc71f0d313236393871a99171b3c3748686873b107c1ce4c89801200041778c87880a1b2c642c7190dc1188e2fc862299070024000845305e232062568c7f8d961c6437b4c7d8ad60f6a63dc4d10a0d1c160c381ea8c9f193c3824c79821a043c1514c77830e06fa63ac0b103e5093615f824c98e7319c169466b8d8a0314328c6510cd531c608e82b1037131be35f86a58e3e1a92636c2e505ce105a381c7030a8131ae1018c69830e0ac41514c678dda1afa632c2b1023a0702126c2010499318e38b868a8d8f026406246538ca61b1a350c7070d411a76393869c8e3b0f441f6453f8a7e181c381c7030ddb1c7c38e467d8e4e19e216dc6eb0cf90b6637a87170dd90a1616d828505b1) (q (ReplayFast.packedGroup 6 0x295440a83e316f611c4660454f836a011c02583a714a203cc51081e100e601142a7856506ab0b8c1aa849306451596023804b074a295c1cf8a49116a0b8c0388a5302f2325c525834f008211d45498517070e0f7420b86cd07ca087c52c454f836a011c02583a714a2288416c807300e22cbc525839f0f610b660da80c10096011c52383a716a108a615482d6835711c402081ab045204a20dac68904a6096412e824f036a153c25082e303c20304039804700e20114003800101d60c8c16c8a79153228a40ab814b152a10f452142d98942042c1718045000e00040ed83ad076202ec0ab814b01260d9c16c8c4d167a2b545f58c47087b11f465b42d9800e001400082d90a6e159455d8b21127e2f9c22a82a308f612bc37b86450cde1a0408c8117042208840cd8bed01ae2fa423883dd0aaa183421e4565800a00042b28ad11672191e10d826f0d5a191453445658a6e11ec25786f90c8e1abc137847b0a6e12bc37b86450d02001c000856508aa331408b819b15a6155456c4565955623f410f8b3f08e22d0c2aa84db16760026225856500110b66003800105b22c845f3845508f612b437b81fd0c8a064c45b42d985b2233447e8cc512e50b660038001054607f40c981b109b60b645688b39188a086c22d826f02321bfe59686ac85b311ec37f844b0aca00245698cc51675002623d8009000e133c29c844f08620b6425746ff800e00042268471095a1bdc37c86450c8e1a04357811704de2aac10f8b3e8d1306d42a780c100e6011c0228c9b03b607740ab814b02a629e454b8a951486331451441b58a9e128408581e1018201cc0238a650d122e6437f824f04ba09641298bb9171624ac171804501d6038c55b832307620d445da86291762120c6628b1d08ea010466380930546206c51285370ac612bc0da86f90252191c10886af04dd289631c8bba90370ad415c81288dff153c06086891732011c532810b03c201cc03880451936078c0f380f3156e2e2c5d786ff06a2054458e821b103632141f18bbb0bce2eda37fc0f312560b8c64a46e38c8e1b8c20246cd800a0004643826e8d13153c060807301e629aa2a7c4a100e6011c022854f074e1a243668c9b049e055c0a586fe943f064c0fe48b78d02045a37fc2e3008a03ac19183a5069e2a0c53a8a81147e331451246cd8a9e128402281f90d120e9c1718099008e01c41cf86cd064632941f98cbe8d13153c1d384a102160b8c022868906460e7c1e586ff1936052c45b48b988c2002400083e104360bcc64c826e916f0ba404c8071008a038c0218023012e06240fe46ff826e19c2344c54f0132011434480eb19351a2618b8caa8c5317e4314454f89420b8c0f08073008e01c402283a7116e153c530834f06460e7c1f98417070e32f454980f301d605f4263881a8a9f011c03984a105c601142a78a6d0645153e18b854e8c831c04357443d8be616a20f0c237018201cc024804b009a011c022800700021a240f0864115fe28cc57d8aef15d2076c0858149086610f423c849502962c045718455095a1bdc3228681022e064c0cd8bd31605190611b80490096011c022864115e22bac6588c9a8c8301cc024804b008e28b4289c049009a011c1d383a5194e28e40ab814b02a628dc5158a311172086c50f41e1846e0304039804b009a011c022851303c22a145d08b6303b6042c0a4849b092a052c0a98c2318422cac5ee8cc5158907862898689046e012c0268047008a29dc5ae8b4f149a244c17081e101760e8c0798011003a2abc07783f587ea15741ad8467197a30221fac04b009a2d940238a4d0746244c03883f5082e0f445be851785c232d21fac04b009a2d5c1708071070e0fd45be830a87eb01cc025804d07ba0f9c642821f16d90786025804d0a2629dc5a78047149a075c0ef8913046e01141d18cbb0a26012c026804714ee29343448b5d169e02dc1d181e116d60714170891300e60114003800101e603945578b57198e2c5410d88b916ce15741ad8467197a105c1fa83d116de0c0c241838916d2133c0cd845b022e19fc32086ff0a2d331e17081090082008a604c30914ff0f4420b4a778a261a2411b8073009a011c02280070002042c53b8149086610f423c8495164a29fc5318a890296290422a84ad0dee191434081170326066c5458bd38712155c2844b25821601140a484950936127c05d80f30022007407783f907a2331c6048b97180e2b045e9814b198a2c92663c441086632d618583c7061129de289804d008e32d453181dd151a01340238a2781e6289c53b8073009a011c0ab814b15122904662c21b117132d6026851303b624a43448b9703d2079c0f1823700e601141d180b7190632ea643c0d919861ab2641c0f317122ad41708ba91252042c02280e50046010458d821b11722e941ad8467092a320c20b83d707a2112c181838909b5320e1ad8cbd0ab22eb245cc007000211ec22a8cb48a271a2411b80c100e6012c0238071008a0b8c2898c9b11722d7c527891501760eb40798011003a2ac45ac8b7301de0fcc18b841714aa0c242338b7d88ea05e245cc2371936321c1d38a4b116a0e7c1a782e3046e03cc3d88323092622e420b80d101dd22e61c38a9302f11ec6079834f116a0b8c1f98417070e32f4549855d02f1144e3d88689046e03040258047008a) (ReplayFast.packedGroup 6 0x198e347870f0cc52a2e0838133151328ac03c4a878902015409a4a858ad217842eb4a83820e033411f813501c22a063488a798e0219da11ac123046308d4148823094ef0c5c1fc45a98a4a18822d1c2cd1939143e15482a5054e1ee2039c5bd00e510de2d484370b45142e28784350a1529d604e853f09ce068c536c7210d371c1c34d409587720ecc04a80ba94d711fc2564a6983020742532c4750251298e2b485a094b715a423885a094b30b2412f4a5788da0e542874a55987e30ec29c8c3c94a71aec37e4117820a00bc0cd811694a3023405d4a4f811a02ba526c5f90bee18da2ecc5690b4917562ea843f0bb11c5608586c9893e052235cc28d0d921ae2354c7150d51292e20e83ec9483174c2e8825d07f51c2638c8708831304340c48022947f186429a4a21809a288251cc241026928de00c844a946b1234188c2df062128ce342870b8e021c2a518c10b0936112a516c1351457318c32a4a2980b61832340c681144f1c6432b4a2598c61bd2510c2df062201dc36987170ca922e61a58331112d22de4a4821b11ad206e01d8308902b112c2fd856f082d046e082802f08aa046a31fc00d0cfe1c5c31f47b1851a1af439386b285e30b74178468985be0c3a339c7170da519c608281168cdf0ab4301456b8bf615aa325c2dd08a60cf4178456b8ad6105a323c21b08aa00c408c464588a60d04256461584de1a2c38b86aa8c1b061c04980ba8acb17e42e7862484530b04114454f8b321624225453f855e139c303451789c214fa289c41f0c2910f61b785fd0a56189c14c84da874717dc30986150ad211ac225431981220e0c05742d98bf216cc31241e7859a18a2004c4670605001e22a8116800b0304024804d008e00140048aff1466001c1d48b04800f00140248009009a012c5748aef02ae2c0423d800680e70b2c3114007800a0124004804d00962ba457780471466076c0ab8b0101822bfc03980070002052c5718455095a1bdc3228681022e064c0cd81fd0aae2c0a004c005018201cc024804b008e00245788a3515d6055c0a5815315ca079c1d88b0a849f192c33941e7961211ec22a8af7000e000425686f70c8a1a0408c821b154d002600280490096011c0048a2c83c301c407c4009800a01cc2894005818201cc025804d008e01140038001001200145428ba116c6076c085815718420784611849b0292093c12e814b17ba3094595847d08aa12b437b86450d02046410d8ac483c3055c61080f3158a2f74662814b16550016004804b009a011c0f38a4d000a0ea45b540058012012c02681e7169e078403980050632012c0268047149a011405d8aaf16ca0044025804d07460b6465643a384d6012c0268047149a0e8c489807116ce05e464b8b5d08ea145c1ee86cd043e2db41fac3e507ce105a002c009009601340f38005063303cc5ab40058012012c026804703ce293403981e1169e001405b83a301d6038c5578b6506322d9c2ae8cad009a012c489821b11721b345ae83dd07c60b841ad8b6d197a183218cc073009601340228c97198a2d746638b1485b30084008804b009a22e410d866f16b90016004804b009a079c0798b57000a0114023804d009600240f38b4f01e6293448980bb0746004400e8021150e03bc55783f516b90016004804d03ce012c0228047169e2abc52680b70746075c0ef891303c20014000867116ba32e466386471629079e004804d008e011408581e714c60c6454681dd0936055c0a48a8904ba2a3c23e82d886330024026804703ce289c53142d9809a011c5318157151201cc00380010296290422a84ad0dee191434081170326066c0fe85571515079e0048073009a01140f182d903ce076c05d83a90746007407980ef04ba0964129843d12d20c6221ec157063224f44658965198a052c47d43198c52001c00082a3195e055c2a7814b063230dc6178b31159210f45f04319863230cc5f284830be6001c0008aa9166a115425686f70c8a1a0408c8211043a086c5658ac108e215ac1f285a48a9f157c2a7431997c62b346188cc502962cca0f3c04d00122e8c0798b89156a24a416c804503c6078403983a907462ea40f3825d04b2094c071862905460c6405d8011004232bc0268b890aca054458d88b904362e5c337c6cd06b6119c1ee83088acb01345c48071174a05f464b8b9708ea145c1ee83e50d9a087c5d5431987522ea405b8319174a2eb42ac854f857618e218cc045192e33145cb8cc71635079e1d18929008a078c077801d019e034405d81e7195d0b660048073009a0b640ed83a9021603cc0758ac71649078e04981e301750b660048073009a03ac55a8ba3165e2e5c59281e903c60e8c05b8c82836b16c421384ac801306d40f080c100e6012c02382d90a9e293c5b980f316b22ac41718099008a15940048b7509260c8c1a88b5f1172058c58b41ab84160a8a004c3b116f201146628c97162e2d7c00481ab017500261d88b79192e2d7c6628b1708ea010408483ad05c60074049866f00120c64549830908320e6a337c4750082042448a81af0252084436683dd07c6296c5bd860d98fa105a004cb79122a2ddc26d8008835711d40208109122a01140ef81d7016e07d46638129019e084415186cd03560f8c5bd456596e603cc5ac8ab1122a0b8c1f980eb165e2d7c18b83ad082e))) (q (ReplayFast.packedGroup 6 0xe4c18541a780ba23f42568ad5095e114459d853716862cfc0d3860b167a0a8c1c881b10a151b3647e83dd0d9a087c1fa8b3e84b726dc5ba805d15f62d0423e8b3901f201ac2508b1d0cba1aec37e8713095a109c12d85af821607740a482370b5d096e02e8b4108fa1bf42568451167e12bc29b8ad51676109c3898b430c16096c31c4b3d8ad6105c06883da84b7042c2d781e704b5295e0d98a5695f7017459c80f9094226dc5908b1d04ba2d740ed8b3d148611ec0238b750d63196c37486b10cba1aec37e805d095a2b54226845116762cfc2b48b430bba182c2eb8afb0b412ce64db8b2b009a2ce45ba41b588fa06d2179c2dd05e52d96083813496bf041c2408b7c834f13540d34b5d83ba0972582c10716e607345824b5188fe2b02364c0bd00ed0976034810b04ba1b2257dc23715f52ce632e86bb0db2017423f8310836b1bf438981b4966700a403c4b2f816e008a566c47f1599294e32e8a5309552bfe29981e6944f289c03c405d96722d4402e4ac585c601ac1fb83229507015454146b388320fb202ecb39165e2b1458b8b210d6626dc025805d00d62b9457f8b41091610aa57fcb3915fe2d7202ec9b7158a2c5c5908b390d66124c171805d064a0c8c5998b5f167e2d8c5a083f701f12d7e59c8b5f16bb2b144db8b390d66017459b8343164e2d743454b638096122c5b24b5d96c605ca562cac516712d3e10f86ca96630da420b46cb8482185403e46b39656017459c8b37066e2dea215ca831555056e39386b30519017659c842b00ba2d440368b1700c226dc0358ae5008a2c843658b4f02b52c96260844a8d972c5c5908ae5047e2c740ad848b090e2d0459e8545166e1a2c593802d00f2195c32d87190dd21b2c3498ac7167e2d0c232856916611a2e2498b5c82b708fc0838135164a1a2a02ec42b00ba03dc0ad4ba387c610120adcb3902b610aa581c2b305450c4e2b485d082b7056c58b8045136e2c0c595415b82b601765958ba300be2c5c2468b2100ba2b9411f82df008a0c4a5d1c9b71656011407c806916062c5a5d0c0290da51c5e16f848d0e2e2e5e11f8b0888572ce42158b7b965e26da5bbc05509162a0a5b4c60b16852d9603e85670b622d9434a4b678b860992597c16f163919de02c8b7686270c4c36a87010cee2cba5abc5c307fd2b262488a8486130b84184471795b20c4a33ac41107f110be38b867488572ce45a88b2116ae2dec564849305c610bc2158425158a2c5c02580790cb61ba4349807d026a2d0459985df06462cfc1a8845d164d2d5e5b4842f16f62e5c5728b5716822b2403c865b0dd21a4c03e8b6696af2b2424982e3085610941fb832306a22c9c22e8b3f0ad2175c11b825d162e012c5ab4b97885e2b2402480790cb61ba43498b67171310ac2128b7d847e04d254cc2e1007e2a6228ac1c50a292dee5958ac9009a10bc2128aea96ef2c0456c807c964b1c5c32a8b748dc30f8c2bf45ed86d20eda217c42f0dc217b203ec10700f91b8658e842f099612e40ab8b17020e012c3708b2b05c60c8c5998ac900f2197432d86bb0dd21b9c349813509162d042ef8b37164a2cfa599c241047e2ccc5a046e1963a055c58b804b085e2bfc5a08b770d2a1aec36c8b6a88131b2c1f087190dc21022070c0cd01c110be5b48ac5162e10bc5a08ac9163a2a245bbc48b020e04d4120816d16412d5e544813489130b7c123848916122b6656c86d6962b012c03c4a99872a0c1a217cac5162e2ddc5958a99085e2c7254cc2e3092223f4012802d15322c9c233835106460c1c1f885d987260e1420b442f96ae2cdc02580790cae196c38c86e90d961a4c3588b150096041c248813504de10bc2438211167a17642a28b2716bb119c5ae4b7987e2105a5bbcac5162e012c581cb0300962dd6564807895c7012c369ca3515c61b4a5b9c48506212dbe38c86cb158d069e0eb81a7012606425b6c5b308952dae0268b0084b708dc0a4425584aa096c1514b6980962d9e5628b1696cb1aec38946ef8e321bbc21845ed8bda2c825b1c55b1685000e00180e0964b2c942024b5f8bce2d0a51cc107009601f62458a3880f71344284400180f6000403e4b5d86a213325acc2dd005a0bca5abcb2116a305b458e4b4f89162bfc5a04b15846e08fc58a8b3387ee2b92598c107092604d42438b3d0a86186426683170ba12cbe07080cd155517b62f68b42964b0f8c5554b1b831e0a8a58ac49305c60c8c2eb83510ad22c9c5858b3e944f289c3654b0b805a2b1a2ecc02d05e62b1c1ee8b3f08ca1762584c107091a04d2516c107047e28b403d4b058dae2b640994b038cba1aec36c8a3496030b7c2444aff8bc62d0a57dc21104dd2bde1a68b36954f2a9c34a4af180f22bbe32e86bb0dfa12b2575cac100f12b8e38b865500f12b66374869295ab113c2564ad3959612b2568c4ad159b0c44565c6730de92b260148aaa958f0b7422e83df05e52b160ab8b1c9583197435d86d90621206e171835310352aee1e883fc956f15a4238844a956b0f841794ab1809203840018078955f00b403c4aa9848e1c3a553c6bb0dfa12a254cc02b004e280a244c48906252a5e535804d152b1bec03c8a8f8dd2196a133c49d00c20c8a132c265052e099a546c037149d013e027808b0019191e08286468e1f041c543468f820e090409a8a25095d) (q (ReplayFast.packedGroup 6 0x2c7462e80c100ee195c6478377090a306a1bbc46106ed12161a88c35090a288601380c114412c9e1b584da960b2c1461a46ff8dfe09ba58ec16b13f6012c0ab8b82952731740ab8b83090e05ac4fd804b02c62d1c0158b1d152604cc0e68a9f074e30d454b86d2964326dc32a4a9382d627ec0158693151e01e41928c550686306c01f8a92952f05ac4fd8a97065a00fc60d4b1d82d627ec6258b1718ba055c5c1848702d627ec0258163168e00ac0b68bfb18962c2454f808d163a01e432a8c6315ee2c4403180ba943f287c0894b1d82d627ec0e286ea962f0d2462a4b09890e012c05f8a2b839a01dc5158132960b0e9c54f4afb82d627ec19b8c54952f05ac4fd832506660cb454b44a7894e0bc257bc055047e2d92572c035065604646448a6a95a703940694ad1806a1184562821b15971b443268118958b0f841794aab936e19fa0b5c16b17912a5e6258c1b1527119c1874719891e1c620b5c16b155506d622981b48dc72a2c36ac6e30da905ae54b8add02de05ac0b08c5917f62d1c240864719122a4a55bc119168d2a5e55b8c4b152e2a7c0288add18aa05bc62c8335090230d40b5816117f62d1c323867f18c604cc0e683a518b92ade62a834702de316255ac54918c12a5e56e816b17f605bc62c8c5502c22d1c55a8647165a1bdc5498347066a2a5c6254ab589022aae0aa8b82953308fc47e41db83b602ea54bc3a718692a563238adc952705845a3845509592906240813285df012c599403380660bba0f4c1e909363282344ca410d112a2e02b8310950f160c2254a85840608aa540c18f089529d623f8a6588a62b4252bc4d9011e04320dac1b5094f31fc2534a438bc62c7a325c3750c950bbe1f082ee948332cc36a4a3596021b54203ccb3080d289602a8b5e881310240da439b88a60e6a501ca0309610226188853b0111280e37a89b78ce615d247ec45302691c9e22884ac8e3f00ec23383068e33150c26643138922177c18944b189621094257471788da094a389c0610df91c4647d841686ef0ddc178470f88a612aa383c57515b2190a331c411076902d60e680b50cc604ca380c4a106451bf624983228de731b459e46f1893e2902347c4810d1d1bae0258a8a8dd30ce454b41a78902069a373c48516091b2e02586ca8dcb016438b46df855e29d236ec5fd082d0c3e170830e8db709045b146d980962d3a36bc05517111b361708ab689130164244431580b22e5a003c105000d04560828114822704140894119820a0462176c2dd05d90bbe16e82ee85eb0b7417a424d84da0932098c107026104ce083813285bf0b7c18a41b5868206d235dc6eb0dbd197635d865c801b1ba400646b78dd21b9235ac6e90dad1ac638386dc8cd31c1c33446498e3e1922357c71f0db51a9e39386a68d2b1c04388465f8e32197a218c6f30861196e3788430851b1adc14646498d6a0a32006c6490019014e0298b728c870164584426785c6099a313c33716d5116e0848a64822f116c08b45a98bf216a22bac0591469144e2fb851280130b8400441e380ca078a0c8c5fb0ae9043608681908c4317e431046258bf2189230bc5f90c4d04a60848128860b0b84182430b85c20c2a26dc5fd09b5184e2fb86128c2317dc308460f8bee183a191c2e30645083e087820e87b70b9c1ed45af8bee185a183c2e1060d0c0e17083028b5b1274562456585961592215c06d193510a61708a92861f0e2c18341c388fe0b7c569830e83630f441fc4149868206c202ec63b0b1e18e2027c04f01e2017209ac481020e052409a41bd837a0a4c0e14251881a0eda02ec42904a20172070c055020e03845408a8680bb2b9458b805500ba12042158b208853013c0aa8b1c836b00cc0da439b88fa0524554439388da2a621c8c2c918d5096e35d869484b3161c518425386d20e6a128c0f7009d06c6019864518fe06d20d3c07d029328942564089959612aa027c9b700ba2bdc4db8149162e012c55589b7034e2ce40a48b1700ba1204599865d0d761bf438984ad084e013c57283f70b5a2d02027cb1d136e2cdc59c8149162e017424081b1164e2ccc32e86bb0dfa12b425785370dce2e8c59f8ad51676096450181070cb61ba43498133038a10a432b87190c8600a4066800d009e02245218067017505261298148836b0b742298ab48293069c58e89b700ba2ce41288045009601240238b1715ca290c08584a107ee076c5a08149046e06d435d865d000200145288a0284a32c8459c8b37136e01740d38b1d15562ccc32e865b0d761ba437386fd0e261a4c5d18b3f01f20fdc0358b4108fa01f40da84ad15aa12bc58b8237084e2cec29b810b094205242d781e71686182c31c41a7834e03cc128425996d2295a128cae5034e096458b89b700922dd402e84810cba196c35d86e90dfa1a4c2568aa908a22d041288b3e84b3069c129c1531639094602e8251162e120432e865b0d761ba436c86930e1e08dc542849d06222caa128c49f04a22a120d8c02d152a19120d3c9b7034e2c5c025805d09022ce45908aab1666196c374869300fa2d0424e86b0834f2aac07c8b39094201ac0858b1d136e096c0238a4303b605241298259046e0b8c1d6805d15f62d0423e84a506460d9c59088fd0d9a069c37c86fb0e021ba4357865b04de000410f8005167e280c2388b3d007e) (ReplayFast.packedGroup 6 0x289e6398604943f0b4c50ccc670c0d27ee2388306937b047411649af80ca008a4d6c07f02f91e7e19080e907fd145e1e185168f3313f464847238ad61692389c29d03751bf6100815a8d771aec39146eb8dd61bf402c805713591bf637589bd00aa26ba375c04900960134574465f80960cdc369419986b21c4a0b5c3e7043a1bfa029c03507ce322c563400782d627ec3cf8053000e0ec461a816b13f60ea4625833303310f96246813283332f241f2800702ae2e0c0cc805302d627ec1d886d318690666029800702d606644fd43e5800e014c0b589fb07ca0666026819887cb001c029819902d627ec3cf816b13f6316419c847f15820f920f4c06503d10f960b5807913f500160028078851b0744350828c83330ec461a4113805a289c56340d18902191205ac15b0d2e068a04fc02906862b12003cadd02d627ec0038bfb016a2e0c0148a9f008e03442128199189602fc03a86570caa2cb46318133179207141f281fd0326027c0898b4687cb2ad4029409f82d627ec56e8029153e011c05f80750cae197c0c981ad1432022c04f419981a2109456e816b13f6001c5fd80b5170600a454f8047145a2f240cc80790dd6195c0e2865f165a07f40c9811315262d1a089c21b022506665e48add145a05ac4fd800717f600a454f86fd18b2066432b865502c62cb46318b47152a086c0e28a1e81a32b740b589fb00522a7c02383e518b21e6406880788f3302d45c183e518b21e646258bc915ba28b40b589fb000e2fec0148a9f008e195c32a865f165a318c3238a41168e07140fe8193152706b450c808b017a027a1f2c79918962f2456e8a2d02d627ec0148a9f0332195c32a8b2d18c62a4c0e28a94833305ac4fd804700a6066403c80bd14322a5c1f24a95816a2e0c0b589fb153e011c0298133091a0f92516c0530a962f223cccadd02d627ec05a8b8300522a7c0238053017e01d454786fb0f3214dc5e4854518b212041a584aa8f332f240b589fb162e001c5fd80b5170605ac4fd8add00522a7c02380bf00ea19546318657165a28b462c8a93038a04c43398c8f0aea30d462a8ac518360d443cc816304da2ada549c1fd02c6064c3388b46945b05ac4fd8add005202d45c18a9f008e02fc03a8a8f0df612041a584ac800f05ac4fd8add005202d45c18a9f008e28b462c8481179231541a682ef0cae19545478b2d18c61bec52081c5152612ac29b81fd02be064c0038b46952711540af8b4694a711d45494a2d82da2f22515c56d041d2656320826e8d9300fc18240b5816a2f22257c47500820c2a222c6fb0961076e26c810c816b02d40ab8c58816b014c54f816b13f602d40ed834b0672312c1f2c3a51869076e0b589fb008e052c5a380cb805601e205ac0b502962d1a05ac657165a054c54a8bfa80ef111421a85a480a7014c2578a9e80a7032c05a8c5918ba076c0298b4708aa11ec03b84ab0a76312c52989948197317405a8c5903b6014c5a3807708aa11ec255853b189605ac4fd8047009a2c1203bc1db019628640b589fb0df62a3c002816b13f6032c50c81db0df62a3c1f28a9f0dea317405a8c5900a62d1c22a8077145a312a257c0b518b2014c5a3845503b6032c50c8c5d08f605ac4fd8aef07cb009c02386c880a7315457586550ce6076c05a8c5918ba2bc4257853b189628ac1f28a9f00a630d2257caeb151e1bec0ed8c5d016a316423d84ae94572bac32a8673016a316462e853b1456312a578caeb151e1bec0ed80b518b231740b589fb009a30d4258853b07ca312a575c1db019628640b589fb132a00160028000932b076c0b589fb01962864013807887cb265460d834f07c9265654786fb18ba02d462c847b0c890f9605a8c5918ba2a3c37d81db08f611d42148041070e0e0418484ad016a31644ca845118be0f9420b4a9380820c22529c655145b19cc515c1db18ba02d462c847b074e0c4461a4077804e11ec060853b14a601da37ec16b01a227ea0edc16b13f602d40688c58819702d462c816b13f6032c068c34d18a9032e5e4816b13f6032c0238a9f011a012c5c1804503b5032e05a8c5901962d1c22a8a2b18ba11ec0b58af113f5032e515816b13f6032c54f804700f2032c54f8a2d1791032e01e86fd186a0b8c0848067011a008c0658add145605ac4fd8995074e0eb45e481ad149e10841cb83f308b603441088b11009201e406a8c930cb128b60b589fb008e02d462c8c5d0caa318c0a58b83039a2902515c16b0f3e27ea510c34f061d1bf60b589fb0dfa1e7e0148adc811311ec04446fd816a31640b589fb009a317423d8aea816b02d45e4448588ce0d6c187c03f061d0fce1d6841687cf087459b41cb88ca179c266419982d601d44fd40b598ba05ac4fd8b1d152628640ab8b83090e06640e58a9f011602f405a41cb82d627ec57d8c35074e2c5c625419998ba055c5c1848702d627ec5498a19004e2c740cc8c4b03962a7c1d38b2a86ef118417841cb890e009c05e8a2a833331740ab8b83090e05b45fd8163168e05ac4fd8a931432009c58e8995018212145848a2100ee28b454f8c350cae19545888067191e2cb463186fd06ee04cc5b283f3075a306c0e481cb0472105c56e821b022604640cc845f0d72317c39283e70c12002420f879e966f117c08c4b2b95d630d2242c32502d627ec5498a19004e)))) (q (q (ReplayFast.packedGroup 6 0x2e7c1bb803515951dd63ba87790895337627187c2992f0aa464b4c95992a1c9266dc1b7046133662ca823083cf16ec0f34cd790e60f344304cab8b2a32aa66ac36f09b5334e102802299a3073c1228102999f15a457f4cad86d23082362c5cd1959194632886c4999b09f417d45d788220eca1b5c2b30406332a086c36b06da04322b7c5f903ce105c24e856f07e2175a665c2cd0bf217342e38a8198f22a041514cc98fc61f2c432818118f91b1e3638100997f0b0465f4cc78f9614fc4324cc58c5e210a660c17f038132fe15f87d49977081c1514cb981661f8a65bc41d02012ed61728bb4996b00fc1854cb38502210a658c56f089532be27187ca95f7108457d42fb84fe0bec4054cad8b8e112a3f6c5a303f90bee40687f305f61fb43e884dd0fe6329e1548a1904511fb626e880d05522bfc2de87ed057e325e50c82d685f7325c17d4c7d89ce31f264bc62f0b5216ec40347ff8c5e168a17dc7f30ffe1f4411486bf0dda329c3f982a910121ffc3e882290d7e1bb41e682fa8fff1fcc40482a90ffe325c653c8090f6a138c3f982a90c0d1ffe65382fb85f61ffa655c5f50bde12fc5b64ca785520f3464bc7250ca60b5c15f87ed18bf16f457f469b857e31ca1c8c527099207e42b142fb884202b41e382528513108414441bf856e02b40df4289856e2bea13fc80f1106221417d8ca7081e211c154827f09ba181c39087250d36194c64b84c504520b5c3f38289057e0e440fc882d0f9e04dc0cf811102e909fe44282fb108e317c13f87cf195614fe154853f0dbe1c941448c958ca60b5a13fc847192a09fa62fc847110a18e443f8cad0f9e138c07e842118be286a656c40f05520e4416b86bf0dda0f34655c42110d1329e1408882994b062c26d439185820afc3f3839110590bee17d888298c313246304233856204740fd871304651c0e27083c30e060f3257dc0ad02010f36270860685f7221442382a9192e131414082fb09ba325430387210e4a1a6c329822905ae1f9c14482bf03f220b41018137137a05d457d87ce85f70a04262884705521e2c3c38c9504fe1f3c64d8087105a0afc16b86bf0dda14fc43482b318aa0f3417d8205020203e41b280a700d6008a13fc1fb04fd326e64a8c9a993b0be423b4c97910a18e41408c969937080c62a4c97992e326626585f4992f211c64ac2a91906322e3928653190f0b0c16b4c838aee18120d0c111034116de2db85c1089531f604e81a298d701c4064451b8a3614842254c6785660402630c1fb010e04740be4c5d8562317262fc09d10d131760fb81270a47061c0dd451d862e0ffa198c51d0a46112a06cc03101b102261988088977312045dc4b7b866e2dea572c46115c910261a0840891fb0d0447e4a75865629d2181c47106050e661b48398987f07dc61f4c5988a22e0a5f5c45f17d52bae1658aea966f0f6459b4b7380522dca62ac2b3045d26f615889bc85df0d341774377806a0dda1f2c05907c92c2e1a18b0a953f0abc54f4c4d80ae2c02337cc730cdd306e2378c1a9673108c59c470180da1c0222dc04108b5312e2fb82bb0b5e1404277841707ae112a5a0c7250ca608a22cec2b50b3a08ba52cc13714b11c5e15382d086070c0c2108b4087331c5c1cc4c47987e112c2fd820718d13116102808c987f04ec2918704987b2c744d7c63d0b451c4e14e8291023a06ea046c1eb03de02344d7427f856209fc08e8713137930de29785b90c4130d61e180c4986716ec2f7437f818a199c357837e9863019438a4c2198420eda617c42102013096295844a98470f241294c2194a2019c1d94b6d8b722db260dc03d036e04a2604c02d08a61ba25fdc02b08aa1ba206cc3e30442036238fc19906b2119c40d871f17db10641b48a7e97d7088408c408980b202225f4c23f02692f9e2c7861297c70e242824be180c603ba5e9c46117a52f7607883fc97a700d45e946e780b21b9a51bc03508c219c200dc01b146d2f4e1788c8b0ce12e261ad8b889793114c178434f869e2e22214c34f071210a25dcc44f09552df634d86c28dcb0cdc372435d88da00ec1ae8b7c976b0b8c1d94bab81d6170c1314ba98b5a03e2002c02700092e960268310974713445184b9785c20b8c1b14b8988da2df25c1c47d09592df61c4830696f7013403c4b758c9a10c25b9c04900e90de61bc834505e12dae17183ba8dab1b545804b69826e09dc0bd44f7850603e2275c4eb09ee112a5b1c2e705c60fea5afc6310576108c59c8c910b0613d2360c2d50d531aa436044d78bfa135c20b42fb879a0bec1b34b4f87a20faa27ac4f509d2112a5a3c58b0b36112a5a1c43f086616925a0c471061202ac08041a588220ff20d0c1a5050e068259ec1f916792cfe1e485ec967b04dc0f64b3b827a099259cc2bb0c25196e211865a956b0a9c55a41f188e604a20f6c1f1053207b259bc0e507f92cae31785bb0b512c762dd8afe962f04dc1324aeb8b9e2baa588c437179d2c261668616960b1a740e74afb8222067a578c1810dbd2bbe1ec80d295d703ac131484b89ca212a574c371012d2b7604c819c816b060405a4ac582b61a5c0cf4ac18b5a0ee255bc47308de16ba55ac18103452a7e27386088cb70aec648407b88d601ea006c00d0cb52a5e27c84ed08952a56156857b0c092a4e1018a41823a08aa516cc670c09) (q (ReplayFast.packedGroup 6 0x10841e088690d621c8454f47138a5217e457f80730b8e1c5c66543c188421074434887109ce02741bec3c105d60df2351c1ff04660b0c15982a90e261e1c3c587cf0a7e0b5c43486bf08421bb408080ab0a5207e43518733852e0a7462247138b4618bc3e5853f10ca12fe2d1862f0a4e0f2426c42458d7e0b5a119c2b103fe17fc10881d30466091442c863910fe0f1457d83cf03ea2eea122c1ff059a17e463482a9097e0b0c16b86bf0dda091225fc1f503fd091608e871284670aa425f8c8683ff08cc3f38233048a08a435e82c105521f3c399818103fd0916158824504660aa43f3887f0f5f08a435f86ed079a2bec434473385521f9c3e782290a7e060435f88690d320acc56e4245848a080c1198c550aee0aa439987e6847717f411d46c78cfa1a74668815a848b08cc3f386c7046602cc65f82a905ae1af433e882d048a1f3a328c651018d1b1e11987e7055208a425fc6bf0dda0ac40fd811d135908ce64d823285f316f43124233997e12fc11982a905ae1afc34c86ed05f20acc2b783cd01661ebc3ed84e30842181e30181010aee02640d0c1a104610be665f823305520b5c36186690d7e1bb425f85ff0422074c15982f9079a1b1c27186068d8f1efc3e183c508421b1a17cccbf05520b5c35e867d0fc2209c3e482458206060412282f8972f138c0c0819e897f326c25f456f81661f82119c5250465049e0938cd88467326c11940738c5e01ca119c2330add2b76115842102222b74080456f997e0aa416b8b9716d615ba5cbccbf05520b5c2b785bb0c5e1afc37682b30552185c14b8c55045615dc2ca81090ee618245b684dd087915be15982a90d7e1a6466483c906d210842b74245848a056a5b5c62f0b5126b6115871384621c4c2bb84dd0c050bee26381fb023a0bec4d687148ac310f45b642fb898e07ec08e817485170f445254233997e0aa416b86bf0dda181c30284dd0aee08ca0ffc1ff02b509fe14581c9049509660e982fb03ae09fc666856104b12cbe62f89ae84b3204c12c85331026096436fc9af03ce20fa12cc7d7058a09643de884109c61f5c0c081a30d3e1b7c28880b303a1068e1578699034631f404c8837056630ba36fc7d703021b7c41b82b3084204041e38cac84b30964565cc3d107d26f605c8b2e8fab0814634425985621d644de852b0a5e1f5408e82590c7a2b2c3124259810e132c2f881790b2a09623eac7d5160b097404380f8937b0ac44de8a93952618a24dec2b1137a2c0e30b8a93852e29024dec63d0b7620fa3eac7550eb2021c08e81790986112c103856913791cee5bf8b0d047e2fba0ebc1d3199a0bec13f81d70ac3080c575883e83af074c66682fb04fe075c66285a283af158442141d3999a0bec13f81d303ae326c1e585251606158439d459781661f522b0c52507962ed4262862f0ac216a461b85f5152616cc2cb842b010e05e41b3810909d612ba39dc2b30e7604046108369198d2c0e0e982fb199a3182565c29704552a4e04a808106c928b6528800f149d1cee2108cc68e2f167c20e8c6c83530ac40d4822a8d47320c62a456f9842040217cc2c10452060458286bc83af074c66682fb04fe075c17c852718c20f2c3e5853f10ca13661b484210ade0eca17cc1d704fe333417d82f915fe1f2c29f85c7040617e41598c55045611cc665859f09b21da217cc203059a17e463441d783a61ffc13f41d38552333417d827f03ae074c31e82f905860b5c30b86bf052e0a3c376887b0d4629040fe46a38552315411585770c06137408e8cae85f318f415482f9197e0b5c35f86ed10f60f3425f81fd0d4512fe08e82a9197e0b5c35f86ed190608c217cc63d10f612fc0fe87170e4a194c11487af0a7e138c17c8bca8e2f0aa41e686a3995e0be6192850b18f6113423782f9159512fe10182a9137a320c392865304521f8a21acc6d0895074e0eb8ccd05f609fc0e984bf086a178c35181fd010e05ec12e80f88d4710d42ee86a1823a08c226cc41918d910d615484d9197e0b5c35f86ed086a18a230ec2b1148113661658628897f0aa40398cbf05ae1afc3768617086b0a5c1478c83045d074e0eb8ccd05f609fc0e98619086a12fc2ca85f0886b09fc17d8ccd03ae074c30e86190bf210d410182610216126c26585f10552161c64187250ca608a439d844b09b22c0a21ac4cb055232fc16b86bf0dda320c2f842db85622a4a11dc18b0545074e0e98439087610d465541d38a220aa451681fd18f608ec5ca8bcb09c2138c15987af0f862f0c1608229084202cc35e86c3020229cc33e869d0cd202641d8810303a6030c3728bac847714443e487e1058602cc0c081d10d3e1a8c350852b0a5e192416d86c30eea040c38b82d904760b2c4134a2d899617d42c385f30c3e125c15885f918f20aa42bb852b08961cec399ca2d0451075e13f89af0e6609fc17d8ccd0552079c2d18aff0bba178c16182d70d7e1bb40eb812519ae327426e860683af168c2d985b90bc6177416685f919c62dac0eb82e505252dae2d185dd0bc6338c0438b9704620b340848123029607cc05c8b6a99c716cc2dc82cd0bf2021c5cb817d02f60a4c0848123027207bc5b5c0b70046081462a4293853a0a4c54042e585ca2daa670c29d052608ba657ccaf1795337e10381908e6714cc13f472f8e5e1ccc2254acb963e) (ReplayFast.packedGroup 6 0x198a0d1c1a3018e2ce432d866504b204343ac8755108206a411742598846319a117c7d70166137404c837f106e0da41c78c2083470434063865b09d20acc3038b390b36162c211866501361d643aa844b05660404516851f0fb216a414b849d04560ee41dd81230631031e08680c6825f08ac239822e818f04bc42087d7058e02cc04d87bd108a138c0c0821104b2068c41986670cf60f140818bb5018d04be422809b0f7a1f5c3328af1106e108415981010a4a0da41e48c2080bf05d40be805f194104b6059837e801b04bc096800c833b06040ce472186ea0dda379c419072d1b7e24e85d2850f0f2c14346238b2a112c5b6851f0c45123e08688428767123c1d946b187b20fea30ec18703ea06ea0d4c52b0c39026e0868cb301360434421859103511a8e2c88842895f0c2c257803f0371126e24d85348c3b14bc5a3409b821a32cc04d82970c3912ce25985f28b0f0f5c2da858719bd1a8654b8cd508951a5e2f386328a0b03c457a43c781e20ffa04dc09b0cca14cc086809b0cca1b7c282809b021a1d543ac83c68ccb0434423463f821a32ca282c1f501350f1e0c382b1023a0f1c0dd425387620ffa04dc10d19660ac408e8a850136094c08e850502fa1254650806901f1094e08687550eb2026c08e817300fe047415882528a0b047408582b100be328422082538a0a094a300c36907750ece248862885b70c5c1d9409b821a210c140809a824f049c507411b8922174a06fcc37184a185a062ca7d047e28ea04dc10d03f6026c16d8812813704343eb82c7016604742ce821104b204344208833078a1d5c3a9859d0562064c10882310aee2bec41b83cf09c2013c300871b0e4219f4334864f020603142a080dd01be026c08d4505815214122cec10d1089141615880a519a608aa276ca09138a02f453343c7878e13b462344f982fa05d4262c05f0e290f1e27c8c5c85f702a40dc411b823600bc31f425398e20a7411541cf8596173c0e740ad815a10841294245855218120e9c5cf0c51073e2928628827707e409d84b7151a07b20dbc1f3029607ba0d4c2b5036d068663580f8824f02f44e9410d821a0a0409381cf0b220ad40e982450f9e0a9c2118b390b5e068416181a8848b073c15a810d0b220a040dbc423046204040db85ae83a718ac2d141cf824e074c12281ce850f13141b241cf83a6221409385a303a6049c442810d0c5e0a043e14127821a0a040e9812704061ac40c6c59118a9049e0868281197e0acc093859108462ce411881010b5e18ac04c81b709ba20b43f386970f9d049e65f810d03a6221441587e5024e0a1c3e6412785660a0457d8127078e0bec0c6850509a22c0a0c6c1d305662bec43387e501660bec43e83c3105632fc140818d0132073c062418d8566063463242fb85020bec5b543c783a61f9405982b315f6219c1408127105632fc317887d0786073c0628099031a319428284d10d421774549418d853a29020a3c595024a08c2086c1d3135a0acc0a3820304e608ac084810d05920a8c0c682450846040401e8a5901ce038c3bf8022848b080c15982c904e608ac62a8473110a1e14665813704c106a634c8244821b074c0a38665135a220c101827318aa0acc1158423020200f42ce82cb15d60a8c0d4808f14ae02bc0868c210de60f1c12f870103c60eea332c27304061ac20a3c883028e168c3324147935e0b0c1598423020202640e986650d4626b431d82cd18f2051c2998aff18da2cf45e586bf0d321f5455a87cb04fa06823eac2cd0b96127c3ea4bcb85ae0a9c3e547d585661afc34c87c7054e2f2c05881f3053a09f43ea4bcb8d8619a406288730786218259ecaff0a66108c15984d9071e16bc3a78b470b9621d23eac22b054604440bf819c828f0acc21181010152029416687d5030e0acc63c84230a6631b401189bd011a07cc0d98147156b16bc3a78b46935f074c33289af0d471a8c2d18882951b2a340bd474f831e33522ebc5d707f519963a7866515690dfe1e1837e8ccb0acc2118101013232fc414887b0fc632e40e780c50786219457d87cb050f0a9c0c08b3d05ad073e33286690cfa1a743618103050a0b5c11f8287039d068615984230202026426e860b03412ed606d81e095bb0dbc29584da956b074c440474f8566074c440842302022ed43518b390cb6162c2cd84e91106137404c8cbf0e9e1f8c3e58697854e060455a8add0d2d1d3e3a7874d089616a42e58822976b220427e86a30cb52da618b8360967b1af456ec0b30d8d26be4d78884935b17e42fb88848fb3149430b46b1910a2bac43b46a3910618b4440460789f6144a0e9c27d03a50f061a688548467149461041ff81661f620e9c5ff0422074c1e0820318aa0acc11581090aee07fc16482330d4604dc52c812304c2039c07186070f1621643e780230d6214fc08080a710d1181e2d185bd0c790f062ff821103a60acc11986a303fe0aa416182d70d7e1a6435786ed0f86216443f87cf0782138c30347c3859a168c2998aff187a18f42ee8c5504620a74077c2050f8607bc0f580b9029e03bc07c47c3829605840f980f9017203ba189c0eb062603c45b447178b0e3152389c0e9063a0ffa351c2b3046607fc2ff821103a61a8c1018c55045615dc08484730a521c4c3c588590f9e1ac4080803d14b22cf407189bc8d63))) (q (ReplayFast.packedGroup 6 0x3142b7859709ee037c260826702f22bec04380f103fe0f3c1e2873a84cf0a0c0aa8b5d01f1031608681bf03fa0adc0638283046a17e42d9813f0a220c64133861f18f216ec27b80df0982208c54e8a4505b205e452e80f101890b660aa842b09b226a2133c5f90c3e31e42d982af03d213dc06f819509820a8c5148178846b0434310828303fa06fc08685bb0b7208d405882e509ee134416c8283056e144c0bc8afb04cd144e141810b02aa10ac30083b907760f3c1b78c990d9a0d8a268c283056e09740788afb09a205e227bc109024206bc2b044d997f62a4211ac10d0b7607f411a828909ee099e03f808704ce0f3c04a42d982de03e211ac1bf03fa043409f85bb0b560a0c06382b701b60974078823515f60f3455182d909a3132c1e78ac085b305e454e81ad035e14e416c43cd855e2f821bfc5c110190bee08f82fa863308bc3c287790a2e1d6212bc8131056145c40f4235904e210443e82a90469033e12b80ce85b327f450d80bd1541049e0938a7c846b210440482bf04690abe00e8017017509e66368cb1082d008600d8021017509ce05987d084b3140c10ac58d0c2106fe16c810c836705d40b980870999033e06781958ae2083a0c7c41d056e09e209fc65b08460ae40d9412d8556065410e821304b104364418847018e203c3c58787021a09ac136882d037e2ce432d858d0b0604b427885b7089504b615d865b09ba2ce42c6887f0f0e1e2c06387cf031e1f9c0fe813f062621a404e812c831f1f3c32d84dd1672163443f87870f1604dc16484d90a1221a4268818f013a07cc058837e837f031c407887f054a221413982c305ae1afc37683cd10d22ae410f82150c06192426e84e302fe06fc3e74273910a031c40782a510fe09cc15b81f50f5e1f9a139c885018e203c43f82a50f9e138c645826b0c0615dc10f821d04e62ab2086c847141226bc15d8b390b06163432d887f018e203c15287870f1626b40fa87cf0c12144c16886c30cd221e429882af0626112c43484d3063202c408642af850616fc15746098586031c43f89ad059204dc0fa87cf1672160c2c6865b101e0a943c3878b05a21b0c33484d90a1221a42988608941326bc063880f108e221443f82850d7e1bb454a8871054a0f344348a0903ea1f3c27186030aee0a2c43c4a09851207f24e2c2a5054e1ed22dbc5b7055d18263048318935f0a0c5ca45178552145a4d6c65b0576108c0fe81b38366040240ac5b507ae0fe23eac5b50b7e2a5a3e4c49d10291da60c082ab0c911aa627f81be8d33306c0804609831e31d226cc28305760c4c26c82af897217ca086c10d076d0a362df831f07fd09e60548100827f09e425c813f02f605d401c812884331bb4301819f8d32192410c819e83a3138c0c082af051a074434f86990dda2e5c10c8608844b089443387cd09ca21f2112c22509c23372112c2250f91065e10082bf032e1aa412547338572160c30946fd84f2098211ac26d04691b1609081748d830a0c263817a8d73044466046a3803e006405d467b8b7a18a2335ca5b07d9199e16286fc8ccb112c362852f0c51198e2e78aba8ae715cc1ec820e8afb210c2be88288c7f0804111420d8bf608341514623862e0d92307c5f708360f441f983fa8407080413682028b8309b4415459f855a0f322cec11f010a05f22cdc109021605d22c9c41b17cd160610482628afb09b44054513857e20b220fc66b05090dae5b6841f06d509f60ba827d02f513662e08312897f15a42e9436b8a02163430741d38596074a189c41f0a26184c2778501150d0be6249844a849b15dc12642f78ad22d0c2e942d985960be20f2ca9510e1024e0f2809284fb00e40f8427382c617d212cc6b90e4a180a126c111044508d6360824c84070b44637822283ab11942d0412f8b26112a092c581084e15f2086c3bb062e0f3a063c10d04fa023412c87550eb2031c3518c55046a08c414b829d040e08144de81250a621ccc0a581f281df14cc26c408d818e03bc1648203011a09cc08682b30eb21d5409781d504c20dac42341d584060b24333814503aa166c225422589ce218a0ebc31b06c9065e15f82d0828f065c30140ef821a210c332810d0eb2031c1408147059a17e42d18b1d0a662bfc2ee85b30b723154118829301dd023631f808c82770f4417b8c9e811b043404680c70eb20b24101813704c229641598c550cc60c4a046c08d021a031c565884681371da40cf408d8b3a04ec3ea80c7021a1d643328527011a043c33d408d8422075c41980c7053a1d6404d87bd040a081c08782b3044a1ffc0468cb70202167c41d8303084211ac41b809d09ce0bac508408d8a4e0234584413b8faa199416c82b30bf231e406386670136043462a8759025e333c29382b30b3e112c65b84bf02750b6615985f918f2031c333862f05b2043462a87590c451f5606382cd0cc91f0e1b78a7e8ed329b4301408d811a00dc0be854d097a1d3c159859f089632dc25b813b0792158a3a9c46f0a0d19ee62a829d040a07bc11a89bc8ccf17f458d4663840604dc130812f199514c629685310895166e2fd8cba8b1700f411841db883229fa049c09303b5123e2c8862b1671031e13e80c683470f6420b40c7818e068c332862b091d151e15382d6871f0424087822c8633027461a422f98da10843b441a98a8e) (q (ReplayFast.packedGroup 6 0x2ea22cbc5970b6e30b41998c428b6f0cdc1a48c268b2f27dc4f8832f13d116164dc8b45066e2cd220cc419184e302c19d8c2c8ae3086c10e8ae0895f2f0c2578bac8adf0d0c5e1456b98160d0c61645618ac227844fb833b13e115862b08349068630522b0cc19067e310a296c52d13ee0cb460c452d86520cdc4f044af86522e7a20cc41918320c9c6214419861a0cbc296434f975a24e438f427988321acc38e841307a609e4593829d0532097c30b85da824f15bc192856b0bca177c2f18c0117ea13041a78041007e00ec55f8b2313a612bc19b868717ca2a3c2d6812716e62be21a7c56113a60d2419b8bef17ca28841a783a7141e049c5fe8a7d004e011c03a8657165a045c2c2456f8bca178c2b789d30ae203c457c45718bc617944a6856b0ade274c38f8be517ea177c600857102ba2d6c24686e2824f01c4507812701820e9c5f745859646058c5ca456f8bca07842b585e50bc615bc5f283510b5915c61f18abe8adf178c2f285710ade2d6a2b8c5e50bc6055c5ca456f8bca178c590804d0add15ae2f285e30ad62e522b7cb33157d15ae2f185e517b62fd42ef8c010ade274c58586d10cba00b42b58157162a2d6a2b7c5e30bca15822b5c5e50bc62f6c5fa834313a615860b78b948a5b30541948c268a2f2f6c60e8b2915fa2d8411f821d04dd144e2bf842d15ed142651981188a0b15ec09f44ff93ba08744e744f993660ca44da44f7809e313c10e8bee89e70a94271866e89b30aa42718a190a8d09f62c8827c81af18ac06b44d185063262262c02b16f5096615c8258895f00c45f544358a5a1d3a1f9c42318950eee4ec833d13e50ebe0758b56874310541db42b185620424087822a8733128422541bf872a06fa1b5c44b03161a8218cc24904ab276412a89f285cb104420683ec84fb0ad42d74273803a004c0574267884616ba12ec345181909261248c17065a30a212bc24913b2095619589e484930ce41a28c0480230f6400842358582151a117c42b02f1081631b8a4d17bd07a612e83f8839304240e441e3860e00542254011840a2b4a007c011001e02ea0e4c10b02e506fe2368cb482ef10ac0bb41b387e20fca056c4ff079202b209fc2a9192a0912097c06300b603e2086c4110775024e163809281bf161409740d7986e035c277843c81af0c4c1b5828f0c4901ee59c807b0cb5031620d854f0c25024e33e86a702b6040c0e38248811b031c062813f03c6023459c865b08d615dc08685f9084631b415d85a30afa024c312862105320af4295852f01ae29cc12b85970ade09cc0d9854f0896080415282d30ad61afc1d583a106d21a945d68bbb0a12088c0df83c3032612bc5e98b9e81af0ebc2b58020812711ac21182bb0ad216941ee81011836024c07980f701be32e406b41b381661f5a06bca23145e28f453389a7019a00c402480d71986195c03c832506860e4c53040df9862183c5648176812713e424884cd160a06ca046c10d0b460314046828f0c2e32e428882b70566037a046c13f018a078c049808d021a18845e885a30afa2e5411781e907520ec45aa8bbb175a06fc24480f315e9024e09f80c5021a168c117813f018a078c08685a318622d5404982bd0c3e02340e48bcc812704fc08685a303c630c45aa82af0bf2185c1d483b117762eb40df8059136e195404681950546024c51489cd00f200a455c41e3821a168c09f80c503c608be65c8a7283c704fc08682cb0c2e14ac31285c70b9a08dc2d180c50bf20ea41d8802117762eb40df870716aa04f40f18a51141621ec06083c3139a03fc0438399109106fe1978bc2827f06fc086813f0fd9033e06780f8837f06fc2d1810c83a311cc2d041bf818a07f414481d110f6210c44081bf10ca0aa438141ff883a2d3a0f1c1e304a9074643d88431102145c43241c99086202c3f1888110520aa4114820103921ec20dfc87b10861f8c4408539194d008635180210895037e43d880b0f961f8c44082c703a1031608685a3021a03141418b9501be2f440df81ff14e6165c61b824104862d5457a8069194107fe5e8810d0c4207a41d483b116aa2eec5d682410e0e0f1441340df846a03140868283172a031c2fc85bd0b7616e41338a730ade095c13e84cb098207fc1e28bbb079e0dcc2108369045e09e4295843d0c0213cc2158323002e037a13eca730b2e0a0c5ca827d16aa05ec16cc23f0a0909f612e84c501f1099e61883cd10462d5411f8af4846b031c08680c508462ce432d858d0b0608d40df828305b2043413e80c50bf212e4172825704cd0b9608685f914be29c43108c6d0a562e8c2258a4704821d3213ec5f90d4630dc133c62118da309211ac423057616f42dc85e10bbe1a6402f40df8b7616cc2fc8235099613042ef8b6d01be10f41b7828f0a16108420b83db07de0e4c0804235850609f42fa40c5821a168c0628235037e165c2b7828303fa0adc2f984cb02ae07fc1e28afb079e2fbc628824116fd095e0598736846b031411a8511050607f415b81bf04ce26b453e8aa50be6055c52e8241104e2bec12b4267846a144414181bf021a17e435183b1186e14ac172816f0982099c2118b390b0610d2133c10d186e1a8c2fc83190896099c07c42e5818a0b6614185f284cf20541e640c5846a144414181fd056e06fc08685f90c3e16cc63c813f0632) (ReplayFast.packedGroup 6 0x49412788ef0cee2392127c23f0ea10596016865e82c3104c17184010eb50496092889b12c60cb44a94125824a225419b894e824b0ca41a1889681a317f42fd85f90922176c5b1844a8073058406881250072059424e81c7049d09e613c8953067a25c2127c92d0682249a0b2c24f1251034e4a08335127900e6078812501a205940b0814f00720364127893d1226239454188ca8073053c0b280f1024a03440b080390212034c4958347125909e61a0834712a1034e192806108260ff4191843308f20b8c1508415053e0e9c0698023012e0c3c496834111c6244449d8a83119109c61d28950849f0cd4496423d847a0cac19a8952847b258c1a0894e84730d744c9412582c205a449740d182d20584497823902ca05840a780d080b324f402c890e81a3318c14d829f121a249424080d104c224dc1208643125217e44968125124e0d4c40e412582922312068cc63124a034437b8c8f144a237c33985fd082a103c084892d0aea24a4171849d0b5a1f240e3835708de11cc493892b1262049449a40d18212034211cc16502c2053c0b481090dea24bc486892501a308e449b892d09021c9c49a85fd01a2249c2588ad50d9a24c424b835d126614ec4954239890212c42568ad508a624c449381c706ba24ac33b853b1252126449941c78bfa17ec08482e108ea112a092c45707be0dd417640d988fe120448940d592ce0d744b040cd92ca2554196889c8147114c1958a6a81430f7c22e857e81271204256405780ae0b7a02ac5df14c500be16182a504020b4404986bc801f0da43e0400b819a00c406a866d049e318c34386d70231000e09385e50bbe178c19284c70016000c007802f02d205745bf8b61170a2e0458c845d07be00d41f386870d9e32a417a402f8bc6002c045800f005e01540ab8b81068626fa045c52d0ad627a202ac5e50392178c19284c70016003c2b0802f09821244171856f137e229c380806d073e16d42e183f10e2a112c20b8435071a0f3a017cb6102ae2e7a007c5e30bbe049c0058325001e30745cf816f02c614b44f08b29181600ac2d6816b047e2bf2007c5e30bbe049c005800f064a0d0c194802f0b5a27a40b784ae805f178c2ef81270016003c1a18055005e05a405140558bc6177c093800b001e0d0c4ff816f179d00be2f185df024e002c00783df068600bc10e80a1136205bc57a402f8bc626e40b78b1e801f0c9460c8c57001e14b44fb8c2d005a16b4587823f0ade05ac0b18b44801f05bc5e14003864a0ef42b0841902d205bc0ae85ad001e2f0c19d8c1d1652145c57e86ab047e0154217800302d5003e5b0833b1701002e2f285e30016003c017808b1702055c5e1408b81160c9419781250b5a0362092c59702ba2dc206cc71f01f1022e5bf8157177500be0058325024e13042f285df0bc600bc2cb803b02d20c2404584f7189e0f7405080f11619022e2f1800b005e165c0b78bc30016178c017859702de0cbc1a7402f8bc6177c005800f011600bc06c8b4502c62f0a06cc5e30bbe002c007808b005e03641a4804f02c62eea06cc00f0e3e178c2ef800b011600bc4dc80a382c62732050c23f04de1aac0508c630dad022e62b8c4f06921c7c4ff402f824e178c005800f064a16b4045823f0982087422f802f06120f7413780a18d5a1aac3848c630a25022e5868b0f06921c7c4d8402f804a05aa007c00b05c20c9409384c10bca177c24885e3052a17ec2fe8985134225e42258349065e0424085838f114e25bc4858923033216b410e85c311e208fc39e400b85c20c9426084910bc6121400583a7001e00bc14d82950bf60a842fe88bf074a112c0f1899d0212042c1c481c11216248c0f9899703360734396402f80161c7c19285b6801f12142f1800f140e055c505400f890a178c0938325001616b450085df143a04ac11f800f004a01040b58a04801f16b426085e50bbe12442f18309060e2e241c383810e3a0d5400c83a504f1002e24285e3001605bc505800b02de178c2e38b55001605a40b785e3001e00bc58f400f801605bc2f185df024e003c5e782d902d5003e0b4816f1485002e2f185df024e12142e6800b0146009c00782390d19003e00585e3090a028c01385df0982049c2e385cd001e028411b816b0249003e013808b00961734192830914a6161406c821d08be0f9c34286870e162a3c03a80bd001e071409983e5085a1b84616400f838e0cdc0078a90838f003c54d40a18016178c24280a3098e171c04580a1070e0f7401385e30bbe1734093871d01b2087c11e8425085a15fc386864d038d08f6013804b15ee04cc0e28271066e2c1c11e8075017a0f345484271804e2c3c11e8075017a0f3454d423d804e195c11ccb2d038f0f9c092c58502c6170206ccadb066e2b3a051ca15066e284a050c325079d022e5c0833716e1002e2f185df0b9a049c26385c7090a0c944fb88a7134a26fc4f489cd02c6161410e845f005e178408c8237047208f411f867f0d061a144d88c630cc2324c320870b07ca09c40e2800b00120f7409282e5055208a435e8cbd02b629fc0e383cd1351002e0178373071227f40cd800b0116028a005c38913fa066c1b983bd135600bc1f180d9024a002c11486510141178630a86428b8f05740ab85c68b9b315c4ff83371871171e4e685c1975a0cdc5e145b78bca))))) (q (q (q (ReplayFast.packedGroup 6 0x12c1a6868e8003015c01c84a502f60584012826f038e126423a810905c2103c2fe84150f9201ac227847904e2069c254891d122e1bd437d84cf069a30ac5478005000222ac5108915017e22d428a8a5084e3071c23c892113060d3456a86fb151e0bbc46c426f80ae00e4252817b02c2244c13786fb151e258c17788ca84df0b645dc41a7954e28e20b0c1c705d214dc12781611226259c025844f0a7225a424b81a712d905860e3847505c217f420a840f02121f2424c8161133614e40034161838e1264174816113222474227804b034f069c1a682f482c311d417485390a7609c44ba8a3914421a4c4578a8f004e25f405ec34d1629015e01c8893121e015c49d81c702c224f4249849902f6250c4a3826f038e124c4a180bd0df62a3c4a082ef118d02f60e38493128602f41954161862a05844a1431580ae24ec0e380391126243c02584a5067205ec18a8acd06572ee44a2824f0aaa253218ac4790a6e093c4a28acd15a9015e02b893d02c2250c01c8c09112505860b1892480af17f42fd810905c6015c4a1846905f1015e4878109004a00e4449804b00ae252c24582e3094a0d140bd81610932251c1a7870f04df14dc29c824f12890586229848b0072224c01682dd0096041c2fe85fb0bf20424225846f08e625144a481610ace1bdc37a86ef191e318c267864b0266251c49f81c50a9614d202bc2e30bfa10542fd840f0bf216b41fb849d0f920c942ed85d1089a130411b81351285009601c805702c60094449890f1286012c240826f12960c54195893b067b0cf422984ac869f012c19ec6fb151e0c3a195c03911260424170840f0bfa105423a87c9127a231c014865f12810c561a28339127624f424e81c684df00e40128893121e012c470805702c6250c5548693151e02f459988c682c3114c1a284ac817b0d344a040a3804e113c1bc402580ae058c01c85fd0bf604240b085ab0146009448c804b14721a343498a8f062a255416e802d00f201d4066833f05c625cc3658211017a0cac090826f08950cae245810703e204a44c5844d08de159c4c386ef099e0e944c440bd807a22b405e83a711750c560b1891914721a4c54785ab038e0c54137c1631232012c0d688ad004e01d405e80c1117625cc1d383a90945009602b816101460094137824f0656246c2278539067a0d3448b432b84de093c288847d014616ac0258a390d26318c54786f505be1b2c108832b061e255a195c24f02c6071c251845b035a22bc013800500ea0d2c05e8975074e22f2137c47d014614dc0fd826f096212a41a583450672113c138831512a2157c4af43158656116a138c9151222244c214891a84df1bd437c86fb18c619045478a3911ba0124121826f061e084422d8910804b058402b80a3004a09c448e8549124509c6138804b0d1e0d341a2831486570844365402584e2093c195844f004a246a195c47d09521bd4631833d069628e4195891c867b11f4254833d0096069a19ec6fb151e1bd421788dd04862ac2138c47d0a6e093c012891b11ba2474227853d00920cac25686f50df619cc5478c4d061e09c2195c345067209c61388912849f17f42fb824e804b012c03e8c630dea1a4c547847d0d96084419581a700f2001456a844d004a04a40d781ad115d0cae025807d0d262a3c187834d062b0ce417a42718932071c13842f592c6254c4bf8499038d028e0b18039113a223c44580a305ea0b944508499112e122419a889a85eb2aa463186f50d221a5412084810952109c2d842e58bfa17dc29b8539113e093e0d7875281472aa463186f5090200e42fe85fb0212071c44a84530736028c254833d112e2264171844b08de227c29c83a51141058602b816300720584127889d111e222c4528481144a127463181c70dea2254322889a849f0b8c2fe8415081e0424127891911ba2484024849d0f92071c2398911123e0c3c48b82f50cad093e02582e5093a26344778a250d262a3c127834d13050c3e1a28aae85cb012c17185fd0bf604240e3844b089a11cc172830f0902012c5f484ad11c623b447382f50ded0c3e1728955131600b403c865712f60bd66478b0a85cb0b944aa82ed868625ea172c34d068a254a0b0c05702c600e40b081c7024a1bac17a82e5113a223c54c889485cb0bd417682e485eb23a447288e301b22992176c23f05da0c54512896485db1a443498a79151e2ac2172c91912263024488416180721bac02b816308f2058448c888f11ba244c19c82ed05ca1952176c33900f200a446142e58ce62a2a0b0c0390dd6015c0b18161092e263445288ef12da0ce45128693151e093e03c802911b1058623c80390dd6015c0b1829f0536097c2fc84a302c208fc44588e911ca0ce417285d5159a093a172c41307f5058620983fb02c10b7e227853909510b661a68962849f222c47483390e4e23c42ee88ec82c317e441240d192f60ce444d4057853e0a6c12f8039082604240bd846901a2058423c84930802015c452894b124223bc4b686e51305015e375829b053e097c49289290bf2015c46e82431049015e03e86930d6a015c46f416592be0cb4453416182120a7c14d825f007205ec23480d10bfa17ec0e3844b05c60a7c14d825f024a0584265824f1126243c4a0893d02ca24ea127c41305c6100412788dd1242090c3a5424f85c6) (q (ReplayFast.packedGroup 6 0x3665638c7f0c89033664286d481830f8c46440a38a96015a02ec5f70bf218e202bc5fd0bf2077424d404181ea229a01cc039112e25841a48962807300e444c832f113500e6199833712e1009645c889906722582000c0390002054401280cd0942071c020805705da227202bc3450682226a020c89512aa0d344a9402580820304012805d00ae00040a58151021202242378473014502f6024830e814724bc05e8931014624aa05ec02d126a12c44968b6f0ded028e29c83a51265027e1d28998804b009402080010296042404f405d80ae00040a581510212017405180cd094202240e3844d125e14f425586f7191e02f449340cd80820306000814b125102f6016864a813f11d404f40a38002052c051846f1261028e02080010296042404fc929011317f42fd82e30731017602b80410002052c0a885fd0bf6042423c81c700ba02244b2898705c611bc2254089800205440a5805708f2071c02e847d008200040a585fd082a103c0848929126e24c4171846f0f91017602e853d125d01764938425005a0dd41788c8f0dee12c449740578002052c01c8890808300040a58039112200040a58151125e00040a585fd0bf611fc19c804105c211d4518808915aa12c429b80570bfa17dc4988be31255015e29d893280833024012c0010296249a000c00102be243401c80250002057c44840338bf617e436f402791320d1c44d4025804a00040af8027069a24b2014c3a512b1009e000815f004a009c240804b067a249a013c0250002057c2fe84150bf6103c2fb810905c211d401380290f9224dc62c8935044e07442f489388053012c4948b51118a0bbc49640278df62a3c0258b3311890096000816702be24ba000c039004a015c00080a3017a05ec48c8029006626340608041004e027c4684027931a28e43498a8f03f606b44568027019a294c2fc85f100ba17ca066c325162903060198955005a263451c8693151e012c1768078813f1b64365898b042207c2019c0c10212103c2fe84150066255417087c912ca036401989550182042420785fd082a0b843e4896500962e844684033818200e4174802d019a25ec58a8657191e00cc4c38459013e2342019c5fd0bee06bc286837300662342066c3250b5a0332060c43308e611d44aa802d0182259432f897a8183255402585fd0bf617e42d683f7064a176c11b80c116ca04c424381c5131214d42a484d0818300b45444029817a028c0008057004a17f42fd85f9021200a40e3895505ba0304171844b089a11bc2398121130e262c0b083f70ba1058648c8107053617dc14f8261131a122c1208a390ace096c41887bb09be10c2060c0bd000200a40e389190072259406680c1026b17ec2fc85d3046e1c1a014c0a3000202f448c80c1093a00a44b240d9866e25ea014c97b0cbe00a446840c1800202f448c803902f6028c02b841505360a7c130898d048203640fc898f0abe15244b987970182308445640d98bee17e431a898e817b028c0b180bd097212dc25d80d90bf2217a06cc10908d2011c4948337130a17dc2fc8632817b042423480470146015c01280390bfa17ec0e3844b017a253c01681250bf617e409a80d90bc625ba09ac91312da048e51c8693023b2a3c58a40bd8bf202f4196811d09961d9208ec5f90f1903662e880eb0ba502f62fd85f91222123405e895d01b2174c11b81250c862b645d240d98bc6257a05ec91114721a4c35a862712a5028e0008039113a058c44840478bfa17ec17182f8800300e40008047111e225401c8481113605244444047800200e4252817b008e013453a833908fe022405184b081130ce40268acc808f000401c84a502f6015c0128109008e24444a7804b0902022451c8c630dea02f41a58951074a256416f89570aae093a05ec4810d1e028e56a8537049e255a044c94f0bf617e44ae808907ee12742d6844d0bb60c9411b8134808f00e4252817b08a60d140238c8f0dee12c425680930a6e11ec06c824f123a246c1d2853d1229011e02b8047068a114c05e8a8f0df6024c05140bd80ae011c0b080a3923e2c2c48b4047868a114c01685fd0bf617dc23980bd08fa12b437b86f50df6323c6318a8f16b20bc451c83dd06e6169c091811d0a1a246c05180791156011c52788b4817b11cc1a284530bfa10542fd840f021202f4171844b0f9211e425686fb151e069a05ec34508a600b448980930df62a3c05e8962834f24840b0c04b061d02262fe8415081e25744a782e30f91000602b8039094a05ec00081610672013404488c300522ccc1388a8f049e1bec29b84b081130ce4026830d038e129401c826f06ca1b4c19c8029034e23341c9867711a62364227849701122352137c339038e01041378029034e06b41c58677149e236445884970dce2352138c91b089e1ba2137c33915c5069e0138029115105860008039094a05ec02b888f0072071c44d83350cee229424b88a105ca280a000c1c708ea0b8401c84a502f6015c2fe84150536103c2fc829f0212000444788970f92126413088a51142090417288a7105e071c23c803903f6155422d889f04220b7c4ca86f8800300e4252817b000205844b3824f0aaa25ba0b0c00100ae00e4252817b02c211d417085fd082a103c08487c9034e06bc127845b0aaa084449186cb1345069e48d800712fa) (ReplayFast.packedGroup 6 0x4480889d0056250c2fb8965009a009403c86570caa323c596867307ce262c033895508c22d6408c83dd042210dc2ee8b011319019e045810b000224044a185fd0bf60a542fb829f08e208ac468844b0b4e086c24f83dd131a03344bd40258bee17e4098802480a300044808033128603c446888e9043605540058918808b013419b8a348067006c1418a4c804f009c1a5834d12e100960128973113a0ccc4b2401b8036263c019816d1271006e00d896f0002242c22a8985066a070a020c4710111006e4c2806713460a6c14f84130036257c02088f107fa1c044918269048e205c1a08343131e066445340418036257c019804506860102022c08b00ce268c00d8045131e124c2fe85fb00a201a4225405192be103c209846513420fa41ef84c1109d01164af847d0292236a00dc06700361284249898f008a01441a680f1114d0146033801b0942124c022892300ea01ac45340459346263c49188f1048e038446d401b80ce268c000890b0826006c4c7845500a22e0c37a8c63008a23c41fe8aa90e02248a022c06700360144019806b114e011403ac0011216268c4c78455170600ac08e86fa80d703d4019405180ce268c00d898f08fa00cc1a68347114e25e41d2835d074e26744cb88bf05be056437a892318c6073402881328037022c01985fd0bf6119c00d844b03c60c8c00a830900d201ac34583c902e225e41a488a680d7103c2f5871c80d300cc141876080cf00cc1358067131e049c13b811a80cf00cc03380f7114d019e01989850b5a23c4000890b00560d340248079151e1bec22a8093008b248c0a9893880670004485894d04de229c019804500ce263c22a806900d625bc2d6898511e20d3402480cb17d22a3c49186fb0e2a12b40be847b03ba2672035c00117f6242a034c0670be6019c4c7804504de229c000890b00d22fec4b7806b02160224215898508d605f40ee81f9069a265c4ce853910b501ae000817880d3019c4c7894d0002242c13788a7052a0a7c4d0822d043a1fec1a6898480cf2534000890b04de229c14a829f130a019c4d18069134208b42f7821d0ace1fec3a286cb01420cdc491895f12de119c0444069811609bc45389850002242c01585fd0bf61194034844b008e12544b7865f124501a603389a304de229c4a680011216042c49186cb0436236a033c08b008a2534000890b0bfa17ec14a829f0922046c26085df0006112c4d0822d043a1cfa022c26f114e01a44c780450216019c4b780890002242c4a6802b046e05ac4d0847112be0d14380829b0bf20a7c07582630b86217a034c0450216019c4b78089129a0004485826f114e00ac23284671342257c1f386870d9e2c2c4c24067808a019c4c781571271019e000890b04de2fec4534045846e0004485826f114e0a6c14f892304c2097c2d6806680670004485826f114e0a6c14f8033046e0114491825f00d6019e4b7864300ea1a4a022c13d0067253413788a70bfa17ec209803300da01a44b788f1008a268c2008243102e05040b283390036119c4c7404580da25bc4538001121617f42fd85f9093e006c2e984c117f6263a019c08b008a00644a685fd082a103c4918067134601f44b7806b00661f244788985098217d4238823f131e23f44af407d80ce268c491894d0bfa10542fc830d091a01f434983e515ee07144788063117e073449c899d092e14d42a583b480fb0004485826f114e01d654784c51309019e4a68001121609bc453802b1246011403e86930d6a2a3c1208075017e25bc1908066817f229c313898480cf248c150829b00ce22fc05f8979074a26740f981cd0fa509be1378938823717ec2fc811a84df2534000890b04de0b640aa892302de263c2408985066a0d044b7895f074a0d744ce899704e20b7a16cc2dd05b205bc4c742d985b22532137c94d04de05bc4c782d905bb055449142d98002242c22a8481095a09c637b8b2d0c8e236a09ac491026909be4bc816f131e0d1c4c2425b82020fac1f6803f08e20e1418342578b2208c212ac2a1000206ea127c4fb0cb5092659c85550b5d089e15c879883e313f429141d18b222ce20d7c2bb0201069e31d808c8117022c3ae81a70efd059e1548a2682c70ab46398a948117022c17182e701e20fec3b9408b85c20b8c0b181c7064a110421c808b099a000c0d7877281170b84171816302ce071c2ac808a838f092419b834d0686301a0b1c16702c607c42ac81c703a107c617082e30115071e17182e1038e06b6194833513b5059e0b381ac83a30b8c170825482c71dcc0b182e105c6095c4f9843908820c9426682e303a1058e3b9843908820c94171816306520d044f384cd03a30b9c00183f8835f0b8c17383f882c70b844e182e113b20b8c4ea833513b605b40ab8163137613e417089cf064a10e422089d905c6275419a89db099a022c00181cb13be13fc0d741c793aa06d61a089e6835b0b8c17081ad13b2279419389ea835b0b8c17081ad06660cfc60241ad85c60b84606832d183d059e0b382e305c206b20d7c2410bc106b60d689d5065e275a0d6c33b0652278a0b3c34302cd069e17182e102f7132c043836282cf0b8c1708349066e300a0b0c47d068206d2050c45f006a142405040cb8092032a0afc03505e505462df83f880b7016c528414b8abe0172098c55f0c71))) (q (ReplayFast.packedGroup 6 0xac0aa8041008e14dc02b804d12b214ec0988950809b113401a8053009a28dc3438b2d151e1bdc3228b8308f622844cd80bd0b5a23aa026c537089a17dc0c9804d08d6142c4cc837308f632045e4404d882a103c2fb804d074e0e5c02889910a7625d2028c4e31095013620a85f70bf204c41db404782160224020844d094a17dc25886f70df6323c5968a8f0c8e011c42e88c9006a0bc451b837309ce064c28588d2808f05540858089089a01b438084a10002155423b81f91942011c44a80cb01d6238a023c29b0bee0a7c01a815f02320f741088bab086d0106226893b006a010402385550abe15244a2893f128e0dd423d84a6808f00d4020844d0bee217402b894708f6036438784a712921bdc2358b2d128a139c51b40418a6e015c4a3847b0a7203644a2846b129100ae0198925004a1294019800102fa009401c810b0112113438080270066006c2fb85f90056249c01a804702322cb437b84b10a6e24d402085950c69011e0128027006600e408580890056249c56887010036084446b8041806a11342fb85f9008210dc1ee82f3191e1bdc25885370c6501062ee841317b900ae0008295081e0a7c2098577043a014c11683e901821fd2013c039004a009c015834d068222540aa89268057254c1a2802980b2226a013c01b0066009401c80410052042c023804d011211b44be8059000223fc013889b074a00ac4bf83e708f6322416f404d92c6129402c80d0808f0d3419a8047112e05544944047868e0d34023804d004e0554495404d874a22840aa8932808f042c044846d069a011c44f81551261011e23d8347069a0104014857700020a7c14a822d08a217dc0268027111a087416f86f7165a045c08a8887032622441c5855f008d01360aa805d125501060268155124900a608580291282034c4a48341011211c449d402980820144085805b066a0d1c1a0802900be019c035808901aa08f2035c47108d6255a033c9770472256a014c341068e0cd40858067011200a4238809f12ed00a6014827880cf022c2fe85fb047a25ac4b484711461017e02d8335000211ec02f88fb11960b7c644864680bf016c1a3804100a2042c044805d12ee11c413c405d80020a840aa87010942129414d8ca300be0a6c14f8bab1499016e020805100b30554496404182160d3419c83451302258c020895280a3042c44d88a3066a0d0444b8041112900e601284a50066000401c8178809b25041a68892807310542078413007201340fc805100b63232028c01b007201342af8549074101360198001004a12940ba404b8bba10dc52d83ea8073017400d4025804a01ac0b780388093250410e8980808f011c02487b309c21eda024c4e709c62002023c8030f7213944084039804a006c0358033007200042fd82950bee0a7c0ab8047114608ac03a40478116223c000888d112617f42fd829505360a7c2bb821d045a011c45285e3092201243fd87450896119c0924047811616ac12082610e7a01443f74039804a01ac00d803302ae000401c88ff008e01f40258906808f000447988f705420a6c14f834906860cdc02788f911f60e9c1d284670092011c45981f3120a098448481cd04821cd2025c00111e6012c47b8415081e104c08988f908ce0134388867701262422026c00111e623dc14d829f0092011c130890904821d2201cc02500d6006c0198157005600e403e804d009201e402c894b0142248202cc02b009a012403c829f053609840008295045a01644a08917043a09043f440598926000414f8295045a0164033821d0d9501e64a4891f0246267a024c29b053e16b412f804880cf247c10e80530e7e2444233804680b300ac2ad8949121e012c02c865700f10166045845f0bfa17ec2fb8c8f165a2b1c338893b0326119c033844b128a1d7c2718762809b00ac051804d127a243c02c86d2814700ac4a0898112c6245c55583e6809b00ac026896b122602861f3868116290136015804d098a195c32a8b2d0ce60f9c580891f133e024e2f1813480fb0094035801b0ab617dc2fc8696807301ac00d85f70bf200e4012806b003600cc2ad85f70bf218d42ad84930396055c20784130bc61304023801500fa0fb4184407d812601f41a1895b12ba1b6c488407d9302260c36d8916807304c401c406b804a01ac019807d0bf617f404581c900a101f62fb801b006617e403e84bd0c65024e4a0893b0686224a03ec08b000217f42fd81c9089612540b9406b804a00cc00d80010bf60a5414d85f7053e03c4115815d04be0124035806900eb179c0ea406b88260ff4000829f052a08ac492829b053e097c46f893704861faa034c00100d223dc483821f118101a645b821d0442231a033c4630a9a141a028c4b9164901262f1811a804b24bc0008033003601440bc808b0002240444e802b128617f42fd85f70bf2042c01288e90092019c06586570caa323c596867302620f9c4b9898b00d20224225896508f20c42034c001120211c423589550e42261a033c89d029625cc1a4897a804b042c0008901113a00ac4a18105052a0a7c01285ad01122634226897b00ce0d0c1a4895512e611c423680a3045a262c2f88987131208741f385670e8e120c2678b7480cf250c4bd800112020a5414f806712aa11c4116898b0be208743fd40678002240456888d0804b) (q (ReplayFast.packedGroup 6 0x18e4046407d8576108c03e80ca821f16ec53b410b83f6048425e817c81ff061c14882090376050401e801481bf13f4316865a818b202c437857b110102fe2708c96814312442f184cc812711ac269801e8007000c08b408b80060282044c003018901e6001808880eb000c05f406d800601e2035c00300e901a6001806c80cf000c0354061800601a202fc00300cd0176001806080b7000c02f405380060172028c00300b5013600180528093000c028404780060132020c003009100e600180468067000c020402d800600e2015c0030d99008e00180328043000c016401f800600aa00ac0230007005400140198ab6154432d4015802a07e4045810f0886006431c85f90876112400a82cd00b21ca406387410f021d5431e84470eea03fc00f872f01261d3413682bf02c613cc3b585770e3a1dba00ac01902ae057c0ab8019002a0a0c31e808a802b00542fc801f057a112421d8447088600840ac810b02ca186c15887290e6e1d543a68741016609b452480df14f505960ab808a82b3005415b815902ae00640afc639011505662fc82cb18f1055e0fd8014803f0adc63c4015802a07f400c815902ae1e1a00ac1fd089210ec22384430042005400f8165015e057c3c3416583fa157c2aa85490032111c221843b089200841288c2302b1057e2928b3e82b3111c221843b08921ca43c087370e5e2bc43b34157888e110c21d84490792168c29280210bd9055605780ca82a7048430e415187a20c7c0a840b9827202e40f6414b84122bba007c3d3001d05261e885d903fd05060fb8c76827b0aec13341358502063208ec2a50239046e152811a82670cdc0d6412d81d6198a049c5bd0125034e31680d281c3106c07040d1859a034202ac46500a9015e14c8056824f0a5412a41258556067a083c19b02590036083800c82470b14363411d84da065a08dc2bf040501e602e807880d30b2c0344119858a09fa02bc2a100ad045e0628624822b0f4406041138c56164a084c62d0c0d03ee0c386a881bf0a1435e867d0206091c3a640d98572037a00cc7870032036432d84fd01150366315877a803304240018015003e032c05780fb0c0e036400c8549167e077c05d4109800603640fe82cd0f0d041615d8423049103d613d80f4813f09b4154869b0c09024e085810f05961bf2001c00305061dea001c77b0b36000c2f181c9021603c413280930e99000e2cd84cb039203c408580030bbe2e5457a8b5517a22ddc55c4003821208c42f78109024e000c39f8571163d024e082809f01262bb204fc247013e2d32082cb93013e2bca07ac0eb16cd03862c7871c81bf07dc0f840d98bee0aec63c40d784361bfc32340d58c763242069c4e90c2e0a3c14c8c91081a136a068c5270c5103360d689d48197108c0d740c58b96171401540c1862e0fea05fc5bb0b06028431040b7830e029405b8ae8817b0bac1bd40a387a229da050c52f0a5600aa04fc243047e2d4a049caf304822b9a045c08d0e51022615c873304b23244278802a80fb00fc0df830b08e216ba03cc08b06d501d604580c480db022c06b406b8116037a034c08b0cc9019e04587d480c3022c189405f811614c202ec08b0a35016e04589bc80b3022c540405781160a4a029c08b16d901460458a96809b022c1f9404981160cc2023c08b16bd010604584f48073022c275403581160622019c08b0a9d00b604583a28057022c22540238116008a014c4cd0aba05ca013c5bb0c41009601d806106a60c8c40d8bed060d006e019801b0072042c012808908e2000414f8295045a009c2fc87fd021602242388068804b00a400d80270072042c01284a5006600042fe8415081e104c015871108fe00b41088035093e1b34034403588261054000840f0e2217ec2fb83f910a217c423885a707ba1a24202402d882600040198027052a0a7c01685ab07f208ac3fb402d811600e40158413082a00042078711004a009c08585fd0bf6242424f844b089a070a015c033004e000414a85f9053e08ac3fe802508aa00cc01381c3127a086c4654029804e0094019800111fe250422a802912c629ac37b8b2d0c8e233a014c00111fe00cc00d80270072042c14a85f9053e0224238822d00921ff200dc0270072042c01280330036000401588ff12a60104044802d0cae1bdc01a85ad11ce032c0144035800223fc22a8b83130500b600088ff006a11542fb8c8f165a0ddc51b8119005a0122020c00111fe00d422a85fb0bee258c5728a6b0422012437b8c8f165a057c1bb8a3707ba169c016c46b12fa192c27284e7125a01444b8402b804e00e40128033003600ac0168455008224ec4a78a6b0dee2cb432388c88083010449e847f0292231a020c4550bf617e4209805300820134604896b008e00d422a85fb0bee323c596815f06ee28dc08c83dd0422169c23589670c961394273892912c201462af885c809b11542fd85f70826225c4518ae514d6084437b8c8f165a057c1bb8a3707ba169c21b846b0bba227c1fc84e710a5011e37b8b8312da1774378404195a20554462402d80021054207841311f21c44604888d02aa23d2015c02700720094000802b11f223d4000810b01120554446802d008212c420386f88083000429b8057120a11ec29c80d9120611ac483402b8072042c0448027004a00cc00d85f70bf2) (ReplayFast.packedGroup 6 0x51c4094001856e02dc29481f7030e0b240cc8213028a000402481ba81cf0adc08c8c76816b09dc05a811901ce2cea109c1f70e09084628084ef0111083e0698aef0029077e270826d143d076e20e81de82570adc0954059841e01620c4cc1d08b62d2a01cc039031203cc146407b847e18ac03d417f815e024411e4109821217e414581ff03b62cac1808a5b06da05fa0fac3690479042615d8108838f14741ff81550642024c1ce41b783fe0e5406541b581d608c20cec2cb04d1056e1e881f5047505662e78277162d04ee1e58210827308d45be815a8267016c02881b6808307e402041298c26154c2d740cd86d20852041c319019a071c09981b480df04e4041806e80a717140d740278c5e0a040ac8c33004e1464094402d8866328200dcbed0276006a007c3c917da08842908369001e014c01682ff0de5056e153819c828f092c2888a6881370aac163809a820f080415586bf020e1a9431f41078d7a1afc0ad86ed028d038e1568218816b038c2c0409b8302138c04d8213020e02d204dcac5042e026a12ac255043f095c10f824284af0cec1a3834913b509561dd89ea84a719ac1f54251818a3002126c299053a09dc12f417f81a6069206ac2b504fa035205ec3bf017900f615d8423156e00f207fc6a50c9205fc07f4121898204840be418b83162b72125c2cb0cf509260628b1081ff0ae407f4247892a050a121cc0f18760d0c4f641e98572140c0a940cd8632071c0664151938e2e741a18bbc81ff06ec12685ae80cf05440334001800203fa04bc1e907f500d601a809684831044120416b882205aa02bc1f900ad00c60fd8030814f0394053400f8bf6003a10dc28104ad002e10d800a82b318bc0ac402f84da00ba120c40d04b5064e2e18192847f18ac01341298b0e165400f403d825200f40654037806e032a11ec23b0e45088e1d9814281ff061c07f420d844608e20a7c14f01f1082e21583fb085607a20a6c5fd0f85050e03484cc825730fc0c3814d027204ac30e8119041a012207fc1430546082c0a280fe847717dc20d8a7e847317e420b423183a6173c129403b80760faa045c1d30b9e06bc045414b86c20d9401f84c3061503b6076814a845b0ee41da867506de125c51f422b975e2ec41a08b98832b0a8c111819507f908a611483df07c22b5a114cc1307c62b0a0dcca5100c7018c0dc4223882615cc1514221882a0b6c00d4097802a046404b41938326065411d419b898e0a0c0cd421f869a0d044eb421583460142108c3170bad082624983fe8407149406885c50b9601b402481fb097a158a0fac41b06de008c1f641718572106c1e885c50b9601cc0b880230b5d07ce17e8362831b0ae42c6818c83570adc0d541f18b762cdc15b83af01d607c2087c5bb166e0adc389810f03df04640f741f183c60c840d541ef881604020f6c0e901ca046406541e789e201dc09e404d87960c5c02641c9884616fc0e48078839b07340ff41e388160ff20efcb4f14b60a2a0e6c9fb0515072e5a08a94839316d42ee81c48387061c0fa81c2838b01cc09e41bd8152047c0de41c3856e0bea086c10d07f506e619083fe82f70c5c0bd41af87ae29da0d6c0c101a703a406941ab820204660528118833f2cdc05b81190195061641c8835152a1fc20c1cb39027a13f431d412b830e07dc0dc411d82a601b2089c52703cd034e0728014812b0c5c1b1404d812a03a42eb400d8226003443a863110f214943ec85a9186e034c14785b3009a00cc10a4113822621e208cc0a90029044e00687a5011a18ac43a40dd88461644140827d19b6032a009c2bb0226004a039c50309e2007a02bc13900fe1b02018c4c705061672006c8770f4a003441f8879018e201c16182a905ae1afc3768a9510d600c43ff887480632bfc2d585a30a660b34063880710e618f459780bf0b6616e42ee882310c2292c1f7811d07aa0c0417f812b00a2015a006c83f0fbe1e940cf88790166031c40382c105520b5c35e86bf0cfa1a9c37680730a4a04fc64b8103152a208c2bb84570af221d4435826d04020374091862f14961da40c181850b5230dc1f783d30f8e16ac0368475023200345a4803115bd067e160887302ae02fc3e3828910c10036006824a833707ec36241998bf606aa0abc4e3194d00360ab800c824b0aa416082d10d7e138c0c0812509e503ee0fb80fa80e71494039887481ff012407f419782b61ae41114041808207ba0b2c2cb0b9e0592001c28f0c2e135c001405780ae07ca0c9c5bf0b6a007a0c6c5030b5d05c61b786dc82bf18f404641578efa1dc43c48193031a1db40af87830c5e1d5c0b88743152a1c943298c3d02ad064e3c48b2b011a1caa0c6c757031a1e0c20e81930ee21e2439883d1021e17e415b825b082d064e16184d90ee21ddc5958788831b0aec089878882eb06941db415585760c0c0ba80ca814f03a405340ab8bee108c1b4841707b20c84053c0cb0127029c055801480eb02241b1806988ca118c09e401d86420fea009c4230bee18ac0348b390cb630dc03c85830b1a024c03a841707b600740098154831318c401c85bf096505d60df813c82d7173c0b581d282e3031c39541498bee0524065416b875610020b2c6250c52149431e415f82be18ac3c4415f8cb62ce43c4877108d601d20acc51f004d055e1148738822f)))) (q (q (ReplayFast.packedGroup 6 0x1624145404386a201a425d8173012e10441e883d700fa1694023400980d2050c0508493078e0022017c00d0c7600540348001007a0aec2fb8087005e0b341d98173026e03e4018c0e500a60162017c00d010e07fc5c38b8d01f22acc06d80eb07c22084402883b005e1f7200ac001001a00c401b80f10196015c00a857d0f522154076807f0126073418280430c5a220a021c63b079e05640fe822b078a21ea00ac057006200dc21185f7001a00540aa83d11662073200ac05f0c5a00c40658037001a07fc02185490abe0414078800d03f201fc528801505ee05d200aca5101da005404883b680bf015c0188037001a017c0aa81490399017e006863b00ae00c406580f1006e000415d85f7008607f4166805f02b203bc030c273015e023c0ca405f801a00dc21185f7079e14cc05580cd0c01015e04380318576108c006803107a232dc0ff80f9007e034c0488239040900c6006803100a315f401ac0eb01f100c6006803100fa029c07c4031806200d431680410abe216412a821f17e20d145eb4041800200f40be4035800200f415d85f70c7605f40fe82cd02f207740ec80cf0c5100c604a800c803b27045c3833f1715004e0628b90801305cc123817c8003003400082b70012004c00e85bb03921eb408b805f03ee050409380fd01520294069805103661ac200ec01300120034000801d006a03940188050806b003403180ac803b0004009801d006a045c3d64035963a003200ec00d0012018c0cf8013801a000400985c3001230c40e485bb0f5a045c15b82af059e0192009c009055e003400082b7037232dc03180bb0c1a0dc4009801d003e045c01a80eb01e60b3c080840f054628ac26385f0806b0adc020401f8f261e443cd87ab03961e8a00ec5f7084607b40c6841707fe0a341eb83b100f200740e24013856e00340048001037232dc0588013165606d402b80db01e603c4144810100e6102c10583f907620c7c3148297057a0184046806d094a13042f38035032213740c5801e80db17c40bc8577022204fc406811b105501863f98845030a19e40814057801a002415b81b90083078c0804035806a325c1bf4035850a1b0c3278017992e21f443383c30a81002600082b7001a018400480350b6a1eb408b805f002e015c0c381f701ce0394577829702a60102032c19b0325015e00b8035001a00042e180090e2a01843d681170b6a16fc0cd806c802f000403080090f5a045c02b8001050600d400082b7002e003400485c3059e064c03087ad022e01fc0854043971e2acc5c38409171900d60308009001a000402187ad022e0adc03280e50232040420680310069019600680ad00871e7c006400980ca01840068001056e16ec0f8806f015a03cc07880e50512046465b8101081610341fc8035165630f4215811f008600240bc40738f261e443cd81450f5501be00680010b761e7a032c06100020034039808100ca16d403787ad022e07dc02f80e7016a039457740b5830e0a5c141808702160102037c0e9063a01ba040c073001a2c74000407380c2003400082b7016a020403980eb01e2039416781190202103401a806507ee064c26081f280e7003415b800100c202d404080c1081601ca032c065001902de3c981470f55020600b8713063a02042e182cf03260a0c265812106ca0d8c0988471193102d6006810f000102b61fe81e300e70f640d540658e260adc53b8b3703dd01860068001084607b40e483ff06422cdc0d5401d8b06182c652801e800301840328637003a061c00680b70f52057c07d81f7000214a42be8073018a10dc60081c30172083c14b812b03d501ce1e8818f035a0732032c061003a0adc00685a3187a2bfc10185cb0b8a154c08e40618f520074144800d03da02dc030801d001a2bfc0b885cb0b8a07140f485a480c3069c0c181f709fa036429481bd08e602e40e085a50ada083a00ec7a9003a057c05688830f5200740af800d039e149402688430afa1f8c14286bf0dda0b0c15b80b300c203cc0fd8065196e0314122888080cb003429280990152107c0e083bd018a10dc11985d7075a29ba030c2b701660a1435e86bf0cfa1a94376810301b6018465b80c5086e09146008b91101a20ac2aa82a50402065a030c2850d8619a435f86ed013202a420f80c303820c140628437048a2f6419f8856803b0a2400e84230f5201844218cbf034e13f42be82850d7e203c41682a5040207ec07f40619086037c00e857d001a07b43d4806101ee032c04c80a9038201f40f3807500ca1f6c431884901660f1420f406580ca1f8a030c84301be00742be800d03da1ea4065809900c1019643d80b30786107a030c2850d8619a403287db0fc20f0c0d0401d84ee018421187a9034e089c00681ed019602a405280ed002a0c8400e812f03520432032c0b303c2030a030c00d03da108c2fb812d01be074c2b285cf0596079c0b5852f0472068c1eb8073038a018423980b5053a06ac0ce8713064201941e7822c80eb0c5c03a83fe838304540e640b5856e02d40e042078502081c38b4185830a2a542cf883c84271f3c29f886883bf14143d14107855a041c16941bb89ce027450b4199818e1ea20a3ca950f45051616082ad0f4e1e840ef879481c702343d44049855a17fc420811710761ef454a818109c6038c38d86670d3e) (q (ReplayFast.packedGroup 6 0x304410e860b18250026000800d000601ec03e8005079e108c2fb89c505860b5c35f86c30d5e19a4005807101ee00dc0658099015e293c0488009076a0edc20b8b7907ae17c42c6805b018602cc3f3400b801a01ec16182d70d7e1abc1e7807d0012004c42c4009811a01ec2f3813d09ba21fc4348871017a2162002c00d02f6000e0068003000a002c004800f001a000c079800b001210dc02a8aba801f0a2c0b682488017001400180f704d60024005800f086e031462d89ff18ae0d3442187f9109a215c1618162801f002400180f3001a10741e8825307f9002e00180f7001a188c00283cb01c50026002800301e60034065865b001207fc0db803f038100260028b390cb611ac00182bb084603cc0068b4300ee0082002c00301ee03cc1358001001a001431e86370012005421b80c5001615642a1855b03a6003c4e58bc106922eda00ac41d05160f440258aba80170024002800301ee09ac0008437018a09dc005800f002a00644fc834713dd00661a68349189100564fa8c5306963102007c8330f7e1fe442b88190586041a005c63d0aa6157c00580190792031421b80150586003c5e389cb069a2f0200cc38b0d91002e062843700160f2400a850f05860b5435f86ed016e003c04183a709da05441a689ca802b1ef43cd8845037620da005c099077a0314421850f05860b5435f86c30dda19a405b800b001f1efc3fc8857020e2062004c00d000603cc002863d0c6e149409d4005801a108c0658005051607fc2cc803f001207d40e640098006003400280f302290016002863b000603cc006800900d21534018813c8013001431d800301960aec21180f7001204f409481bf00260d9c42a4009800a18ec00180cb0132000407b826b0012055442189c505860b54361866910aa004c1de855f0f52002e0a880c9069a0d145cd400980ee2d0c00180f7001a002c0158094800b000c06582bb149a03cc000800d000a07fc0a4812d157600fc30d8060800b18b400180f3001a003c0028069028602841044005801e000c0658005027a06fc316800d000200f407b80f304ee002410883cf10aa004e12a821f0026090c19f8c1680270d2c12e400f8006032c002813d037e0aec21180f7001a025403482770016186c04484d509a60832005c003001a03cc28e4005968618b400180f301ee2934065800502860554305800d000200f42118277001218640058b7910aa003c1c183ce801f087c3d4887b078a2952005c08310a900261ff8aff03fa05da002c07716860034002802b00e9001628e800c800700040068009000603c400280130afa1ea411b815f010a021c42a800b001e0732005c437018a2b8462b8b13002a316c0b4815d1696002c5c2401581ae0d040c44013800a000c0788009001a253400c828b03fe11c452d85a107fe10fc01240058012003431b800502ca15f2002c0090c6e18f4001800d000a004c20e83d1007604240e640138012031442188810586059a002c087000700340288009001a0014009800500120004071800d002a00740018bf5086e075423281ff087e03e422d80e901d6008c0fc8b948047274c42c8ca1069200a45f74003801a000c14580c5172215142a884bd0c4210f4044401d801a002400280e3002a004c21b80550145005600a8bf513a60f045fc40038bf210dc20e83d103fe0fd423880030481005629b8bf5002a006621b8250802b2fe419283dd08061adc222401385160942002c009001a293431e8637000a00542a1855b00320a2c0094019886e01540ff83f50c520a3c1204015800a003400486370c7a2934000801501f203ac14580c517e627445fb834d10661fe442b809f1031005607c80eb086e10741e881ff07ea012c22d867501a208ba002c0090c6e18f400680050a9a15642a183910099001600080090c7a18dc07c800d01ca03ac07483250a6e005421b80c5157a27440028a0d0126006422d803f02fa05e418581f9005900665fb8bf306c62f641fb816117fd00560ff81db08b606c4068817906363282002cbf3000a101c32c4009801a002459c865b08d600542be87a901d6023412780f9006e021c0e68030802b0054065803700122ce432d846b0002108c00680e3049e05fa00ac009002a007401180191729008e59c800d0cb6032c1c981ff168603e407280eb145603a4000803d057617dc020817903b23282010c021034a08f200ec0090cb6005427482bb0846003400e84b5006600840d7401d8012196c00a84e9049e0aec00680410aae075c1b3806b00f900560718009801a005403480090afa03ac00e871903a618ec2a684b7027a00bc0188023006e057402181cc805f00d4006401d80d21324045863a8013005403485f7001a0024316854d0a8604f400e803701e200bc0ae803103fe073438f83ff092212fc0158043849a2c9a018c5a507ae15a41fe402f896a0d641af83ff03fe12fc2e485a4803b005403482bb001a00bc00e8155196e03e401f80a7060d007601780150012156c2ac862d003a2162017c0150012003425a802f01f2029c0ad807c805f003400480150ab22da2004c01500d20004006863b001207f40b782cd04460ecc16682bb0bee03e407580308013003431d801500d2000401e82bb0bee0024043802f06b60d4425d8173008604dc16680f90196029c072814b00b2) (ReplayFast.packedGroup 4 0xb0c0ef8792800300142108003001a001c004800b108a1fcc0008003001a211c5958b1d0fae0b1c0598048801300142108003001a001c000800b0a1e000c006800f16562c7416182d70d7e1bb400482d70d7e1bb400980150fa2055c4044015952a1f74436809b0249004e16b86bd0d3a1f94059818114d2048c28881d31055003e161800b00020052005c005001a000c15d80a7051a017405380e10bee10841b4828d0346011c2ee860b038d0016001800d000a1074003c28b029a019a002c0050016001c0028001001e1ef43f9883b1066211441b857b013a139c54f86bb06f9003e0038005001a000c000800f05862cac009854704261f3200ac50f05ae004e35f86ed101e0794442400f8a1e0f3c2858225022e2c740fe82c305ae2ecc5df86c30c9e003c5e283470f7e215c29f8848801f129400b4007800a000c000800d000e002e00f879b0f560b0c000878f09b21e9c001800d02261eb2003c007062e021c14340098f6a1f3454a87c4800f142c11281170b76001c58e83170a3a07f40788ba7177e01144e44005801a000c000807d000a00243d180390f3a1e84175878f079e1e9c1df84e5182a3044606860b045100260068003007201f40028001007a000c1e7808d00121ef43f9883b1066210441b82eb078a13941418bd5009e))) (q (ReplayFast.packedGroup 2 0xe0008423001614dc001879b01aa1e94633801101321ea414082070436164406e81350b163384088846f0f1e0a5c09c81330f21000e000848f0005003615f879a801700243d4863103a20002004c001018e1e9a003c0bf0f41000e0cc8002800b0a04075814f01e900060068005001600043cd801b0f56) (q (ReplayFast.packedGroup 1 0xc13a82b30f4a001454240038f4a1e5400087a9001a1eb400187ab0f36009c00480070f5200043d680270012000c3d5879b0f2a003414484d90f1d) (ReplayFast.packedGroup 0 0x406387a90002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23044 : (runProg 6 (evenMask 217) (s23044,get4 s23044 0) p23044).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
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
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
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
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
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
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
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
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h47 h60 h64 h74 h76 h78 h80 h84 h103 h108
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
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
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u47 (R u45 Z2297 45) 47)
  have u37 := (R u47 (R u45 Z2303 45) 47)
  have u61 := (R u47 (R u45 Z2304 45) 47)
  have u13 := (R u47 (R u45 Z2305 45) 47)
  have u111 := (R u47 Z2382 47)
  have u48 := (R u47 (R u45 (R u15 Z2386 15) 45) 47)
  have u43 := (R u47 (R u45 (R u15 Z2395 15) 45) 47)
  have u63 := (R u47 (R u45 (R u15 Z2398 15) 45) 47)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s23044 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5621,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u29 Z1255 29),(R Z6931 u64 64),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2241 u111 111),(R Z7731 u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R (R (R Z3179 u46 46) u61 61) u64 64)⟩,⟨⟨(R u76 Z176 76),(R (R (R Z5866 u48 48) u60 60) u112 112),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u76 Z1455 76),Z7131,(R u76 Z1455 76),(R u76 Z1455 76)⟩,(R u49 Z2579 49),Z3489⟩,⟨⟨(R u78 (R (R Z722 u74 74) u77 77) 78),Z6380,(R u78 (R (R Z722 u74 74) u77 77) 78),(R u78 (R (R Z722 u74 74) u77 77) 78)⟩,⟨Z1756,Z7364,Z1756,Z1756⟩,Z2777,Z3823⟩,⟨⟨(R u29 Z1044 29),(R Z6644 u108 108),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1951,(R (R Z7617 u64 64) u108 108),Z1951,Z1951⟩,(R Z2972 u60 60),(R (R Z4702 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5688 u48 48) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1327,(R Z7040 u74 74),Z1327,Z1327⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7770,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R Z3258 u111 111)⟩,⟨⟨Z270,Z6016,Z270,Z270⟩,⟨(R u93 Z1497 93),(R Z7166 u64 64),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2617 113),Z3540⟩,⟨⟨(R u84 Z922 84),Z6444,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u103 Z1809 103),Z7514,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u103 Z2819 103),Z3877⟩,⟨⟨(R Z1118 u24 24),(R Z6708 u64 64),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u103 Z2006 103),(R Z7652 u24 24),(R u103 Z2006 103),(R u103 Z2006 103)⟩,Z2994,(R (R (R Z4871 u48 48) u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5743 u48 48) u96 96) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1369,Z7086,Z1369,Z1369⟩,⟨(R u113 Z2513 113),(R Z7800 u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3318⟩,⟨⟨Z366,(R Z6180 u74 74),Z366,Z366⟩,⟨(R u29 Z1555 29),(R Z7248 u74 74),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u84 Z2669 84),Z3616⟩,⟨⟨(R u84 Z972 84),(R Z6508 u108 108),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1832,Z7544,Z1832,Z1832⟩,(R (R Z2866 u24 24) u64 64),(R (R Z4450 u48 48) u112 112)⟩,⟨⟨Z1146,(R Z6818 u24 24),Z1146,Z1146⟩,⟨Z2043,(R (R Z7670 u24 24) u108 108),Z2043,Z2043⟩,Z3034,(R Z5470 u60 60)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5802 u43 43) u48 48) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1408,(R Z7108 u24 24),Z1408,Z1408⟩,⟨(R u49 Z2532 49),(R Z7848 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3375⟩,⟨⟨(R (R Z536 u12 12) u43 43),Z6252,(R (R Z536 u12 12) u43 43),(R (R Z536 u12 12) u43 43)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7291 u64 64) u74 74),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2748,Z3726⟩,⟨⟨(R u84 Z1027 84),Z6572,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1866 u108 108),(R Z7596 u64 64),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2887,(R Z4578 u60 60)⟩,⟨⟨Z1184,(R Z6847 u64 64),Z1184,Z1184⟩,⟨Z2151,Z7701,Z2151,Z2151⟩,Z3082,(R (R Z5577 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5643 u48 48) u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u93 Z1292 93),(R (R Z6975 u24 24) u108 108),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R (R Z2268 u12 12) u48 48) u60 60),Z7737,(R (R (R Z2268 u12 12) u48 48) u60 60),(R (R (R Z2268 u12 12) u48 48) u60 60)⟩,(R (R Z3183 u46 46) u61 61)⟩,⟨⟨Z194,(R Z5964 u74 74),Z194,Z194⟩,⟨(R u29 Z1474 29),Z7139,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2589 49),Z3496⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6396,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1762,Z7371,Z1762,Z1762⟩,Z2783,Z3843⟩,⟨⟨(R u93 Z1076 93),Z6660,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1962,(R Z7634 u24 24),Z1962,Z1962⟩,Z2978,(R (R (R Z4707 u48 48) u63 63) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5699 u48 48) u60 60) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1351,(R Z7045 u74 74),Z1351,Z1351⟩,⟨(R u49 Z2493 49),(R Z7776 u108 108),(R u49 Z2493 49),(R u49 Z2493 49)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u78 Z290 78),(R Z6036 u74 74),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u29 Z1504 29),(R Z7206 u74 74),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R (R Z2650 u20 20) u60 60),Z3575⟩,⟨⟨Z934,(R Z6460 u24 24),Z934,Z934⟩,⟨Z1820,(R Z7530 u64 64),Z1820,Z1820⟩,(R u103 Z2823 103),(R (R (R Z4030 u48 48) u72 72) u112 112)⟩,⟨⟨Z1127,(R Z6747 u64 64),Z1127,Z1127⟩,⟨(R u103 Z2013 103),(R Z7656 u24 24),(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2998,(R (R (R (R Z4895 u48 48) u60 60) u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5756 u48 48) u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1381,Z7096,Z1381,Z1381⟩,⟨(R u113 Z2519 113),Z7805,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3325⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z6196 u74 74),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1590 93),(R Z7261 u74 74),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u84 Z2673 84),Z3620⟩,⟨⟨Z988,Z6524,Z988,Z988⟩,⟨Z1836,(R Z7563 u64 64),Z1836,Z1836⟩,Z2875,Z4474⟩,⟨⟨Z1161,(R Z6824 u24 24),Z1161,Z1161⟩,⟨(R u103 Z2059 103),(R Z7680 u24 24),(R u103 Z2059 103),(R u103 Z2059 103)⟩,Z3041,(R (R Z5499 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5810 u48 48) u63 63) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1412,(R Z7112 u24 24),Z1412,Z1412⟩,(R u113 Z2552 113),Z3395⟩,⟨⟨(R u76 Z547 76),Z6272,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1712,Z7323,Z1712,Z1712⟩,Z2762,Z3756⟩,⟨⟨(R u84 Z1031 84),Z6588,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z7600,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u113 Z2921 113),(R (R Z4604 u48 48) u112 112)⟩,⟨⟨Z1193,(R Z6855 u64 64),Z1193,Z1193⟩,⟨(R Z2183 u108 108),Z7707,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3091,Z5588⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5648,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1307,Z6996,Z1307,Z1307⟩,⟨(R u109 Z2322 109),Z7743,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3206⟩,⟨⟨(R u65 Z227 65),(R Z5984 u24 24),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1485 93),(R Z7144 u64 64),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2603 113),Z3503⟩,⟨⟨Z883,Z6412,Z883,Z883⟩,⟨(R Z1788 u39 39),Z7390,(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2787,Z3855⟩,⟨⟨Z1091,Z6676,Z1091,Z1091⟩,⟨Z1967,(R Z7640 u24 24),Z1967,Z1967⟩,Z2985,(R (R (R Z4821 u48 48) u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5705 u60 60),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1357 u74 74),Z7057,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u49 Z2505 49),Z7785,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3301⟩,⟨⟨Z300,(R Z6104 u74 74),Z300,Z300⟩,⟨(R u93 Z1531 93),(R Z7219 u74 74),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R (R Z2654 u20 20) u60 60),Z3586⟩,⟨⟨(R Z957 u20 20),(R Z6476 u24 24),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1824,Z7535,Z1824,Z1824⟩,(R u103 Z2832 103),(R (R Z4351 u48 48) u112 112)⟩,⟨⟨Z1136,(R Z6778 u64 64),Z1136,Z1136⟩,⟨(R u103 Z2022 103),(R Z7661 u24 24),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R (R Z3023 u43 43) u60 60),Z5433⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5776 u43 43) u60 60),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1395,(R Z7100 u108 108),Z1395,Z1395⟩,⟨(R u49 Z2524 49),(R Z7817 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3337⟩,⟨⟨(R u65 Z447 65),(R Z6212 u74 74),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z7266 u74 74),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u113 Z2708 113),Z3641⟩,⟨⟨(R u84 Z1019 84),Z6540,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1847,(R Z7570 u24 24),Z1847,Z1847⟩,Z2879,(R Z4504 u60 60)⟩,⟨⟨(R Z1172 u24 24),Z6836,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z2110 109),(R (R Z7687 u24 24) u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3046,(R (R Z5516 u48 48) u112 112)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5846 u48 48) u63 63) u112 112),Z141,Z141⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),(R Z7116 u24 24),(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,(R u113 Z2556 113),Z3417⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z6292 u64 64),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1735,(R Z7335 u24 24),Z1735,Z1735⟩,Z2769,Z3773⟩,⟨⟨(R u84 Z1035 84),(R Z6604 u108 108),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z7604 u64 64),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u113 Z2934 113),(R (R (R Z4675 u43 43) u48 48) u112 112)⟩,⟨⟨Z1199,(R Z6862 u64 64),Z1199,Z1199⟩,⟨Z2229,(R Z7712 u108 108),Z2229,Z2229⟩,(R Z3102 u108 108),(R Z5599 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5667 u48 48) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1316,Z7029,Z1316,Z1316⟩,⟨(R u109 Z2360 109),(R (R Z7753 u64 64) u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3242⟩,⟨⟨Z247,Z6000,Z247,Z247⟩,⟨(R u93 Z1490 93),Z7150,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2613 113),Z3528⟩,⟨⟨(R Z907 u20 20),Z6428,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u103 Z1797 103),(R Z7500 u64 64),(R u103 Z1797 103),(R u103 Z1797 103)⟩,Z2815,Z3868⟩,⟨⟨Z1112,Z6692,Z1112,Z1112⟩,⟨Z1972,(R Z7644 u24 24),Z1972,Z1972⟩,Z2989,(R (R Z4849 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5723 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1362,Z7064,Z1362,Z1362⟩,⟨(R u113 Z2509 113),(R Z7795 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R u103 Z345 103),Z6132,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1535 93),(R (R (R Z7237 u24 24) u64 64) u74 74),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u84 Z2663 84),Z3596⟩,⟨⟨(R u84 Z968 84),(R (R Z6492 u24 24) u64 64),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1828,Z7540,Z1828,Z1828⟩,Z2841,(R (R Z4403 u48 48) u112 112)⟩,⟨⟨Z1142,(R Z6805 u64 64),Z1142,Z1142⟩,⟨(R (R u103 Z2028 103) u111 111),(R Z7665 u24 24),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,Z3030,Z5441⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5782 u48 48) u63 63) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1403,Z7104,Z1403,Z1403⟩,⟨(R u49 Z2528 49),Z7835,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3355⟩,⟨⟨(R Z483 u12 12),(R Z6228 u74 74),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z7271 u64 64) u74 74),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u113 Z2720 113),Z3651⟩,⟨⟨(R u84 Z1023 84),Z6556,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1854,Z7580,Z1854,Z1854⟩,Z2883,(R (R (R Z4536 u48 48) u96 96) u112 112)⟩,⟨⟨Z1179,(R Z6841 u108 108),Z1179,Z1179⟩,⟨(R u109 Z2122 109),Z7694,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3050,(R (R Z5546 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R (R (R Z5856 u43 43) u48 48) u63 63) u112 112),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z1448 84),Z7120,(R u84 Z1448 84),(R u84 Z1448 84)⟩,Z2575,Z3460⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),Z6364,(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨Z1750,(R Z7352 u64 64),Z1750,Z1750⟩,Z2773,Z3797⟩,⟨⟨(R u84 Z1039 84),(R Z6628 u64 64),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1943,Z7608,Z1943,Z1943⟩,Z2953,(R (R Z4696 u48 48) u112 112)⟩,⟨⟨(R u84 Z1234 84),Z6871,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z7722 u64 64),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,(R u109 (R u93 Z3147 93) 109),(R (R Z5612 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5623,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1281 93),Z6951,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R (R Z2264 u12 12) u43 43) u48 48),Z7733,(R (R (R Z2264 u12 12) u43 43) u48 48),(R (R (R Z2264 u12 12) u43 43) u48 48)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u84 Z177 84),(R (R (R (R Z5867 u48 48) u60 60) u63 63) u112 112),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 (R u76 Z1459 76) 84),Z7133,(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,(R u49 Z2586 49),Z3491⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z6384,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨Z1759,Z7365,Z1759,Z1759⟩,Z2778,Z3827⟩,⟨⟨(R u29 Z1056 29),(R Z6648 u108 108),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1954,Z7625,Z1954,Z1954⟩,Z2973,(R (R Z4703 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5693 u43 43) u48 48) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1329,(R (R Z7041 u24 24) u74 74),Z1329,Z1329⟩,⟨(R u109 (R u78 Z2365 78) 109),Z7772,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3259⟩,⟨⟨(R Z272 u14 14),Z6020,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z7169 u64 64),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,Z2626,Z3542⟩,⟨⟨(R u84 Z923 84),(R Z6448 u64 64),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1815,(R Z7521 u64 64),Z1815,Z1815⟩,Z2820,Z3878⟩,⟨⟨(R Z1119 u24 24),(R Z6712 u64 64),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z2007 103),(R (R Z7653 u24 24) u108 108),(R u103 Z2007 103),(R u103 Z2007 103)⟩,Z2995,(R (R (R Z4884 u48 48) u72 72) u112 112)⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R (R (R Z5744 u48 48) u60 60) u96 96) u112 112),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1370,Z7087,Z1370,Z1370⟩,⟨(R u113 Z2514 113),(R (R Z7802 u64 64) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3319⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z6184 u74 74),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z7249 u74 74),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,(R u84 Z2670 84),Z3617⟩,⟨⟨Z979,Z6512,Z979,Z979⟩,⟨Z1833,(R Z7545 u64 64),Z1833,Z1833⟩,Z2871,(R (R Z4451 u48 48) u112 112)⟩,⟨⟨Z1147,(R Z6819 u24 24),Z1147,Z1147⟩,⟨Z2046,(R (R (R Z7672 u24 24) u64 64) u108 108),Z2046,Z2046⟩,Z3035,(R (R Z5476 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5807 u48 48) u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1409,(R Z7109 u24 24),Z1409,Z1409⟩,(R u113 Z2549 113),Z3385⟩,⟨⟨(R u76 Z541 76),Z6256,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7311,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2749,Z3729⟩,⟨⟨(R u84 Z1028 84),(R Z6576 u108 108),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1868 u108 108),Z7597,(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2889,Z4582⟩,⟨⟨Z1186,Z6848,Z1186,Z1186⟩,⟨Z2152,Z7703,Z2152,Z2152⟩,Z3083,(R (R (R Z5578 u48 48) u60 60) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5644 u48 48) u60 60) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u93 Z1293 93),(R (R Z6981 u24 24) u64 64),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2314 109),(R Z7740 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3195⟩,⟨⟨(R u1 Z195 1),Z5968,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1477 29),Z7140,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2590 49),Z3498⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6400 u64 64),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1763,Z7373,Z1763,Z1763⟩,Z2784,Z3847⟩,⟨⟨(R u93 Z1077 93),Z6664,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1963,(R Z7635 u24 24),Z1963,Z1963⟩,Z2979,(R (R (R Z4708 u48 48) u63 63) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5700 u48 48) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1354 u74 74),Z7054,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u49 Z2494 49),(R Z7778 u108 108),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3291⟩,⟨⟨(R u78 Z291 78),Z6052,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u29 Z1505 29),(R Z7207 u74 74),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R Z2651 u20 20),Z3581⟩,⟨⟨Z936,(R Z6464 u24 24),Z936,Z936⟩,⟨Z1821,Z7531,Z1821,Z1821⟩,(R u103 Z2827 103),(R (R (R Z4031 u48 48) u72 72) u112 112)⟩,⟨⟨Z1132,(R (R Z6763 u64 64) u74 74),Z1132,Z1132⟩,⟨(R u103 Z2015 103),(R Z7657 u24 24),(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z2999,(R (R (R Z4896 u48 48) u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5759,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1382,Z7097,Z1382,Z1382⟩,⟨(R u113 Z2521 113),Z7810,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3326⟩,⟨⟨Z406,(R Z6200 u74 74),Z406,Z406⟩,⟨(R u93 Z1592 93),(R Z7262 u74 74),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u84 Z2674 84),Z3633⟩,⟨⟨(R u84 Z1016 84),Z6528,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1837,(R Z7565 u64 64),Z1837,Z1837⟩,Z2876,(R Z4492 u43 43)⟩,⟨⟨Z1166,(R Z6826 u24 24),Z1166,Z1166⟩,⟨(R u103 Z2062 103),(R (R Z7681 u24 24) u64 64),(R u103 Z2062 103),(R u103 Z2062 103)⟩,Z3042,(R (R (R Z5500 u48 48) u60 60) u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5838 u43 43) u48 48) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1413,(R Z7113 u24 24),Z1413,Z1413⟩,(R u113 Z2553 113),Z3397⟩,⟨⟨(R u76 Z548 76),Z6280,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1723,Z7324,Z1723,Z1723⟩,Z2763,Z3763⟩,⟨⟨(R u84 Z1032 84),Z6592,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u109 Z1905 109),Z7601,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2927 113),(R (R Z4654 u48 48) u112 112)⟩,⟨⟨Z1196,(R Z6856 u108 108),Z1196,Z1196⟩,⟨(R (R Z2184 u74 74) u108 108),Z7708,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,Z3093,(R Z5592 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5658 u48 48) u96 96) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1309,(R Z7008 u64 64),Z1309,Z1309⟩,⟨(R u109 Z2323 109),Z7745,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3207⟩,⟨⟨(R u65 Z232 65),Z5988,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1486 93),(R Z7145 u108 108),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2604 113),Z3505⟩,⟨⟨(R Z904 u20 20),Z6416,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1789 u43 43),(R Z7396 u64 64),(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R Z2809 u63 63),Z3857⟩,⟨⟨Z1095,Z6680,Z1095,Z1095⟩,⟨Z1968,(R Z7641 u24 24),Z1968,Z1968⟩,Z2986,(R (R (R Z4833 u48 48) u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5712 u48 48) u96 96) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1358 u74 74),Z7059,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u113 Z2506 113),(R Z7786 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3311 u112 112)⟩,⟨⟨(R u15 Z308 15),Z6116,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R (R Z7227 u24 24) u74 74),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,Z2659,Z3589⟩,⟨⟨(R Z959 u20 20),(R Z6480 u24 24),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1825,Z7537,Z1825,Z1825⟩,(R u103 Z2833 103),(R (R Z4352 u48 48) u112 112)⟩,⟨⟨Z1137,Z6796,Z1137,Z1137⟩,⟨(R (R u103 Z2024 103) u111 111),(R Z7662 u24 24),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,Z3026,Z5434⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5777 u43 43),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1400,Z7101,Z1400,Z1400⟩,⟨(R u49 Z2525 49),(R Z7820 u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3339⟩,⟨⟨(R (R Z455 u74 74) u77 77),(R Z6216 u74 74),(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z7267 u74 74),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u113 Z2713 113),Z3642⟩,⟨⟨(R u84 Z1020 84),(R Z6544 u108 108),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1848,(R Z7576 u24 24),Z1848,Z1848⟩,Z2880,(R (R (R Z4533 u48 48) u96 96) u112 112)⟩,⟨⟨(R Z1173 u24 24),(R Z6838 u64 64),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z2115 109),Z7688,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3047,(R Z5526 u43 43)⟩⟩,⟨⟨⟨Z148,(R (R (R Z5853 u43 43) u48 48) u112 112),Z148,Z148⟩,⟨(R u76 Z1442 76),(R (R Z7117 u24 24) u64 64),(R u76 Z1442 76),(R u76 Z1442 76)⟩,(R u113 Z2557 113),Z3418⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z6352,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1736,(R Z7341 u24 24),Z1736,Z1736⟩,Z2770,Z3774⟩,⟨⟨(R u84 Z1036 84),Z6608,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1924,(R Z7605 u108 108),Z1924,Z1924⟩,(R u113 Z2939 113),(R (R (R Z4676 u43 43) u48 48) u112 112)⟩,⟨⟨Z1200,(R Z6863 u108 108),Z1200,Z1200⟩,⟨Z2230,(R Z7715 u108 108),Z2230,Z2230⟩,(R Z3103 u108 108),(R (R (R Z5603 u48 48) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5669 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1321,(R Z7030 u64 64),Z1321,Z1321⟩,⟨(R u109 Z2361 109),Z7761,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3244⟩,⟨⟨Z251,(R Z6004 u108 108),Z251,Z251⟩,⟨(R u93 Z1492 93),(R (R Z7157 u64 64) u108 108),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2614 113),Z3531⟩,⟨⟨Z908,Z6432,Z908,Z908⟩,⟨Z1799,(R Z7503 u24 24),Z1799,Z1799⟩,(R u103 Z2816 103),Z3873⟩,⟨⟨Z1114,Z6696,Z1114,Z1114⟩,⟨Z1974,(R (R Z7645 u24 24) u108 108),Z1974,Z1974⟩,Z2990,(R (R (R (R Z4854 u48 48) u72 72) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5733 u48 48) u96 96) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1363,(R Z7067 u64 64),Z1363,Z1363⟩,⟨(R u113 Z2510 113),(R Z7797 u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R (R Z3315 u96 96) u112 112)⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z6148,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z7240 u74 74),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,(R u84 Z2664 84),Z3613⟩,⟨⟨(R u84 Z969 84),Z6496,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1829,Z7541,Z1829,Z1829⟩,Z2846,(R (R Z4404 u48 48) u112 112)⟩,⟨⟨Z1143,Z6808,Z1143,Z1143⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R Z7666 u24 24) u64 64),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,Z3031,(R Z5451 u60 60)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5783 u60 60),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1404,Z7105,Z1404,Z1404⟩,⟨(R u49 Z2529 49),(R Z7841 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3357⟩,⟨⟨Z512,(R (R Z6232 u64 64) u74 74),Z512,Z512⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z7277 u64 64) u74 74) u108 108),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,Z2731,Z3672⟩,⟨⟨(R u84 Z1024 84),Z6560,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1856,(R Z7587 u64 64),Z1856,Z1856⟩,Z2884,(R Z4568 u43 43)⟩,⟨⟨Z1180,Z6842,Z1180,Z1180⟩,⟨Z2133,(R Z7696 u64 64),Z2133,Z2133⟩,Z3051,(R (R Z5554 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R (R Z5863 u48 48) u60 60) u112 112),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u76 Z1449 76),Z7126,(R u76 Z1449 76),(R u76 Z1449 76)⟩,(R u49 Z2576 49),Z3462⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z6368,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1751,Z7353,Z1751,Z1751⟩,Z2774,Z3799⟩,⟨⟨(R u84 Z1040 84),(R Z6632 u108 108),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R (R Z1945 u37 37) u46 46),Z7609,(R (R Z1945 u37 37) u46 46),(R (R Z1945 u37 37) u46 46)⟩,Z2965,(R (R (R Z4698 u48 48) u60 60) u112 112)⟩,⟨⟨(R u84 Z1240 84),Z6876,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R (R Z2237 u108 108) u111 111),Z7725,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,(R u109 (R u93 Z3150 93) 109),(R Z5614 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5633 u48 48) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u93 Z1286 93),(R Z6958 u64 64),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R (R Z2266 u12 12) u43 43) u60 60),(R Z7734 u108 108),(R (R (R Z2266 u12 12) u43 43) u60 60),(R (R (R Z2266 u12 12) u43 43) u60 60)⟩,(R (R (R Z3181 u46 46) u61 61) u64 64)⟩,⟨⟨(R u84 (R u76 Z181 76) 84),(R (R (R Z5868 u48 48) u63 63) u112 112),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u29 Z1468 29),Z7137,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2587 49),Z3493⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6388,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1760,Z7366,Z1760,Z1760⟩,Z2781,Z3829⟩,⟨⟨(R u29 Z1057 29),(R (R Z6652 u64 64) u108 108),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1957,(R Z7631 u64 64),Z1957,Z1957⟩,Z2975,(R (R Z4704 u48 48) u112 112)⟩⟩,⟨⟨⟨Z35,(R (R Z5697 u43 43) u63 63),Z35,Z35⟩,⟨Z1342,(R Z7043 u74 74),Z1342,Z1342⟩,⟨(R u49 Z2490 49),Z7774,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3260 u111 111)⟩,⟨⟨(R u78 Z281 78),Z6024,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u29 Z1501 29),(R Z7172 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,Z2628,Z3564⟩,⟨⟨(R u84 Z924 84),(R Z6452 u24 24),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1818,Z7522,Z1818,Z1818⟩,(R u103 Z2821 103),Z3879⟩,⟨⟨(R Z1121 u24 24),(R Z6730 u64 64),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u103 Z2009 103),(R Z7654 u24 24),(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z2996,(R (R (R (R Z4889 u43 43) u48 48) u72 72) u112 112)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5745 u48 48) u96 96) u112 112),Z88,Z88⟩,⟨Z1374,(R Z7094 u64 64),Z1374,Z1374⟩,⟨(R u113 Z2515 113),Z7803,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3320⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z6188 u24 24) u74 74),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1564 29),(R Z7257 u74 74),(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2671,Z3618⟩,⟨⟨Z980,Z6516,Z980,Z980⟩,⟨Z1834,(R (R Z7551 u64 64) u108 108),Z1834,Z1834⟩,Z2873,(R Z4458 u60 60)⟩,⟨⟨Z1148,(R (R Z6822 u24 24) u108 108),Z1148,Z1148⟩,⟨Z2049,(R Z7673 u24 24),Z2049,Z2049⟩,Z3037,(R (R Z5489 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5808 u48 48) u60 60) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1410,(R Z7110 u24 24),Z1410,Z1410⟩,(R u113 Z2550 113),Z3392⟩,⟨⟨(R u76 Z542 76),Z6260,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7312,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2750,Z3730⟩,⟨⟨(R u84 Z1029 84),Z6580,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1869 u108 108),(R Z7598 u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2893,(R Z4588 u63 63)⟩,⟨⟨Z1190,(R Z6849 u108 108),Z1190,Z1190⟩,⟨Z2170,(R Z7704 u64 64),Z2170,Z2170⟩,Z3087,(R (R Z5579 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5645 u48 48) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1299 93),Z6989,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2315 109),(R Z7741 u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3202⟩,⟨⟨(R u65 Z221 65),Z5976,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z7141,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u49 Z2591 49),Z3500⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6404 u24 24),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1765,(R Z7376 u64 64),Z1765,Z1765⟩,Z2785,Z3849⟩,⟨⟨(R u93 Z1082 93),Z6668,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1964,(R (R Z7636 u24 24) u108 108),Z1964,Z1964⟩,Z2983,(R (R Z4728 u60 60) u63 63)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5701 u48 48) u63 63) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1355,Z7055,Z1355,Z1355⟩,⟨(R u49 Z2496 49),(R (R Z7781 u64 64) u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3292⟩,⟨⟨(R u78 Z293 78),Z6080,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u29 Z1507 29),(R (R Z7214 u64 64) u74 74),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R (R Z2652 u20 20) u60 60),Z3582⟩,⟨⟨Z953,(R (R Z6468 u24 24) u108 108),Z953,Z953⟩,⟨Z1822,(R Z7532 u108 108),Z1822,Z1822⟩,(R u103 Z2829 103),Z4314⟩,⟨⟨Z1133,Z6766,Z1133,Z1133⟩,⟨(R u103 Z2016 103),(R (R Z7659 u24 24) u64 64),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R (R (R Z3020 u43 43) u60 60) u63 63),(R (R (R (R Z4897 u48 48) u63 63) u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5769 u48 48) u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1383,Z7098,Z1383,Z1383⟩,⟨Z2522,Z7813,Z2522,Z2522⟩,Z3328⟩,⟨⟨(R u1 Z408 1),(R Z6204 u74 74),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1594 93),(R Z7263 u74 74),(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2675,Z3637⟩,⟨⟨(R u84 Z1017 84),(R Z6532 u64 64),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1838,(R Z7567 u24 24),Z1838,Z1838⟩,Z2877,(R (R Z4494 u48 48) u112 112)⟩,⟨⟨Z1167,(R (R Z6828 u24 24) u64 64),Z1167,Z1167⟩,⟨Z2068,(R (R Z7684 u24 24) u64 64),Z2068,Z2068⟩,Z3043,(R (R Z5501 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5843 u48 48) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1414,(R Z7114 u24 24),Z1414,Z1414⟩,(R u113 Z2554 113),Z3412⟩,⟨⟨Z554,Z6284,Z554,Z554⟩,⟨Z1733,(R Z7332 u24 24),Z1733,Z1733⟩,Z2764,Z3765⟩,⟨⟨(R u84 Z1033 84),Z6596,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u109 Z1906 109),Z7602,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2928 113),(R (R Z4655 u48 48) u112 112)⟩,⟨⟨Z1197,Z6857,Z1197,Z1197⟩,⟨(R (R Z2185 u74 74) u108 108),Z7709,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,Z3096,(R (R Z5593 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5665,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1310,(R (R Z7021 u64 64) u108 108),Z1310,Z1310⟩,⟨(R u109 Z2325 109),(R Z7747 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3208⟩,⟨⟨(R u65 Z233 65),Z5992,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1488 93),Z7146,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2605 113),Z3506⟩,⟨⟨(R Z905 u20 20),Z6420,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R Z1791 u39 39) u43 43),Z7492,(R (R Z1791 u39 39) u43 43),(R (R Z1791 u39 39) u43 43)⟩,(R Z2810 u39 39),Z3861⟩,⟨⟨Z1101,Z6684,Z1101,Z1101⟩,⟨Z1969,(R (R Z7642 u24 24) u64 64),Z1969,Z1969⟩,Z2987,(R (R (R Z4844 u48 48) u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5718 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1359 u74 74),Z7060,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u113 Z2507 113),Z7789,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3312 u96 96)⟩,⟨⟨(R Z323 u39 39),Z6120,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1533 93),(R (R Z7229 u24 24) u74 74),(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2660,Z3591⟩,⟨⟨(R Z960 u20 20),(R Z6484 u24 24),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1826,(R Z7538 u64 64),Z1826,Z1826⟩,Z2835,Z4374⟩,⟨⟨Z1139,Z6797,Z1139,Z1139⟩,⟨(R (R u103 Z2025 103) u111 111),(R Z7663 u24 24),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,Z3028,(R (R Z5438 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z5780 u48 48) u60 60) u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1401,Z7102,Z1401,Z1401⟩,⟨(R u49 Z2526 49),(R Z7825 u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3351⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R Z6220 u74 74),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z7268 u74 74),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2714 113),Z3647⟩,⟨⟨(R u84 Z1021 84),Z6548,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1850,(R (R Z7577 u24 24) u64 64),Z1850,Z1850⟩,Z2881,(R (R (R Z4534 u48 48) u96 96) u112 112)⟩,⟨⟨Z1175,Z6839,Z1175,Z1175⟩,⟨(R u109 Z2116 109),Z7689,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3048,(R (R Z5527 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R (R (R Z5854 u43 43) u48 48) u60 60) u112 112),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1443,Z7118,Z1443,Z1443⟩,(R u113 Z2558 113),Z3422⟩,⟨⟨(R u76 Z599 76),(R Z6356 u24 24),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1737,(R (R Z7342 u24 24) u64 64),Z1737,Z1737⟩,Z2771,Z3793⟩,⟨⟨(R u84 Z1037 84),Z6612,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1936,Z7606,Z1936,Z1936⟩,Z2942,(R (R Z4694 u48 48) u112 112)⟩,⟨⟨(R u84 Z1228 84),(R Z6866 u108 108),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2231,(R (R Z7717 u64 64) u108 108),Z2231,Z2231⟩,(R Z3104 u108 108),Z5610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5671 u63 63),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1322,(R Z7035 u64 64),Z1322,Z1322⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7767 u64 64),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3246⟩,⟨⟨Z263,Z6008,Z263,Z263⟩,⟨(R u93 Z1493 93),(R Z7162 u64 64),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2615 113),Z3536⟩,⟨⟨(R u84 Z920 84),Z6436,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1800,(R Z7504 u24 24),Z1800,Z1800⟩,Z2817,Z3874⟩,⟨⟨(R Z1116 u24 24),(R Z6700 u64 64),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1975,(R Z7646 u24 24),Z1975,Z1975⟩,Z2991,(R (R (R Z4863 u48 48) u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5734 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1365,(R Z7083 u24 24),Z1365,Z1365⟩,⟨(R u113 Z2511 113),(R Z7798 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨Z354,Z6152,Z354,Z354⟩,⟨Z1553,(R Z7245 u74 74),Z1553,Z1553⟩,(R u84 Z2667 84),Z3614⟩,⟨⟨(R u84 Z970 84),Z6500,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1830,Z7542,Z1830,Z1830⟩,Z2852,Z4422⟩,⟨⟨Z1144,Z6809,Z1144,Z1144⟩,⟨Z2030,(R (R Z7667 u24 24) u108 108),Z2030,Z2030⟩,Z3032,(R (R (R Z5459 u48 48) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5784,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1406,(R Z7106 u64 64),Z1406,Z1406⟩,⟨(R u49 Z2530 49),Z7844,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3359⟩,⟨⟨(R u15 Z524 15),Z6244,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7285 u74 74),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2734,Z3675⟩,⟨⟨(R u84 Z1025 84),Z6564,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1857,Z7588,Z1857,Z1857⟩,Z2885,(R (R Z4572 u48 48) u112 112)⟩,⟨⟨Z1181,Z6845,Z1181,Z1181⟩,⟨Z2136,Z7697,Z2136,Z2136⟩,Z3079,(R (R Z5567 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),(R (R Z5864 u48 48) u112 112),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R u84 (R u76 Z1453 76) 84),(R Z7127 u64 64),(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,(R u49 Z2577 49),Z3465⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z6372,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1754,(R Z7361 u64 64),Z1754,Z1754⟩,Z2775,Z3800⟩,⟨⟨(R u84 Z1041 84),(R Z6636 u108 108),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1947 u37 37),Z7610,(R Z1947 u37 37),(R Z1947 u37 37)⟩,(R Z2969 u60 60),(R (R (R Z4699 u48 48) u60 60) u112 112)⟩,⟨⟨(R (R Z1251 u72 72) u96 96),(R Z6877 u64 64),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z7726 u64 64),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,(R u109 (R u93 Z3151 93) 109),(R Z5616 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z5638 u43 43) u48 48) u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u93 Z1287 93),(R Z6970 u64 64),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R (R (R Z2267 u12 12) u43 43) u48 48) u60 60),Z7735,(R (R (R (R Z2267 u12 12) u43 43) u48 48) u60 60),(R (R (R (R Z2267 u12 12) u43 43) u48 48) u60 60)⟩,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z5956,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u29 Z1470 29),(R Z7138 u108 108),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u49 Z2588 49),Z3495⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6392,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1761,(R Z7369 u64 64),Z1761,Z1761⟩,Z2782,Z3830⟩,⟨⟨(R u93 Z1070 93),Z6656,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1961,(R Z7633 u24 24),Z1961,Z1961⟩,Z2976,(R (R (R Z4706 u48 48) u63 63) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5698 u48 48) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1348,(R Z7044 u74 74),Z1348,Z1348⟩,⟨(R u49 Z2492 49),(R Z7775 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R Z3261 u111 111)⟩,⟨⟨(R u78 Z282 78),(R Z6028 u64 64),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u29 Z1502 29),(R Z7180 u74 74),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R Z2649 u60 60),Z3572⟩,⟨⟨Z927,(R Z6456 u24 24),Z927,Z927⟩,⟨Z1819,Z7523,Z1819,Z1819⟩,Z2822,Z3881⟩,⟨⟨Z1125,(R Z6736 u24 24),Z1125,Z1125⟩,⟨(R u103 Z2010 103),(R Z7655 u24 24),(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2997,(R (R (R Z4894 u48 48) u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R (R Z5746 u48 48) u63 63) u96 96) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1380,(R Z7095 u24 24),Z1380,Z1380⟩,⟨(R u113 Z2517 113),Z7804,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3324⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z6192 u74 74),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z7259 u74 74),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,(R u84 Z2672 84),Z3619⟩,⟨⟨Z981,Z6520,Z981,Z981⟩,⟨Z1835,Z7559,Z1835,Z1835⟩,Z2874,(R Z4459 u60 60)⟩,⟨⟨Z1160,(R Z6823 u24 24),Z1160,Z1160⟩,⟨(R u103 Z2057 103),(R Z7675 u24 24),(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z3038,(R (R (R Z5494 u43 43) u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5809 u48 48) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1411,(R (R Z7111 u24 24) u108 108),Z1411,Z1411⟩,(R u113 Z2551 113),Z3393⟩,⟨⟨(R u76 Z546 76),(R Z6268 u108 108),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7320 u24 24),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2754,Z3732⟩,⟨⟨(R u84 Z1030 84),Z6584,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1870 u108 108),Z7599,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u49 Z2895 49),(R (R Z4602 u48 48) u112 112)⟩,⟨⟨Z1191,Z6850,Z1191,Z1191⟩,⟨Z2179,Z7706,Z2179,Z2179⟩,Z3089,(R (R (R Z5580 u48 48) u63 63) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5646 u48 48) u63 63) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1304,(R Z6991 u64 64),Z1304,Z1304⟩,⟨(R u109 Z2316 109),Z7742,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3205⟩,⟨⟨(R u65 Z226 65),Z5980,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1484 93),Z7143,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2602 113),Z3501⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6408,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1786 u39 39) u43 43),(R (R Z7382 u64 64) u108 108),(R (R Z1786 u39 39) u43 43),(R (R Z1786 u39 39) u43 43)⟩,Z2786,Z3854⟩,⟨⟨(R u93 Z1083 93),(R Z6672 u64 64),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1966,(R Z7637 u24 24),Z1966,Z1966⟩,Z2984,(R (R (R Z4808 u48 48) u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5704 u63 63),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1356 u74 74),(R Z7056 u24 24),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u49 Z2497 49),Z7783,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3295⟩,⟨⟨(R Z296 u72 72),Z6084,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1509 29),(R Z7218 u74 74),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R (R Z2653 u20 20) u60 60),Z3585⟩,⟨⟨Z954,(R Z6472 u24 24),Z954,Z954⟩,⟨Z1823,Z7533,Z1823,Z1823⟩,(R u103 Z2830 103),(R (R Z4350 u48 48) u112 112)⟩,⟨⟨Z1134,Z6770,Z1134,Z1134⟩,⟨(R u103 Z2019 103),(R (R Z7660 u24 24) u108 108),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R (R Z3021 u60 60) u63 63),(R (R Z5426 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5771 u60 60),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1394,Z7099,Z1394,Z1394⟩,⟨(R u49 Z2523 49),(R Z7816 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3335⟩,⟨⟨(R u65 Z446 65),(R (R Z6208 u74 74) u108 108),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R Z7264 u64 64) u74 74),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,(R u49 Z2682 49),Z3639⟩,⟨⟨(R u84 Z1018 84),Z6536,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1845,(R Z7569 u24 24),Z1845,Z1845⟩,Z2878,(R (R Z4496 u48 48) u112 112)⟩,⟨⟨(R Z1169 u24 24),Z6829,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R Z2082 u72 72) u112 112),(R (R Z7686 u24 24) u64 64),(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,Z3044,(R (R (R Z5502 u48 48) u63 63) u112 112)⟩⟩,⟨⟨⟨Z139,(R (R (R Z5844 u48 48) u60 60) u112 112),Z139,Z139⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R Z7115 u24 24),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,(R u113 Z2555 113),Z3413⟩,⟨⟨(R Z564 u79 79),Z6288,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1734,(R Z7334 u24 24),Z1734,Z1734⟩,Z2768,Z3767⟩,⟨⟨(R u84 Z1034 84),(R Z6600 u64 64),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z7603,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u113 Z2933 113),(R (R (R Z4674 u43 43) u48 48) u112 112)⟩,⟨⟨Z1198,Z6860,Z1198,Z1198⟩,⟨(R (R Z2188 u74 74) u108 108),(R Z7711 u64 64),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,(R Z3101 u108 108),(R Z5595 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5666 u43 43),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1311,Z7028,Z1311,Z1311⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),(R Z7748 u108 108),(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,Z3209⟩,⟨⟨(R Z244 u77 77),Z5996,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1489 93),Z7148,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2612 113),Z3527⟩,⟨⟨(R Z906 u20 20),(R Z6424 u108 108),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u103 Z1796 103),Z7493,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R (R Z2813 u39 39) u63 63),Z3866⟩,⟨⟨Z1102,(R Z6688 u64 64),Z1102,Z1102⟩,⟨Z1971,(R Z7643 u24 24),Z1971,Z1971⟩,Z2988,(R (R Z4846 u60 60) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5720 u48 48) u96 96) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1360,Z7062,Z1360,Z1360⟩,⟨(R u113 Z2508 113),Z7792,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u103 Z342 103),(R Z6124 u24 24),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R (R Z7230 u24 24) u74 74),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,(R u84 Z2661 84),Z3594⟩,⟨⟨(R u84 Z967 84),(R Z6488 u24 24),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1827,(R Z7539 u108 108),Z1827,Z1827⟩,Z2840,(R (R Z4402 u48 48) u112 112)⟩,⟨⟨Z1140,Z6798,Z1140,Z1140⟩,⟨(R (R u103 Z2027 103) u111 111),(R Z7664 u24 24),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,Z3029,Z5439⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5781 u48 48) u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1402,Z7103,Z1402,Z1402⟩,⟨(R u49 Z2527 49),(R (R Z7831 u64 64) u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3352⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R Z6224 u74 74),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z7269 u74 74),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u113 Z2719 113),Z3649⟩,⟨⟨(R u84 Z1022 84),Z6552,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1851,Z7579,Z1851,Z1851⟩,Z2882,(R (R (R Z4535 u48 48) u96 96) u112 112)⟩,⟨⟨Z1177,Z6840,Z1177,Z1177⟩,⟨(R u109 Z2121 109),(R Z7690 u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3049,(R (R (R Z5537 u48 48) u96 96) u112 112)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z5855 u43 43) u48 48) u112 112),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 (R u76 Z1447 76) 84),Z7119,(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,Z2574,Z3427⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z6360,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1749,Z7345,Z1749,Z1749⟩,Z2772,Z3794⟩,⟨⟨(R u84 Z1038 84),Z6620,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1937,Z7607,Z1937,Z1937⟩,Z2946,(R (R Z4695 u48 48) u112 112)⟩,⟨⟨Z1231,(R (R Z6868 u64 64) u108 108),Z1231,Z1231⟩,⟨Z2235,Z7720,Z2235,Z2235⟩,(R u109 (R u93 Z3141 93) 109),(R Z5611 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5675 u48 48) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1323,(R Z7037 u74 74),Z1323,Z1323⟩,⟨(R u109 Z2363 109),(R Z7769 u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3255⟩,⟨⟨(R Z268 u14 14),Z6012,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u93 Z1495 93),Z7165,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2616 113),Z3538⟩,⟨⟨(R u84 Z921 84),Z6440,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u103 Z1808 103),(R (R Z7511 u24 24) u64 64),(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2818,Z3875⟩,⟨⟨(R Z1117 u24 24),Z6704,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 Z2004 103),(R (R Z7651 u24 24) u64 64),(R u103 Z2004 103),(R u103 Z2004 103)⟩,Z2993,(R Z4866 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z5738 u43 43) u48 48) u96 96) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1368,Z7085,Z1368,Z1368⟩,⟨(R u113 Z2512 113),(R Z7799 u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3317⟩,⟨⟨Z360,(R Z6168 u64 64),Z360,Z360⟩,⟨(R u29 Z1554 29),(R (R Z7247 u64 64) u74 74),(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2668,Z3615⟩,⟨⟨(R u84 Z971 84),Z6504,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1831,Z7543,Z1831,Z1831⟩,(R (R Z2864 u24 24) u64 64),Z4430⟩,⟨⟨Z1145,(R Z6817 u64 64),Z1145,Z1145⟩,⟨Z2042,(R (R Z7668 u24 24) u108 108),Z2042,Z2042⟩,Z3033,(R (R Z5468 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5787 u60 60) u63 63),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1407,(R Z7107 u24 24),Z1407,Z1407⟩,⟨(R u49 Z2531 49),Z7846,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3373⟩,⟨⟨(R u15 Z529 15),(R Z6248 u24 24),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7289 u64 64) u74 74),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2743,Z3677⟩,⟨⟨(R u84 Z1026 84),(R Z6568 u64 64),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1860,Z7589,Z1860,Z1860⟩,Z2886,Z4574⟩,⟨⟨Z1182,Z6846,Z1182,Z1182⟩,⟨Z2150,Z7699,Z2150,Z2150⟩,Z3080,(R (R (R Z5572 u43 43) u48 48) u112 112)⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),(R (R (R Z5865 u48 48) u63 63) u112 112),(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R u84 Z1454 84),Z7128,(R u84 Z1454 84),(R u84 Z1454 84)⟩,(R u49 Z2578 49),Z3488⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R Z6376 u108 108),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1755,Z7362,Z1755,Z1755⟩,Z2776,Z3818⟩,⟨⟨Z1042,(R Z6640 u108 108),Z1042,Z1042⟩,⟨(R (R Z1948 u37 37) u46 46),(R Z7611 u64 64),(R (R Z1948 u37 37) u46 46),(R (R Z1948 u37 37) u46 46)⟩,(R Z2970 u60 60),(R (R (R Z4700 u48 48) u60 60) u112 112)⟩,⟨⟨Z1254,(R Z6882 u64 64),Z1254,Z1254⟩,⟨(R (R Z2240 u108 108) u111 111),Z7730,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,Z3158,(R (R Z5620 u48 48) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23044 ok23044)
