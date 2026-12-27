import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s40189 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391773) (lf 1153011673955860492) (lf 57349)) (node (lf 1368103) (lf 16107044931) (lf 1368103) (lf 1368103)) (node (lf 680003) (lf 7896026213243641315372) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 137998105182220) (lf 1892455) (lf 1892455))) (node (node (lf 9740205152082650513412) (lf 3424599) (lf 1153055654958497812) (lf 9740205152082650513412)) (node (lf 26941055082509) (lf 9297978754052024352796) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306960629957) (lf 7896125293534955274286) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057823949) (lf 1071941933532561430) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11745222791) (lf 711654507528044572) (lf 91264834207782) (lf 11745222791)) (node (lf 12282405043) (lf 9297942726354516951070) (lf 12282405043) (lf 12282405043)) (node (lf 14430134423) (lf 7896107283534492270646) (lf 14430134423) (lf 14430134423)) (node (lf 7986913395) (lf 107762542051396) (lf 7986913395) (lf 7986913395))) (node (node (lf 237595) (lf 900815593925050414) (lf 140753058463824) (lf 237595)) (node (lf 1548467) (lf 7527055300772736909352) (lf 1548467) (lf 1548467)) (node (lf 14967038111) (lf 131955086458956) (lf 14967038111) (lf 14967038111)) (node (lf 14093884496544902529118) (lf 1152998479547695112) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1335435) (lf 3211559) (lf 6125057700878335901710) (lf 1335435)) (node (lf 127005875364007) (lf 8855148809891132719132) (lf 127005875364007) (lf 127005875364007)) (node (lf 1892553) (lf 9298059827641410191404) (lf 1892553) (lf 1892553)) (node (lf 1892519) (lf 1130494775464869902) (lf 1892519) (lf 1892519))) (node (node (lf 13624500363) (lf 3539297) (lf 972859988790345750) (lf 13624500363)) (node (lf 846771849111306380) (lf 112160655638556) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 62127843418185) (lf 9372026949020989390894) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826572574767) (lf 1044925283906158628) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7748434236364146507923) (lf 10940022812) (lf 9002983976757023670310) (lf 7748434236364146507923)) (node (lf 134702322573477) (lf 100066161770526) (lf 134702322573477) (lf 134702322573477)) (node (lf 778333) (lf 9372026953419035902006) (lf 778333) (lf 778333)) (node (lf 16980549875) (lf 140754334285892) (lf 16980549875) (lf 16980549875))) (node (node (lf 1302559) (lf 12080021539) (lf 9076870070726705397868) (lf 1302559)) (node (lf 4362575917) (lf 9297978760649094119464) (lf 4362575917) (lf 4362575917)) (node (lf 17248821465) (lf 138553498501216) (lf 17248821465) (lf 17248821465)) (node (lf 141304359002305) (lf 8559964864919107715080) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 10000343173) (lf 3277107) (lf 7969876223440722624526) (lf 10000343173)) (node (lf 7046766631) (lf 7084324429206577840156) (lf 7046766631) (lf 7046766631)) (node (lf 48933703852041) (lf 9298239971626505338924) (lf 48933703852041) (lf 48933703852041)) (node (lf 132506789159081) (lf 140747891392526) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10537246853) (lf 3244399) (lf 7231871364596804927524) (lf 10537246853)) (node (lf 61026049777679) (lf 6346436652957855711262) (lf 61026049777679) (lf 61026049777679)) (node (lf 14564352197) (lf 9298023803242437673012) (lf 14564352197) (lf 14564352197)) (node (lf 140203773485231) (lf 972868789379727398) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 2080563207) (lf 774711505823563816) (lf 1062968266563715120) (lf 2080563207)) (node (lf 65424633258023) (lf 8855355976573503766558) (lf 65424633258023) (lf 65424633258023)) (node (lf 1728667) (lf 9298122889031309770816) (lf 1728667) (lf 1728667)) (node (lf 140204310421687) (lf 1130531064315183192) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1843393) (lf 918839882200670272) (lf 1843393) (lf 1843393)) (node (lf 12684992669) (lf 8265105207707556298792) (lf 12684992669) (lf 12684992669)) (node (lf 1925349) (lf 85221278351368) (lf 1925349) (lf 1925349)) (node (lf 3219847) (lf 74772159791112) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617434119) (lf 3260741) (lf 8781325800401094754324) (lf 2617434119)) (node (lf 92919873962120) (lf 9297942725255005323292) (lf 92919873962120) (lf 92919873962120)) (node (lf 15772262603) (lf 7896026214343152943150) (lf 15772262603) (lf 15772262603)) (node (lf 68726792478765) (lf 1062934734143586324) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1215997189164187654) (lf 3342711) (lf 7969876235535350530084) (lf 1215997189164187654)) (node (lf 35737416622121) (lf 7379472335485979164702) (lf 35737416622121) (lf 35737416622121)) (node (lf 1098999269854691476) (lf 8855446060660679245876) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 62129722499121) (lf 10402529328) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 963870386419851410) (lf 900814494413422636) (lf 140750642348100) (lf 963870386419851410)) (node (lf 450613) (lf 138549069316126) (lf 450613) (lf 450613)) (node (lf 1810589) (lf 9371909869724328706120) (lf 1810589) (lf 1810589)) (node (lf 2056435) (lf 140753058881640) (lf 2056435) (lf 2056435))) (node (node (lf 88255274414894044026257412) (lf 963882476215304259) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575583) (lf 7895990184446622285868) (lf 12953575583) (lf 12953575583)) (node (lf 7315693637) (lf 1107970729612066824) (lf 7315693637) (lf 7315693637)) (node (lf 3227913) (lf 1153049057083326472) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 155659) (lf 3359007) (lf 882782498147827724) (lf 155659)) (node (lf 56628003266567) (lf 17046986878) (lf 56628003266567) (lf 56628003266567)) (node (lf 97926681079912863791333380) (lf 9297978762848117375020) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986864231) (lf 1062934733606715404) (lf 7986864231) (lf 7986864231))) (node (node (lf 13490004101) (lf 3277145) (lf 738672807629848598) (lf 13490004101)) (node (lf 90671650296583557193433100) (lf 7896071240443822080028) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 990904631520952460) (lf 9298077843139431333934) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507057627309) (lf 140747891458070) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1171593) (lf 783712100156727324) (lf 140748628820006) (lf 1171593)) (node (lf 16308953267) (lf 7379508364282998194206) (lf 16308953267) (lf 16308953267)) (node (lf 9076798002144061571222) (lf 8855355989767643299894) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577896691) (lf 1130522266879852612) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269907) (lf 1008901984982138926) (lf 140753326932048) (lf 1269907)) (node (lf 1564851) (lf 95668786282536) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 8855446079352376918102) (lf 1843297) (lf 1843297)) (node (lf 115457101795695841518534718) (lf 5534689829625983565832) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 872488965) (lf 3326247) (lf 8560027918612425900046) (lf 872488965)) (node (lf 8486285992611741450374) (lf 6346436651858344083484) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1892567) (lf 8855355984270085161004) (lf 1892567) (lf 1892567)) (node (lf 62129453998121) (lf 1130511268139532302) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 42333143932939) (lf 3342691) (lf 140747555340310) (lf 42333143932939)) (node (lf 8707709974640019669132) (lf 8855401011470265925660) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1513271052884082760) (lf 7084369478396991160372) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 13503584177088541573166) (lf 1071946881670430756) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 3557007381) (lf 810734797835231262) (lf 107757508788272) (lf 3557007381)) (node (lf 134702322458773) (lf 7896071241543333707806) (lf 134702322458773) (lf 134702322458773)) (node (lf 104576584825608356753915930) (lf 7896107289032050409536) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664461493) (lf 138004279394384) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10551960982613777399822) (lf 1135006070465912884) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4094074909) (lf 8265006128515753967656) (lf 4094074909) (lf 4094074909)) (node (lf 942181) (lf 139654083887216) (lf 942181) (lf 942181)) (node (lf 141304224686305) (lf 6125057697579801018376) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 11074117765) (lf 3506491) (lf 1071934784022380558) (lf 11074117765)) (node (lf 57727649128485) (lf 8264916049926136627228) (lf 57727649128485) (lf 57727649128485)) (node (lf 15638012101) (lf 9372080991117006307372) (lf 15638012101) (lf 15638012101)) (node (lf 1049465172316979368) (lf 747682760227078164) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13758603405) (lf 3408241) (lf 8781397866791225835556) (lf 13758603405)) (node (lf 131403384971431) (lf 7379454321087469649950) (lf 131403384971431) (lf 131403384971431)) (node (lf 14161584277) (lf 9298059832039456702516) (lf 14161584277) (lf 14161584277)) (node (lf 16040911023) (lf 1062940781927301158) (lf 16040911023) (lf 16040911023))) (node (node (lf 30238650327059) (lf 918826688060915747) (lf 1071984262045827120) (lf 30238650327059)) (node (lf 135801968418983) (lf 8265105202209998159902) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810525) (lf 131954281152576) (lf 1810525) (lf 1810525)) (node (lf 140204310192311) (lf 1130534362850115672) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 352291) (lf 1080969474624847936) (lf 352291) (lf 352291)) (node (lf 4362592311) (lf 9371909852132142661672) (lf 4362592311) (lf 4362592311)) (node (lf 1990887) (lf 85221278613512) (lf 1990887) (lf 1990887)) (node (lf 3326211) (lf 882780299124572168) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208302727) (lf 3457357) (lf 738671708118220820) (lf 11208302727)) (node (lf 127554691580040) (lf 7527082315773431414812) (lf 127554691580040) (lf 127554691580040)) (node (lf 15772246155) (lf 9297978763947629002798) (lf 15772246155) (lf 15772246155)) (node (lf 68726792429645) (lf 1130493676490096662) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 11745222795) (lf 3375485) (lf 1062939679261327396) (lf 11745222795)) (node (lf 62125695672361) (lf 8855211861385427648542) (lf 62125695672361) (lf 62125695672361)) (node (lf 1761367) (lf 131953475846196) (lf 1761367) (lf 1761367)) (node (lf 13577312604388730732592) (lf 127553751547952) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1543675913) (lf 963864884028997667) (lf 1153040265016705092) (lf 1543675913)) (node (lf 532533) (lf 6641602578033813061672) (lf 532533) (lf 532533)) (node (lf 1826911) (lf 138551887888456) (lf 1826911) (lf 1826911)) (node (lf 14020088513050675216444) (lf 1130537662727225452) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 99517145063557) (lf 1135019264605519939) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114325175) (lf 9371729710346070769708) (lf 17114325175) (lf 17114325175)) (node (lf 6778560549) (lf 698136016963354636) (lf 6778560549) (lf 6778560549)) (node (lf 3195149) (lf 6051171644292049518604) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522847) (lf 1044912086343876620) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 6346391615862070296604) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 112713432342661) (lf 8265006130714777223212) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577798375) (lf 1098963530625744908) (lf 16577798375) (lf 16577798375))) (node (node (lf 1138699) (lf 3539291) (lf 9076536757075279380502) (lf 1138699)) (node (lf 90673421238057828838834188) (lf 9298023790048298139676) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1958091) (lf 117659421818926) (lf 1958091) (lf 1958091)) (node (lf 139104127393965) (lf 90170355744804) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1543675923) (lf 819740898585133084) (lf 972868784883367974) (lf 1543675923)) (node (lf 3557187621) (lf 8855247890182446678046) (lf 3557187621) (lf 3557187621)) (node (lf 5973401673) (lf 117659958689846) (lf 5973401673) (lf 5973401673)) (node (lf 9224480056519836713138) (lf 1130533261996294212) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10478164980977407000588) (lf 1135002774548742190) (lf 140753863868496) (lf 10478164980977407000588)) (node (lf 1466539) (lf 7379508369780556333096) (lf 1466539) (lf 1466539)) (node (lf 1585320401457348688) (lf 9298239994716249522262) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304358887647) (lf 8559955857719852957704) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1409392645) (lf 3506477) (lf 747675608838094862) (lf 1409392645)) (node (lf 26940786663461) (lf 8264898035527627112476) (lf 26940786663461) (lf 26940786663461)) (node (lf 1646665) (lf 117659287601196) (lf 1646665) (lf 1646665)) (node (lf 13282128667113555558440) (lf 1044920335231418382) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 42334217805837) (lf 3260777) (lf 8707908120375079010326) (lf 42334217805837)) (node (lf 26941189349391) (lf 8855446047466539712540) (lf 26941189349391) (lf 26941189349391)) (node (lf 7718232147) (lf 9297978767246163886132) (lf 7718232147) (lf 7718232147)) (node (lf 132507192090799) (lf 140748495478820) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12147925139) (lf 918821190502998046) (lf 140750642249776) (lf 12147925139)) (node (lf 1098977826827436180) (lf 9298023791147809767454) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2056413) (lf 8265060184905422045248) (lf 2056413) (lf 2056413)) (node (lf 2023543) (lf 138004682096720) (lf 2023543) (lf 2023543))) (node (node (lf 12819095695) (lf 864791194952532022) (lf 12819095695) (lf 12819095695)) (node (lf 8389107741) (lf 7896107275837910876200) (lf 8389107741) (lf 8389107741)) (node (lf 942183) (lf 1130480481410842632) (lf 942183) (lf 942183)) (node (lf 1157564759124345024) (lf 8560027915313891016712) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 13221798021) (lf 3408193) (lf 8781623034677966864398) (lf 13221798021)) (node (lf 3288670217) (lf 6641611578635998052380) (lf 3288670217) (lf 3288670217)) (node (lf 15638012041) (lf 8264952088618760306734) (lf 15638012041) (lf 15638012041)) (node (lf 16040960235) (lf 882790749048438804) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552835717) (lf 3195253) (lf 972867685371478052) (lf 112711552835717)) (node (lf 855780147877691534) (lf 8855193846986918133790) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14564237461) (lf 8855355988668131672116) (lf 14564237461) (lf 14564237461)) (node (lf 62129856946281) (lf 1098969578946330662) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118208171532435) (lf 1080956277062172707) (lf 140753326932016) (lf 118208171532435)) (node (lf 135801968320663) (lf 9371909846634584522782) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389369933) (lf 139650862661696) (lf 8389369933) (lf 8389369933)) (node (lf 1144050111280234678) (lf 140751984877656) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1400995) (lf 1135012670153392192) (lf 1400995) (lf 1400995)) (node (lf 4228309039) (lf 131952670539816) (lf 4228309039) (lf 4228309039)) (node (lf 1990819) (lf 1044920334828765192) (lf 1990819) (lf 1990819)) (node (lf 3457285) (lf 972852292208951304) (lf 3457285) (lf 3457285)))) (node (node (node (lf 1171591) (lf 3244369) (lf 8560172037099036901396) (lf 1171591)) (node (lf 11745468587) (lf 98966515908636) (lf 11745468587) (lf 11745468587)) (node (lf 44535388872717) (lf 7896071250339426730030) (lf 44535388872717) (lf 44535388872717)) (node (lf 110016382146554406048989228) (lf 882790749182656534) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11745353871) (lf 3506557) (lf 140748494864420) (lf 11745353871)) (node (lf 11216124835161333678124) (lf 6641611579735509680158) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 103367511432038939215151126) (lf 139650057355316) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303419347177) (lf 130852286480432) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5972877321) (lf 11544059948) (lf 1044953867785797712) (lf 5972877321)) (node (lf 499755) (lf 7895981175048344272936) (lf 499755) (lf 499755)) (node (lf 8523604055) (lf 8855401037858544992332) (lf 8523604055) (lf 8523604055)) (node (lf 141304224653533) (lf 1130538762238869612) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 125906229502117) (lf 14362001475) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 7527082324569524437036) (lf 1581121) (lf 1581121)) (node (lf 15638241445) (lf 1130493675819008012) (lf 15638241445) (lf 15638241445)) (node (lf 3244303) (lf 8559964867118130970636) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1138823) (lf 3260709) (lf 8707836057283482812428) (lf 1138823)) (node (lf 127005338443943) (lf 7084261378811794538524) (lf 127005338443943) (lf 127005338443943)) (node (lf 13758931077) (lf 9371810775139363586092) (lf 13758931077) (lf 13758931077)) (node (lf 1958119) (lf 698140415144149006) (lf 1958119) (lf 1958119))) (node (node (lf 11476770955) (lf 3440993) (lf 140747555078166) (lf 11476770955)) (node (lf 130303739125901) (lf 109961632350236) (lf 130303739125901) (lf 130303739125901)) (node (lf 1826959) (lf 123156980039726) (lf 1826959) (lf 1826959)) (node (lf 9298240007368015970476) (lf 90170356006948) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 12013707411) (lf 918820090991370268) (lf 1098969576328790054) (lf 12013707411)) (node (lf 7852171301) (lf 7084369466302363254814) (lf 7852171301) (lf 7852171301)) (node (lf 14564384969) (lf 123157516910646) (lf 14564384969) (lf 14564384969)) (node (lf 1675407238955417700) (lf 1130537660042870852) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 10537312397) (lf 918833285130780707) (lf 9076861052532334362712) (lf 10537312397)) (node (lf 2056363) (lf 9371756729744811786280) (lf 2056363) (lf 2056363)) (node (lf 17248821471) (lf 9372081014206750490710) (lf 17248821471) (lf 17248821471)) (node (lf 9445881521099197104318) (lf 675614714117668872) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4630683653) (lf 3211569) (lf 78070694674446) (lf 4630683653)) (node (lf 3288670247) (lf 9371702679952213475356) (lf 3288670247) (lf 3288670247)) (node (lf 57730333745221) (lf 123156845821996) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108608430249) (lf 1071941932995690510) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11610988683) (lf 3244397) (lf 1153052356557783062) (lf 11610988683)) (node (lf 61026184060943) (lf 9372026939125384740892) (lf 61026184060943) (lf 61026184060943)) (node (lf 1728659) (lf 7896071253637961613364) (lf 1728659) (lf 1728659)) (node (lf 17114734831) (lf 882796796832153638) (lf 17114734831) (lf 17114734831))) (node (node (lf 12147925125) (lf 10940039198) (lf 130849266335792) (lf 12147925125)) (node (lf 3691405335) (lf 109961766567966) (lf 3691405335) (lf 3691405335)) (node (lf 2056415) (lf 9371864829330008408128) (lf 2056415) (lf 2056415)) (node (lf 69826975162423) (lf 138005219033168) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1581215) (lf 12215148598) (lf 1581215) (lf 1581215)) (node (lf 16980123837) (lf 7896125290236420390952) (lf 16980123837) (lf 16980123837)) (node (lf 942147) (lf 738675560167014408) (lf 942147) (lf 942147)) (node (lf 1157563658807279808) (lf 7969741112153366380552) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 1543577607) (lf 3547567) (lf 675621311187435540) (lf 1543577607)) (node (lf 92919941079177) (lf 7895990175650529263644) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107668906121) (lf 9371756733043346669614) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943787) (lf 972862741596012564) (lf 16040943787) (lf 16040943787))) (node (node (lf 25840603750411) (lf 3162487) (lf 1098968476816900132) (lf 25840603750411)) (node (lf 1071961176664227982) (lf 6420241643651337650206) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443482261) (lf 8855401024664405458996) (lf 16443482261) (lf 16443482261)) (node (lf 62129856913457) (lf 140748629696550) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 118209782210711) (lf 1134999476013858856) (lf 972885277557784644) (lf 118209782210711)) (node (lf 1107986125593821334) (lf 9371954882630858309662) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101305037) (lf 9298077857433082495048) (lf 15101305037) (lf 15101305037)) (node (lf 1024123) (lf 1071984265065775208) (lf 1024123) (lf 1024123))) (node (node (lf 29140078338053) (lf 13423108168) (lf 29140078338053) (lf 29140078338053)) (node (lf 8523341871) (lf 6641611587432091074604) (lf 8523341871) (lf 8523341871)) (node (lf 7852597349) (lf 1071941932593037320) (lf 7852597349) (lf 7852597349)) (node (lf 3358983) (lf 140746615816200) (lf 3358983) (lf 3358983)))) (node (node (node (lf 1122313) (lf 3293523) (lf 8560262109091584475156) (lf 1122313)) (node (lf 15772016811) (lf 7527091322972686172188) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939109294114947084) (lf 9298023799943902789678) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639757) (lf 1044920335768289302) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10671480971) (lf 3408255) (lf 8707908128071660404772) (lf 10671480971)) (node (lf 3691421747) (lf 7895990176750040891422) (lf 3691421747) (lf 3691421747)) (node (lf 16577667287) (lf 8265006136212335362102) (lf 16577667287) (lf 16577667287)) (node (lf 140753663541484) (lf 135250333057072) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 729109) (lf 819750793317302307) (lf 140751984590928) (lf 729109)) (node (lf 516123) (lf 9371720700947792756776) (lf 516123) (lf 516123)) (node (lf 1843423) (lf 8855446073854818779212) (lf 1843423) (lf 1843423)) (node (lf 9445872513900345000124) (lf 1130538762775740532) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8412526040113757855906) (lf 15033172003) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17248559293) (lf 9297969755648862617644) (lf 17248559293) (lf 17248559293)) (node (lf 16443547845) (lf 137998104920076) (lf 16443547845) (lf 16443547845)) (node (lf 3375385) (lf 7231862344203410636812) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 548869) (lf 3473693) (lf 76971183046668) (lf 548869)) (node (lf 30239724216359) (lf 1135039055815114819) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613893) (lf 8264961094718503436332) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 972862741059141644) (lf 7449944167) (lf 7449944167))) (node (node (lf 11342520455) (lf 3490135) (lf 6125057705276382412822) (lf 11342520455)) (node (lf 59926672416805) (lf 9371765730346996776988) (lf 59926672416805) (lf 59926672416805)) (node (lf 121509793800333) (lf 8265060175009817395246) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057823917) (lf 1130534358420930582) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11745353871) (lf 756694358065217564) (lf 972868784883105830) (lf 11745353871)) (node (lf 12148170899) (lf 9371729702649489375262) (lf 12148170899) (lf 12148170899)) (node (lf 14967038103) (lf 109963377180726) (lf 14967038103) (lf 14967038103)) (node (lf 7852679251) (lf 138001863278660) (lf 7852679251) (lf 7852679251))) (node (node (lf 253979) (lf 900815587818102830) (lf 1071986461069115472) (lf 253979)) (node (lf 1548459) (lf 7895990182247599030312) (lf 1548459) (lf 1548459)) (node (lf 2089183) (lf 9298239989218691383372) (lf 2089183) (lf 2089183)) (node (lf 14093884496544902529086) (lf 7231763262812585050120) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1335443) (lf 3227943) (lf 738668407435853838) (lf 1335443)) (node (lf 127005338427527) (lf 86871887822876) (lf 127005338427527) (lf 127005338427527)) (node (lf 1646727) (lf 9371846803936382615596) (lf 1646727) (lf 1646727)) (node (lf 1908841) (lf 85221681004558) (lf 1908841) (lf 1908841))) (node (node (lf 7453250302387237781643) (lf 3162467) (lf 1044917583902015510) (lf 7453250302387237781643)) (node (lf 1062952877763674276) (lf 9298077833243826683932) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 62128917192781) (lf 138550143057966) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438324271) (lf 1130531060825522212) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1220629) (lf 10469531676) (lf 1153040263003439142) (lf 1220629)) (node (lf 134702322573461) (lf 9297978755151535980574) (lf 134702322573461) (lf 134702322573461)) (node (lf 761939) (lf 138550679928886) (lf 761939) (lf 761939)) (node (lf 139104664576181) (lf 118757658394704) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10551816850382935736334) (lf 12080930868) (lf 9076897092324469669996) (lf 10551816850382935736334)) (node (lf 4362575901) (lf 9371765736944066543656) (lf 4362575901) (lf 4362575901)) (node (lf 1153045214564942040) (lf 139653010145376) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304358904033) (lf 8707538817509052563464) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 11074084997) (lf 3359035) (lf 8560172033800502018062) (lf 11074084997)) (node (lf 57727112241161) (lf 7379472334386467536924) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874249) (lf 9372026947921477763116) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080992019110461640) (lf 140754333843470) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11610988677) (lf 3285391) (lf 747687703466000420) (lf 11610988677)) (node (lf 91276186993368266130636814) (lf 6420223629252828135454) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16443449555) (lf 9371810779537410097204) (lf 16443449555) (lf 16443449555)) (node (lf 16040943791) (lf 1130522264866586662) (lf 16040943791) (lf 16040943791))) (node (node (lf 3691241495) (lf 783718705078321192) (lf 1071975465952673840) (lf 3691241495)) (node (lf 65424633258007) (lf 112160789856286) (lf 65424633258007) (lf 65424633258007)) (node (lf 2056395) (lf 9371909865326282195008) (lf 2056395) (lf 2056395)) (node (lf 135805995245751) (lf 1062968269717995608) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 123158188507292) (lf 963875879145439267) (lf 123158188507292) (lf 123158188507292)) (node (lf 16980091053) (lf 8855401018067335692328) (lf 16980091053) (lf 16980091053)) (node (lf 1990885) (lf 137997836484616) (lf 1990885) (lf 1990885)) (node (lf 3227907) (lf 972852292208689160) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9666265043505212620807) (lf 3293509) (lf 1153003977911222292) (lf 9666265043505212620807)) (node (lf 127554691580068) (lf 9371729701549977747484) (lf 127554691580068) (lf 127554691580068)) (node (lf 13758980235) (lf 8264961095818015064110) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930637) (lf 1071941933398343700) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1215997190170861578) (lf 3449251) (lf 8560172045895129923620) (lf 1215997190170861578)) (node (lf 62125695688745) (lf 7527046288075924013086) (lf 62125695688745) (lf 62125695688745)) (node (lf 1098997070428668052) (lf 123157382692916) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 62129454063665) (lf 16844980272) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 963870385950048390) (lf 900814488306475052) (lf 8560262135479863541828) (lf 963870385950048390)) (node (lf 532535) (lf 139648580960286) (lf 532535) (lf 532535)) (node (lf 16980353229) (lf 123158724870216) (lf 16980353229) (lf 16980353229)) (node (lf 2056427) (lf 140754334580840) (lf 2056427) (lf 2056427))) (node (node (lf 99517413531813) (lf 1008918473160097827) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114341567) (lf 8264925065921484406828) (lf 17114341567) (lf 17114341567)) (node (lf 7315693605) (lf 1130538755527983112) (lf 7315693605) (lf 7315693605)) (node (lf 3293449) (lf 9076861008551869251592) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 286731) (lf 3408159) (lf 7969876222341210996748) (lf 286731)) (node (lf 88858040197222780681601030) (lf 17046683715) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 11953940559313576148996) (lf 9371765739143089799212) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449927719) (lf 1130533258238197772) (lf 7449927719) (lf 7449927719))) (node (node (lf 110512261111941) (lf 3359067) (lf 8560027923010472411158) (lf 110512261111941)) (node (lf 90673421238059478307651620) (lf 8265006121918684200988) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1062970472097464460) (lf 9371864819434403758126) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127590605) (lf 140754333909014) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1155209) (lf 783715955829489692) (lf 882796791798988838) (lf 1155209)) (node (lf 16308920467) (lf 7527082316872943042590) (lf 16308920467) (lf 16308920467)) (node (lf 1777753) (lf 112162400469046) (lf 1777753) (lf 1777753)) (node (lf 16443662547) (lf 1044942876092203076) (lf 16443662547) (lf 16443662547))) (node (node (lf 1269899) (lf 1080959579020197934) (lf 1099009158747635792) (lf 1269899)) (node (lf 1564843) (lf 9297942731852075089960) (lf 1564843) (lf 1564843)) (node (lf 12986944728738600517712) (lf 123159664394326) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304358953199) (lf 666607514862911496) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1409359877) (lf 3375405) (lf 8781388847497343172622) (lf 1409359877)) (node (lf 8486322021408760414342) (lf 6715371533333206204444) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1761415) (lf 112161729380396) (lf 1761415) (lf 1761415)) (node (lf 13282160193960349040712) (lf 85221681266702) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 24740957888517) (lf 3178857) (lf 8560262110191096102934) (lf 24740957888517)) (node (lf 1062952877763625100) (lf 117658213859356) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1513271053890756684) (lf 7527091336166825705524) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 13503584177088541540398) (lf 1130537657895387172) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 29139004465157) (lf 810737553727979550) (lf 972885277557686320) (lf 29139004465157)) (node (lf 846776247694688404) (lf 8265006123018195828766) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1827037) (lf 8265042170506912530496) (lf 1827037) (lf 1827037)) (node (lf 16980549813) (lf 129752774836304) (lf 16980549813) (lf 16980549813))) (node (node (lf 10671546511) (lf 1144013269854748707) (lf 10671546511) (lf 10671546511)) (node (lf 8389107765) (lf 8855301938875533361192) (lf 8389107765) (lf 8389107765)) (node (lf 827459) (lf 139654889193596) (lf 827459) (lf 827459)) (node (lf 141304224686273) (lf 738665108900970504) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 13221601413) (lf 3522875) (lf 140747018469390) (lf 13221601413)) (node (lf 2751766537) (lf 94568469331996) (lf 2751766537) (lf 2751766537)) (node (lf 13490495625) (lf 7084360467899201519662) (lf 13490495625) (lf 13490495625)) (node (lf 1080992019110232232) (lf 1130494775867523092) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 13758734477) (lf 3457393) (lf 1153012775078117412) (lf 13758734477)) (node (lf 105015105872015) (lf 7527028273677414498334) (lf 105015105872015) (lf 105015105872015)) (node (lf 16443482329) (lf 9371846808334429126708) (lf 16443482329) (lf 16443482329)) (node (lf 17114718383) (lf 1130533259983028262) (lf 17114718383) (lf 17114718383))) (node (node (lf 47832447049751) (lf 918826693899681832) (lf 140753058463792) (lf 47832447049751)) (node (lf 135801968418967) (lf 8855401012569777553438) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510321741) (lf 9298239982621621616704) (lf 6510321741) (lf 6510321741)) (node (lf 135805189939383) (lf 1130537661385048152) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 417827) (lf 12885426211) (lf 417827) (lf 417827)) (node (lf 4362592303) (lf 123156577386536) (lf 4362592303) (lf 4362592303)) (node (lf 1892515) (lf 137997836746760) (lf 1892515) (lf 1892515)) (node (lf 3350935) (lf 7969876220142187741192) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122439) (lf 3490125) (lf 972858889278455828) (lf 1122439)) (node (lf 127554691563656) (lf 7896017197248293535772) (lf 127554691563656) (lf 127554691563656)) (node (lf 1679437) (lf 9371765740242601426990) (lf 1679437) (lf 1679437)) (node (lf 59930162339885) (lf 747682760361295894) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1171595) (lf 3391869) (lf 1071946878650286116) (lf 1171595)) (node (lf 62126769446957) (lf 94568603549726) (lf 62126769446957) (lf 62126769446957)) (node (lf 65426915254295) (lf 9298239976024551850036) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507192107241) (lf 138004279394352) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 188437) (lf 1008900880973791267) (lf 8781695121958818873412) (lf 188437)) (node (lf 434217) (lf 6715389554328785485864) (lf 434217) (lf 434217)) (node (lf 6510338135) (lf 139651399532616) (lf 6510338135) (lf 6510338135)) (node (lf 14020088513050138345532) (lf 1108015258624950299) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 125906229469349) (lf 1144026463994478659) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819226783) (lf 6715425585324827770924) (lf 12819226783) (lf 12819226783)) (node (lf 15906709733) (lf 698139315498287116) (lf 15906709733) (lf 15906709733)) (node (lf 3244301) (lf 7969633027961332547596) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1106053) (lf 3178789) (lf 1062926485121794060) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 6420178592157042720796) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15369576645) (lf 8855301941074556616748) (lf 15369576645) (lf 15369576645)) (node (lf 1908967) (lf 1130537656284774412) (lf 1908967) (lf 1908967))) (node (node (lf 1006739467) (lf 3318163) (lf 1153011674626949142) (lf 1006739467)) (node (lf 90673421238059478307602444) (lf 9371810766343270563868) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1663119) (lf 9298122879135705120814) (lf 1663119) (lf 1663119)) (node (lf 9298240007368016167116) (lf 137999715532836) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5570207763) (lf 864780749122306076) (lf 1044926379995037734) (lf 5570207763)) (node (lf 3557187605) (lf 98966650126366) (lf 3557187605) (lf 3557187605)) (node (lf 6510288969) (lf 9298122883533751631926) (lf 6510288969) (lf 6510288969)) (node (lf 2007157) (lf 1071964473856475204) (lf 2007157) (lf 2007157))) (node (node (lf 10478164998020038606868) (lf 819754099167117364) (lf 8707908156658962727000) (lf 10478164998020038606868)) (node (lf 1466523) (lf 8264952085320225423400) (lf 1466523) (lf 1466523)) (node (lf 1585320401457315920) (lf 9372026971011221946454) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9445881521099734106334) (lf 8707529810309797806088) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2483134469) (lf 3359023) (lf 7969741115451901263886) (lf 2483134469)) (node (lf 2751782949) (lf 8855193845887406506012) (lf 2751782949) (lf 2751782949)) (node (lf 48933703852101) (lf 9298122878036193493036) (lf 48933703852101) (lf 48933703852101)) (node (lf 13282160193960348811304) (lf 1130531059349127182) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 9887797112474035109892) (lf 3309929) (lf 1153049058022850582) (lf 9887797112474035109892)) (node (lf 61026184060971) (lf 123155772080156) (lf 61026184060971) (lf 61026184060971)) (node (lf 12470512451469747699730) (lf 9371765743541136310324) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 140203907735783) (lf 140754334023716) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 99516339626117) (lf 963857187447791646) (lf 118753162035248) (lf 99516339626117)) (node (lf 9002857884217955877012) (lf 9371810767442782191646) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810587) (lf 8855355995265201438784) (lf 1810587) (lf 1810587)) (node (lf 69826975260759) (lf 134150821412944) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 8191210140077751713934) (lf 864791188510081078) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559221) (lf 8855337967672552390696) (lf 12953559221) (lf 12953559221)) (node (lf 843843) (lf 698136016694919176) (lf 843843) (lf 843843)) (node (lf 1157564759124213952) (lf 747672308155727880) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 7231862348606289805445) (lf 3473729) (lf 1153040261392826382) (lf 7231862348606289805445)) (node (lf 7046832169) (lf 6715398554930970476572) (lf 7046832169) (lf 7046832169)) (node (lf 128107668906181) (lf 8855247898978539700270) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726091) (lf 1130511268542185492) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552966797) (lf 3228021) (lf 1044925280483147812) (lf 112711552966797)) (node (lf 1071961176664260774) (lf 92369580261406) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16443449493) (lf 112162266251316) (lf 16443449493) (lf 16443449493)) (node (lf 62129856946257) (lf 1130537658029604902) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118209782145171) (lf 1080956280485314600) (lf 140753461166128) (lf 118209782145171)) (node (lf 855784546461073558) (lf 8855446048566051340318) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6241755165) (lf 9372081002112122585152) (lf 6241755165) (lf 6241755165)) (node (lf 1112522164304265398) (lf 140754334449752) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1466531) (lf 1135012667535679552) (lf 1466531) (lf 1466531)) (node (lf 4228309023) (lf 138549740404776) (lf 4228309023) (lf 4228309023)) (node (lf 1089999768121016482) (lf 1130531058946473992) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3482023) (lf 1044909887320621064) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208417415) (lf 3293521) (lf 972858889278717972) (lf 11208417415)) (node (lf 11611234443) (lf 9297969746852769595420) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162573) (lf 8265006131814288850990) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091627) (lf 1130511268676403222) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1302671) (lf 3539325) (lf 8560262117887677497380) (lf 1302671)) (node (lf 11216124835161333678120) (lf 6715398556030482104350) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 12618104422856315822102) (lf 9372080995515052818484) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 1153054011731837160) (lf 138004682096688) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 729111) (lf 11543273516) (lf 1062968266563715152) (lf 729111)) (node (lf 499739) (lf 8855211866882985787432) (lf 499739) (lf 499739)) (node (lf 6376054815) (lf 117661435084876) (lf 6376054815) (lf 6376054815)) (node (lf 141304224653501) (lf 1108016360619688046) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 125905692565637) (lf 1135024762163740739) (lf 125905692565637) (lf 125905692565637)) (node (lf 4362592305) (lf 8264952087519248678956) (lf 4362592305) (lf 4362592305)) (node (lf 16443613413) (lf 747682759690207244) (lf 16443613413) (lf 16443613413)) (node (lf 3293455) (lf 1153003977374351372) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 1153040261258608652) (lf 1204359)) (node (lf 100616656707719) (lf 7526983236581629083676) (lf 100616656707719) (lf 100616656707719)) (node (lf 15369543813) (lf 7896107278036934131756) (lf 15369543813) (lf 15369543813)) (node (lf 16040911015) (lf 1130485979371716622) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624254603) (lf 3473761) (lf 882787995705966614) (lf 13624254603)) (node (lf 103915460010125) (lf 9298059818845317169180) (lf 103915460010125) (lf 103915460010125)) (node (lf 1958031) (lf 9298167915131978907694) (lf 1958031) (lf 1958031)) (node (lf 9298226494919463764140) (lf 137999715794980) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14161191059) (lf 963856087936163868) (lf 140748629082150) (lf 14161191059)) (node (lf 7852171285) (lf 7527091324072197799966) (lf 7852171285) (lf 7852171285)) (node (lf 123709622509769) (lf 9298167919530025418806) (lf 123709622509769) (lf 123709622509769)) (node (lf 1675407238955417652) (lf 1107993270875504708) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 14832345237) (lf 918833285130903604) (lf 1153051261475323992) (lf 14832345237)) (node (lf 2056347) (lf 7379517376979811090472) (lf 2056347) (lf 2056347)) (node (lf 141302345474265) (lf 131956428636256) (lf 141302345474265) (lf 141302345474265)) (node (lf 9408965512754617893054) (lf 7231799291609604079624) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630814725) (lf 3244337) (lf 972855590743572494) (lf 4630814725)) (node (lf 26940786663433) (lf 6420241642551826022428) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933166948361) (lf 9298167914032467279916) (lf 48933166948361) (lf 48933166948361)) (node (lf 132506789388489) (lf 1130534357884059662) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13758472331) (lf 3309933) (lf 1153055655092715542) (lf 13758472331)) (node (lf 25841409253391) (lf 138548935098396) (lf 25841409253391) (lf 25841409253391)) (node (lf 16309215443) (lf 8265006135112823734324) (lf 16309215443) (lf 16309215443)) (node (lf 140203907735727) (lf 1130511269750145062) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 810733704834072708) (lf 10603749406) (lf 134148203872304) (lf 810733704834072708)) (node (lf 3691307031) (lf 9371846796239801221150) (lf 3691307031) (lf 3691307031)) (node (lf 1826971) (lf 8265105220901695832128) (lf 1826971) (lf 1826971)) (node (lf 69826975031351) (lf 17181139024) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1843359) (lf 12214362166) (lf 1843359) (lf 1843359)) (node (lf 12685058221) (lf 8855355982071061905448) (lf 12685058221) (lf 12685058221)) (node (lf 548899) (lf 1130493675550572552) (lf 548899) (lf 548899)) (node (lf 3162371) (lf 8560036922513145774088) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617319431) (lf 3178821) (lf 675621313334919188) (lf 2617319431)) (node (lf 128104447402149) (lf 8264925057125391384604) (lf 128104447402149) (lf 128104447402149)) (node (lf 1044953874296242312) (lf 7084369475098456277038) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 9224444023324234301610) (lf 1130522263658627092) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 25840603750407) (lf 3211639) (lf 1107975676205858852) (lf 25840603750407)) (node (lf 8781505959233624260750) (lf 6641602572536254922782) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443285653) (lf 117659824472116) (lf 16443285653) (lf 16443285653)) (node (lf 62129856716849) (lf 140754334040102) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 118209782145159) (lf 783720904101576748) (lf 1044942872669454404) (lf 118209782145159)) (node (lf 1107989974220062870) (lf 131951999451166) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16980386013) (lf 8855401035659521736776) (lf 16980386013) (lf 16980386013)) (node (lf 1040507) (lf 1130534363923857512) (lf 1040507) (lf 1040507))) (node (node (lf 88253503491431971867082756) (lf 13422362691) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341855) (lf 6715398563727063498796) (lf 8523341855) (lf 8523341855)) (node (lf 7047258181) (lf 1130534357481406472) (lf 7047258181) (lf 7047258181)) (node (lf 3383707) (lf 8560262102494514708488) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4899020807) (lf 3342675) (lf 8781623037976501747732) (lf 4899020807)) (node (lf 15771984011) (lf 7896026204447548293148) (lf 15771984011) (lf 15771984011)) (node (lf 130305886871749) (lf 9371810776238875213870) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639725) (lf 1130531059885998102) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11745222795) (lf 3473791) (lf 8781695104366632828964) (lf 11745222795)) (node (lf 3557187603) (lf 8264925058224903012382) (lf 3557187603) (lf 3557187603)) (node (lf 14564384919) (lf 8855301946572114755638) (lf 14564384919) (lf 14564384919)) (node (lf 140753663541480) (lf 138005219033136) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 729097) (lf 819750800632234030) (lf 1062977062656868432) (lf 729097)) (node (lf 1007679) (lf 6641611585233067819048) (lf 1007679) (lf 1007679)) (node (lf 17114603743) (lf 123158993305676) (lf 17114603743) (lf 17114603743)) (node (lf 9445872513899808129212) (lf 140754334679156) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8412490009117514285188) (lf 15033720928) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140750441922748) (lf 9371756731943835041836) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443547813) (lf 882790748511567884) (lf 16443547813) (lf 16443547813)) (node (lf 3408153) (lf 738667310071709708) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 90119) (lf 3490077) (lf 972854491231944716) (lf 90119)) (node (lf 30239321546759) (lf 16912769148) (lf 30239321546759) (lf 30239321546759)) (node (lf 11953940561512800755778) (lf 8855256905078282829868) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7986815079) (lf 1044920335097200652) (lf 7986815079) (lf 7986815079))) (node (node (lf 13490004103) (lf 3539287) (lf 738672805482364950) (lf 13490004103)) (node (lf 59926672416781) (lf 7379562406379015110684) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886822541) (lf 8855355985369596788782) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091597) (lf 1130537656955863062) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9597722761) (lf 774708756574732316) (lf 1044926379994775590) (lf 9597722761)) (node (lf 16308936883) (lf 6715425577628246376478) (lf 16308936883) (lf 16308936883)) (node (lf 135804653068439) (lf 7896125297933001785398) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986896979) (lf 972885277557686299) (lf 7986896979) (lf 7986896979))) (node (node (lf 1286299) (lf 918829992434565166) (lf 1099008059235991632) (lf 1286299)) (node (lf 1548443) (lf 8264925063722461151272) (lf 1548443) (lf 1548443)) (node (lf 1826975) (lf 138552156323916) (lf 1826975) (lf 1826975)) (node (lf 14093884496544902398014) (lf 7969633025762309292040) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 729663413244969092) (lf 3260711) (lf 7231862345302922264590) (lf 729663413244969092)) (node (lf 6715398561535624495238) (lf 9297870667660967264284) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15503909065) (lf 7896125292435443646508) (lf 15503909065) (lf 15503909065)) (node (lf 62129454227529) (lf 137998239137806) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1155085) (lf 3260771) (lf 1062931982679932950) (lf 1155085)) (node (lf 1062944631225090188) (lf 9371864809538799108124) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192777) (lf 139649654702126) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826438291503) (lf 1062939682415673380) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1946329107) (lf 1134992876326379548) (lf 9076861025044543668262) (lf 1946329107)) (node (lf 103915996881045) (lf 7379562407478526738462) (lf 103915996881045) (lf 103915996881045)) (node (lf 778315) (lf 139650191573046) (lf 778315) (lf 778315)) (node (lf 16443662517) (lf 138003205521488) (lf 16443662517) (lf 16443662517))) (node (node (lf 10551960965571011592206) (lf 12080144436) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8389140541) (lf 7379562412976084877352) (lf 8389140541) (lf 8389140541)) (node (lf 843877) (lf 9372081019704308629600) (lf 843877) (lf 843877)) (node (lf 141304358904001) (lf 8781325793804024987656) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 13221568645) (lf 3391803) (lf 972855590743834638) (lf 13221568645)) (node (lf 3288670245) (lf 7527046286976412385308) (lf 3288670245) (lf 3288670245)) (node (lf 57730333745161) (lf 138550008840236) (lf 57730333745161) (lf 57730333745161)) (node (lf 1080992019110461608) (lf 738675560972320788) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13758472325) (lf 3342703) (lf 7969741127546529169444) (lf 13758472325)) (node (lf 91277957943850287122169894) (lf 6641584558137745408030) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14564352149) (lf 7896107282434980642868) (lf 14564352149) (lf 14564352149)) (node (lf 17114718439) (lf 1044926383417786406) (lf 17114718439) (lf 17114718439))) (node (node (lf 5838725143) (lf 864783498371137576) (lf 140751984590896) (lf 5838725143)) (node (lf 65424633159703) (lf 9298077834343338311710) (lf 65424633159703) (lf 65424633159703)) (node (lf 1663131) (lf 123158187999296) (lf 1663131) (lf 1663131)) (node (lf 140204310323415) (lf 1130533263338471512) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 303139) (lf 963875879145463872) (lf 303139) (lf 303139)) (node (lf 16980091037) (lf 117659019165736) (lf 16980091037) (lf 16980091037)) (node (lf 1876131) (lf 882790748243132424) (lf 1876131) (lf 1876131)) (node (lf 3293443) (lf 1044909887320358920) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9597689991) (lf 3342661) (lf 738671705970737172) (lf 9597689991)) (node (lf 1044928033423917192) (lf 7084360458003596869660) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1925323) (lf 8855256906177794457646) (lf 1925323) (lf 1925323)) (node (lf 68727060930605) (lf 1130537656821645332) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1215997190170861574) (lf 3187075) (lf 972867685371740196) (lf 1215997190170861574)) (node (lf 62126769446959) (lf 7895981169550786134046) (lf 62126769446959) (lf 62126769446959)) (node (lf 1098999269451923604) (lf 9298167918430513791028) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 13577312605488510992464) (lf 118757658394672) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 963870386419851398) (lf 918828892922937388) (lf 8707836088069808390212) (lf 963870386419851398)) (node (lf 450601) (lf 9372080983420424912926) (lf 450601) (lf 450601)) (node (lf 14832738461) (lf 131954818023496) (lf 14832738461) (lf 14832738461)) (node (lf 2072701) (lf 1071986464089030764) (lf 2072701) (lf 2072701))) (node (node (lf 95119098552453) (lf 13690830883) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819292335) (lf 95669054717996) (lf 12819292335) (lf 12819292335)) (node (lf 7852564549) (lf 140747891343368) (lf 7852564549) (lf 7852564549)) (node (lf 3326217) (lf 1153051256106614792) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548875) (lf 3440927) (lf 8560172032700990390284) (lf 548875)) (node (lf 88859811120685952419553314) (lf 1144052852273938499) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 11953940561512599404548) (lf 7527136367765052981292) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7986798631) (lf 1071941932861472780) (lf 7986798631) (lf 7986798631))) (node (node (lf 13490266249) (lf 3391835) (lf 8781388851895389683734) (lf 13490266249)) (node (lf 90673421184014633310388236) (lf 8855301932278463594524) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8707854107422429315212) (lf 8265105211006091182126) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127590573) (lf 747687708499165220) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9530605704) (lf 783712101566103580) (lf 7969876236634862157862) (lf 9530605704)) (node (lf 8929043885775664726162) (lf 7896017198347805163550) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53332287348809) (lf 8265105215404137693238) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577880275) (lf 1130531062973005892) (lf 16577880275) (lf 16577880275))) (node (node (lf 1286173) (lf 11678277678) (lf 140753461166160) (lf 1286173)) (node (lf 1564827) (lf 9371729708147047514152) (lf 1564827) (lf 1564827)) (node (lf 12986944728738600517712) (lf 9371954913417183887446) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304358953183) (lf 666607517010395144) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 2483101701) (lf 3391789) (lf 9002749776382260445198) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 7527028272577902870556) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1892487) (lf 9298077842039919706156) (lf 1892487) (lf 1892487)) (node (lf 13282160193960349040680) (lf 137998239399950) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 42333143932933) (lf 3211625) (lf 8707836062781040951318) (lf 42333143932933)) (node (lf 1433647) (lf 9298122869240100470812) (lf 1433647) (lf 1433647)) (node (lf 1513271053890756680) (lf 8264961099116549947444) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 140203907735787) (lf 1107975678689460260) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 99516339626131) (lf 864777994370547742) (lf 1044942872669356080) (lf 99516339626131)) (node (lf 1098981675319574692) (lf 8855301933377975222302) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1810643) (lf 109964048269376) (lf 1810643) (lf 1810643)) (node (lf 16443547829) (lf 138004547862608) (lf 16443547829) (lf 16443547829))) (node (node (lf 12819095703) (lf 1144013269854871604) (lf 12819095703) (lf 12819095703)) (node (lf 4094009373) (lf 105564391079976) (lf 4094009373) (lf 4094009373)) (node (lf 827427) (lf 10402881584) (lf 827427) (lf 827427)) (node (lf 141304224555201) (lf 738665111048454152) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 11074183301) (lf 3350935) (lf 8560262105793049591822) (lf 11074183301)) (node (lf 7046766629) (lf 9297933718055750565916) (lf 7046766629) (lf 7046766629)) (node (lf 15638143177) (lf 7527082325669036064814) (lf 15638143177) (lf 15638143177)) (node (lf 1080992018976014504) (lf 85222083657748) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 95118293049477) (lf 3482023) (lf 882795691481890852) (lf 95118293049477)) (node (lf 131404458746023) (lf 7895963155152276619294) (lf 131404458746023) (lf 131404458746023)) (node (lf 14832836757) (lf 7896125296833490157620) (lf 14832836757) (lf 14832836757)) (node (lf 9372026984762366017710) (lf 1071947981182058534) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 84023517546408279781031942) (lf 918826688061136936) (lf 1071986461069115440) (lf 84023517546408279781031942)) (node (lf 105015642742935) (lf 117658348077086) (lf 105015642742935) (lf 105015642742935)) (node (lf 8389402717) (lf 9372026958916594040896) (lf 8389402717) (lf 8389402717)) (node (lf 1144050111280365782) (lf 1130538760896692312) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1351843) (lf 12886237248) (lf 1351843) (lf 1351843)) (node (lf 4362592287) (lf 9298167911833444024360) (lf 4362592287) (lf 4362592287)) (node (lf 1990891) (lf 972862740790706184) (lf 1990891) (lf 1990891)) (node (lf 3416479) (lf 8560172030501967134728) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10134610055) (lf 3178833) (lf 140747420860436) (lf 10134610055)) (node (lf 1400875) (lf 8264952078723155656732) (lf 1400875) (lf 1400875)) (node (lf 59928551710733) (lf 7379562416274619760686) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792233005) (lf 1130494776001740822) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11745222791) (lf 3416479) (lf 1098968476817162276) (lf 11745222791)) (node (lf 62126769446953) (lf 9297933719155262193694) (lf 62126769446953) (lf 62126769446953)) (node (lf 12618104422856315822162) (lf 9372026952319524274228) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 141303419363565) (lf 129752774836272) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 5972877333) (lf 1080958479508570156) (lf 1153049061109858372) (lf 5972877333)) (node (lf 532521) (lf 7379472340983537303592) (lf 532521) (lf 532521)) (node (lf 8523620447) (lf 9372081006510169096264) (lf 8523620447) (lf 8523620447)) (node (lf 114852565098911132447113276) (lf 1108015261108060268) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 125905424130181) (lf 1080981565829988419) (lf 125905424130181) (lf 125905424130181)) (node (lf 17114325167) (lf 7084360466799689891884) (lf 17114325167) (lf 17114325167)) (node (lf 16443580645) (lf 698140415009931276) (lf 16443580645) (lf 16443580645)) (node (lf 3162383) (lf 6051198665889813790732) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 1098955282677628940) (lf 1204357)) (node (lf 100617059377319) (lf 6641539521041959993372) (lf 100617059377319) (lf 100617059377319)) (node (lf 13490495621) (lf 105564659515436) (lf 13490495621) (lf 13490495621)) (node (lf 15638257831) (lf 1107970729880502284) (lf 15638257831) (lf 15638257831))) (node (node (lf 2885804043) (lf 3375457) (lf 747680004737122326) (lf 2885804043)) (node (lf 95119232770189) (lf 7527172387765978988572) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040681615) (lf 9371909855430677545006) (lf 16040681615) (lf 16040681615)) (node (lf 9298240007368016167084) (lf 882795697320525860) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5570224147) (lf 864776894858919964) (lf 1062940778772955174) (lf 5570224147)) (node (lf 64324987412517) (lf 9297969747952281223198) (lf 64324987412517) (lf 64324987412517)) (node (lf 1549291054346977352) (lf 9371909859828724056118) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 68727329415221) (lf 1130534361507938372) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10478164998020038606860) (lf 864790095440904244) (lf 8781695132953935151192) (lf 10478164998020038606860)) (node (lf 2056371) (lf 8855247895680004816936) (lf 2056371) (lf 2056371)) (node (lf 1585320401323098192) (lf 138552827412566) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 9445881521099734106302) (lf 8781316786604770230280) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 4630618117) (lf 3457327) (lf 1153012773601722382) (lf 4630618117)) (node (lf 22542605918217) (lf 92369446043676) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874309) (lf 9371909854331165917228) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282160193960214593576) (lf 1062934733740933134) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 9887797121270128132100) (lf 3342697) (lf 9076861016248450646038) (lf 9887797121270128132100)) (node (lf 26941189316623) (lf 9371954881531346681884) (lf 26941189316623) (lf 26941189316623)) (node (lf 1761491) (lf 7379562419573154644020) (lf 1761491) (lf 1761491)) (node (lf 16175194343) (lf 91269867372582) (lf 16175194343) (lf 16175194343))) (node (node (lf 10537312389) (lf 1008893184392585246) (lf 127550328799280) (lf 10537312389)) (node (lf 1098981675319459988) (lf 7896107270340352737310) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1827027) (lf 112163071557696) (lf 1827027) (lf 1827027)) (node (lf 69826975260727) (lf 138005084799056) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1302685) (lf 900819991971561526) (lf 1302685) (lf 1302685)) (node (lf 12953559213) (lf 109962437656616) (lf 12953559213) (lf 12953559213)) (node (lf 942187) (lf 698139315229851656) (lf 942187) (lf 942187)) (node (lf 9482770506746634698944) (lf 7231871349203642138632) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 1105927) (lf 3506497) (lf 9076861011850404134926) (lf 1105927)) (node (lf 57727649128457) (lf 7084333436405832597532) (lf 57727649128457) (lf 57727649128457)) (node (lf 119310502109321) (lf 98967723868206) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726059) (lf 85222083919892) (lf 15906726059) (lf 15906726059))) (node (node (lf 7527046286980775231620) (lf 3277173) (lf 1062939679261065252) (lf 7527046286980775231620)) (node (lf 1071952929991475342) (lf 9297915704756752678942) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16443482309) (lf 9298077846437966217268) (lf 16443482309) (lf 16443482309)) (node (lf 62129856946225) (lf 1107976778201088038) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 100615985488007) (lf 11275624488) (lf 140753863868464) (lf 100615985488007)) (node (lf 1107989974220161190) (lf 123155906297886) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8389369885) (lf 8855355999663247949896) (lf 8389369885) (lf 8389369885)) (node (lf 1144050110474928310) (lf 1062977065811017832) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1351717) (lf 1144019866924638272) (lf 1351717) (lf 1351717)) (node (lf 8523341879) (lf 139649252048936) (lf 8523341879) (lf 8523341879)) (node (lf 1876069) (lf 1062934733338279944) (lf 1876069) (lf 1876069)) (node (lf 3514795) (lf 1062924286098538504) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1237127) (lf 3162451) (lf 1044916484390387732) (lf 1237127)) (node (lf 15772000427) (lf 9371756723147742019612) (lf 15772000427) (lf 15772000427)) (node (lf 59928551661581) (lf 8855301942174068244526) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873101) (lf 85222218137622) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1433743) (lf 3359103) (lf 8707836070477622345764) (lf 1433743)) (node (lf 11216124835161333661736) (lf 7084333437505344225310) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14564384979) (lf 7527136373262611120182) (lf 14564384979) (lf 14564384979)) (node (lf 1153054011731837160) (lf 134150821412912) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 172041) (lf 1135001675037114412) (lf 1071975465952673872) (lf 172041)) (node (lf 1007677) (lf 94569274638376) (lf 1007677) (lf 1007677)) (node (lf 8523603999) (lf 9298122895628379537484) (lf 8523603999) (lf 8523603999)) (node (lf 9445872513900345131228) (lf 1130538762373087342) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 125906229436549) (lf 1144031961552699427) (lf 125906229436549) (lf 125906229436549)) (node (lf 1441187619047702576) (lf 8855247897879028072492) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906676933) (lf 1130494775330652172) (lf 15906676933) (lf 15906676933)) (node (lf 3326223) (lf 6125057699778824273932) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1335431) (lf 3326245) (lf 9076861010750892507148) (lf 1335431)) (node (lf 127005875314855) (lf 7895918118056491204636) (lf 127005875314855) (lf 127005875314855)) (node (lf 1026932878649892996) (lf 8855337969871575646252) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 2023655) (lf 738675560569667598) (lf 2023655) (lf 2023655))) (node (node (lf 11476787339) (lf 3490145) (lf 8560172038198548529174) (lf 11476787339)) (node (lf 130304812884133) (lf 7896125283639350624284) (lf 130304812884133) (lf 130304812884133)) (node (lf 130856783528078) (lf 9371954891426951331886) (lf 130856783528078) (lf 130856783528078)) (node (lf 9298240007367613317292) (lf 972867689868099620) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12013723795) (lf 1008892084880957468) (lf 8560262118987189125158) (lf 12013723795)) (node (lf 64324987297813) (lf 8264961087021922041886) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101272265) (lf 9371954895824997842998) (lf 15101272265) (lf 15101272265)) (node (lf 1675403390463279156) (lf 1130538759554515012) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 12684861581) (lf 963869282075697204) (lf 8781713156148537688168) (lf 12684861581)) (node (lf 9224227824150015983770) (lf 7896026211044618059816) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305049) (lf 9298240000213807661152) (lf 15101305049) (lf 15101305049)) (node (lf 141304359002353) (lf 675614716265152520) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 78582687194285503361908741) (lf 3162419) (lf 140747018207246) (lf 78582687194285503361908741)) (node (lf 57727649128487) (lf 6641602571436743295004) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729259970569) (lf 9371954890327439704108) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789388457) (lf 1107970730014720014) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 95118293049483) (lf 3342701) (lf 1153056754604359702) (lf 95118293049483)) (node (lf 61026049810447) (lf 139648446742556) (lf 61026049810447) (lf 61026049810447)) (node (lf 14430134419) (lf 8855301945472603127860) (lf 14430134419) (lf 14430134419)) (node (lf 16175194287) (lf 91269867634726) (lf 16175194287) (lf 16175194287))) (node (node (lf 1237015) (lf 1144001175226966046) (lf 17180524592) (lf 1237015)) (node (lf 7986405415) (lf 7896125284738862252062) (lf 7986405415) (lf 7986405415)) (node (lf 1728715) (lf 8855401031261475225664) (lf 1728715) (lf 1728715)) (node (lf 13798700558169410289718) (lf 17181925456) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1581213) (lf 1135007169977540662) (lf 1581213) (lf 1581213)) (node (lf 12685058205) (lf 112161460944936) (lf 12685058205) (lf 12685058205)) (node (lf 106994141370981130044981282) (lf 747682759421771784) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3187075) (lf 1153012773199069192) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1543626759) (lf 3195205) (lf 7969669061156398088212) (lf 1543626759)) (node (lf 128104447402121) (lf 8855220867485170778140) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663051) (lf 7379517380278345973806) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 1044920335634071572) (lf 1941613) (lf 1941613))) (node (node (lf 9961448981879698046982) (lf 3252619) (lf 140748494602276) (lf 9961448981879698046982)) (node (lf 35737416622125) (lf 6715389548831227346974) (lf 35737416622125) (lf 35737416622125)) (node (lf 1098999269854691524) (lf 9298122882434240004148) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 62129722695761) (lf 107762541953072) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 819742003734659206) (lf 810742495423397932) (lf 1062957271447371844) (lf 819742003734659206)) (node (lf 9076653868811560468630) (lf 9298239963929923944478) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810637) (lf 117661166649416) (lf 1810637) (lf 1810637)) (node (lf 2072827) (lf 1130537662458789992) (lf 2072827) (lf 2072827))) (node (node (lf 88255274378863047984037892) (lf 1135017065582231619) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575607) (lf 7379481350381815316524) (lf 12953575607) (lf 12953575607)) (node (lf 7047258149) (lf 1098963530357309448) (lf 7047258149) (lf 7047258149)) (node (lf 3178761) (lf 8707836055084459556872) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4899020805) (lf 3359063) (lf 1153049057888632852) (lf 4899020805)) (node (lf 8633859947400709554314) (lf 8264961085922410414108) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 112713566560397) (lf 7527172397661583638574) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307900154029) (lf 1062934734277804054) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 96217938911367) (lf 3506559) (lf 1153049058962374692) (lf 96217938911367)) (node (lf 7717953587) (lf 8855220868584682405918) (lf 7717953587) (lf 7717953587)) (node (lf 135804250415255) (lf 105565330604086) (lf 135804250415255) (lf 135804250415255)) (node (lf 140753663525096) (lf 17181138992) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1261056275651919880) (lf 864786796906020910) (lf 1071984262045827152) (lf 1261056275651919880)) (node (lf 94905178124558540946620442) (lf 6715398561528040243240) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827031) (lf 9298167931624653324364) (lf 1827031) (lf 1827031)) (node (lf 9335178535360133824700) (lf 140754334695542) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8412526037914533249156) (lf 15033172035) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 565315) (lf 7084369473998944649260) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 1130511268005314572) (lf 15369543845) (lf 15369543845)) (node (lf 3424537) (lf 7969732107153134878732) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 548871) (lf 3522845) (lf 140746883989516) (lf 548871)) (node (lf 30239724199943) (lf 16912449603) (lf 30239724199943) (lf 30239724199943)) (node (lf 11953832472922519257092) (lf 100067101294636) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7047274535) (lf 1130531059214909452) (lf 7047274535) (lf 7047274535))) (node (node (lf 11342520453) (lf 3211609) (lf 7231862349700968775702) (lf 11342520453)) (node (lf 59926403915789) (lf 7527136358968959959068) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062970472097464516) (lf 112161863598126) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104396091565) (lf 1130538756467507222) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1171597) (lf 774704902311346204) (lf 1107976775717486630) (lf 1171597)) (node (lf 12282388627) (lf 7084360459103108497438) (lf 12282388627) (lf 12282388627)) (node (lf 16577650839) (lf 8265060179407863906358) (lf 16577650839) (lf 16577650839)) (node (lf 7986896947) (lf 972885282054144068) (lf 7986896947) (lf 7986896947))) (node (node (lf 1302683) (lf 918829986596020270) (lf 1108015258624950352) (lf 1302683)) (node (lf 2056381) (lf 8855220874082240544808) (lf 2056381) (lf 2056381)) (node (lf 17114587295) (lf 139651667968076) (lf 17114587295) (lf 17114587295)) (node (lf 14093884496544365527102) (lf 1152999579059339272) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1089541) (lf 3309863) (lf 738668409583337486) (lf 1089541)) (node (lf 8486322024707362447522) (lf 9371657643955939688476) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14430052487) (lf 8265060173910305767468) (lf 14430052487) (lf 14430052487)) (node (lf 57731139051561) (lf 882790748645785614) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 24740957888523) (lf 3309923) (lf 1098960780235767830) (lf 24740957888523)) (node (lf 1062952877763674252) (lf 8265105201110486532124) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1513262256791060552) (lf 9372080992216517935150) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 13503521126143666995246) (lf 1130533259848810532) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 29139004465171) (lf 1144000075715338268) (lf 1153052357631524902) (lf 29139004465171)) (node (lf 134702859460757) (lf 7527136360068471586846) (lf 134702859460757) (lf 134702859460757)) (node (lf 778267) (lf 9372080996614564446262) (lf 778267) (lf 778267)) (node (lf 16980549861) (lf 127553751547984) (lf 16980549861) (lf 16980549861))) (node (node (lf 10551960982613777399830) (lf 1135006073083625524) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4094074925) (lf 7896071247040891846696) (lf 4094074925) (lf 4094074925)) (node (lf 876645) (lf 138554572243056) (lf 876645) (lf 876645)) (node (lf 141304358772929) (lf 1153003977105915912) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 10000375941) (lf 3473723) (lf 1044913185855504398) (lf 10000375941)) (node (lf 26940786647049) (lf 7895981168451274506268) (lf 26940786647049) (lf 26940786647049)) (node (lf 14564270277) (lf 139649520484396) (lf 14564270277) (lf 14564270277)) (node (lf 8855486620552901755048) (lf 1130493676355878932) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11611119757) (lf 3375473) (lf 8560036937906308562980) (lf 11611119757)) (node (lf 91277957943850287122169870) (lf 6715371534432717832222) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16443400389) (lf 109963242962996) (lf 16443400389) (lf 16443400389)) (node (lf 140203773452463) (lf 1130531060959739942) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5838921751) (lf 900812295390167080) (lf 1062977062656868400) (lf 5838921751)) (node (lf 100617327796375) (lf 9371864810638310735902) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956932425629850) (lf 9371954901322555981888) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204310323383) (lf 1071975468972752984) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 319523) (lf 1008911876090257472) (lf 319523) (lf 319523)) (node (lf 1564735) (lf 9298122875837170237480) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 1130511267736879112) (lf 1925351) (lf 1925351)) (node (lf 3318163) (lf 140746615554056) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134560903) (lf 3391821) (lf 7231862348601457147924) (lf 10134560903)) (node (lf 1044928033423917192) (lf 7379508363183486566428) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1663115) (lf 100067235512366) (lf 1663115) (lf 1663115)) (node (lf 62129722466349) (lf 738675561106538518) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10671480971) (lf 3219847) (lf 1044925280483409956) (lf 10671480971)) (node (lf 35737416605737) (lf 8264916051025648255006) (lf 35737416605737) (lf 35737416605737)) (node (lf 1098999269854576788) (lf 9371954894725486215220) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 13577312605488510795824) (lf 138003205521456) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7896026205551422750854) (lf 918828887084392492) (lf 8781623064364780814404) (lf 7896026205551422750854)) (node (lf 4362510377) (lf 6420241649148895789096) (lf 4362510377) (lf 4362510377)) (node (lf 16980353181) (lf 9372026963314640552008) (lf 16980353181) (lf 16980353181)) (node (lf 14020088513050675347548) (lf 1130534364192292972) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 125905692598437) (lf 13690830915) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819292319) (lf 9297942734051098345516) (lf 12819292319) (lf 12819292319)) (node (lf 7852564517) (lf 140754333794312) (lf 7852564517) (lf 7852564517)) (node (lf 3178765) (lf 1153052355618258952) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 548883) (lf 3490079) (lf 972854491232206860) (lf 548883)) (node (lf 88859811084653856798556166) (lf 6198817663272125448220) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758963909) (lf 7896071249239915102252) (lf 13758963909) (lf 13758963909)) (node (lf 16040927463) (lf 1130534357749841932) (lf 16040927463) (lf 16040927463))) (node (node (lf 900812293645844612) (lf 3490139) (lf 9002749780780306956310) (lf 900812293645844612)) (node (lf 90673421238059478307651596) (lf 105563585773596) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062970472097415308) (lf 8855401021365870575662) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 130307497500845) (lf 1130494776941264932) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1204243) (lf 810733698323603484) (lf 8560172046994641551398) (lf 1204243)) (node (lf 1482805) (lf 8264952079822667284510) (lf 1482805) (lf 1482805)) (node (lf 6510288983) (lf 8855401025763917086774) (lf 6510288983) (lf 6510288983)) (node (lf 16309182643) (lf 1062957274601717828) (lf 16309182643) (lf 16309182643))) (node (node (lf 10478020865789331144716) (lf 11677491246) (lf 1108019656671526992) (lf 10478020865789331144716)) (node (lf 2056383) (lf 6715425583125804515368) (lf 2056383) (lf 2056383)) (node (lf 1585320401457348696) (lf 131955757547606) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304358953151) (lf 7969660047360073564168) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 4630585349) (lf 3457325) (lf 9076536752677232869390) (lf 4630585349)) (node (lf 1384489) (lf 7895963154052764991516) (lf 1384489) (lf 1384489)) (node (lf 126458200129670) (lf 8855401020266358947884) (lf 126458200129670) (lf 126458200129670)) (node (lf 108807456308923179341512744) (lf 972862741193359374) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 42334217674757) (lf 3228009) (lf 1153040261929697302) (lf 42334217674757)) (node (lf 26941189349415) (lf 9371909845535072895004) (lf 26941189349415) (lf 26941189349415)) (node (lf 1728595) (lf 100067638165556) (lf 1728595) (lf 1728595)) (node (lf 16175194347) (lf 1130538757407031332) (lf 16175194347) (lf 16175194347))) (node (node (lf 10537312403) (lf 900806791725080606) (lf 1062957271447273520) (lf 10537312403)) (node (lf 1098981675319574676) (lf 105563719991326) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1810635) (lf 7896125303430559924288) (lf 1810635) (lf 1810635)) (node (lf 1135041812513980596) (lf 130852286480464) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14966579351) (lf 864791188308672547) (lf 14966579351) (lf 14966579351)) (node (lf 8389107757) (lf 7527172394363048755240) (lf 8389107757) (lf 8389107757)) (node (lf 876647) (lf 698134917183275016) (lf 876647) (lf 876647)) (node (lf 1157564759124345056) (lf 7969732104954111623176) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 13221666949) (lf 3375425) (lf 8707836058382994440206) (lf 13221666949)) (node (lf 57727112224777) (lf 9371720694350722990108) (lf 57727112224777) (lf 57727112224777)) (node (lf 14564270217) (lf 7896017207143898185774) (lf 14564270217) (lf 14564270217)) (node (lf 7449976939) (lf 137998641790996) (lf 7449976939) (lf 7449976939))) (node (node (lf 112710479093893) (lf 3178869) (lf 90165322580004) (lf 112710479093893)) (node (lf 131403384938639) (lf 8264898036627138740254) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443449541) (lf 8265060178308352278580) (lf 16443449541) (lf 16443449541)) (node (lf 1974385) (lf 1130534359494672422) (lf 1974385) (lf 1974385))) (node (node (lf 100615985488019) (lf 1008898681950502947) (lf 1108015258624950320) (lf 100615985488019)) (node (lf 135802505322663) (lf 9298122870339612098590) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321693) (lf 138551351017536) (lf 6510321693) (lf 6510321693)) (node (lf 1144050111280365750) (lf 140751985139800) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1368227) (lf 12885450816) (lf 1368227) (lf 1368227)) (node (lf 8523358271) (lf 9371954888128416448552) (lf 8523358271) (lf 8523358271)) (node (lf 1925283) (lf 1130522262853320712) (lf 1925283) (lf 1925283)) (node (lf 3449251) (lf 1153029265873731592) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208351879) (lf 3211601) (lf 882786896194338836) (lf 11208351879)) (node (lf 3154485291) (lf 8855247889082935050268) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162629) (lf 7527136368864564609070) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016824881924623630630956) (lf 85222217875478) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1171591) (lf 3473789) (lf 1107975676206120996) (lf 1171591)) (node (lf 11216124826914795126824) (lf 9371720695450234617886) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 12617996333166656897046) (lf 138550545711156) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 141303419363561) (lf 138004547862576) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 188425) (lf 11543085091) (lf 9076861041537218084932) (lf 188425)) (node (lf 516157) (lf 7527046293573482151976) (lf 516157) (lf 516157)) (node (lf 6510338079) (lf 8265105227498765598796) (lf 6510338079) (lf 6510338079)) (node (lf 141304224719085) (lf 1108015258960576620) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 99517413499013) (lf 14362001443) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325151) (lf 7379508371979579588652) (lf 17114325151) (lf 17114325151)) (node (lf 15638241477) (lf 738675560435449868) (lf 15638241477) (lf 15638241477)) (node (lf 3211535) (lf 6051207673089068548108) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1335429) (lf 3227941) (lf 8560262104693537964044) (lf 1335429)) (node (lf 96218610196615) (lf 6715326497336932417564) (lf 96218610196615) (lf 96218610196615)) (node (lf 15369609413) (lf 9298023798844391161900) (lf 15369609413) (lf 15369609413)) (node (lf 16577847527) (lf 140754333827084) (lf 16577847527) (lf 16577847527))) (node (node (lf 9597722763) (lf 3408225) (lf 972859988790083606) (lf 9597722763)) (node (lf 130303739125925) (lf 7896107269240841109532) (lf 130303739125925) (lf 130303739125925)) (node (lf 1958111) (lf 8855446057362144362542) (lf 1958111) (lf 1958111)) (node (lf 8855504637150434525356) (lf 1130511269615927332) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10134659219) (lf 900805692213452828) (lf 1071947978161913894) (lf 10134659219)) (node (lf 3557072917) (lf 9371756724247253647390) (lf 3557072917) (lf 3557072917)) (node (lf 15101272279) (lf 8855446061760190873654) (lf 15101272279) (lf 15101272279)) (node (lf 68727329300533) (lf 1098986071620747332) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 85837127663780156267462668) (lf 900818892459933748) (lf 1153049062452035672) (lf 85837127663780156267462668)) (node (lf 1400987) (lf 98967321215016) (lf 1400987) (lf 1400987)) (node (lf 15101321433) (lf 139652339056726) (lf 15101321433) (lf 15101321433)) (node (lf 9445881521099733975230) (lf 1153002877594271752) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2483200005) (lf 3178801) (lf 882783596853985294) (lf 2483200005)) (node (lf 57727112241189) (lf 9297915703657241051164) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120437257) (lf 8855446056262632734764) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789404841) (lf 1130533258372415502) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10537246859) (lf 3195245) (lf 1153051257046138902) (lf 10537246859)) (node (lf 61026184060967) (lf 131951865233436) (lf 61026184060967) (lf 61026184060967)) (node (lf 1990867) (lf 7527136372163099492404) (lf 1990867) (lf 1990867)) (node (lf 132507192058031) (lf 137999849750566) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12147990677) (lf 1080950779504255006) (lf 129749620490288) (lf 12147990677)) (node (lf 1499191) (lf 8855337962174994251806) (lf 1499191) (lf 1499191)) (node (lf 1827019) (lf 9298077853035035983936) (lf 1827019) (lf 1827019)) (node (lf 69826975162455) (lf 135250333057104) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 12953313437) (lf 918834384642531382) (lf 12953313437) (lf 12953313437)) (node (lf 12953559197) (lf 9371846801737359360040) (lf 12953559197) (lf 12953559197)) (node (lf 876611) (lf 698140414741495816) (lf 876611) (lf 876611)) (node (lf 1157564758318907584) (lf 747672310303211528) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 1006706695) (lf 3522881) (lf 1153052356020912142) (lf 1006706695)) (node (lf 7046766601) (lf 7527055294175667142684) (lf 7046766601) (lf 7046766601)) (node (lf 128106595131529) (lf 9297969756748374245422) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943819) (lf 137998642053140) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 3309941) (lf 1071946878650023972) (lf 1171471)) (node (lf 1071961176664260750) (lf 9371702681051725103134) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14832672917) (lf 8265105214304626065460) (lf 14832672917) (lf 14832672917)) (node (lf 62129856913489) (lf 1130538757541249062) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118208171532423) (lf 11274838056) (lf 140753998102576) (lf 118208171532423)) (node (lf 1107989974220161174) (lf 9298167906335885885470) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1843421) (lf 112163608428616) (lf 1843421) (lf 1843421)) (node (lf 9372058511608756486326) (lf 1130533264412213352) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 29140078370853) (lf 1080973872671359048) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228243487) (lf 9372080988917983051816) (lf 4228243487) (lf 4228243487)) (node (lf 7315726437) (lf 1130533257969762312) (lf 7315726437) (lf 7315726437)) (node (lf 3547567) (lf 1098953083654373384) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 3195219) (lf 140747421122580) (lf 1368199)) (node (lf 11745452171) (lf 7084369465202851627036) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947140) (lf 105564793733166) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057873069) (lf 137998776270870) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 96217938911371) (lf 3383707) (lf 1153040262869221412) (lf 96217938911371)) (node (lf 1466419) (lf 7527055295275178770462) (lf 1466419) (lf 1466419)) (node (lf 14967054551) (lf 7896071254737473241142) (lf 14967054551) (lf 14967054551)) (node (lf 132507124990184) (lf 138005084799024) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5972860937) (lf 810743593928343587) (lf 1098997064119550032) (lf 5972860937)) (node (lf 516139) (lf 9297933724652820332584) (lf 516139) (lf 516139)) (node (lf 15101321431) (lf 9371909871923351961676) (lf 15101321431) (lf 15101321431)) (node (lf 9445872513900345131196) (lf 140754334629998) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6641602578041397330052) (lf 1144031961552699459) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17248559295) (lf 98967589650476) (lf 17248559295) (lf 17248559295)) (node (lf 15906676901) (lf 85221546786828) (lf 15906676901) (lf 15906676901)) (node (lf 3326231) (lf 738667307924226060) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1204363) (lf 3162407) (lf 6051207674188580175886) (lf 1204363)) (node (lf 100617059360903) (lf 8264852999531353325596) (lf 100617059360903) (lf 100617059360903)) (node (lf 1761481) (lf 109962706092076) (lf 1761481) (lf 1761481)) (node (lf 16577781927) (lf 747682759824424974) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 3514795) (lf 1153029266813255702) (lf 13624270987)) (node (lf 130303739076749) (lf 8855355975473992138780) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395977) (lf 131953073193006) (lf 53331750395977) (lf 53331750395977)) (node (lf 1957999) (lf 1130522264732368932) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 1080949679992627228) (lf 8781623047872106397734) (lf 14161207443)) (node (lf 99517816152213) (lf 8855256897381701435422) (lf 99517816152213) (lf 99517816152213)) (node (lf 123159866687688) (lf 131953610063926) (lf 123159866687688) (lf 123159866687688)) (node (lf 1675407238955302964) (lf 140750642962500) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 8117414155484147122316) (lf 1008905283517022260) (lf 9076861061328427384936) (lf 8117414155484147122316)) (node (lf 4362575925) (lf 100066832859176) (lf 4362575925) (lf 4362575925)) (node (lf 17248821469) (lf 9372026976508780085344) (lf 17248821469) (lf 17248821469)) (node (lf 141304359002337) (lf 7969669054559328321544) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 9463472261) (lf 3195187) (lf 882783597659455502) (lf 9463472261)) (node (lf 2751782921) (lf 6715389547731715719196) (lf 2751782921) (lf 2751782921)) (node (lf 57730333810761) (lf 131952938975276) (lf 57730333810761) (lf 57730333810761)) (node (lf 128108474212521) (lf 1130538755930636302) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 112710479093899) (lf 3162479) (lf 747687701318516772) (lf 112710479093899)) (node (lf 34637770711055) (lf 9372080982320913285148) (lf 34637770711055) (lf 34637770711055)) (node (lf 16309182611) (lf 105565196386356) (lf 16309182611) (lf 16309182611)) (node (lf 17114718443) (lf 137999850012710) (lf 17114718443) (lf 17114718443))) (node (node (lf 2080563219) (lf 774711497837576227) (lf 1044953867785797680) (lf 2080563219)) (node (lf 7986405399) (lf 8265060166213724373022) (lf 7986405399) (lf 7986405399)) (node (lf 2056403) (lf 117660629778496) (lf 2056403) (lf 2056403)) (node (lf 140204310421719) (lf 1044953871208480856) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1843357) (lf 1144014369366499382) (lf 1843357) (lf 1843357)) (node (lf 16980091061) (lf 9298077839840896450600) (lf 16980091061) (lf 16980091061)) (node (lf 1892581) (lf 1130494775062216712) (lf 1892581) (lf 1892581)) (node (lf 3195139) (lf 882780298319101960) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617368583) (lf 3227973) (lf 8707538824106122330132) (lf 2617368583)) (node (lf 128104447385737) (lf 95667980976156) (lf 128104447385737) (lf 128104447385737)) (node (lf 1679563) (lf 7527091332868290822190) (lf 1679563) (lf 1679563)) (node (lf 68726792478797) (lf 1130531059751780372) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1215988393071165446) (lf 3277175) (lf 882795692287361060) (lf 1215988393071165446)) (node (lf 62125695688749) (lf 7084324430306089467934) (lf 62125695688749) (lf 62125695688749)) (node (lf 990910679371776148) (lf 9371909858729212428340) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 62129722695729) (lf 138001863180336) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 963857191810515078) (lf 864785697394393132) (lf 1098986069003206724) (lf 963857191810515078)) (node (lf 4362526773) (lf 9372026940224896368670) (lf 4362526773) (lf 4362526773)) (node (lf 2072797) (lf 9298122893429356281928) (lf 2072797) (lf 2072797)) (node (lf 2089211) (lf 1130538761970434152) (lf 2089211) (lf 2089211))) (node (node (lf 88255274414891845003001860) (lf 1144024264971190339) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575599) (lf 7527055302971760164908) (lf 12953575599) (lf 12953575599)) (node (lf 7852630117) (lf 1130537656016338952) (lf 7852630117) (lf 7852630117)) (node (lf 3211529) (lf 8781623031379431981064) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4899282953) (lf 3408215) (lf 9076861015148939018260) (lf 4899282953)) (node (lf 1417261) (lf 100066027552796) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 109962840309806) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091621) (lf 1130533258909286422) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10671480967) (lf 3539327) (lf 9076861023945032040484) (lf 10671480967)) (node (lf 92487031301390908245950482) (lf 95668115193886) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16577650899) (lf 9298023804341949300790) (lf 16577650899) (lf 16577650899)) (node (lf 1990771) (lf 17181925424) (lf 1990771) (lf 1990771))) (node (node (lf 1269787) (lf 864786790463569966) (lf 1108013059601662032) (lf 1269787)) (node (lf 1564861) (lf 7379481348182792060968) (lf 1564861) (lf 1564861)) (node (lf 17114587351) (lf 9371954907919625748556) (lf 17114587351) (lf 17114587351)) (node (lf 2089087) (lf 7969624018563054534664) (lf 2089087) (lf 2089087))) (node (node (lf 8412526040113556504708) (lf 1135030259721961507) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 614467) (lf 7527091331768779194412) (lf 614467) (lf 614467)) (node (lf 9003074085041038983332) (lf 85221547048972) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3375389) (lf 8560027917512914272268) (lf 3375389) (lf 3375389)))))))
set_option maxRecDepth 524288 in
private def p40189 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c762f5804b08924c6e242841c8907120c23e8546a60b17bc98253198afa151a98bc5970a3d4c561fe840aa4731844226923886930d241a7839c90c72134470422b839e08aa3e3c7c710c54c4e39e9311919e236647288d8a61f184c224930d8bde1922985d2e321cd4c26875849b204d4c1e0e3805b2517183494553058892190a981c6f121e14bfe1fe92fea603140c2a352ff805e102a97ec50721114bd60e386130422182c87586ef0f16190c20f874ca5c74bd497152fb9002202a93fc2790739217693f885ca5f300bc97252f7838e18341a28210a5eb184c226842f25db13ec97652f3856a083a978c5a10a3d4b6e96d8828a5df01d497652df91ce4b7a976c16f21114bae2e686cca5d3231435352e7856e083a972c3fd0bca102a971c17b21c94b8625a8508a5b3181438085d90e7a13a427590e500ee18842178431088e4b6422790df115a3eb41fe88e7005e4b7e42e840aa5bb0d1495d52db909a22d431652d98862111c31885db21bd4b5e0d792a0a5ab224c3f152d380ce023a968c61d06b701ac217435986b20e241ad52cf8bda192292fc1c524bd4aee0e392baa59b010c965c06b011d4b260798160a58f071c19e8241042249dc31952c590464b0e46e87f0a58313ec21752bf802a004c0ae52bd8026057a95dc60700c2084219ac1e902720cc619a838106614ae60c1875b0ada0f6c3c291b1034d47be03b91eea56f160c35c8792a3fb0fb48fe52b5a56a33041d78beca56b0e941cf83a117f10596298852b07d21e5a0b0c165003605821b3c367255d4ace0e6804903ed4ac61e6856f24954abe1b68cbe8d3b045c09d46998d3a170434c48ef91de20be466882ea55b09bc16352ab8bfa07fa954c4c90a8d4a9e384872e845b0f9c1f5822ca54b0f941a952a38ba20092950c11702bd4a7e2df85c10d9946f6163875b23794a7642688b4a5370c8c09d52998bea47820eec1c500660a1c0ee5297826e0cba3aac75f0eba1eca3a8c7510b921d5294ad13722721b4489a48eb86fa23ac4745293839e4a4630f822c91ff0f7c905484b91fe0df442c884aa51f12dc38848d191ce2342946c1d104e60092945c33d04214a2600e85d2a50f206446ac8c311a94a16180839ca507073c30d85d2a503215c3ee48158102205493fc8e70fbd49f6457883b91ba20ea93dc62f24f3083c93bc857115521ce4498872a4eb239441b527384e20b42732c3171cc949c62e987610e1a151a937c4530c8549b6307864491d723dc42147cd91d61f34935c8970b1d10261fe8408a4d314cc2a28488a4cf0cf45cd5265838a07723b3c7590ecd1c2e3b0870aa4c70ff42ed8435081149863f588168e171c2c2a3525f862e177401b81dea4bb176c21c8630a4b71cac3bc52598b0e0fbc3cc524ba496163a92bc55d081e122292ac75f0afe1d243cb525383060f4c0a181a6a45f0f2c91752518e4e1c842e9524f875e19b43b5524d8b22492e1fa889d113e2152924c6510f8123262a886631191491e1f18798a48b13c4921c7cf10191dee2b1877a8f831d743bc877b0e1217cc2e947bf80221f043df52418b221e1c471d1af11291ff647187fca47f0fb43cd523d8db2180c319523b8bba077291cc4f9085d48de26384d50a8d487e0038001243d48d6184839ca4671574245523186020d52917c3a507e9220e0c28882a45b045c0b1479b8ebe1e6a915c1cd00a2009271dc55d0a8d22fe47288be8f8f1f1c46b4e399c7638e42a35229a44622b2913c5fd00a21072912c89310c5488e4738814903b04641ce47cb8f962072910c18b0145487e2ed863123c6102a444c8c31111220e2a38387033d20264418808a43b156490dc45f091148660f28024a42f007c0b35207a40e202290ac69f05ad1f6e40487db112a1642909c5f70d2d48463af822d0c36187c3cd520f839e08b208ec11d02b9483608b815ca41709c416b520982060b5a903c8f71129481609a812f0049480e2e6872ea403157426f51ffa3d616428fec75f0b061b2c3cc51fb839e188411651f990be1fae46e87eaa3ef1e846c248b991ba22e28fac7a10d2230428f9c75d0ef547c6473885ca3df1884115487d91ee21f28f6c801112d20b6476882ca3d746dc44b488391ee23a2440c89f11051f3e3e78880a3d3218c449881aa3cf0ed48eb488790ba239c44347958ebe1e528f2c0070002176c204863123c7217447388aca3c3194434a48c7918e1b9a8efc27105a5477630886428c9b17b439785c90c85192e32585bf0c9923d63ea88f09197029432e91d6918f23d447b88c68fa71f4c46551c7875a471a8edd1af11d10b6e1ae839105b547660e881d30739475e13882a6a3ab207c472885aa3a7118c2a351d18eba0f0c348877c91471d6445151cf90a220064768800a39b078c1dd82a0a397048c38984e0a393199414751c78aaa19943b551c58602470e13883bb073947060c08555032546fe8db8850914715543b4485791ca207a3ebc7d710ad1ef63de88a30b7946f63c388fb106b233441a483391ee20ca8ddc117004946e625a84e091931b9c3b588c9236f23b447551b5909e46ce47b8808a36323f4407c89f101d46be47b88f4a35b029415351ab87760a8a8d4c3f5100b23d447b884e8fab1f5440251a78302153c1d181928b2b060c2b783cd034d164e2ca85210b25469632d83970a8d) (ReplayFast.packedGroup 6 0xaac31081cf00ce3a6474d842f09f6140428190e502f241a40208117004a042408584670a8e028c0cd839107061a7426c832c84231c0438e4205a186139c9ad84e7098a20a422590df089e439421890c30c0e0aac96f925d20d222ac08b88e5103e139c30381c7098a0aac033841f040a057c10881ab00be409a414d0c3098a0aac03384e70c464c84968842f21de1864875936d21ca43b44149027116a00547fd536d898a0aac03384e70c4605e49b640e781ce0092990c2ab09f6439427390c30c0e13140338623048222d4022804121be41a4867c43925bd22d6131808e9053139c120860700be4a2c414884d116a18b436c90cea5d318b496cc5a70d4d42262738253219d1fc6191839c840b131422590df089e4394218841f09ce181c19b84c50556019c0b18161022e0684834936525be216c10188e50fda03cc813820501c90aae26284e721121fc4034816b02e641a487282ab269208bc9b190ef067e4c8496c92e8a64313143f88069211205cc87282ab02d641a486784e726c643bc3028621085e13d427b9349045e43b474c8e9b11be230c458862d0db243ac2489320855742240b990e5089e1312152c2a507060aaa9b9c52f09394dc602285f9083a13542639358a6871af437b47f1a112430c86793430fe2409a9b7c6d10c551fc6273823d098a018430381c70fe14db6834826326914dae022844b011d4da604980e0a6cf1af437d53658072102a93dc23d24f54d8e22784f925a14d863288692a63717d498d51c587ca47129aec11726b943b687684e6a6bf213441452e384a64b8a993c241264d4d761a88162a6b708f48675279847a071c91e82b724f14d1e22f848aa687042426253338c2e4cca93dc1c7056e1b6493d5341a4ee18ba96fc03925be497299cc241251649dc318419d833a035299bc13f01bd102e1fe85db08154aa626b92a8a5bf22b41fe85db25bd131626290cea66b071c1085327838e181c99350ed8bb243b42ed84cf21bd4cce3c5874ca52301cc0e7835125214c362d3862ea613066409d4fad81f60092262cfad02f61312973c1c725cd13167d684c5268d4bb630392f2898b43947d692ed268601d4950811721ca4c247d684e704aa3a6c74c81ab035e25540868047099a1314012809b0a8d4c2e2ed86030db218ba984c4e70c4609aa97ec40f01a94bd645987e391261f8c040529d8fca4a7431752ef8d9648fa971c6df0c5d4b0641485bd109a22a2878c075258143a62628546a1cf12642a348c580ea141c21745b58aba1382273d30d21ce4c2c21892ef00d6139c99a85b521de4b8c86190e70c264c2c21892ef00d610bc97e84e90c1a139c87687010e7a237c4618825038e08bc108820d219e017c15b93088b6b4c34872930b0862439c30992ef00d610bc283935a89cf4b8c86190e70c264c2c21892ef00d610bc97e84e9038e17b43248643045e1b3c86784e721de1834874805f204e126c87582b7041a20a442688c511c21a9c2da873ca1d3439c309930b08624bbc97190c30bda192427390e921dd139e87385ed0e1243c497190c321ce184c985843125de01ac21785072112018432490cf0c861b3c11792fd25ea1bbc9a084e6a61b4b8c86190e725de01ac960908900c248e4877860d0c264c2c218842f25fa13a498690ed0e021cf446f88c3104a4a2c1179336a61b4b8c86190e725de01ac960908900c248e48778613261610c42f692cf21d3190c117928b219e207c472883721d2042415a9026a5df3eb497792e321863eb48738613261610c421784e925fa4c34876933321de48e4872843b21be09849875333847e016c3069338a61b4c2c21890e70c264b8c2f682610c9149062b69240a5c74c2c21890e70c2601dc971930d04ba19242f69333266f439c985843125824cda971cfad21ce01dc971535b82e642229a0c6ef0de24d0245bc8e7116d4d6622f8546a6af097404753558bca1c729a9c045011d4d46070934f91ca1fb2460c8dd11814c8e14285e108ea4c8a9a6d27505dd4d2e1608c66a657071c99553498082023a981c6a7105221344624ffb8356057a3f8c2b5041e208c46e87f101c2024c7fd50e98d9e439c98182ef21d20a147fd534782ea41a2421c8f710860df2247c55d091d4d16218808ea68742240b78faca6174c2c03592ef1f594c1630993049ff7042c7fd5341a1d6193c87452f3838e08ec979533f8af2168a99ec7090e991fde42687f6a66317ac32886eb0d2d4c2e9858fad2662439a8f7c1cf23dd4cde99b9088a6774b140705339a5161c04431c73d10c620a299ad30f2667023c02084e2a663184c228842f2662141c87789db266a19242f690ed0e024ccc047533588a2184c217850721de276474c825d010e430c867833d1a06054c0858109004a409c23382b5014609dc63f5331a1124cc4844845124724cd499bc08f008205ac8345335a11243bc19f825d06b2340a974c4d321d9139e41490eb109a182c15b92e889c7138c29684e6a667009c022804121be41a42f2831b08161f1c38e533182e64392997c3b505414cb63088644a657083c1799275a4ea207a986c61504ba115c9865329867e1cf22d6c5ad0b4a4c9e19d8210a637012c98d532588be1272945c1c725154bf619e833b25fa43ba991c64f0ce14b0630992c0a64313342a352c1889a4b0298fc5cb0049)) (q (ReplayFast.packedGroup 6 0x4c3645691f1205a042c7fe4feda05a3fb296ec08d15914b462ab84dea577155c2a35277a5be1b8c93b526fa5be1b8c42b9374a393066491050ed8aba486a846c45f24ad2b2699d8ac8a1171af437c508382620482817c5d90c6140b601a926ea05721c44578634a03f1c249994ac9a6da40b48e480a31592407c810902920461b8c035823d0c0e018496892b7205e40ac96e82b711ee208c2d390ec959340b48e480a300d64adc217860104c6420c8d292bb25562b22841d08b2106423411e908495932ec40a28ac8a5772ec40a38b9aa55716148fac3e70365423e15a820ea11b422c841908d00be0b0436b820f1046215c46088ab261a1a9a816d08f205a4cec810502da392423c80f80a323ea4db481492ab00d64b4495b8607008a133c817902b011e40b41a286d7045e176496d92baa11f4cec84740118022038299cc045253717bc20e528f81264242847c0a32392423c8fa5091856a471a847c06b085e180495b90e525a2423c02e8263011e011401f929b26724a3c04982b501c24b0c41191a5041d423e9be908b2106423484884cf0482017c36b82c10426423c42b85d9115618b299dc06921d547d68fa80a2a6474cec10551f5a646011403590e523ea023a9c4c03925c94e1e3778642a70b184499e5383839e00929c0c30702414dfe2d2840880234b0c008537da11610d4843537b89be4de629e8488a6ef21c442f532380d6439499190e1086a43ca9bac8ab0c6b18d42d28632a6e317d49a3536d80d643929b2c58703654d76231922085b70f9416d509186760cf4848527b8f8a209a92dc4710811472603390e5239148463719022a393028c92d8015008a00fc908935d00ce10bc87592b70c02057c0b181a107ce161424e82d908be47248148fe9204a40848118471047a2eba8e4d1c924f64d6c86490bf057231f293dd365047a0ad4871927b1ffd4d9686b90cd1fee0b0493dc47118f947268e48baf24f64d6a9aec06725564ce4049842f21d6180494d805f02be058c0d0833701be4a3c96182b51046084a9adcff508e243029a9d1e3258949de93b92c4a6733ffc21a8ff8a64710fc21990e2a6434b142ed803925e722b4977d1f126294bb68d981a6a393408c85f90d71fee017c8e452d7822e4b5c01292e388ce127296fc05f056a181c10752c7895a21cc45952c58bb618ba95bc619085d4aae814843520494a6e863843521814a3e8698435219949ee02f82b5041e4b1407252798dc61b6c87d526f88e2498a92fc3631959496e0339211011d49660188471080d49562ec8634a49f17d420e524787ca0d5291dc4670049484603390e523e947ee3758642a3eb43ac13151d1816e00928e4c0930582471e07092c5041d46968d290d30472431a8d2c24104a642fa877c61b045143b646086a6a1d7188421750e58c2610ba86fc44b26e1430e30392c691931d6446450898f3e47d247bc60724f523b62eb92e291cf181c93c48e58c0e4ce246fc45326a523760e79210919b1d8c8d248c3875e4722454c07326b9229e02b92ec914b1b54991489f80b64bca2d6c0610b590d9e1f88366913b046494d4893838a48ea448c759249d223e3ae925a911b17bc93741938302064a0d1c183034506a60c181a88edb1d643b641e1838a07820edc1c503b5077e0e281de832b06040ca41978302065a0c7c181031d06460c08190880b0ff4202440787fa101a206c3fd0819069e0c181a6834b060c0d24213838e084a105c1c70415083e0e3820e841b071c10647838eb61e0a3c4c75b0f111e163ad87848f031d6c3c0488b8eb2471a3b4c7590ed11dae3ac876a8f0f1d6c3c3485988724d92408c8591021201e42c88069093227c424486b913e2272426c89f10d51f2642687c88feb21343fa47e5909a1f9241fc893107d1f1644987c48fe7224c3f9403d919a00f2434c8cd10d1211e47688468fb323b43ec486791da219a43ac8f710e9018e47b80628f87230c3e1487b9186237a438c8dd10e12116473884485ff239c17f47e991ce1fa2420c8e510811f4647287d08f7723943dd45bd915216f243cc8a70b7921de45285bc8a5322442944875911614a2424c88f0a51211e4468528896721ec259484590ee12ca420c875096520fe43c84b286fb21241be483d908e0df23ecc84506f90bfe41f82fe8fa320f417f47c390820bfa031c7d900c500f63e8803c80231f0c00847bb8f7600423e2c7c500211f263e48010a0d3173434a422d839e08b2813c1cd25553a6e3b0928e83bb178c0ee4e998ebe4ada3bdc75d0ef52316126925e916b1d7c923412183120482388c7610e2109f60e8827c8f271d7c3c947978ebe1e5a3ccc75f0f3108a60e78228844f073c113419f830a067a0ffc1cd03fd07f60e681fc83f307340fc41fb839a07ea112c1cf0449196e3b1865a8ef31d743bc47778eba1dda3bac75d0ee90c360e9830c83ef07340fb41b3830e06ca3bec75d0ef9228e1d888a29053160c977481f8c3a23123f6c3e924a9139e3af9258855701dc8fd42058ac647420cdc39107160d52051c4c50556019c10280a3089e43940bc9069022e073c02080250122139c22590df0bb610c420f935d254243bc0d081ab0c0a409c8448631115623943f680df09ce131415582050146113c872817920d2019c20f935d21de1814218844b21be422490f40a3898a) (q (ReplayFast.packedGroup 6 0xcec5cf5345a1de467c8a785b1224a08e49de90b506b20cec93e882124464d1487f825f173d4d168a785b1224a08e40fb93b922de133c26891a320fe0c6c9a253b98b6244948a78239277207da9ded0ef233e43c40fb53b9a77200ec83f81df0632134c8d153b980720c5c0ef52d388b2010c12f92d2a68b00dc0ef527d80c20cec99a50efa29e16c4892823903ee181c9ce927d0c5a22ac42b92df21de4154030849b216a468427d82b7041a0cdc964527d83ee176c2ec9211a2de133c8d150ef8c0e4b7c1079055056e48422d8c1f7089e07dc877825921fe16c418c8317234648a6269907e8b6348a48cf90ef04b243fc8a7825303ee49f48b785b109a241fa2d8c1f721de096487f914f2452467c129927d22de133c8d185dd118a206491188d5115a461c371862d0b621c72877d0ef00d24d2483f934506360c5c8d190ff00864ed62fd81fca68b01a48a79229233e094c0478045008645bc93e90fea45343bc03481f7229e3dc47b6845904ba4ee430a934921fe4b3c83f824523460c745cb50ef83ee48a4877919f08b2097430a92cea1df07dc91484cf22de0c3c8a7825324fa43bc87f527d8bb6453c01d81df24464e744568635086a461a914c30f00d2453c8d1927d21fe0cc412285e7268a09748cf939d230e4ed48b7803b086a077c9148634a76b07dc9d5c4d106614d160fb844f269149f60fb90ef84b2010c034844f0c4247bc9698229095b0c041f2835683ef453c7b88f6d095a43fc021806b276a4ef48cf93c30896461c37190ef224a47bc0fb862104520c041f291c503f617ec1298bd109c61bdc19293aa83ef43bc892914f277a467c8c386e3268a4ed403584ad21fe010c0fb81fd04fe16fc11482ad04a643f6177927d0c6943be9e1844b277a467c9a290fd21dd4f0e03593b5095a43fc9e0c043011d4efe1dd91d6a77b4ed403584ad21fe010c228808ea68b4ed403584ad21fe010c9a253b5895a43fc8cc825f233e4ed421f9186a76b453c25690ff04be467c9ce8259224a08bc31a88ab10ae4b7c9da53bb80d2023a9dcc25f008601a498653b78be207ea9dac10920a947e691188ad0c5d12b68c3914f048a47e40ea84ad0216407415282812332112c815c513183d12b622584ad276a467a256d199229e10fc371902b09594ed699c93b38aba117c085848aa63312d498c53b18aba4d1a8fcd16f007617a48cc914f0212042c82a9187203a10cc1408471012647e29d7c03b0bd24c5418b93ad90ca1f2c0ef535385024d4a9d3c05f056a181c995539d8dc6461a9c8c093203943f6218914f089611448b7919f230e08f487e53878c1e4e1a9a9c5e924ca47a498a530d8c2a17c496ec22b045207f48e281faa5af17f40fe52c787160a9a93cc5fd03f549de2be9324a4bb13448b74b9d86b20cec5ce52118936468287ec607020a407481286e3229d43be8c3916f21de415487c914ea1f700ec98a50f98c0e49da877c23d229d43a63038243041d438e31080f50451431e34486f6859f0b3c843c61b241d419e08b80e7254140a616790eea04b4d4c8164fe987ce0d5a564c4cd21d1217e0d081c2894f129c5648431014611442259029204a042c7f48471205a217c43892110951129e253845115913ffe14c8ff98caa4d6a7fac3dd07f53fbe2c78847112d169e2d393a69fdb1b8c36b90d68f6b0c0419547738c3e08a2253cac9089e129a353c3091d35129e56484310146129c9c890c721a2094c371930d0c69129e7fa92dd23de01a4310822907ca0ab4564844b039e10c4051808902163fb47518ea121c6434c7ff803508e24e8487c86a709220b2436186cb0d7a48840128307073a43f41fc87730f6a162490e84a70d2621bc2ea91f108111a9e87d9279095221bc43691f1117e10242d385a50d4d3fb67fa8ac90862028c9d686e304a63fb435e8635273a4b1a7f6c0a3159210c47fa93ad0dc60ab403481cf24ba094c31a88ad23e23fb496b8ff9205a05cc7f74ff9a10e3fe402e93689fdb028c37182530c6a22b48f88fed20cd4eb61f282ad219a3a4c7488ff7012640b401a847110b6217c9a787eb10e2001407080b3094e12a40d0805d031a162436b90850386437486b834707f24eae164839ca75309e42e9525da69e22ac92e40e58a6a14f424e40e3845a4e8a002c0e5000a038a9d3c2b90d4d4e962e38692a74716140d9506782f2419a9bbc65926b7026413e525d84a618d2863c44f08a243ca810d02d08e24e4a7facff52042028c5649023086211442259029204a181c11e86e3258a22b48f8902d02163fa2860c10b1fed3fd656484310146497485f84510896431c08590c10dc64d6c7fa84a926ee40b29d0c5e1012600d414291f9816a47e4204539f8a1e363a9cec50f178549760518ac900be10c422784510896042c92e8ffd21e643440498607047a424292ec05f24ba4e74303823d0dc64b7c8488857012622ac9628ff8a73b0ad402f90e31ffe024c01a847101c21fbc9a791f10fd221b420480b5095216941749090a4bb434c8668ff70c0e434c81691f1115a469492e539b83424e662c481c2a72f183c2f586eb0c8949be11e926ea72b11bc9315393a6ee12a29c8c44f089643829c7c55d271b117c243538b87d20e729bec55b0ee94dd640091a68c57175c36e862aa64f01849934fed90b23fb299dc8750ffd) (ReplayFast.packedGroup 6 0x172497554218aa21daaa0fc2df2791485606b9214a83b0e0c1bf8381042a0b4c3c58354832f20c43ea8196a83717ec2fb877ca83309bc16f828ea82f0f148f948918aa22242a0ac6bd01ea1272a09c46701d64882a08c21f2549503e3a08747281b1a0c33b85d2a8170f3c3c24881910213c29e3c3c3278d4ffe06193fea80f09c407a86cb280d5026138940787da0b5aa02c1e30655500e30a8642a8031a843c353ff817200929fec1e304c14fee180832ea7f314dc24553f7909223c29fac731027a0d629f9c21b06a54fc68df876aa7df138429e848a909b213423b53c78ab64f1a9f6c61b044d4fae8d78786a7d30c1c25c8120a7cf08d488253c78f524f1a9f2c5f703f94f7e1d885550cba1daa9eec1e306594f5621485d2a7a71c4c19753cb80de00929e4c6a1118d4f1e34391f2a77303d447f48c7918e1e1a9cec665111623bc145536d87b61e14969d1b1035148a60948192a4230ccc8ddc3910545468e1c582a2a343149423c519f865a466691384dca30f0f7c16b516f8986151a8a7c73b0f09449618a82909103220447e484d909a23c20fcc5fb03f143fe2018476a16b0a8482ac2750d2540a6027924ea03b04f439883569fc708541684f718bd24b4a41ec24525a51fa6228936c8b5b17b42d641f780da46ea004c009093607da3f0c5a5041d1aae8d0839c859f01bc16743d1805a20549de42f98c0e016c874933505f20f4416388351079179630385dd0dc618ba2d6c60f0dde191215fc06f205107de8a785ad233207dc7f1905500ae0afc8b7802f01021f7c3f493d5031a066480e8093016611c48c345ada33207dc7f1905500ae0afc8b7802f01021f7c8f893d50b5a013435545ada33207dc7f1905500ae0afc8b7802f01021f7c8f893d50b5a3dc487f9315065217948d145ada33207dc7f1905500ae0afc8b7802f01021f7442b87df23e24f543f091250d3a42d42d69314a3330afc8b781f727923f8a15fd3c727a90aee2ee802d0c0e015c3ef87dd2446215c44981df114e43a499a82f9074e0aec15f884310560a3a8a7c7e1224a07dc11f8fe2805700ac21d9314a1f701240fd507f862e076a3f0c1f71fc6453c12887e121fe00b483f919f20aa015c90887df244602548d1817b02ea48a48cc4f718bd243ea3f0c1f71fc641fc8cf8f711eda096c3f093c3009a4f4a96ec5fd00a24b7292ec04d0bf60ca40fe507fa4ba07dc7f1905500ae453c12a907f277245ba83fc1f71fc641548a7805724ba07dc7f1825520fe020496a88b3273a18d283fc1f71fc600ac83f93c789a24f1a9dec5dd25a54ee601785db26a30204977d2ef0fbd4c3635e8228a53b20ec17751f98bba4a728d0c65904f91f869de90b48c67177430186d923f24b4a2d3c02900ae0202004c63326a242d498685a7203a4684004919f0c064ee40fb8fe30fc2015402d9125230e1b5c812916f278a4f1e9ee9198a78b13ec22390ea8fc34c343f05351a61a07dc7f185a7203a00a49dc8059010218ce98691a10012467c30193b925aa22cc8c386d70c654a7694e8080a61b00248cf925d83ee49747f152e789ee13d42a345a78012467c0fb8fe30b4e49762219186a1cf11ac20447e18fc24ee40fb80811fc53dbe02381990d3a0c3c9d693148b4f1f849dc81f71fc6041c82a80570102041c82a91a10012467c30193b90fba4b5445f88b3229e1b642d3862e9ed7124c24c92a88fc3461c004919f03ee3f8c01690ff005e45bc015907f09b6468c2ec91a10c064ee436b862f115e21c4254846b244e111c9e246aba1fe16be2f49314801307dc7f1800900b24f1c85a400980124f2a17fc28105dd0026004918700e207dc7f18f711eda16bc17f802d005e00a487f916f203a112491390e509ae11f498c45af83ee3f8c220843724ba466217fd14f2342461c36d93b903ee3f8c04087df0fc247c443885af05fe40722d7c5af009a013c87f93db22dd16be2d784a88d53096c98645af88d611c48b783f38bde4e4219cc49321cd0c4630592e685ff041c004d05503ee3f8c004802f005645bc83f84d12789025618c93de801717b43214009a29e46847b78f6b27720ae40fb8fe326a2015c90887df0fba22fc3f0883b269e0014070800b0012025417f86db230d0bfe91182ef05e616bc1d083f30aea1e1447c88fd105a1f6440782910622069c0ef83390b520bfa2d7c6a90b5e1aaa9a8c1f71fc6453c8d082b900ae4ee4014809326a248460fb8fe30102461c21b844122de466426890f124214f8e23593e18bd210229e8c60b00524f429efc5e703bd4f760fb817b1fc54f6e2f4925aa7b3118432d53d786020d5a9ead07f03ee05d47f153d382ea41fa9e5d3cb20fd4f461608081279f4a0410753c9886e461a9dcd3b92792467a9e6d1f1080d4f2e0fb8fe302d205dc85a90f123314d469a887dca79307dc7f193c702de42d29e3c1f71fc643c49e2c17b23314f0e039930ca77b07dc0b78fe2a77307dc12b8fe2a723112420e53458c4208a23f3c7bb0fce02d2947c8710951484685a816b20fd43be274851e8b63017c94741f783ee453c2d89125047243bc8cf92110c164684878849b216a4154030833b056a082c41192c301c2042c9c85211a4224d12969c03305024992908c1f725a643fc2f385e924214b4e877919f229e16c4892823903ee097c96990b506b2)))) (q (q (ReplayFast.packedGroup 6 0x3c8aa3bc40927432174040530388ea4e8245dc8bb244a102237fc397071a1bfc93ac0f505ad38e691188389c23384402880451b7138466e280431d292f7e02788bd82ea391237fcf65070a0e5c153930328e238e436a88bd0dfe36e45ef8e1124ea3a32708d303117a1bfc5ef8db9070a0e5c1538f651c721b54a388e1128ee09aaa43c56f06e151de0bd816f1d3a43c47334e11a9222dca5efcdb9045e520c12a82290c2a3a8237fc8bd26061bfc1179483048e092411486151ba11bfe2f186ff117a0e141cb82a71eca4c0c71c86d50c9e51c40ee8817117219c42398dc90dfe0e141cb82a71eca4c0c71c864f28e21b542f181dd102e22e43388473290a3d94027895d82ea395237fc8bd070a0e5c1538f65260638e436a94710a6614ec2a28541119a009c6f78daf0bc6091c932881310ae2f7c37f8df300b60c4237fc64f0daa37bc2f18027048e499491188ad1026071400b8385072651dc7028615241e25746fd83fd290e1ef437f85d30bda18f4708832d06322fd2a43c6091c2a48e4a3a495d9bde071400b83850726013c2f78deb0656174c18b86ff12ba2f643de86090d4a38543a08bfaa8ef180c317843d088a37ec701804f278a51be6f581691bd92f7e1c28397054e51dc5b994911be522f61c28397054e3d949818e3928e222f46f78bdf045e09241188e05270637ca5efc5e3008a1b54327802728de499245ec5330a8a3d94022848d070a0e5c15393031c721b543279471117a2f7c2f181dd28df205c45c94850ce12f7e0228e9508ea021c5b748bd808a1b5411788bd1d2a11d45ef8c29056e524474648bd845e01141248231117a11d478593831d7122f611885e3045e010436a864f004e06145228671185222f43e5949103c204a47244e39a8e215142998e0d1d52521c71c8dd9008a1234789847516de0924118946e9c73521c70680270a8a14cc12381dd102e1fac71c8e63009e1234789847516dd38e670685450a6638e2a43c5e31c1a08bc0ee881b244a521c022804f1bb252560ba8e629c73122c79784730a8a062429d85330a82061c5ef8ae3016a036471c817702d23d1c74084fb1ff5521e70680271e2611d420653039eca0e141cb82a70a8a06240c28533031648ac021804d091a4c0c7898e0d1bb2398c23a8285148a521c0f4949382522fc2a43cb6f04760954a37cecd1eb24e0e30a8228a60714cc2a2818b031248ac2468f650086009c1c28397054e193c36a9383290e36bc9818df30452180430a8e0504aa51ba981c23b2605521e36a8285290e11d42f088a517be30a445d82b7244a1024a488dbd086e3af2a48c2290c2a1bdaa43c2851b8a51dc9a28eb8a8ef0adc11d8b66a7070134021818b031248ac013938328ee37140ba8e50a4eb0adc305805b05de49d4107547f89f20d5aa3bc4750bc2229445d93b7a44a10329c1c22f0daa193c0218daf260637cc12d8e050c0651ba981c2b70c16016c981820e9ecb523c9db8385072e0a9c0c4838d031651dca3f8f6527060b4a7b2d4710312062ca399491290e3d9415b93831d91521ea3994870312062c2398f2f056e4e0c75e5491a8e606240c58e0d056e4e0c6f95471a92251c4704549185020a14752547da8fa0ae415a8ecca8fb151429d85330a82387ca3cc2b71c7151de1c28397054e15142998eed28ee37da9dbc385072e0a9c2a28533276e3bb46fb948f28ef122c7488287290e11cc77053b7a91e0e341c28397054e51e424d82d128ee06240c5947d276e0092a46ceb9056a389aa3ecdf31bd237bc15a828328e54edea3b8285070a0e5c153947728f24edc4a085c50a8a14cc245948728fa52129dbd4790a8a14cc9db848b2919523e0c4818b29114ede1178df3046208f46f793b71c0952360c4818b050a521ca42847324563af411880a2a9174a040405489839a0092a43c189031625940125485a90a11cc2378dfaa90b37fc23a8f00a907520c11882471b79520e746823b1b715206a408249047a3a32a40cea104623b12a3bc385072e0a9ca3c8189031638247648025039a1714752828104622504a3b947d1e1d51fe2a28533091551f62a2853328f6122c20e547b889611241325477870a0e5c15381cd1d4a382414085450a66100c246947712c951e60c4818b270551de2388f2aa8eb05ec70154738312062c4ad8024a8e30a0c6f7546f831606249158dfb008601346d78deb087a4c82a36c1450349223e2af83bf111d4b76310807725b951ae0588194a8d319d434085d2a8cf17d42f984dca8cb1d8ca31c6570a8d51860e881cf05a1517e2a79228a8bb05440ab8024a8b715b43ad81810a9e211aa2cc27705ad515e33f86730ba5515639187290ba5514e2b5856d1a8551468f68590a89f481c2c9544d819e067aa25c53d0a6e14221b8c1a90527481c2c7428d85260dc414654498ada15bc59943e187c20fbc3db5447886e10d47f0516da2c23f3c221916ca88b085416a54438d361bda9fbc75927ed51061e28778a82f159ca0b42d98d960b5616c838b05a950fe07a86bd05ad50f6038842ea8771e8ca18c6bb28614fde9fb876aa873331c1af8d02a86f0f9410a943583360b4aa19c5f103fd50c61f68798a85f075414542278c3e089aa16c4bd024150ae1dc91f2a853207c8758354a84f1a84a12c3db0aea1e1aa11c46724414f4e09193d2a5d7) (q (ReplayFast.packedGroup 6 0x36bc6ec8db91b921b641408249277a10fc40b8dcd10760bd41f881c30b423792319c1890316111412a843d08863c047918dff1e5e028c36c8281277a205c41d82ef056e3af40e793c5004a39d402781691ca9116673181691d010f46045885904aa11641e88e031bfe1b8c51643d1a92e1514299818b03120f4491584890116216431984590c46275c3718bdf1e0e116c2388d5497bf022c22c885907a2275c37192f493af062c0c4922b1e463cbc78086d91e650f46045885908b2275c98f83d093af022c42c863304aa11640c4818b1d3a028c37194971d52180c8128e95088e275c5ef80248c67216404584591ee60624299854103163ac41e88e9d039a48ac012804d09bd0f4612a83d10c66015c7a3849b1c5d3ac6045845910b23dcc98f8eb10f96399e0b78e669d630784045885908b23dcc75886cf25eb06240c581cd245600940268f331ca23cde3e581691ce13cce12a8f33115a47c4a53902d02d21f2c73a4f33a61640847974eb18d9e4c7c01482550312062c32886ed0c324bd43ef92d523e222cc75881cd0bee48ac2e98f1f205a4b1497286051e661c2479b54a78312062c0e6922b004a013472a902d1ca14bd601485a7010201643e592f4a63f09541e8863300ae01643e58e8125eb126c70c4f738d9e09547018a2da5ea37bc2ee802d1ee61f7c96a91f111664c7c3178dfb0c0618142238e0d145a13e495b531f9bde00b42ee93149ee7020402c8f72a5eb06240c581cd004a01346f581691ee71f2c6f64ef5a5ea4b1242cd4971bb2180c04586d910b237146d78dc904a6409270ac249277921666d7808b03c20e5c0c48385031648ac1508db9050209243198dd90ca2216454ac6ed1bc921662fa818903161a5c6e486e3183a25b4208802488b3022c0c4818b08b205ec6d78dc5245636e412493bd244622b40c58189245636e41248858945b095470a8ead07a218cc02b8f73093638f222cc08b0bb6094c22c8631115a47c40bd8daf006a4c5222cc25308b222b40bd88598c6a1b8c6e444598c0e094c0c4818b23e2488c42c817b1b5e36f46da8f71039e36e4026802488a71944941408b811611642298ee9011637dc1cb8385145a3bd40e681cf05423a4475a8263006617741268607152a251c3188941115a02c48f8840908963b7277ac4531dd2022c5168ef50312062c0124ef5808a010c0208edd1d22393412693ae952b06140e68903046e3a42516c43f1dc1252e30286308117114c774894b0116095c6e08043049a3a42045c4531dd2252c0458a2d1b82110c7704a2d808a3b7421a8ee08f9706240c384fb02bd022e2298ee9129652940138df70a8a06142998ef5008a010c0208edd1d2239347708489205a11c443287cb03be04a4516808b15293bd62298ee9129652940138ee51bee370498f8ef5010152962ed85dd1dba01447484ef58fbe488c8f88027262a3b740288ef51d214c7e0c4818700b6016475a8e6f278a13ec0b383511dba3b8477c84710c0a47924a5c94b1dc94a8e0c4818b2545252e2298ee903c20e5c0c48385031600940e681cf0b8a173c1508e911d6a181c11b931f12953bd60ef84d1099e393418e8ef4a63f07347488385072613442678e4d06663bd418e89a292973b846fb85450a663b742448435204a1b3c34b44538312062c2298025039a0e141cb82a10b9e073c22986ff03c217ac4a5931f0c821a5ca3d9268a63f17aca54494b88a61bfc0f085eb0a8a14ec4a58dc108a2191c3758efd821212724a5cdf7039a3a440e78eb5070a0e5c15084530dfe07840c282351282240c77e80b11296112493446ff8312062c98f445388a608bc0f086130bd61bfc32254998b8e1a6a22cc17b1b81114e22c84531b8205ec772445388b2114c29985412931116630984531dba009c6fb8459008201346e08e911dc210dc9ed886521e21f94737805901014f3604093cd0fbd116672684590086529c6e0445988a607842f5805308b2190c37f81e088a707842f594a508a6184ca54c6ff0c853d962f591fa971f0cf45c74efd8bd6191c37fc6f11df907867b286ff03c23b74a528051009e37dc7768e91050e39341c28397054e1514299839309163b8423984cf1dea0ccc18e8bf0a94f43c40b48e6ea94b013c7268045294e37020f0c6ff1bee3bb47b281e1050e529474854a782ee3b920f0c6ff1eca0784a52c043009a3704a51c1751c99078629985450806123437f8df71dda11d42f08f65004e0e141cb82a703c2370474884750bc2092c0ee881b244a1024a38c4371dc107867488185148a009c0208e4d025207849db881a8dff1bfc7b294a31baa010c1c28397054e52947878e0928e201047308f2b0a66151424684712925528e37f8f65294a3c3c0138e09294e3a9402694a2a94f091c7b8881b244a529c9ed8f2aa94f10dc79554a5808a013c6ea94a382ea3982a50c0452933010426f530d812602d237fc385072e0a9c7b286ff29324c34a4b549f899e0cca986d49f0a8a14cc022848d261a01140208e51050a5214a49530d8a661514022848d0082010c14284752926391472a86e11852021c5b782311c92186c9865493830a29140208043070a0e4c1959492a93f15142998daf008a010c2469471290a30aaa4ed39308115266a4c86fea93705d472c4f4f82f63d3aa4cc079292f126c086549182ee) (ReplayFast.packedGroup 6 0x61429d8b6712b6242c14080b1014e3a3470e898500be49a424e80e10fe6209c7068e8d29024b7c7504b6797ba022c6f4838d072e0b441c28c1d05420bfc0f08545031214cc0c58e03091237b40128df329022d9c1408e95086a3a825b3c08716cd37ce2a2853b1be5380e0c4818b008a00926f6c08b071a0e5c1688385183a0a8417f81e10a8a062429d8533031612240128ded290237ce998849c9bdb02240438b7e9bd30e5c1c28c1d05422f7417f808b03c215140c4853b0a66062c6f98de91bde08c424e8e03004a01142448dfb1bda4cc487c8e049c07078429d854505fe2f741c6839705a230746f7808b1be608c46f482b5093a0e141508943011a4adc4c08ded1c063814706c6eb2609380e0c28187087e1b8c9d38e0307e2145c0e14ded8a8a14cc2448dfb266210d47024c7d85023a5260ec2ff0312062c60e4c2382120bfa5eec2ff0312062c5ee8c1d839a2fbe021802497bb3af46ff82ff01160e5c1c2838d0542028c140823102120b4471582b516ce021ca394ae18312062c4a0802493af1bb479d48bd86322da2319c2610c8d0f462f586eb0c650bfe1e882ff117a37444eb818b0312073c012804f1cba05a473c93c502ee3cfa4ebc08b07a222f46e882ff1e16062c0c481cf004a009c7028f2713ae3a840268f3293af10dc8f489d6917b0bfc0f08397070a17ac45e86510dd64e5c12d82a10d2e290e9829268917f4d1487182d6917b07842f582ff0c4222fc21888bd0de2190a45ec8bd117e379478f84371e7525764ae8f07086e3c8a4aec43b08823c0245fc1e112ba113445f8a430de23d3a521c8bf12ba1134a3a88bf12ba1134521817b1e45290e45f895d089a151429988bd09120bfc570808b072e0e14238817b1e8e094436d8bbb04b60a8474e8281185122fe2a28533117a12240f0808b1b5e37246ec8dc50db611c445f8d8092bb151429988bd0912022c0f0895d1b5e37246ec8dc50db611c445f8d5492bb14ec2a2849d05fe257412d90e292bb022c17f90eb117a0e5c1c282a112ba43c4a3a8a431d622b860bd8f06948705ec74e495d8a76151424e895d148605bc6f64a438502399a4aec0d7030e0e341c98ae101ea0aac1ab87490e62308c2ba936c917b07840c5818905fe073c012808b0a8a0e5c1c2853b072648ac224804f054212744ae8bdd145a0cac60e8a43050222f2521c18514862fbc094817b1cb130760ba8dea945b188451680f5241d2f7604581e105fe0e141cb818b031248ac150895d0a76151424e818b0312073c012804f17ba3954a4890f102d239d25eec18b0312073c012804f088203d4155949b145b0e341c9923921e20d5a4aec18b0312073c012804f2456100c6d78dc91bb2384436d82811b6a0e141c9832b062e2fd445fc6f11bc90bfe045839703120e340c58f7305fe36bc6e48dbd12ba28b4a4b82d31bb20adc30586db17ba48ac6dc803305020bbc41c8837244622fc96c926497bb36f46e48daf0a8a0e3429983930912371421984711b9a48e48788de106ba36dc1a28c5e945b525c4ae82ff1b7a37246d78f7301160e5c0c48385071a062c1698dd9056e1b6c516922b08920a846dc828117b928b66e48daf0a8a14cc2448dc508e22e0463e86411909257617f8dbd0472022a17fc08b04a20bfa22cc1771d810bfe0458f7303c217ac2a2839703120e14299818b05fe37cc02d845912ba122474080810fba215c18892591c19257622c82ff1be6016c0458189031648aca4b8a2d1c1a0204940831088b30bfc6ff8f73086e11046fd8e0309a243c4a3742ff9ee6184c60e82ff08b23af42208ec109a243c472481691cd5116660e84311ee6184c17f9497085e257479784411e8e1344878845892bb016c1c283970316062491582a10052022c0c2838d030e1a7c15b860b06220b4c4108823244620ec4ae84410db64cac17783f10502070c28b8e9c92bb062c0c4922b030a028c14081db147651cc094804f1ca90bfe218808b03c2151429984891db24bd498f805b056e0c444108823244620ec4ae82ff086e275c05142ff9e023a5436d82fe92bb06240c581cd004a01349a986f112ba10dc78f5353886217ac321531f9d7a10dc75c52f59e5e10dc7894ed983c217ac1cb8189070a062c32886eb0d2e191c15081e5291130760458f7303c217ac2a2839703120e14299818b183a122476c92598ca21bac34b82a1039a00940f293969db300a40c4818b1db20734012804d25ea016c04087df0fba47c442b83111e5e3c4c92c8e62a5eb3b640c58189039a009402692039c9205a40bb8e6b21e23b0276cc0291db23af475c8e8d1ee247a68f493da9db300a402d80810fbe1f74911885706223aa47b88f12983b022c7b981e1072e06241c2818b2456112415094971db2016c60e4ed9831606249159203183b3af47668e8d0db60a0460e86f11db1480e01480810fba215c0c5818924560c44754828104c22db27b9c3d1011638146e88f271d8a3dcca4b8f589ee7016c11d80290312062c36d82b70622208c413883b25aa0bbc0408281086e3a849158f0a9e6705d472e4eb18052091c9a94e81805200bc6fd4e2fa4061a525efd261016928b601680291bdd275e1238f708c67183c32143d1a92e0f440c4818b0c6648ac42cc859087a110c78048599b9210d46e2463387a2022c0c281870c66))) (q (ReplayFast.packedGroup 6 0x38740258047009205fc15d86e305f2126c20585db25e64c2ca4a440b9d2a39442ee8f130c0618bc456922311890be6371804b0092011c6ff802908163a547288e270bba015c04087df25aa488c45981df0c5e0c7430286031e2e3c6c17c8f1288171b8c6ff840b030e21948f887e5115a0204962805700b2181470c8e3d06a24afa17cc6510e1217cc94142bb9c12395470e804b1bfe3b74a5281071c46015c9a8417f9c12387402380131caa37fc0bf808100b601647248e6b0f9611620bfce091c3a012402580171caa02946ff92d51166396415d805b02fd0aee96a88b30fbe47c46ff80291d6a3ae470686e30ca2186497292c51da218142f98ed50e12174a0bfc5dd1bfe1f7c91181df11260e9c96a88b30fba215c0bf85e518fa43a46d686d704de0aec17c4e599d2a3a4474685db0dc6181c3174e1d9caa38246ff80290312062c60e8e5908d6121473c8e7d01021f7c3ee91f110ae39d49318e951d720734453802500e2387273ec1890316015402d8025039a3a3273cce091caa396460e8dff1cf200a4242846b1bfe1f7c96a91f1116639d493185e51d71396660e8e551c1237fc0c2818b01aa09fc72c889310364b5473cc08100b6015c0838e1e9cb300a40c5818501aa0a7c13f8c1d1bfe3a4474686e300b6181c45f80811d521f7496a88571166229c9628e789cab382403c8dff005206140c58001004e00bc0168e5d183a1b8c72a848501aa09fc14f8e8d117e39649378e798936387272ace551d29131606a829f098939d623584851dc2498c76e4e5d830a062c72e4e6784fe0352730c4851e0139660c2818b1e2639647544e1d830a062c7138e591c393976013802f005a3b747488e59890a0a7c06a4e5584d237aa71ace411c6a1f02720c53b071a0e4c2a087110ede1e5a71ac6510f161bb43664e118c160c4410782c11c4538367628ecd26163ae2704c07913ae022a702d1ff0ed537fe014822f1bfe37ac2d387f31c0a09440b78e6e9c0b169c1178dff1bd61fcc0458073047e094475a4deb809237aa6ffc5a71bfe37041228db89bff092c1288e909bf7520c75a8e91046a37026f9c5450a7612726f7c6150c8937b626987788f8f1f1c9aa4deb8bee0a7c0fd4de9820a022a37fc18903161bfa6eac1890316173c01245a780d60786085808a81bb10c498a403f88624bba014cf2b007e00a40858e08807f169c7528dd5005a3bb412380dd1c6a015c0f080810fba215c0148e09072e00fc025838d183a3b24168826125be0ad45bf84491ea930760c4818b039e01dc012496d88924e1a01fc5a71d4a3c3c2f4803b0a66151424380dd1c6a00a4704803f1baa10dc02b896d26a100fe1cb8385030a062c01f82a301a925b62d38ea5048e3bb240ac5e90076205493245a7805238240c4818b039a0124012807500d625b46ea41e1886e11046f58f0f1e8639f426881691cc10526024948e81bb00a40838e08805303746ea80291c6a02940f0806d12d903760148e35014a3072014c0a50052375403581e0805302940148077011500a6764823f014a00a42a285330916110c21b8f551e1e17bc9c8801303c100a604980571d92052473e80290b4e1f7406e82b51dd90526764802900ae05246f585a70fbe1f748f88ded10ae4cd419b8de89bdb1694303860d1eaa3db440f844924b63c3a6f5c44308823d548788f429bd306240c3807502b936be160860b238d052611f8ec881bb071c9a78857041e082c06e85b302921eea63ec2350886181c8fc4c238aea06a260ec06503c12fbe026948e97bb175c121862e96e7216477a8f0096db3b8479783111d792d9e2aa83b10ed52b8603b934493af03bc086496d82de39f23f9c08b0fe603bc6d948bf856e4d3418847f39b82022c03b8075071a035c1cb82d11b7a0ad43f98db71b7a0e341c9835304720cec5be47f3845e370404580771b7a01d46d7809300aa0ad46db833b26451bfe2e2802485ff181c2d840e180be4242045c2ff03c2038445f86ff01163c9c12e939681170bfc07081cf0312062c5f786ff0116038445f8bdd05fe073c70181e10ca215142998489072e0e142a082a10fe6028c1248ae10082275c34b85f309c91bfe17f80e1039e06240c58b670116308c37181e101c20bfc0e78e03117e186c9cb8229183a0e5c0c483850316009402182a116e6408402186ff12da02245b64b738dc610d435e86ff12da2dca611c1e101c2151429982ff039e380c24488bf272e022c60e839703120e140c58f0b08e20094021804105423a8472e82812925307645f81e117ba30749cb8e04983b022c0708bdd05fe073c0c4818b17de073c7018dfb086a06240c580251bde09240208deb1bde0e141c9832b062e02245c84bdd85fe2f7407048bf85fe038445f8bdd839e06240c58b67810e0092521ce15130b4a7440b48bf81c20e5c1c688be92db3c2c1248e9492c3180c99047f39bfe0a0405146ff98fa37ea070cc23070a0e5c60e82a117ba0bfc04581e1071a0b446f480e128fa1fcca40895b00660a044c28e15102e206c3f592250dfe40b4a4646ff8bea0114570808d083a11ac98680450dfe380c2fa844b12c225b43768e40930b38c415a8ec492db194434a86cd12da1b8c17284a521123d824adce8d056a38723f9d3310dd6290a070c08b1bd20e341cb82d1070a307415081e10a8a) (q (ReplayFast.packedGroup 6 0x231616982d7012e4f2a453c3bb23760cb244fc3bb03c646ec9ee48938aaa0652432c195100e23cc3b548278a2e168a40ac06f25251fce348877a8fc71f6c0d447e187de4d92240c049053e07fa23dc47b0902151a3eec5f308a51f2e2eb936e8bcb01a412e88de8b5f1fa42be84512672157425a93588b4f17bc224939100ee4394205c55d08be4c62107c067245905fe27c875081a301d43e5402ba682083a013c0290a8a0e5c0c4853b071a062c01580270b4e1fcc6e08dcd0fba36cc6e485af263a371421985e51b7a0b4415a80d102fe2604205802482ff1f742f285af005206240c580d102fe07343f0417f8056169c2d780290fba17946e08db31b7a0ad40688dff08460e341cb82d104c205fa3f0c423004903462a2853b01a212722f2c0270bca30722d7c0270056169c6e68dc91ba210fc6e086e30fba36cc3f98dff005206140c585af183a36f415a90f925be371441184851076035413f82ee8b5f1fcc29985410b5d1f7601585a70fb91f7e0328de8804f169c01343d181961a4a013c02b1bfe0f4421884471b8a11346e887e1183a1fcc0238db51b823724371802712c23762013c02b0fe637fc1e887e1183a03140c48077039e4ffc0148431088e37142268dd10bb6009c0238db5009236e43ef8ddd0be6194454a86968fc3111c6e2844d1ba2176c6e08dc90dc610c46de860721f24b146d988ab10ae126c0388dbd0c0e10c46e08189030e376447b82b700c2083420f8db7066e059a1e8c02b0fe6041c01580290fc20f446e847e180561fcc014931b10b200ac3f980290fc2374408383d08fc300ac01487f31b924c6c6e28dc11bfe1b8c3f08c1d1b7a041c87c8db28fc3176c00987e1115a4c2c3178dd90c0a4adc27c8de08fc347c42ed802726291f7e972831d27591f7608387f28c67042c13044c5807617a4932417f8312062c4a18024805705fc01485450a7600ac045807108171f8c24e402b820e00ac218802902fe0f4630985eb23f637ca015ce09020e00ac60e83d100b6015c70f43d1871a00ac60e839705a20f440c58189104e00940e692a31c1205fc014931d1bfe102c37584c51c4e3ae474a82b5005a2604040841f0fba3c7c42b9333211e183478d44c5839a05fc014931d005630741e88dff005e02043ef87dd23e2215c262863308d64f84204895b0fc118ce6ff802b183a05fc014931d039a131401780810fba215c30983d10bd601e40c2818b01aa09fc3198815083e256c107820b0c1a0cdc3a98eac898b06140c58e8d098a219440a48279c1205fc014931d005630741e88dff030a062c02a80750fc6102c14f80d508d6209c01793cc904f05bc73847e38c2617ac37584230c85102e3f1840b1e022db4017948a8fc706140c58ea91e2600b440a808104fe1f7c06a91f127c5102e0c2818b0db6102c13f80d508d61314188928f104513167468eb9005a4e849f0440b917e3a3440a8eb887a31314218840b00e2388c0158c1d1d6a016c0bf8dff00520f447788e110582208c96187e326d237da3f1d31d28e23b72262c40b00e2388c0158c1d1d6a016c0bf8dff00521314772844d07a23bc49e88e111bee209c72e87e2898b102c03a8892881700ac60e817f1bfe00a40c4818b0116009472e931d1dba51c42058ee5098a224e0b88e6e90cb11ac73344c59dba073474885e901164ebc7b78e4c88173ad41c68393247243c42268ef906ba39bc1a289b481a3184c009808b072e0e34068849b05a100ae009808b008e00aca5142f9820e022a15dc0f505a100ae009808b02fe00a42a2853b0c26102c015844d1eca0be2015c05b0c260124023804b004e004c0148dff12ba0aec0158e45010220543ef87dd04fe47c442b93e1062211ac9988e628057012c4ae805b0092009c6ff802901021f7c3ee91f110ae0c44262802b08123a747a3846b102a09fc99844c5809237fc01485a50bd2083c75482ad01a3005c2f583850a66194437585d30d9a38d434980d10d29102e014817f081613142f2c5410a66004c04585af8096011c26f44c58c26004c2a2853b089a3d94516849c881705fc009808b008e480a17cc10709390aee72881771e6e3c1a0bfc079005238240bf8431263621640bf8e09005210c498d8f0b086e3c9a0bfc17f08163b1402d8e091dd20aec785802f1bfe00a40c2818b098a004c03882f91c62020475087df0fba0a7c8f8885701aa423c235937e898b05fc70481890316131475081cd00920092262ce09081605fc7628ee91bfe016c15d8f0b005e02043ef91f10b5d102e0bf8e09183a011c79942f985763c2c2f4802f1bfe06140c58081102a1f7c13f91f121ce035215dcdff005206140c5804b090a035413f829f1d420aec60e8ec4857700b402d80810fbe1f74911885724ca0c442d28f59113e126c718417f9c1201e40148185031605fc15d8027005e00b473084c4857705fc70482bb05f2219460e804b1e010be670482bb1bfe0be460e804b008e012476e8f130db2102a17cc17f057617946ff818903160be491580a31e5e3b8475e85dd08b10be617c8edc8bcb37fc02a807700e23b842f28ebc90cb3af402d8ee11bfe126c2f2ce2b2916229a22cc05b11ed0be603c8f2f0c061b6475e805b16e50aee6ff85db02fe4bbc2ed92f301020aec24d8f2f26163b8215dc0571c5505fe7048dff1caa) (ReplayFast.packedGroup 6 0x507e1e783f4a81f04c419754018b0206ca8dfd1bf07e94fe62c29324a7e718743a753ef8e924f5a9f3c7d511f94f8e1f187a507f50a268478288a7c30934882476d900e1db29eec3d707b22d629e5c3e327954f6e24e86b50ba651a42fc8486a7a714fc29884dea7971e948a753538c1e4d4a293c5730a4d4eb635f93ac849f093c86993e71f89093e9e58243049e42fa45cc8b9115d4f461c8832105454a5e94b8d4486530eec194829f033d4f368d183faa7973eac11b8fb2a78b1e8444753c386ca34629dec61b0d994ebe2c187990f2e1afc77253ad8d8a51529d4c57507b60c041aa939124731cc409e9238a74f1a7ca1253a1876247029ced40d272f3d3c2e9522d87b615d49169424a6470f6c991539186020d4a032c06700c93cce1d88f32a68302949a04865876215544325091a122224a3b6c8f30ed94dfe8d78dc0a6e3039c9d1536fa6da094c6e9536d9b86095c77553658c6e174a9aaceb7047e370a936d26d0c8a4d4e308879aa6a30cac9a6c39105414d16308874e829715cc1ed8dc1029648b218fc31f07394d063ea8892a6734b640338162a663509447e880f25e94c8e13882d123be035c34f932318454cae0f888a6a10f01a48435323a3625092990c15527e53d0e1f68f428ae315c47354ec58aca3b1298fc27125254c761f591c29d031a0c740529387d64a4a844c3bb03c60c048444eed8ac23bb297cc57d07d21d2494e52f58aea494a979c55108e61daa977c565268d3cce8e088a302463cca972c55d27dd4b7e96c8162859f161c1f782cea5b30c0c08b832aa58b0e4419952ab874a1da2951c7490f354a7635c879aa52f0db45e552938d7a4822524c3a307422922947c57d1c313ab61dd8ead06553d0e36386c11e854a062168024a4f3119435f865aa4df07a4195525b8cba1dbc14588dd83aa0cb2167c8dd059e3bc292cc76f0661453e35c914ea48b160c992477b8d0a1dea920c04b09bd36ce1c483911b6513fe35d84fea4733774916d1b1034d40766ee901d034d48562c286bd242948a61e69020a42b040c992520383a63d1a8ffc22123bd47eea129215184547e629593f89eab1b2c7aa51e98ec609d41ce434186820b128e3c69f0ded3cde0698f36a3770e44197514f8b061e6207fc7131cb9039e07f80e6a1f3078c32e8713114d43ae2aa876aa1d30bdc4214fad82023eb2873c1890606470a07ec555076242440c940f781fa03da871c1332899424647a88a2a11f20bc4014ed18a6e3b42844c137065541fe0398228a04f04b4099802489ff06142c1845f0aca13fa812c3631a3140868e783f49deb157477a4ffb879a26d48da83f49fd3103c2474fe3877a4a5a7b9c3bb07220c7c15048dda522237403787e0859f0b3c46e807303653dbe1c88383072e3caa7b6c39107060cb207bc0f700493436686814516393d9618287108f8f1f1c9c44f61865a0cbc02681fa9eb31f4c4294c278cca309a7aac3ed0206482a7a7c4650cb53d1e18180249e870eec8e191d9060a174a764c55d081e3b2426e4f378aca067a799c71306653b963a38ee49e3f1574243475385a63c7c16b470d8c3a1d4a27fc75f247e151c30e870d09fe1d4a797c3ed0ebe1d1c3a08f2ba3b24ea41ce4f1f80de08aa78dc6b90b060fa4a07879a9e2f078c1324f13860a0e722ffc4130e5a17fa787cead06653be61ce91d904ea174a032c0650fc13bd62078486813b027413e4ef18b0e0fbc3cd4eed826e067a774c6c70ba53b963a085d29dc312dc26e4edd81a64ec276cc6c127b13b561f3839c9da309d432d4ecd829615cc0d34ec98a7a121a762c3bb026e034c0cf4ec18cc6508275ec1eb04d53ae613891aa9d6b388c0fd804308b53ac60f585d29d5b0e441544ea98caa0e72752c6af0d6a174a750c3011fd13a7622e88469d2b078c1354e8d8afa1272740c3bb03e209c415146b18d621adc2e94e7d87b2507a73cc3b1273939d63ad92409be715846f94daf80be36ba5eec60717b939c612d93c29cdf10d48124e6b87b250026dac45f1b691f2e30187ca8b4f30742d34e678bb2252a4b6c5ef12d9398e2b9946c9cc30ea49144e5d87764f7201bc03720fd396603b90e29cab01b47fd4e5180be423a41fc401107d21062008840908b100442244b3880212ca3e8c1cb0fa11f0e0e587c29c9b0eb46fb4ddd8aea37726e0c3d51b8139262bc93249c8b15e43c148938762224a71ec559268d38d621d92f89c63019c9504e2b80ea4f12713c23d25bd36e62c28db8890317dc2404e2380a249e270fc5672881387622b93389c3301dc8754e1180a2409a706c3db236646bc2ba8ddd034e1cc409e85089c13152c25185909bef154ca354df39bd617dc0fe8de9826a067a6f0c57511d223cc8d991af0fae06a4a1282b9245d37761ed87849bb30ec42aa8801236e064c9e988a29b8b08549524dc18ae2453a6dec575236646bc0d3833f0f0936e61f58103036536de2b6858e9b6b4dc42444db3860623126d6c58307de03cc3cd881f0fc131f63dc91fc96e7050c2ca4b6d8ad6153c2c74a9582b24aaa3c1c5590b45149e92281a6868346bc3c387830a4e0d044214a2d893a14bc2d149b58ae605140d349818ade1d6c2c89241112a1a7c8d988ff01ae06a24b0c58f11c61e124aec3e51fc5231e1e786a105ca231a4adc58707de1e5a46fc6b909cd))))) (q (q (q (ReplayFast.packedGroup 6 0x5226036806f2721510e2a6854b168902de2c18561077a3bb409b879d0d721624ab593250182031c05b849d0a7a1194a21956f0a3e10ac27c84fb29121e6aab7c447089a139437b872d0d35510e26f84e107e617e4a21556d8a9a4aaaa44c38906560484a44556b877a041c77655698a9a152c69b470d8f363c4c3865567a366494aab2d1d91e8f3d1c1ce511f85720ad488f51438582450a76ec6891db946fe1d291bf2555558e1eb83d318b530862898c20aac3401414390d0aabf15bc1e687e2aabb0f5ca43555b833e00942968120aaaf15bc1e68370a0d73f0c0ba906aa12f425c7e1816920d513b62b584ecaaab143c69f51fba35e46cc13883e523f5554e22f80cb2465551e24e8547096e1b0aa7dce4d239e0b0a8e0c3cf079a2d626fbc0b10cce37da6cfc3d71369345e1dc83fa95632ac4a7d4c978abe49443bc46c984421b2416a4ab19b3e47f40dc81bd19c60f8c1fd83b507722ac4a8787ed1932554c6d083d72a8e2aca558cab116a6325c1b083d72382345a875c3b1100246dc44990eb014a54baaa3c5551cc21ffc8d989b51b1547063f68ff51b120ee44da92fb2381476e40489b49c5f39ac8ed8ec09b3f367ca878ce29b3f3fd41ee838107060ee41db83b50372367c15d8e2f19ce29b45878ce52a8e2fca717cd9f2aa638bcaaa9557187138be64c8da1187219941378e2f063239e455942bb842a0aeaaacd1db0ed5555e16f8c9d14b6551e80e9546aaab326c16f8c3aaaa7287c573955316ad367e6cf8ab116a633848e0901d0ffd554e2aa94eb111553eea7d8bcaa99b0edc1fd4d0da99a3432aa8c5670f8147862f591e0aa9f08540cd895c8d57007c18386aaaa9b15fc3cc554b86fe1de2aa4c1810306287aaa3c8e911153cde1e08f369bd315841e080cd1bd15516039811caa0b0f94a824e2fa2aa38bc8a8554385824422a8cd51919c555062be8e0caa7f0614205415982b236e2960c1c725820832a9ec3a50ed5546e25d8546a4e31874938547184de0e9c3ec52398b7e17dca384d9da36e3b026bcc3e5042a0f6c2ba8dc524720d5261bd1e10ca2546a613cc271afa30ec3338d9c984f30dc3318c26986f35e461b47f387861fcaa9dc3c307394d9631e9364aa7317dc349553787d2160c38786bf0f3554d633d868d1dc954ce4008e60aa63061c205552f8cba0a92387c5830ba63b94362879a861b1c3c25e830caa070f7c1da9502aa5b0c241aa552b842a0f9499153738a564dcaa94c21507ca477aa93c4bf0e21518647a90ea82070fac0819460aa4b46cc8d791faaa470e4c74d5521876a1a1c3d5855f23e547061d491c11b39547e34e8508aa3b07340e78262aa3716fc36651c1825247021e4c3c9079e3472a8cc3691a894a8e1f492a2aa2f184c2e954198ac61a149a3508f8f3a237a6fbd419211e37daa8ac21505b552c610a895d05aa0e44a58543587ca0854a8a880f11fa3774a1287310d3e50d2a8ac3db0aea308c0d380d7027a544e4ae83911b89544635e9444a9e30ec4a785421814a5082a87c3611a3138be2f98e2eaa0f17dca83550d843e0b42a85c30707395426151804903fb17c40fe5507808607f2a82d1b3235e40741c891faaa0709c446588f9101647eaa80c5ed09c553fe2f882a4a9fb1b4c3b541a387ae068aa7dc36b19c553e625a94f891970ec42aa8801236e232a8fdc3db23f553e63988508a9ef010409d4ecd87a63b32a7ac5bf0e5d232e44988cb0ed553ce4008192a5af014496b54f1900246dc8e0831b114553be1ef83faa9db17b439754eb91e21f54730476d8aaa0ec43b68892a9d30a9c15180492769539e02480470655539697a871fa5f6393238dc71f0b521c6a774c6c11dd151ce1df94730ef9538e1df945529c30cbc026832ca9bf06646f58330a9bb1e848fe54db8aea0f6c0d354d9877e1caca6bc55f0ef9308e1ed8c22a403106409c9200a9ab52dc021832aa04b40946a254d38d7a4c926bcc66d1af1534622f86cb0939533e2f885ed066153360a381431691532e34f80d705a953268f782d4a98f146425a94c5881e4802a61c5f30d2907d60fa8330a9631e2ca5854c184ee508aa5fc1d1039e0b4aa5ec21f282201b416a54a59f5a5292a5dc465263152e62bf879aa1f70ef4776813721f54b4ea1283db0aea4b4aa5bc32b290607eaa5ac21905a952ce9f38786a4ff1d8c93f54b185920d52361c6c30d92174aa57c117065d52b625a85192957157420784dca74f171c34a4343a35e4e9c3ad83d3030646cc8d78c230686035c421826d05ad52a60aa814f0049529e03982d0a94b0b54a2c821f00490d0e1ea85751bba0d0c0d34f138ec23c4aa51c04700920cc2a4dc2d705a2186c11554958a0e1f82871c565077a438aa49c6410df5524625a84e509c2146498d548f897a151a937c3bd026649ba402c80505870e841fa41a3a36620cc0d182c3027a08041a9548d8e563f8aa45c1cd03a60cb29eac49d08ca4f5287dd48321f60caa80ec57507b646cc8d7901ca9070cac2fd832ea9030f9c1aa547d80ea058a9edc45f093a1abc9ed532187ce4c8276ac3011da951d68d98e6285170cb41ce81d504da0a2a758c1371fc60cc41828eb0a8e70cb42fb8f60a8e3098c1358069241d51be2b186850ef951b63ae840aa8d71eac4475441a11e0a3a1a0c3d910660d02a10c65d2761) (ReplayFast.packedGroup 6 0x41c841832f09f638aca1483210996486c3b1956e8eab48ec32e802701c602dc2c4940f09261ecc3aa83bf0ede1dc419c9319291612dc28f842128ad51d60838eed0385503e91d86f101c603d407980d70a1602dc3d58ae11f764bc60de8a3706e32b5ca3a8ad307b60dc291dc0b70b12574437b80e301d603bc2c483b3247618dcabd86410c7a147c25a95f121e2420c01294e7293d48ee1d986f701c603ac077844d2b9a0c0c2e294cf02720092758ce4d1689038e05b858901ca579408680e30de2113497890f12ba215f47469083076606f41fb93250a8a119c8ec95a1060a5292454c1c30b0a4c9424e846701a9038e37b810d2bca039405b8589247656ac1348ebd04d601dc31081e9281e1ecc1df86730ede515c75883051eca070c19784f91152038aa07c65d004e0ecc1fb832129be503c01254df81325164ae7839ca477162437b810d26e602dc6f595bb0f660efc3b7830328e6522caee94df29460c040e1923b28fa4dc2addc5890dee1974013810d2bca142c05b83b30f5606e40de83f706064764add80bb018a102c01284230a3d56eeaf2865d004e476418180a52b22583ca4c822b05aa3eec7fc8ad7073a3c4c2c78301112e20048db94a516d656ecb0bc3ad032952962be923b27aa1cb4a51422b845208ac3a994e7294958569f391a695af15b42b78ad6ac272b4c2c788e3284952cea598194979350945d18ecd17914ea651c93a9141d29064488a40abaf0eb4aeb56118d12554a216d5651e2610b4944560f8032004c06a560d8b2615b424f8b46ac1739345fe4ed19da21a1c37b560981320e72b03ca790296286ab02c56d0ade15ac5a85603899e0cbab00c8f5112157fe1e689b4abfb01cc95055fb9002224c05283bb054e0e446ec51ad9bb2224c1c891ac86431c941908ea90ba557e6abd8648a4773a34215923a9da30eec37895c11da21ecaaf2c5390a861272768c6ef26e6184c37895e51da22de2afbc075085d57d690385908cff0ef433f86730ede537ca458f6504d257ce31085d2abe3074c9cb55ef89c2137c396804b083957b67898ea4abd7144c6b555e99d1a10ba9cbc391060a4e5aaf3c27b0cb54e762e982752739579634383bb0c261274ae0852f08ca2de2ad3d5a709c9578e29e852f09c157861df877ca7d74fac44a55df8ada502aaeec38906fe0cb2aedc56d079e4932ae0c1cd2b8157662b3877ca6db0f3c73a5105a20a4db254dca9b18fe557459c4a9b8a9a153c54d475387220c043a9540fa406503aaebc3b1182d57561558268860700541818131296d3bb61de8eecaba707340e882a0aba353643d955cf8602483aae6c6130c91572e25c90829d370c1474d55c9887a4562ae3c7630d35562e22d958b082a1d8c32a95649dab061c76a536f8d0e5362882c25126dd3eee7dd9104ab8b0e8c0ca55c39fa242840b49072ab830744151541f874a507aadfc5f70d35556e1de90272406556aadec2690dee526490755bb9542224455d55b991222982adbc62128d1404e1418281202556d67e0823f220156ce0b790a0ab6317b42f8832cab5f46d4161557787ba0f7c155547b94fe052c5555475971a557456b53d187764f425bcc3bf28aa1df25b5cb6b16f22dc40a58ac092c315b44b050c5867a2e7a11ad0d1220608d47e14fbb84a6094411c8fba9e8f158c2434a4d877a480c197832d039a409a123c2471f7208c47d74247848e08ec862470d8ade521c2c783db07a62254a3a8d14816f162435c87a5016e3d1c526870d011a55da386c6b90f4a55dc35c8583093a119c23285450a5e14f4992879d0c821c3437b845b2b16501ca3d549f827207a4a4f95a4ab5b0f5cab955ab839a073c13355a987120ccaabac19511260eb4610547b8cba009c0f19575055651eaabdc1cd2af5569e91383308fb715bc3ed81a4ab4b04e4ad1c1e900a55686a7380d49e8f1ae42c18a4d093a119c23285450a5e14f499280b70f4a16247a3870d0d7255de6d681c2a5bf184c9878649259e171427281390262147c21580248e1b1e743d2844d089e1bdc08681c31de24b7c1dd82990e194b7eab7813901a93d1e3d2879d016e29342c481c30d72160c24e846708ca1514297853d264a1d7c1f78ef11b5a1f8430e8423083e55dc37b8f4728ce1a6c1dd957525bd55de31d930f0fd2137c08681312aee058aacfc0c50049567618083e906a5420e1819082946f15342a78a36aaef1d7c18083e90f361d047728ef92aed52662df9498a483035409c9240ab37184c98786490b8a1cb427181392b190a4e2b78293034956661e683f4ab2f1cb419655958046174aac9d16f066156462a6854f0a962a8a74dc7251d35563e28785131ab956360988024ab17116c20784130d3556262f784dcab0f1c94197516f899645baabac3bb2ae95616392940e9df30eec77c55839a6a30547268a8eab032a6424f8aa0aaff33f47668d3eaafb03cc0e1557b839e0982abcc8011c9952161eb8c6e805352140144f47839a17dc7a3869a849f0b84127521187764842abbc01701a93d1e1dd829703de3d1aabac75f07d2476478d552d87d21d04a964a4d81e6162405b87a503851e3e1d183a1074a2932386d38b0f1e13e43865207a40e069aab9c56f0526069a9c5c75f06024e2aab8c513176955ae301862ea20b55ac88282571f6555ae11f82411f89)) (q (ReplayFast.packedGroup 6 0x4de4272402b8c0e00aa91dc6a11ce947561e6856f249946e61d78665048d3d0e3af8f429c77117c71d519180ce4d228a1c16f213d447e3f58822a1030c5c18c9080a18f0324247508384664422833c05b0476020245dc04d09c5229623a80351176229238dc03b06321c6c04a5051881a47541095021a042469a7fcc3691755238e2b7859111c637727b0c53d0a5e137276cc5350b453b461d995dd07f53af6051831923213ac61da93cc9d5314f478f471ba50e1c6a72cc14307a655ca702c5570a2e46e26f0c5550b1647ac4514db3a7424bec0d34c219cc24bec4da4bd785d60b0a5e4c3050d8636ca5d1c3a505d619949f882c2973b0ee43d5877a96d719e49ec4ad78d161c9c3be4a9b8f421fb2425c75b04de212c7354a3787b225824c0c3a32bad231613c8ed891530ea4a2f47db81f65302185c30b2a4d1dc61cb80270cba0e14153402d805a028a357c3db130119dea5f88c48ceb0e949fb4499827a2e72216c06d20cd104e30192e8848f15347024235882a572c0124229849208c488941a5848e08d2071c0e306e2038c9b780b70b121ecc07181a50dde3a541dd86ed2b821abc35a86bd0d3e02dc0dc94970196564411483f708263eec21684232ae110b656b86752752163c9188895112e1cc48d795fb0f022f5a209c6ef1d2a1af457042298172030c0dc8e95077608a47dd842d093255c49ff9203082656142e9442d8d3e3a541148fbb0196564405c80c307760fdc9ff92030cea48c49c8877102a61d320d2c0e3034a0dc60638eec834b038c0d28589016e1eac7688107085906961b880b7034910b6abe810c86e310b4083842d01de0dc407183bb0de257043aa80eb054a0a9c0f783910c26009433b939c8ee348c49c88709295d19de1dd958486e310b407190c72b22041c1b844998a16116cab8437181c63a5407580ef01ea035c1dd95d309322b840718fbb0dee3a540dc83bb016e480c012837108425614a06449981c60eec0f782a1072204e4195442d81c60eecaf2810d07ee030c05c842d0dee570430987552be24e7424c87251cb9126607195e5021a0fdc06180b9085a1bdc30983bb2b82032c1f980e526e6162424c86768eab17b4995467789ba1cb4392939c8933113496f442d8776197433b86830532009c21640e381c61bb4a6c80e309361262386c3cb1bc11266071810d09321bbc13581e91d7a09a4ad580b70b121ecc35e937707660fdc60e95ec8933162405b84990f6519fe2b693eb0b1d17fe27d95f68933038c24d849907ee06f40dc83b301c61af437786ed0d3e02dc086937715c2108c20f8fbb146e19fc2ff845a8cff5814285858f060622540af91b3235e4e445e48ad28bff012c71192fd0042062c78985ff1d4912661fb81bd0372038c35e86ef0d3e02dc5708fbb093255c451b867595ae2b4cb09858f1746559c44a4499a462207c9c841a58b121eca071c0e30b12069424c94d90ace0efc3b7948b0cea03bc0758107204e067a33ac3bf0ede522c37880e5021a066433f832f0c3a0c14a2b449983861614079810d093a22a42328017294651543b786130ded0c860648eec845716140799324834b162407180b70f65038e0d2865d004e1bc411580eb01de03d406b81b90f560ecc07180b7037a0fdc1908675013a3c4c24c958b1f7609a406b957125e112660e795b68643197401394992b220c84ac5842f093248c431dc50727210c8657083211d7a571a24cc2ab2b7a12622d3cfcb086a3f6a24ccfbb06e355c41b84321a93219740138229241e3af41808ea90d3506960d2822b020e4ec20d2c6f70c2608ac06b81b90f560ecc05b81a50c8218ec20f8e592be23d843899385076606f41fb835506420c8c24c850f1699126624c947b1846202c4008dd91c9a361224cc50f1b2d0c8e2878c3086435644b02870d0eaa163c5758323112d069637b8613045603bc217849901d603d406b81b90f560ecc07180b7020e06f4acd957b0c7a4e5c19081e9244e009425e81312106138c09e87130b4e57ac0d28b611446228c47887d515d639345a141a58ada56440d287db1c1a202cac087ff1bb255d461080b11b09169eac88a9b05262bac5118323112e58342c74323900237647584321865a0cac26d95a52b1908ae1d980e32bca04341fb83230cba1bc4013822b08be02ec06286750d021214746842d08b6386416a8ff884570c8c32e80270de20fdc0de810d2bca03949b981b90f560ecc07180b72932583c190841f248208aca6f826884575644b0794992bca197401391d9014a0c0c115815f1f764e445b58a35075a0654a308bd286435794072937326360c82191c10d07661bdc30980e326e60394af281bd07ee0c8c31e95f129ce19042d3841d0641169e08683b30dee184c07187ab26e60394af281bd07ee0c8c31e95f129ce190405281b9016e117c992938d1d1a15a42d3958f2bee0b541a9923b0b1e1dc444b871310021384091819114be40ce881903320a20adc81d5103a23e450c881523b8a9a153c5408abf155a052c51247718b1e225c4008755032a37641d68c448eab163c44b91b714962aec265c3af0ed10c8e37b930f271a0c8626e84df24820c8c0c5960881c71624071923b0eaa0c84079947486431bc413581e91d7a09a4ad5865d004e03ac07780f507661eac31082ab2aee480c01284b90262) (q (ReplayFast.packedGroup 6 0x386c12d84050c024f640e685a50eae141c3b187610c0a38d473fc5f70ba538d60048f690c6a22b48f88e3502de3d149c28e7e8eaf1d8c2a1839b0a7214c40e687570dc6181477d8eef0bee49c23abce1b04b61d847758f570db617dc2298f5a8b4b169437086dd1dd516962d285079e1a181478e816f1ce6141c3ab45a58b4a00bc237949c880b386c12d8207045e1d8c3b081cd1ba6370c31093d90ba6371c2ea85f71bae1b7c31a88ad23e210146e553eb89a2580a9d4c6e30dae3bca9c2c4fd27091d5e3b0875f0c3e0d443ab53858ec21d7c30f874ca4fb22b48f8927ca6f31d843af93f2a68b372c21f8dcea66b13e43a643119dc6389c1888f31093638b2993c6d5117d4c1e9ec86191eb609fc02d8eeb117e1b6c79452ff82ea397a96dc1cd25b54bf668183631a594b6e2f892c2a59313f43a652c38ec61d84a8b52c188863c0a93ec5db087a4bfa72dc17b02ea396a93dd2db260d487e23a84089cef05bc73b4ed782de39fa743c4351b953a0e0b78e7a9c37081c1348613039a081c13485f10ec61d842e948c18eba1d7c2d087ae88271cec76b833b1d0d082e3b0875f2689081e103820b08264d8c30e93d90c61104e2098207086214e429f806b1182142495b81092bc92306209820b040e0964117806b00860e642a183950a7e0734085810924420094087812109a2230478e8ebb1dbe37f471486050b6123061fe84351cee3afc7008e2d00c24c9c0e38035012649ea411c3631a91104e103843104b20e3c1ca8067103e0d5420984fb25824adcaf24413840e082c20986318c623c2421a8f248c6310e421f8f02882709641038431103e082c11793d90c0218643188ec31dce3d347a4833d0db20adc106882310ae230445584128c6309649ec8619040e10c440f820b087e18c242dcc3f193e0b746a4463187320e3c169839506aa3ce47718ebf1e620cf415b8c66841f176479a420b84be3bac12c8ec70416083c0848ec71cf60cec1ca838f06a60e6416895e50ec61d8429881cd0c324f642e98f291e1a17dc9c68f5708de317a105c25f04b23b1c1058823258618c40848e3300be042c9b48e068c63097c77582591d8e083e15b820e8417097c12c8ec7040e10c440f8f5f067a1834775822f1ca2083471982b709363d6a103c25904be08bc1c7839510b6215c1038ec71dd618c473d820b26c6113c7af8355270a17fa105c20704be08bc42d885704b23b1c77586311cf61d843af8e1b1c660ad402f8e5104164a2c300833727ee3d7a70dc25f04b2081c7759379045e216c42b8ec70ec6150c1cd85390a62073424d8f5b0c160adc1068c5d067a49c47af4c5d8a6214fc9cb463180c20cec188820b041f4ea47ad420790b6215c12c822f0c624bf445691f1040e083c3038e2724fa386c62e8e870ec6150c1cd85390a62073430e927127b217dc2fd8e731cfe3a149e68e7698bb0cf410682b709363a0a107c20704b239b41ca838f06a608bc42d863111b20e6490f861d0c323b5c1698ecf067e083c2278c5d05724b2290fd33500d61d8c3b081cd0ba617ec769921f1dae0cfc380873d09d213ac217844f1d854cd63028ed7243f4d8c107c1731d85081e117825910b618c497e88ad23e2081c3008607041d081e117825910b618c442b87610ebe081c90f8e27266a0cdc9f5861d27ef141c3ab53eb845e216c42b928b021238fa90fc259045e216c31892fd115a47c41c7839527d60d5410786190a8614e490f849c841f0e541c7825927d60d543b187610a6214fc0e693d90ba63aec2fd8ed32712392c10784fb09b94fae3b18543073614e429881cd0c3a49c49ec85f70bf63aec75f8ecb279a3b4a103c207011a207a964c1091c41081e08492c9045e096442d863125fa22bc41d8857040e4fac713833d1c7d4fae75f822f0dc60d8c1794207840e1d8c3b081cd1c420ae4767861927b2174c75d85f723ca3b2c2378ebea5930e541c7825906aa0234681521f88524b22318c857071e0e5475b86070c620d5477d833d243e4a2a960c4fb2591487e90f8edf0896340a318c631115a47c43b18543073614e429881cd0c3a49c49ec85f70bf63b7c7718eef279a3bda42dc25904be08bc455885b1dd63adc318c6070c6a18c42ed8edf27b23b8c36b86191de5216e455885b04b208bc97e92c0a7b31d8c3b081cd0bfa174a9e6c5df080b11bc20252c184be09643b18543073614e4298853f039a4de49608f5f24e24d8c9cbc5fb09b94b0612f825926f23c341fe8ec7045e1d8c3b0838f072a0734398860d067a0d549c285d30baa17dc2fd8f571eba4e243808e5f25823d6c9cb93a9856a126c71953979d8e0cf4306806b045e0834412887b0e7a13a495b820f089e39ec0b98f40a5830adc32792c0a70b3b1c19e8399071e18641698f5b056e3174212844f18c23d0427581791cf6083c72f53799d8e1d8c1cc85430ec20e6c29c838f0a620e540e685fd089649c42e98f5f06aa186419e82d31eb60adc62e52fd8ec61d840e6923d0bfa174c30c92fca47b1d8c3b081cd26f2174c3008619270a48f478a53858bb618c29bcc5f70bf64cac3038ecb1da61b7c92a532b91da40bc7b452fda47a3cc4978c6e30c693ff614192648057017c11e82b5005538e61418ffc85eb38e417a52e98bf2381296fc4a30cc6091a943c6070c611f1e18d87c6a483) (ReplayFast.packedGroup 6 0x1b3c301885d1b7d19be337867090e703e431280590ec61d840e68deb0bee234c73f85d30d9e180430c8e0f1de63b3c42ec23d1cdd1f1e3b18761039a3c4478a85f70da318642e9466f80d6010c02c866e8c57189c07c862500b21d8c1cc8761071e07347ab8f0d1bd617dc7038e7f0ba63bac2388ec70c323d6c16982b704722e02313c20f0c4e18ac3688f0d021238cc0858eeb2606381a368c06b008601643688f150cde07343b087630c3231742e946d18086016436881cd0f8e317473f47c781f211bc36e865d0c4a01643b187610a6214fc0e687c70c32174c2fd84dd00d614c429f844f0f974d2427247c79d9e3bcc37b823d17751b46035866f889e023a315c0f90c4a01646e3846f220a2ef2313c0f90c4e371c23786d30d3e197431280590dee44145dd462781f21b4c34f865d0c4a083c02c86d10bae18ac37b87c708de22943e581050c4e17ec3378e128f972eec34f8399071e0b5c5708c85057223b23e3c5d70da61a7c1cc838f0f8e041416b8e2915c200ac75d47c78cba0e641c382a71bfa11cc1428c288c5703e4312820f0c5617ec3e3466f8cde4f323e3c6d30d3e1974298853f1dbe1bdc2378d55089e1372315c0f90da61a7c32e8625041e1d8c3b081cd0ba63b7c37b846f08423552313c04300b207ec13f85d701f2083c3158dfd08e61f2c45c86268c57010c02c81fb04fe180c2eb80f9041e11bc31388b7115a18aa368c0f90da61974786846f1dd61a7c312820f0a6214fc37b8d55089e4e5c10786251aaa1a7c02c838f039a39fc75a8ec723be0adc642466fa3e222b43e5424190ba419a0fcc23b00b64f3c83340f9841e01643b183990a861d841cd8539071e14c43ae875f039a189478192db1e5207e407c8f2d0bee1a4ca068e7f24e23b8c30086191d7e0b4c79c8f31047a0adc9858b8d16fe22ac212885717061cec10640f983f209fc78192db1e52176c1fe820f00b21d8c2a1839b0a7214c40e6865d04823cd407c8f310c9e1b4430187cb115a22ac45b866f1dc61bdc12989510f7a1c0438a8f39172a07c493840f9a5b63ca407c86df1dc503e60fc81cd0ec21d8c30c85d303e607c496d8f291c9e090413f820f00b218d445688ab1dc603e43038ebf15c20ab487e40f99e6a3c0c8f893891cae14c429f80f91ca6137207ccf291e6a3c0c2ed83fd0eba3ce438080f923de3afc0e388e5067a1ef48f2865f174103e61c7839506aa0d5c03b80f884834b6c7948f03041e01643b185430ec20e6c29c8531039a17ec92e8e7f24e2174c72b86010c323cc43688f391d7e176c1c7839506aa090419e927b1736433c6e5844f1e4907e678192db1e52176c312820f00b20e1c3ae8395039a25247008e731e5a11d443991f1115a1f1c79a85fb24ba386c0fc8e7f177e2dbca6a8ebf0cca2f746e547c79e06176c43991f1115a11d41fe87130f963cc430c8e5b1c9e24fc3e34e5b8eba2efc6ac8e5b04ae113c6e54e738ec61d74adf4e5b8e261f1a4a4d2db1e52016402481fb0bf63cd42df8deb1e5a3c0c2ed83fd0c4a083c3ae8e4f0f8e2f4c49fc7610ebe24fc99a8f38927f399c3808605115625245b7893f0cbe1ef24a4c6610cda25243de4e538ec21d7c99a4e4f84a63b8a70dc5fb00b207ec02182571b95376e1208eb691db38cc712823d1c41234e3b1875d2a7121ce01a921e8ce319c43e3c53f0a621372338c05924ba4f4a312c0590a8614c42448deb090d083e218820f0c4a169602c92cc841f169496d820f1e1a0c4696d81cd0bfa39fc76380591c463bac11d9306816b01641c392d7072a4faa006c71d119e234c3de87eb001a02d2107c5a508861114107825700b20e1c1ca81cd1e0617f496b93d91cfe186475f831127d63d22188d3d90c020c4431686d91dc50c4602d88ab10ae0c42313c64f0da219c2107c5a50ec6150c1cd85390a6207342ea86271cfe49c475f8f0300b20e3c1ca820f099e0d548628f4c8c4b169496d843100b2374c6e38e23244e1f1c31385d70c4a375c3448bd08f8f07342d28dc70bfa39fc6df93d90c32376c29c85310ec6150c1cd92711bc64b6c6e98dcb27b2180402c92d7061e10fc36b8dcf099e377c380871d11a222b4316823d1b8510166ed8dbf07320e3c1698dc3047a10122d2c5a5086a10f42188059259a372a2d2c05925b61d5c6e984312599101615b8b7c840f47bca3f8e1880b3081c70d825b00b218849ec84050b4a374c3abc4371e51169621e8e86880b371c9608f0c80b3016477181cd1c3639fc0f581ed0bf617dc03b87570b4a0164202825b045e39dc7948f351e5a03e436f8e570c6a478c9c447578b4a016478145a59c36073478e4059839a386c02c85fb1cfd01662028e1b04b608bc0e685a50eae188473f93d90baa07b40f587c700b21b7431788ad23e249f40b78e7280b33c3473d802f08de0164a3b47c780ee03e472d93850f8e1b847298873116623b497f47c79dbe3bec77b87c71c9d394e254846f02ea394a3e3c7010f8d396e03b8e5b01f314c429f8117004a13741cc854309f64a8434e80f9239149f601793948eaf386c0e687571e3b17f473f47578eae1694202822f1e3a17dc7888eef24fa4caa78ece1b039a39fe3b187612be51d5e70d825b0ec61d840e68f570c4239fa2d2c4051c36096c3b18761039a18049ec85a50eae39fc7ab4757845e)))) (q (q (ReplayFast.packedGroup 6 0x3acc77f8245071e0e541068821104a488c43d881f1efa0d54306833d0b52098c5cf45a980563acc87284e90e7a16a441e8e178216385a106c02b1d66091440f8f7d0c1a08347288f770936390a930c38f072a1cc41aa9266a4ab12d428b84dca4334aa490d4097854e0a8c04b921880db09c44ae83e5073a3714013806d0cba4824151523d87ca09c418091c521ce062c3b894e7004a5224a86523b87c652e2521c39107060caa146c2490502290a0ebc1d70519474605d959e818303048e8521f972e0da45d6521d8bee114a904c1490115479600a92bca03340648f2900f08de402a8f2c47308ea456280cd173203211c48b251e38246469a8e4c271219d4696180901ca20b4dbc3db50fda6ea225a867c3eb2411430e1d292b0a0cf555c95882b90cfd41762c38f5aa07b0f6c4da850f289d40be1ee93d6a00315b47354ffd87b248ea71bc3e31c6d3f1681e954322a53dd61ef91de9ed3031c1504f678286234a7adc7a111693d261ed89b49e43434c1258fc49e3b4694122823327c1212e1ec884a9e2b0f8c3ca4ed781ea0b52765c287050244da761c7cd0ed53aee01580a305063b8a72dc3991cb53ad60c0837c9d0f134c1954e7987663fd273bc283200139ce1ea8e74971b2e344544e6faab25092736c3cd17ad399e065921c9cb700ac1514e5787b619fa729d44722d9393ea288e4c9c970eb414281949bef0eb46fb4e3787721e841fd4e3582ea417270dc3a51d81372e2a78dca9c270b9484c4e0f8a9e0e8c8ea4d9d9b3a2142700c3f1038537f628781452ae531761f68c5c9beb0b9c1614deb816e453a6f1d579112d376e1c193e29b9716346e3d1ed115136c61e186870eed35563d08ab0990b1eac343942a98bb1aec16b4c2984de0b7c73c4bdd8aca03240cf4bbf878a067a5ddc3b327f52e861df832e972b0c041ee8352971b47b42c94b8187b219fa5bfc3cf12c125462ad857b0f3e168a4a4c3df24e5178e2f18ffc928b0424822493f87d252c247bc10b054923d61409018836f06dc0ae48ed8afe151a473c3b327c5239607a954e91a715bc1e995f49173042c80548b783c64b148e645078a0e4e82459c30107765012455d6011c9918ae8db862b16cd22960e481cb0fb121ce172922e90bb15544268b6690770ecc3e3c3011bb119c60f182a48cdf035c731462b8cba57ea313c5a122c118960bc93a08bc30ec42ebc801236e4bcc44945a588e211bc432450791ea2d9a22cc7130813048c07e44058ebe102a1cdc0a510c90c4608582f3a01e028c140913284ab194432a82d6848716fc2e38696841b0cf415b820c80af015c2218080848355ec4a2420f875e19942a6876a83bb17cc3b792a6816b0a04019847303ba4984986405b850a4c9a02cc0510056307496e402b80b600ac96d8f288057016c05a8f2500b200ac92e81791cad00ae02d802b27b218041078f350482393c817424180b600ac9ec805925ae0c3c79a85d9115a234438e87010c3a3ce211dc2531bb5016e02d802b0896169202dc02b27b217f402c87630a860e6c29c838f0a620e540e6805b25b639fc93886191ba636fc0fcc3551bc60cf4202405b80564f64310805a81f306340e1405b80560c44311910500564f6402c8e2304fe17f4028820f0ec6150c1cd85390a62073493886192752016c75b8ecf21fa0ae4710816f02ea05ec7368e4b1d8613ec216405b80b6430c77d88bf1ee902d605a802b839a00ac73f85d503f24b6c31380f9041e08ec7868eeb005e11bc20486e1272508ee0e6802b1cfe17ec0fc92db0c4e01e407c820f0dba08ec93e91f1115a090477b910524a9090693e91f1115a1b7412a8634847703e40fc86dd039a00ac73f85d500b22b84156865d25b6189c107875f1dbe0954283862f21fa22bc13f8285107637f417992b307e23c840bd8f090b425742015c1f925b6189c07c820f04761b742eb82411dbe3aec015805b1c5223dc24d8f14848303e40fc820f0c4e4b6c11d86dd24fa47c44568bdd1d6e095491e423b9e1a3bac763802f0bc211bc120840883f34b6c313820f0ec61d840e681f91e223d5c01784591ece18642e985fb1ed208ec76586070486016c04092d5116640ba11dc1f9039a1d843b184591ece18642e985fb1ed2189c788802f25b63d5c07c820f00b20afc11d8eef1c6e1b8c02b808125aa22cc7338e3488b307e402c8399071e1a7c22c8ecb24ea2b8222cc1f91e224b6c7ab85db0c4e083c02d88f71ddd07e60fc92db0c4e03e4312820f00b21d840e68deb0bee234c739940d1cfe186431584711c0e383c6fc8df50bb61162315c1cd0bee39fc96d8627041e3c343e38edf1d76016c47341f98c4a01641cc838f039a07e478887c70bee1a7c73f8edf04760b4c75d82b7170107e696d86270c4a083c3b081cd005e18ac7ab85f711a639cca068e7f1dd6180430c8ec71eb60adc0fc462b8c4e00bc03c92db01f218ac22d8625041e176c93191f1115a19bc33888d310e61b3cab546718bb619bc1078671250e3b2a338c66f0c4e083c0e68e7f0bf63da47338009270a3b5a337c2570c4d18ae312820f00b22ebc11dc23b25b6189c0e68eeb1dde090c2fb8e7f1d6d08ee96d86270c4a1d840e6825504763d5c76388d31ce61884a064627a5b603e43128059039a189c315866f1bae371c6f585f711a621cc6d88e7f1b86) (q (ReplayFast.packedGroup 6 0x162436787ae8bcf00ac1cc83871e323b7c2f985e705060a8c60f441380560e1c1ca871306320cb46634211806e18c401b826708261c4c0158395070e0cb40e782111d3e082c73f85f51e8a3b9c3e5828317ed084621f84130e2600ac1ca8387065a073c73f85f51042028c10887cb17ed179e2fc85f31e21104e209843f039e39fc79a85f90c61104e7a58631039e17e473f4267806e104c61b80370476188c015841304ce2ed22d4c8f10faa22a2209c02b006e188c131823b070e0e542d4841300ce4644195808f008a18c45d283691721104e01b838f072a0d4c015862304c608ec29c875f0a7e4de4284841317aa2e7c5e2873b1e9a10fc79c45a9805600dc311826304760e1c1ca81b90bce019c8c8808f065616a402281db0c622e422f3c02b0c46098c11d8539071e1d7c1ca853f06a64de42848bc517aa2b4c0a58b9e88271d7c5db838f072a0d4c5cd85390a7e14242098bb08b531d84298875d0a7e1cbc2fc84de89d705cc7344211841610fc40b420b86323d2a087c10f04162fc43318bf4841719b43328cd0821f33545fc866719d500de01b820d00561d8c1cc85430ec20e1c298875d021e13aca76821111821bc41518757041616a42f3869503b6134424387eb0146205e18c8f348fd71fac5da843706323c623f5c02b1d2e3a9c21b846f175d1a560158399070e0a8c5c88b69104210dc34a8283261e3a5a34ad30f1e21082e0158e930416370c771824b0d291d5eabd93648d2b2e4421b930f1dbd179e2d4802b1b7620f445e8dde8b5300ac12282511b7508463ae876109d653b4298853f2b120842275c387072a56c4108d2c30b9657e2105c02b1d260c6477b41db8056076c755831b1c8d076e18c8e64836f00ac2758e931bf20a1c777410f806e08343b187610a6214fc08781b703b6073c30a825d0ba646442f784de83b7083408781db072a0e3c103c81f06a9076e2a185390eba1d7c0ed87af0dde3bf20edc7630ec21d743af81db00ce023c0e081bb0f62057431b863d2b29076e0dd92be836f019c085802b0a860e1c298875d0ebe0e5429f85a1118216a43d986f1065a122c70e84e50082076c08b869d104a06da087c20d0a86043c46086ef0c2601ac08495e883b701a412e9348821f150c29c838f072a043c105835304ba2b84a0a864a821f14e429f85090fd102d63788694806f08340158387072a1d5c1038263128e02d4195810b1cbe00ac7518eeb048a0e642a183870a7214c43ae875f0a7e381c1508883050200dc5fc8bfb147a20640bc816b0aaa23547a08e7b0b424e145f98f5f0ada163c44b91b71146179c10840b5928e1d5c015820704c601a4a8e8ea31dd60914020802b1d4607141cc85430212042c71992211c0e3ca405a8093004a00cc1408f57021e045c0ed8e7b1026205c02e87eb0f764c341fe846b20523c324a3c7570056081c131951d1d463bac12283191eba04240858e331c0e3ca405a8e7f0be63d5a103c75700563a8c7758245040e251c5c88317171e397a4a3c9470ead2e3e02092ca840f1d5c0158ea300d6251c10383172692397a4a3c06b00560e1c1ca93490655081e0158ea31dd609143b0838f0ebe0e545d98f0d040e251c40f861d06a61d3a4a3cec7071e0e547af8355171d081e1c783951c323ca42198f4109f6081a3abc02b1d463bac1228387072a374c1358947065a3d7418c8b910eae2ece775802b1d461f2c5b482830502382a4a3c02b04d6374c7518eeb048a3ca470b89471d8e38549308f5e928f251c2a185391cfe2b842f994151eae1b845d94e17888210dc7a084cf1e191d5e3ab8f0c9c2b207c7414e0b9c0e4c6c7ab4de78056092411e8e8e9baf06ec59c4c37a68a110c2228f24846309241188ec69297150c29c85310a7e0ad4a3c483d805636ec1418dd690433aec79644eb805620842758ea690430a0c1408e0a8f9700ac1cc838705424c6c72d45e58dda30da275c2851be112669a492cf09c908361068de709d6207c24c44eb9efa1794275820d00561f2c13591ee8f9700ac7598de704963b6c13390c48bcb08346f385e502f63d4a2f2c4eb0bca082c7be45e5904213ac0158387072a16a41968caf067a0cfc76d8e8b0c2a17fa275c4eb0c4208346f3816f02f63a2c2ff8f5289d70e3c1ca8355103e0d4a24cc16f1d150836035820d0932208427585310a7e16a441285e504ba1f2a412c761071e1d7c1ca835506a6184496445a980561d841c3875d072a16a2410c02b1d661d843ae830f063253b47bd44eb893208340158eb31dfe09141c387610eba0e5427585a99d0e53b2275c20b1efa00ac1c38395065a2e5c12e8edb067a32ba24cc20d26c63df40158eb31dfe09141c7839509323b6c1318355218912661068f631efa3bfc1c783950c4217fc7458357067e0aac79e86e326ce347a106cf53041a3b6c24c85a909d614fc70c85390a12073c73f802b1d663bfc1228387072a09742f695b1232242045cb45a9841a3b6c0e78e7f0b5209742f587732116192a2d4c20d1db612647a984eb9ec610fc79e44999ea612640e78e7f0baa00ac7598eff048a207c275825d176913ae7be802b1d663bfc1228f63129622b49118e151c2d12660b98e8a841b08341c7839504020d4c9bc8e8b04023d4c0158eb31dfe091429c853f1efa142427590e504c61262106c2010056) (ReplayFast.packedGroup 6 0x3f449042318b8a55eca8e85cb046114c60f081cd00420dfc0e9872b0659121e0e781cd21064372118c08d0c85078601083dd13720d844d141db8d3e3f1415c82b72069052613788ea816b147499f402183c200840118017037a04ec2e285d10eba1cbc0ed89a2804308c40f083870eba173c2e281d3039a0084abd83fb065a0cac05a8713024604dc08581b712ea03f44824021846207842a183870a621d742e785c503a6073401083fb065a0cac05a84db026e1f344818149090e09140db8df112ca3a9c23a8e969207172c2e28649039e11449aa47cd92b2074c0e6832d06561c4c091813701fa240a118d51d03c208c41c3875d03a607344ac81bd065a0cac22c89028463073c0e682311dd63a4c11b8eb68463073c0e68de704623a8a0f0c1e116f6005c010801d03a2074c1dc839d011603545ce8533004e19743be85450b961f34005840f1e8d1f360e881d303c20ee41ce801d01160734085826b049a25520f0c1e112e10ede3c386d30b2107863e683b703a200740e981e107390ede1fc87cd076e042c0e689971cee401c4cbc1cd050e0a1486e47cd932e55ec4aa83b30f99265e1fd81d103a60fe41ce81cd039e37ec5d843b7804e47641d983b70f9b0dac4d143b7976225541db83b3124228143e6892b8aaa53ac5b347cd934e02340dc81c10aaa265c495899f0a2615bc3e68b669763073c0e6826112a92ebe0e7801d0046074c0af948102c52e960e781d3248d08ee40091b704752e4601b8e3a971f0d841b1899496f706143ae83c523b12dae2e581cf0ba2074c1a9835907d21d325b4c84f0a424bb2526c7b723e5196e3a488288a5f19cc29787990a5614dc8f983830cb514be1bf838b23e614bc32d494b8e8a1a524a3c6bb0f35094e10a92308293011c06a848709b6388c196406f87be0ecc138825300de0e4c3b8832b128e052229cc5391f3a05d482d453982d605bc7c640fb85ae114c168406f80de094c1ef83b307f603ec29c829f24b114e6a6c80fb80de0f7c29c91c30766476413880fb235607c40248bc881f701bc065825300de0a7c19885f301f60f7c349810704a903ee03783df04e20ecc789853923b23a04358810711fd01be29c91c507be470c13883b3239a0a840f7806f240603eca4d406f876609c415083df0a724efc2fb8f1323b21b0c47f806f1ee9094e138853907660f7c1298f730ee20e724a3c07100ee0b42129c3df04e2094c8d583b30a72078cae0923d020e47bc168425384e20f7c4a3810705a217ac29c865d004e47148f7810b1d2909361298f21049a095c7d54253848a094c1288fb0928f0f7c29c865d004e470c1d991d9008e2f2229cc3b307be0fec0e085430a721d743af94150f5d23661e582dd29f5230613c8b6a917b19b440b48898d9623fa441c50f0b1d218629f8796907b007c00d8a4c904b1d1439f85d29043143c5b64819a92a20a240bc3a527e20fd23f5c3c50ace04d4a26477384e21dca3e5c27124161dce16891d7243a0a82368d1b30b291a562bf87928c6b156c99f4631900246dc9d091cb0ed1179e2bd855b0f2e14fc3cc429d8d8a1afc2e94297852e0a741ce45dd812a1c0440988d90e790cee19f833b220d1636395949129b114fe30b924923e513ae32886d0871f0e941769598842315d410842678ffe23a411dc89316ce029432e8e3c84230f6c8d991af18461e1c06b869f1c9108362b792070b1907e62c184650d7e12720efc04500d6112c217840b083905fe30285d90c5900de1ca875f071e077c1088037103e0d4c0bf4037841a099c01b821109d60424303823b0056126c0fc844301463b8c7988f390bba1b6493d41f98056188c1318395071e07e2275cebf088604246df420d84ce08440ef80370c46083401583990ec20e3c13182d109d614fc3188eb71c420ae42f38ece8c631d843188e250582179c77946318ec2252c2f3c4f9266514fe01b821104762e22275c399071e0b44015862304c608ec1ca835509d6133c29f8b890bce431477d45e7856a38a421a8e2c8a7f0e641c782d10056188c131823b0a161d743af8eb71c4216845c48bd317aa2f2c1ec853e89d70e541c7835507320b44015862304c608ec1c3832d172e2e7c2758e8f06323b4a29fc2b90a9a19fa275c02b072a0e1c196802b067a3bec7578f791c7e0c6415a8b7a84cf084401b86230056098c01b821104762ed2112c54d0ada3b0a108c1df041a08443108e19072a0e3c2ff84f906ae0aac1cc927484230e5470c84f9071e18842ff835705561af4460420b8ee60d5c11241df83be099c0e78e7f0bf208440158395070e0cb41058cc703b6013c03b853f1c3214e42848117004a104c1cc94128417077c13381cf1cfe17e40158395070e0cb41058211198e207c0e78e7f0bf213ac0b983191d0913ae01584ea8827045c984420b80563a7c0ef821104ce073c1c383951cfe17e4196820b198d077e1088267039e00dc01584131d3e3c241268e7f03be22b477392f11e49077e0158e9f007609342ee91f12446077c10585f31e8a4e5479244138422099c01b802b08263a4c2f386e30145179e0158e9304a63a5c0e78e7f0c6a22b48f885e7005e00d46dd810b1be1179e0158e970baa4c52209c0370422099c0e78e7f0826179c70c820d0076093427485d50eba1d7c98a886123e2222445685150c6a))) (q (ReplayFast.packedGroup 6 0x3c74117801d0c8a1bc400b81d1039a0db41b589cd134646ac010401d802e073c0e6801d04720914865406d847209147d4402382da05dc7cc401d890e005e31989b1046200744aa82070b9e172c0e885d103a6070c0c3810311ee005c03683c305660a1c1f381ad03621b343a78344802f007447b801720da38cc0e690dd0b8a1744397831d1345005e00b89b1004638cc09d48f7846226c40e188f7030e08c44aa820703a2074c03683e1056523de11887b912aa081c0e781cd04c6098437888f6863b0c748aa463392aa073c0e686331c5126c64aa820703a207344af423192aa081c4d8806d046126c60e089b1139938ce4aa81d1040e47340e781cd0c6500764aa820704fe0072716c3d9237902de05b88de9c5307440e6932f004126c60df89b08a77152c469438d871a14ec3cc4033812600ca712d16d1ca6460421e8fd89c4303249774e178b121ee270ac551102d382e2ab851d0b45381e35c92449bcf46bc8d985751bce069a6fdc3bb271537e62a688169be346cc8d794db1bcf4fd46ee4ddf896a145c2844dd38aee53e26e1c3eb0565106e954841b0dfd040610b810105a936fe37d86510df936ee890876f224530de1a683470739004602e809300212f7e183942c979317c430984510c911aa603b86a8930b16fc20e45e38bc60a0c4c24bbf881638625dbc4b71c752ec63899090974b0f14aec434985360a541a44b8f80864eea5b4c3cd17ae2da45d14b7b83124ffc3b84ad796f622a2504c7ff140b05ac0c949fba95236e23e5c3e504e20b4410f875d07861f2c9ff81892a151f2e1e1875d07ca09c43b892350f9527461d1924a93933b2c80149958d0a431a14bc02b052d16362af858c9323061c98e42bb87ca0aea4c6c02b1ce11aa601586a8904f155c413498b8aae02d2297c79d0a5d262637591e0928f0fb44a3483d802a20f24bec3dd246125762ab92548827011c20949538ac62b5a1ccc38b07310e1e1c38e5a929300ac74946ab83121aaa4a1c57d27a91d4e752939c87130e243a9470f87d21c3a4a0c5eb2471248600b94e29227172c94047558bd61d52475c3dd299921861f493ae87330e647b747df8816062c0c4842b23a2009420c92688f9b15fc41287968ef715fc2f3c3b907c614122a1c3090e2114163d088611eb50f463ae953e862f15f4a6943138f3a1dea170c8290d96230477242af8972137a120c79f0bcd01b61e18bb0803b25042e785cb039e07440e981cd003a01b41da95c10542197401382af04821a1c15986cd07ee263408381db83b6415c15a912684830ed40e881cd0542031c12042af83a2074c3af83e30739090650281d1039a0ed415080a52b821974432892080db25040e881cd00da46ac5c789cc80db00744a081d1039a01b4120837f05420abc085831305ca0b84abd89528627262c176957b12850abe0e881cd0542029432e868703a207344af892110ca2812120c65d004e07440e982b304820aba159c75d2a750abe1e883bb171d090632e81d1039a1a1c4af8921136209044c8898910ca2d9c05288f105421f541dd87cd1345090634381cd03a2257c50283cb12420e8c0c0865d039e07343ac8b6711d223c43ea89fb2742268c189831710860abc15990cb0dda4322036c65d003a250403680a50482274443280c7122509064be868713920b8c085824080db19744a081d1039a0a841e183c107762744489892b1329007600e8941039e07440e689cd076a2edc4a4401d928228240e681d112be040c1f885c5039e005c00e802303a65474abd808d006e23ac2a1813b12ba01b45d292a5078604143ef92a702be13f427184b5054a141423d8e1c91d7074c1dd806d11d52ede08382a092bf0f047b44941840e2504010836d12bd2ece61182b928490f462e785c503a2073415083d12b8100ce0198bdf24c92ec634395c0975f15b4a28497b874640821a2c1cf221242648ab8fc5068a25ea38bc3a30aa6064a38ac6a1245916f638b87150b792e3e1b489a296f7200444b8820936326c41038a0986da25524d8c9b10b8a005c01185d1141228144fd892096d71c4c49c4a098e5e04ec70249fb877627ea4d8c9b10376008c00e815f07e228245b585429413008c00e815f039e567447549fb83a607344ecc32d08b20caa4dcc1bb02bd26c62e585d10e9a23ac0e78baf06b1265e2bd8996934f1974aa9499f8af650ea42fc3f110bd265e3d18782932715bc9294287830e0a1a4bacc23299650924b8c211109d25960798a94904f15dc41349598a9a163a49cc1231c09242e16082b92201240e2b687868f9b22a448543418eb609bc3508340850f1d7c1f791d8840f081cabd808d13b1081e01089712af60424085951d039e07440e987cd139a081c0dd81ad05a20a1c1aa88ea850f172c2e284310c86073c0e6898d05ba20144fd851321a2401481d828722061bac8a0480589fa147a103c13d2af600742188109039e074401181d302ba257410383e91272201416e898c900b28241e388048f9b1f3448189cc920b159c5df4903839e0d6447547cdaaf604240e781d103a61cc4481895d06a62dac3a483c707ce273450489390f9a2632481c9cd11d70d8c4dc4805ab5e536a3e6c2dd100a37722a1cb8f13260da44d845318ade07861d792de80430734010837f03c2074c1958123065a1c4c2988137140a) (q (ReplayFast.packedGroup 6 0x2442442c1b5110924b64b38e3a910b0b840de814512ae24b2170c935110a0b844b181b5037a24b24b3c4b901cd258e49a82e112ad2216170896712ae245242ec55f0bcd0b86200856b09de2214408818310ba069c76694db06f6258c2a5854d05c2249c48a8919124a14162c1850485c3069c1eb82e1037a26fa170c1bd05c125fe2c185e685c3274c4d9897f13820f144a982e0926b02d448e80b5126a02d442e81bd138d24d60da893493bf01ac95b49d5836a24b2488c9011222261e2c280f323e9260e3cf91fc816b070405a89ce92e711840d64971a742155499d4967837224024b1c4011d8524c69a98642925f46dc40093a116d6228a491c7a9111d237e2bb8dde84cf0844133467592e239b205ac675016a276c4f388df14161d7c0dd893b0fbe24ba46fc8df016a276c0dd85a11276209c49748df8cea279c05a89db037624ec0df8923125e24c42bb8a0711be25ca4a6c72b040924be4f8892f10b924de01b87de926315d42aa893691bf279c50387a90f0519d633a8a0112621e8c41388de927b10744ae48df9262237c05a89398f4615ec35c8e99145a1874a1e49318cea2804498855711be1ea499f4937874a0ffc200875b030621244788769079e211c40585b90b5626d41b48eb326221c72498c1bb1416281c4988575127524c62a888df0af202d449d83cf0eb610041ff8183135a2124423813d11fa215440594251bba507c61182b90e62263c9708e1912e924be28889f091bf145c49788df13ee142c42e81bb1279237e28b850b13e2217449885a111be24ea498c6750a16145c4f681bb10ba24da497ce770a2e3afa33ace770cea142c28b885d13e119d673b81a108d606fc33a485d8ae63a8c92195fe909b0d8c48846758cea21344918a0712a23aec42e875b141521762a983a3079a060c20083ff10ea28244d6484d8cea27a448c83a3109a15d44a889ea909b0f3442683f5109e46cc8d783cd034e04f44a889d509d23b1a426c2e5130e0bb4175894d12ce0f0c42689eb2a560d8c4db484d87da090233ac0b5125e3abc1d280b507fa0ffc33a891712323b0433184a1109919d61e68183016a19d4331885d1d4a27aa42ec931079a02d433a866303060e943ac840107fe0b9442e887292630f345d180b50cea198c4b1485da37e213c428871310ea20042b981931272278233ac3cd1746060c20083ff0cea205c2ba82e5126221744f58963930e501c4b3485d87fa0ffc250885c9263260c4ef940712c524be1fe83ff125e24c448084a11d4d02d605a8e77837624ea4d2c40f1cee1c4c7648f610cba0e6c92b495786da0d8c1b489571276248c4d28e8f13753b0e73f887f09dd1e9e389876b0cba3b2205ac7a70a3a254450587a7016a1eb44e78ec313ce02d43d387a912e708444278a011cda25cc765c6912aa502d63d3855b01693b1e4da89e09d87107c75fc9f10aea0f6c3ad8145135a06fc2a98922935b060c20083ff0a5220440d347a79316281c3d389ad1d7715d450549ad8f4e26b475d4dd380d600924eac9eb13c2374ca0549ad8eb2060c20083ff0aaa0ec443a88470ffe23a440593a11cc21da49298713135a05ac4dfd4db034e0f344ea49ad824605aca6d89ad177626fa3d3c759030610041ff8ebb0aaa1e9c1e68ebf10ea211c3ff880b274205ac0d34ebf8ae6107c4f847a78f4e273a75dc1bf12453ade32e91e69d670f342dc85b311f2202c6ee9329034d3a962ba8ea49d5f15542a889189d57198c5b34ea78cc62172752c75908020ffc29488490cea1f5c47e941f0daa1e1a751c401028a13ba74fc3b325093a5e2c1929c9d271c940d640f781ee06ca747ceed026e0c041de926f065600ac76a80991d1e2184ae54e8f860249bc99080249d0f0f9410a82d3072235e21b3c367243d3a168d991af1765383e1728e0e97430c045d04e838d0e1e74a0b4e7f87fe10044234e7b8762091a73bc55d01fa228c09188f126824dea738c679035939a61e080c723ad39961b08363197d397e03890e49cb7156c3be49c9a0262722729c233251539462af877a9c8f1ae434386f88a0b0f8c1dc85630a0908fe7e3823f2211390e0bc8f8a876f2154435884f235e0f3c2b6854d076e37e271fc3ed23bd38f607882d49c2b198c70a4b8f84b22e3a3e5c5f30ca606b200bc0170f952dee00b8b7a8a0b005c28245e7802e179a3bdc0170ef51f3600b87cc85c3005c17049fb802e27ea3efc0170fbd13ae00b84ea853b005c14e4825802e209229fc0170a7d090600b82409c67005c91e4097802e025a060c017018138a600b91d083ef005c0fb4e03802e4b0a11ac01704691d4e00b875296f3005c5bc4c97802e556a4e6c017192d26c600b90269347005caa84955802e551a4a1c01724e123de00b953490c3005ca54470f802e1c3a3e0c0172a6d1b0e00b86c28e9f005c774472f802e4eb2358c01727b518ce00b89428ba7005c75245d1802e4dc22e7c01710c1172e00b8fac81cf005c07340f7802e03da2e2c0171dc9121e00b8f1a885b005ca064345802e1ac218ec0171c050bd600b945c850f005ca2b4231802e51a2103c01728a9074e00b920483a3005c9ff41cf802e10b20e6c01724a106c600b87c0835b005c2e94025802e0092081c29703f5018603092f680433dc414082f4803b19748e340178b9617140e78017039a) (ReplayFast.packedGroup 6 0x1534112801d0cfd0ede17283b710e5212617283cb249920461d88e7b2bb61f9e36a936c891b017406c8205900246dc3e640d38ace1a44102845f01a63cdc26d848c8f9b000c1d8855527420654760811100621f9a3ccc8930eeb50845b347279bb20dea2ddd28d284516e61808d788b6f09c41f291c526463c4c1c38221085916ce34294d88b5715543ff88e91c962d9a294c3b7283d13b6398902e8803378c70443ff871640721bdc80b11f23774a6d82e18e6204f481740b587ba4692003c3a505ca2322001c529110a0b8449980b50006001c442854f030210041ff89cf0a5227c42b58b6d1fde0dec44a875910fa281c276908f0e62280441482e5131d14a600189cf0a520d8c4dd452992ca02d21bdc007074622142a7818108020ffc7f7837b24950ff625c947c86eb1ffc44a88e911264bcc2c8431b87d21d242e840b5800e02d4001c003037224ea0d8c5191349000e00388850a9e15bc0d8831b000621342c7875906f6225444b95732366200409e892513a60514730925313e626a44de800d8e9240ba001c1b100061d6450340038362001c0c083ff080222142a7856f109223c400680030e26228c503400d910a15bc0d88123120e281a001c007110a153c2b783ff0802060429488110362000c1d183a90762274c4d48bbb24a626f2001c003000e06041ff8401110a153c2b7884911e219745b381b1140d000e00388850a9e15bc1ff8401030214a44038195014a142c27195e31cfe225c2c8884911e20c6c0d8923300062d9c4f4849f1c12277450186b908921bda001c007110a153c2b783ff080206042948807032a39fc44b8591036211cc4f48003138200341e989b7177622a44cd400d800e22142a7856f07fe10040c08529100e064c0b689ac8007001c0c083ff080222142a7856f109223c44518e7f112e16442948807032a11cc0c987d70b7616e400185b30b5616dc0069598863706c4442856f0636001c2a7818108020ffc50687590762241c29488491cfe2134091880711e2225c285819511461dac2c880a525e61c4c32e92e513d506c6442856f000e153c0d8884d0b1e0dec1ba88972ae6200450241b187fa12d42af850b125a24cc2bf872728ce1dd43bc872109d61a544a581b08eeb15fc1bf83850f3251943e647278afe12d42af875d0eea47cc393837f070a1f34a31879892670c6c505492d924a24b205ac18d016a070a496c31b139e1e84505492787d24fba492c1a1000e063405a8e0087fb0ff4170888487fb27c400388850a9e21341bd8dfc86e7142c1fe431b910a15b4003854f08020ffca2d88970eb606047f788210a260dcc4f8400d8636392c006491f82f2469a48ec3b91399246e2af81cd0ee9245e25a954092231d743ef4907800e060420083ff12e124063ce954b229d0e3625d8f6483631d7c3cc838d06fe06c42a3865323e51ab61e18745104a081c34681f11e1d14be356852e90eb119433d88cc902f03cc3f047f78e92251a3f2c41708320a7449693248bcf0b9440b45d18b062402003c007110914fe1e080c7033d06ce2c082f503650ff6a258e8c87a31e2c29f4379881e3d842444007800e0b842898373883e276a170c50f13e102061f785d0800f0b842f38907110a001c0de875b0a9a21344ea854d08020ffc3ad856d1fde0dcc2c78897236e1da41bc89610b7216cc2d5836906c64c4c38e4007920e22142f382e1000e27cc1e28917126602044f081bd17ba271409b8369133905363898bba81031d6c2a5884c800f001c0de85e6800f281c48388850bce0b8448e891b07a215b43ad83fd08020ffc00380810a96162c44a889710ea219c23b865d174a136c2698f04800f048c00380818b1a0da44cd400f830a4c64215846703a5001e2a5849f0ada1d6c48885b9001e001c00185b30b1e2dfc44c836306da1ff439e88e10fca1fdc040814d02f9246e48388850eb6179c48f891b1381247e3ae953f0bcd24762f383c5120e22143ad891d12362f744e0491d8bce1d740c2840b110a24742a589e6923b241c442875b109a255a48dc54b109a2752212c40b08be1d8401b8ef5084a08c248ac9050ace52445d2458d826e163448249078bce241c48a8a071416179c2b381850afe1d7425a85470ef6273c1b189bb123312449514917836a179a48ac2e113e124362b3897e920f221448681b5127524063cb879b0d721ee2442c0b513f9213620083ff030615bc7f745e7816a24742f3854d124a1d742a5891905c21f7c48d45e7816a24742f3856d0eb610041ff884d110a06e448a484d816a24742f3856d12c621344804885910a24022f3c2e1123602d448e840107fe249c2bf89671202060c2b78907122a0f8c2f38917124a1e843cb8fef09f23d4248bc92705c2246c2bf8907122a179c05a891d12ce24042b789588bcf02d448e85490a9a179c4924907816a2474493896712020b8448d8907123e2434492879d229e1ae41bf852f12962732486c56f1269241e49380b5123a245c2c988a10fae259c48080b5123a39b448383cd0ade1d7c170891b280e243417283f506ea24442a587df1231245e170891b016a2474252841f122d259e0dc8915109b0b8448d80f3152a21324b1c75b122125663ac8910926b060c1ff84010eb21534423889712b1244620083ff110b060c7f742e185c205144428147027a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e17a89cf1b5a03cc3f083ef0b12174427e84770f72139c429869f0a26107c6b280071aad36b607987e107de16242e884fd08ee1ee4429851316f3107c6b448bba44e22ea4e7c9cf18ed2a46ab48d371aa62a4460b856d1c9d274e825911b056a44f24e7c2f52ad216240798a95139e1ecc6a883d91cea412c15582c12235273e07982f50b120fbc3f085d109fa11dc3dc8f7310a73d4482944778d72107c6d642f588ee03cc54a81b51ec60f2c17a885313a62af45258aa10ada0e8416e89ce93a7153c1d186ad1b0e2364623485381e62a542c081b505ea3d8c42989d30d0e2af4550854b0d5a4db41cf869f14e24dcc072887508522de24e9cabd156e274c55048538a9e0e8c1b488530d5a4dbc67848538a9e0da42c487b7111e33a47fe8cf08d5b4db4aed82b705720aac81842f585ea11de0798a9506ba3d8a17acf63211e061c07981b5152a1f8435684b50abe3bf422e846705ea3dbc52582dd1eb621444298855156e2a8443387d310d6199c2a5859308ee1ba428585130806188ca50845b15313dbe2af83691ede048c7bb885510d6164c285851309be138420a872b198d3dde7ad8f7586c6301a7b7c3cb12f60b947ab4f478ace1edca0b8f471c3d3d8e0da8f631ede3dce2898f71883e34b27b7c9fd0b253d8e0798a9511623d8c9b78f698b123d963db888e9ec731dc84786ad036a34d45478d491bee30525f6ce4d1cc22fb24fec8971002560a3bbd60b14ed1ab60798a95116203cc3bb83ef13fa04e43bb83ef01e627f40f781f91d5a0cc4356876f12b53d7e0da95909ebb0b743368df89eb70f2c16e82c29eaf0d8c68f4a4194822a423bbc3ef018602e408381b28e530efc39487769ea3256c06b87e109fa45e2373c6670dcd3d360e882a68dcf0b7c3734f4ba82e387c2b38f478be63cd434b4f458a9a152c6c2446988d2579a7a1c7e32abe558a79ec9b1120901260ff804d0092241279cd29f09d53cde15b911a937746dc4dd4a01876a0c0474f91e9251a056c50093d69d670ec496f423f847e094475942298452028a4ddd3df13752e063508b809e6b1d8ca5d4dc38afe370a798c57d254654b414e41db83b63f12796ccf1171a2af2790c6fb0df217ac20f84290c913c6e2898c7e9e3305bc7ec4f118c7a06b211bc6510c1e1bac3664229845208da787c5f306653c2683b90a902d23f62782cb97115228d211bd101046e44d277ec75d1df93bfe3a4897c9dfb157c98c48ed8ebe23b277dcac313262df24fed3a302a206cc23389fc9def17aca7f4ef38afe4a8a3a1c6f10c6e1d0c1534dc384d24d4c6e14743872209d41ab874303593bae1558eea97bf113422795d4861b1b548ba41e782a62f7a090c2a5054e078c0f38391251a0c340904eefa41e370a775cdc30c2609a24a0c9410ca21a4c3d086cc9b8709a46e182609dd309a413085f1270d3b9e6918e5916c13b96a8482a69d7f56d41288ebe9dc719443194edf8be63b1a76dc67d1de9390e835817b1c853b4e2df93a49d933b2494a4ecf87be09c41da91e71d5e09543494ec98dbe45ec36c91828dbf1b5436f917c903b062440e4ec7a16a0a92329c6531d193b0e0f18f6d23993afe11c8fb69d7713ec08585389d6708e47de4eaf854e17dc1504ea78a9a152c644430d89760c348f481ac9d4b054c9468c369d47111421c8fc89d1f144c1064e7f8afe50c273bc57f0cf61a347a18825247d39ae9f395de9ccb01d49704de38ac62de23fbc57f0fed377e2a6854f1521370e2f886429b7b09c46e14d5f8c7a1bda5dbc045249d1936982864d09c52db61e1855f0afa4a8c35f86c5039a1df435389d496d712449734a2d8312523a48ac1cd1229025e1c88096941b0a9c152804d25191f8e2b787e2923315fc48c4a079e8619da458c8b11cca33f2458ce65140d05fe458817e9417056c0a980249413078c8d54a0786d232ba502c3631a450d761b18c66857f0afc1ae4a03879e36f444a435d86020d7233ec68f0cfa06b2500c74b0e864a2218fc02b063d27f60ab82f5251a488207bc3eb01ed27de1b18369196527ce205908d006d0aa613a82a8819b12ec38840bd817a03324f8c68723ad27b61b48cf093d70c1c15949e986d22c4a4f3ce1f174a1a1c3db4227a7da089c91d49e185420a942f5905493bb22a466d49dba39e5712385c46503991ac622f870b0d610336066802493b30c1c01249d58d1a19ec0d649d38a963ff24e7c54b2499271e1d48194938b170c83448ef9552083c52347e58ebe161c5db87e49187222c47788c28ad315a4b0289c18f4a50c24dfc7c510f126f62a6859123d622424ddc801235926de3318665184926ce1b48cda935b177c46ac71d11aa21da4d4c761246900463b08bb68007000c00845bd800616f23e4c0030f911eee00187ba90f3000c43c4877800621da3dec0030f791f1600187c48f7f000c3df499d86c634424cdc4c11c75263e01b8338926345c48b985eb126125c607284b90b95259e1b18c6082c7439c8e2816292c730c44558d7292b3103c28f95e292af0eac96f493b99b222a455449358a9e2ab23d3c7a70ed124ce06b8e068ecf3db45218713033254bc3b3492d88be495c6af4925827a1cc48178c4e920f541444a45258a42149439594d909c6197487f48c98776078c18089d8910b1164196484d879e0b948d48e6a803b) (ReplayFast.packedGroup 6 0x157c1dc8c6b14c62e3462c872b0602467a7e2c31b083e359c25a855f0eba3f126b3c49f0946359a7e2cf230afa151c2488f230672322a57ed29f270d0b862c98895235e46cc52e8afd0a762e34a6d8ddd05c2314a7d8caef1c9a289a7bdcf7b15fd3eb62a5856d0b22225c4008fa91ffa2b642008a129f532ba47268a209ef73ff45ad4be999422c0c5f48a630ade10027bcd60f0219385e6358a631cf22e3462c4c8ba2ea44cc15c904498d731ac72c8b0298cb44e488b82b5209114ee57e8e5918c90c6e7288007883e3de429d8e170636322c0038edb1b0e2d0c7bd8f7d8a9a3612616c3691eb630b27bdcc8720ce0e946c24edb8a26355a18dc0070b120c6c76d4f3982d643f276dc53b1c2e3d2a74fc45f1db50de62ae8378820717dc081434980560d2219dc7310675385e2358e169abf4bac79c46df8dc21b7a192c6831abd0c7e192831e8fcb061c3f2436787e20d9a723c3dd1d3d38ce3ce8e46868f0d1caa249f1878627c2354cc1d0d51094e1f282529793097c5e445bb877638ca003c53b1c2e3de47ac8007083e16242dd8b431aae321c6c385131ef624545504f7b8a9e0e8c8334f799c2e14ec0798a951e953dc61b48a68800f001c70b8f6f883e3d8e6ab84a51b013d661e583cd15ed3d2e1b18d0a9c2f152c003849f0a7616247a58f59083e2ce463f8f631ede35a41d289a306c6307c681831b1ad60dcc38690670bc24aaca9e850b15321c4c32e8e169edf2ce42c485bb1ad60dcc4008f6f122a247c54c4f6fa0ce24541d18a9890a70db44294f6387960f3457f4f5d87960f3c1e68b029eb3001c7a8c4a3093e107c6b240a1814209f279ec1071e793d2e003849f0a7603cc7a1c41f152a393e1b18d029c2f12d4063856123320a92616ccd506e230b2707d221004936b61d283a31545322e1e583cf19152ff61d2801c86e715bc47c880b112e3774a1294db1846163c398869f027a035c1b94a099662396467f4919825236ca2ebc3b10bae225a29dcd35000e0d7624f8f708267128c6a4400782660d745048919000e14ec5fe8369190e31542b78371194626f45f24c978cc654f25fecea715ee2c0c580856d0b2226f444b8ad9236e031ca9e83690cba2bc41b68671158514ee7538aff0ade0f342c88895112e46cc40081a70a76297a5b9c8a30e022bd64498b67015a02a432f8669137d28261ae8c768a7705ac8d3435d86ba14ec2a6854b1b0a152c2a78aa10b1a252e1b48cd28a770d7409980070b1214ec2b68591112a22843eb8f5b06da24643d989cf0ada16445758b6110a72bd4569453b86ba0f2c09980070b1214ec3d98b630ade164444a88a123661f5c92981a71eb60db40b9816b1a4a27b46238bd522f241dc18084d31cb914ee003813306ba0f2c4298b630ade164444a88a123661f5c92981a71eb60db409e8d2513da311c29d8bd490a716243db888f13d90d761ae8007026651242c48591112a214c48c87b31296273e742913c929704cc6a8492786e2070a48cc0070b12070c48ac1850ace3cd43ae800f08522452453c1851e951ab60f380c08a771a1c1808a0903c60e2c13a88a706ae1d2c10341338a76252c2b783cd02661ab47538591112a46cc0d3813d16e60da4633892718a91ab60998f450a76252c2b78591112a46cc0998b730d5a4be42b78591112a46cc5b986ad2abe1ae423b46ad8b2222843eb85890f721fb468f88731a4511de06b8476826704cc6438007139e04cc4a5853b06c636047078aa11a16061448c8efc826714ec4a5856f0a96164444a91b316e604cc356879d0fda319a356c133129615bc2a58591112a46cc29d8b73079a069c09e88a10fae1ab464b874907d2327c1b48e6d17f9325e5ed8bd718c91ab6099853b129615bc2a58591112a46cc5b986ad18cd04ce00385890b7614ec4a5856f0a96164445087d71eb60f341b4889523662dcc0d3813d0266301c3a483e917fb4f5c5fb4133929614ec2a5955f079a15bc2c88369112a46cc5b981a7027a035c3568d1f1c1e29fc0998cae822304440014133818e04ca4a5c0071686001c57f853b000e252c2a58bfd15d6268c5b04bfd86da2d845698af50b262db6289841f16712bd61d28897236e54f43b490f913d1268e1e58f5c929714ec003894b1346273e2c485bb8d7214bc3ce86950b7655324d1c57f11764a8c34f8b5b15d63d6c7ac86e6929714ec00386ad11770d8c590453b8afe001c29d956911762bd42b78591112a46cc9298c5b0fda4a8c35c8e16917714ec2c4831b0a7655a442983d70ade3d0c2c880d701b6036444a91b3034e252c4d188bb0d7211de23b89af8556242a4d1c56f2ad2164444a91b31296225c8db925312af33fc4488bfc9297494c67a48bb84fe55a42b78591112e22548d9925319fe26bc67d820512ae29dc1b88ca890a7001c597453b98ee14ec97c8d4910a6001c29d8b2f0afe4a8c69a856f0d3e382444d87d30dce3052429c53b0d5b1d245b645bb92960dfc4d181c28a77001c5978cfd1a6a050c29d435d8a9634d2099c905026604b421585bb192d001e4e780f3152a001c1ae44fd86c62a0a17acabd188e22ac6c34007939e03cc54a82f51ebe001c27e83a50d5a03cc54a85d186c6349227ec00705ea3d7c4e780f30b121ecc825913d05724db46d544e7818622ec1524477a09244e415a82ab222d)) (q (ReplayFast.packedGroup 6 0x152c1148f1b05c215fc45a87ed0556126c4e94229800e114c2bf8043116a1a7c1f181bd045204540dc83fb0b26225c8db83b3076a1b9c24a4453800e045402181bd0372114c114854b08f20f5c3f180d70556274a23cc593112e46dc400854b092a39641d984b314a626ec63444538b26225c8db854b1ef6289c5b28eab16bd0d56039815c8453164c44b8801112a001c1ee87ed1fea23ac73c8381076a06e4113901d1e59089e7d68fb08087045400385890f5e010c28583550c9655c411482270fa508a62bf87491cca2b8411493c11d7d0d5600381b9037a010c25a8f1b0a16162408a87af0afe00dc2a5800706aa1e2c284813d08a6144c59c88d31a05114e2c487af0afe142c0038f1b06aa1e2c73284b50a12054c2298347000e16243d7878b0afe142c73284b50a12054c22983f908f213640438b8f0216307475280a30d32272481544d987f2126c086841303a24ddc3268c37241209aa23cc4910ce211e40438b8f183a0cac19684d9263111e624d8719021a062cad0445387c6370c0cd8087004a042ca0943558f5e0f8c77982ab1b86042411ccc650243242c81c82b72061010e00381bd000e06e422981210c96164c44b88010b1204543d7800706aa089c02184791e09010e2c487af06aa089c11c85890f5e1e2c325857f008611e611487cb1d7d010e2c98897236e00dc2a587fd2b5a04f4215849109364b84ae584790216023c9a4808b0086564a23cc10d03a2152cad6813d006e396429c85451736134442c8ac88473192c2c988952366152c29d8efb0fea44d411c911286ab16243d7878b0d3e164c44b91b707c611e424a8ae10b26225c8db854b06b2066c1aa813d02b6054c1c095ad0dca1ff40e882a11d7e541c153447987c611e240ac61b20fd1ff656a8a0f1d562b42229c7fd0b1204543d7800707c615fc3cd84f908a507d6396813903e91ff62c481150f5e001c0908ef3044e192c2c9889523661f4c77d47f58c5231fa3e9cf1d1f761f2e021842b011d048600381b902411b66451876903cf0eac50a41218b1204543d780070b26225c8db86d9092a00dc3e587f50d8a17fc24d842b09221e2c34f83e30afe0fe43fe810b010e022c56481e712820484373c6e50a96164c44d87d31cb2347c3738c0683cf0d5c0f383911c1d1ff601b8eeb021a0d5c1c98ac91d751f2e25a83e30afe152c791913308a60fe434f878b1cca142409e849b2b5a411437282b522220aac75280c3010e043236cc0070b1204543d7857f006e205436c8007076612d42c988990ffa162408a87af07c615fc01b8f232266114c3c58e650a12126c82282b522220aac0a987cb0ce3078c0e886711dbe3b0a36cc0070b1204543d7857f006e1b6440ac7f50f161b141d98491085617fc81795cb1dde042c043808b004a2b248b791bb28251fd61f1857f09f21e6a36cc007076612d42c988990ffa162408a87af07c615fc01b854b1e4644cc36c878b1cca142424d87cb03c64b640ae81d11dfe04340438ea48f97126c09e857f0d321c6403c810b02fa4064091922721be0cc238cc3b307c6370c0868eeb26ee30da36cc57f1de645d429d86d50db224c2374cb15171a2892372c59311361f4c44b88011f521b9c56d8b8d142119ce331866715d915162c9889b0fa6152c1eb8e59290e347c2a286e505721ba22a2c6630cce3022259ca531c9a2f6a24aca5f171a315c7558c5288f33bfc9eb86c520fd114e899857f1de61e6c8ba8c8b056e20548884429971a39345ec41ed8a960f6433f8429227a10ac15b920f2235045600381150f560ee42af91f30ce607b2214c69f0df610ac89e863727063cda18dc909171a25da0f6c4291239045620f831b0a96001c08a81ed05c306e4af5850b0ada164444a89171e363ff42898b36822b107c08a81ed893e128c6b24115800e06f42a581ed000e06e420f845305c22d6c1ec867f0d3e28dc2b6858f112a46cc44b875b0afa060c742891729b6308c21485ff01ae11e424e81151d3911e606b84290abe15f41dc876509d2127423b845d08ca0f747f781cd10ea1c143be913b107e1a5c46b85d50e31114e2a581b907723ff457f854b1ffa15b42c7889523661d6c27481831cae238ca6d8c230852017406b847908ba114c08a8fee88f31a7c74644538abe152c2c7889710ce11742328fef039a1c143be84b30cba1fd49b4847883e707444ea82a7054a09d494681f3035907b600381bd0636107c6b38593112e200400381b90eba152c24a81ed15722d7c5c68e4d1cb233b46218d2129b21cac5dd83dd08a512563ae854b18d62fa453183dd171a3164a6c872b1776114e32e868d026204e40138a00841b2a0c7268c0a83db0c6c20f8d670abe001c1dc81ed1e7647cc3bc8efd1e6a1c843e5913d041a463424a93bd13a5083636c82b72302185488d41ed800e0c6c20f8fc51ace06e42a581ed253e4bac5b18e5907ae083409e8d251e5a53642298b9483db0fdc2af81b90afa0ee42a5842b200a0f5ca43820d01ae11dc09e849d10ea15142328467085213e413e81cd06b20d5c4d4877d15c20c1c31980250bd607b4043826aa00b164c44b8801096a157c7d88a2716f62e3477e8b1708ce1cacad38131200704e40124875896a157c2be887508ee10a427c81cd06ae1df418489d49f8b0c6c20f8d67096a001c0dc854b1f8a) (q (ReplayFast.packedGroup 6 0x46cc23c925306e620047308e4d17d651ac60445318ade152c3ff88951c9a163c289841f183d11e6a82800686eb0ec42a5837487a739847268bfa85eb050c1e989188473225444b91b31002494c7308cb283c3001c11c81e1280e0bd455b8a230a62292a17ac8ab0a7615bc57541e18472001c23c82f50ada14ec55b81e1149514ee45583b125be30fa23cc7650a9603d476780a508f22af455b8a2309461aba23cc8650cc62d6ca818da88473001c11c84778afe270222ec0f50d7a51147904239800e0f7c22982f5287e107c1368239022a292a11cc7590a96060445583b115d625bc60f83db06e608e428989610cfe1f6440091b7028204fc304870715e9114e1ef8271287d0c266928309188d10a672680b128810c6e1d7866d0eb2393405887ff10061db4421882f22490c2638f92528473127c74740a18abe3bf479a80a0803b39845f84007803a321c00e830908521524003823912fe0c6a11cc54f0472001a214c429003a001c0dc8b4288530074185801d0852360472c8453000e00741848d8723ee1fb468544538ade163c44b95ad2aba036c06c91b71002083c003801d13ca1f340de8aa0885300746438007279600741848d8687f3107c6ac4309800e007418481bd064b153c550431b837a5642184c1b916860c24185c41f1db50c261b9818307b215b43ad84e91cb255744b0867f2ae6035c304869f027e3a3422e88470e0a211446d873c85e331347308a56847306f455241158a960ebc448866d236e08941b98b6c803b04547a8801c822b007408a8007093e2de411c849f2796107c6b54239837a08e40dc8b6d093e08a42a585e106e508e62b6849f0a96163c44b85e10453107c54c41ed994622445f241218a2635b2089c4671591038e5b2889115dd03361858b60812f1ba40f38ec116b5010e62988a914b900862a583090ade0684929853b1d56294a00ec41f000e007406680070a96010c00e856f0b2222549e58020803b00740038043022a038c08981b9037a2bfc04b83b30372152c184831b27c6385a04bc1ed0242025a0f6c1bd14be08e411441218342152c1788c6a8227038c00e80070086045408981ed02420ecc0dc93e316c5048608981ed0b26225c8db8121037a08e40dc86e9061722445754239876a4f8a090c1b916c5044e2a583d70fc6035cad6847713a6421c78c40e38b26225c8db8801003a001c02186cf022a152c1f884e91cf206f4071809714be060c2b78e4d08a608a45b393a11126228c875875908da11d49138847022644c2071c1bd037239e43f6854b01c61ba45b181e707b219fc112869f0cba1be2071c7ed037a39e47968593139e225200ec0430a96001c3d2801d2bd615b42c88895004203360dc82e0804357ac2858916803b00840038043022a048400e809783722bfa00ec007037a001c08a804300420074090809703720ecc2c9889710021e942a240978f4a3cb200ec1210a960f6433f869f012e06f400e409781c604241558238803b00740dc86e8803b152c1ec867f0d3e28dc3988593112e46dc400889103720fe436c81e715d61c4c112801d0856197421483250c6e1d4c907830b019a025c11c44299e0a0aac11c81091d7d04863d2854b03420484635854b02420c240de831b8b2622548d994db184601742a583db0cfe25843048897236e200472c813f12f22dcc52942f1837a0bc2184ce5918d10bc62c988952366536c611805d0a960f6c33f89610c12225c8db880114be0c6c09f8b7308a504862c988970f4a152c09081bd07f23cb41788e591a4d0bc62a582f1100226ec72c820c85e3396454141218a960f5c3f189af0cfd008600380430f4a152c0dc80210a163c6caf584b50ada164444a812105c3144c59c412187b238349478de68043001c0de82f10b26225c40080070372010c3d281150042048417083b30a8a0f742a58a3707b219fc398869f12fa4f5c83f85c90b7e038c084863285c3164c44b91b703721e942a586e911222bac5b181b903ce0ed451b83d90e6210ac00e86f11dca4e0c0cd41e78762079a090c02105e2001c02187a50a9656b409e81211e5a164c1eb8479112904861ee83012722082c03480e280430bc42c98897236e001c0dc83dd00861e9408a854b004210a437488910db21c4c57583b516c600dc51b83d90cfe1cc4170815b02a62dec0e88121068e3a9406691e9010e07943ab826a8243066c15386f10242042413442e186ae0d641c883070612087410d82e0885320040dc87a5076610a42a2cfb1144e26ec5b2442987ba152c51b83d90cfe1cc434f897d27ae086c0a9857d01c6021c08492e300490086003804305e2152cad6813d00421e94796800707f2045402182f10a9656b409e802107ae1f8c2c98895030646bc435889707ba1d6ca12901d1bce1a7c15e82f7060e0c2410e821b06fa10a4192842d03a21d0c37b4429a36e20042148abb11220eac51e44299c9a0ec41d48bf8804308bc1ee86cf07e20ecc180939101c62e3c08580a306560cb426984db201e44cc010915885e3001c0dc80430f4a10a42a2411385e21c0c0898841106d15166528aff0b26225426cc3db08f32b846f34453971a315a214c1bd15fe164c44a83dd0f4a0fe465283db203a379c1c8830706020c2410e821b14be08a4170c42d1e9908a62c98897100210a2021c0070086) (ReplayFast.packedGroup 6 0x2d0c8fe88890ade107c7b18d871b0247dc8dc8c2a861706f4007830b0452003c7b7430b86162d0a22ecae3075a1172185c30b1542342c2a78f6686170f6c550854f0616238cab98b8d0e6204f48178cd288bb064c091872b177508a60de800f0452001c23b8d868453001c330822925260e0ca77422988ba1984003800f0452196a22ec00708ba19860dc87ab000e003c336865bab220f7c5a1869b0cb61adc1878c2b1b0a0ebc4f28aa11a160d0c0a188e925722d9c26587390e6a177c33088d48d6f56441bb469b9542540c6c2466d8f5619b41d98301154236143938b428cdb2d0c3d5959106ee196e40083728ca3286c7308b0a86ef2a847308cd2803b0074522435d9efa1642099c66705d60dda007c133001e001c078881882670d74007800707d603c4a00815702a206d40dc8a950266194434d84a31ead1946003800f07d603c454a81b9280205440ab86508267152c32881330cd9194613881d129364734458449f811a04321aec00f000e0fac078940102ae05440da8a950ca2196c1ae869b093e03c47a1469b9eea17442a5856d0b22225c4008e4d06c629fa1aec007001e0fac078940102a2055c328865b036a06e42a5835d0cdb35445d795828cb707444f84651801e001c07881b9152a16243d9931f25261af419482790df61be431e869a86ef0e84a7d8377085118ce35b94b483c32ba43368b5c822b0f94942400f83c2045400788ba8b9709c44af432981ea532208ac329001e1f342a58007022a128c32d85ca822b001c48a8b5b0a961fdc2998aeb0b96127c36c811516c1172e2c8856d16c50e265608253071114ce1f28185078209c406391d71d5e26a4216834523fd0ca644b91b7001e1f34003891506510e261b48ada865318cc06641e183c2003c5974135826a04bc2e5400f83c215bc00783890652382423cc8231a3d0ca600787cd071215bc44a91b324a6347c45087d7112e46dc0f0854b08f2325c7368369065230242c68bea8653225c8db856f112a46cc9298d1f0a96325c0038589078209c4063895f23ae00ac69185670ca214cc19489e68ca30da42b791b324a632ba23cc56f112a46cc92981e119fa0e26007838908f118ce07a87028713162400381e10f9a003c1c485b70ade0f3444a91b30352035c3818897236e16243dc87ed0d5a1cfa1c4c7cd071207840078632815f075c05780028c67001c2c485b7830a03d432d80171e8d0ace1f2818504e2005c1598de901d203b44ec4595878209c40638de912be475c75793e50d261944a944389801e1f340f085890f721fb423c88951aa21ab4003400f8f9a245400742238eba06141e283e506020e7413b927f0442087c10389b127f5003e0f08007001e0fb43fb8deb1161003e007856f0f9a078400385b7044618cc44a91b324a63492111c00703c21f3400785b70ade152c111858f0a1622c425a85611dda04dc20f95ee844716dc2b7854b112a46cc8d792530b2a50944ba8369027a1a7c3e98caf1dda572c060821704460e2487d47d386d2225c8db80c71cd21974a9e8eed19dd16de2c487b3079a15bc2db8633112a225c8d991b70352035c381873f9b562244623470387ca06141e08271018e39a44d48eaf01f516de35688e906d216dc39f85b90e051cfe677889117ed16de0c283c104e239a4a9585b71be6257a007c56f0f9a0784003800f0afe39fc4a387f70f3a1cfc3a287d3112a225c8d991b724a6255c2168e68801f07840078d508fb30f9416a9459043e074a007c0070ade1f340f087d3112a225c8d991b724a61ab448a800f12ad1f4e2b7854b1ee6163a356c3e50ac246cc8d7952512ea0e0c13b821f03a61ab40cf400f800e09c44af802b018e0f042b0800f033d1f360f093988f9728fc4488a808da3247c3ff81730da119de7268c3e8a670f0c1f6827121ce1f2c29980270ee2197406191ab0efa19dc0f887230e9d1f2e1f682711cee4efc8d580c303e2281a3b6c89710022bac7268a228eaf03d4a884743a43e1c7e1b592ae83c306f40f047079cc239345fc420d912a225c8d9880124a60832381c6bd1e410c267308e4d17ed08a61dc94ee83c3078400382290612288c3818b6129ba2d8a381c56d0e0e1c0c38cc54b16b62c842518e730d3e4ee2383c56d0e0b1934381cb5b08022baa373cb5d08022bb2326c70316c10c2611481e1061219343738abb15362af2373c54b156e29fc2518f668c9b0c242b78229000e11e444a91b324a6541453f430984520784003864d0dce1c1c382856f1ca20c22383c56f0e0a2a6c62384011b511c162b78c450802369a373c0070dce1c142a5870702863d4446947079c6e3492382c007280e36aa373c6e70e0703d400b46e78cb636aa326c56f07be152c23c8895112e46cc8d795251002494ca6d8ddd04e23984726813d0e622fdc8178c0688f315bc2a58f510b2108a623c8a2308f2001c23b8abd0ade11e40f0854b0c9a163c28982288c9b001c2b783df112a46cca9292530706193454086e58f5653ba326c907000d11e6003847708f219345b146d9883e2cea326c56d08a6193444b88011c9a2baa326c54b16da163a2a2ce611c9a2b6a23cc00708ee07842a5856f08a611e43198895112e46cc40092530a8a0832319c54b0b1e107caf545459c9a0f4c62485318f5639e223cc00703c2114c2b7854b0a62)))) (q (q (ReplayFast.packedGroup 6 0x20b48fd94db181e04f409f86672a2a2e9c17484ad015e32e22d5cb2d0a6234f21e9c1bd041908e64488c92844f1efc3f7420d807a001c356820d28a62a4c6a18d4d1042143c25188971b9646dc6618eab1ed2354a106c007157a152c0dc96050d5e143c2c788971002089c1e9823900de08347d84239912e20047308239162d0f4e0dc854b0b55089e2a596050d5e143c2c788971002398472691b7044e0ab43728eab0fa60ee432683d30f9a3ec2326c54b0a1e163c44a91b3002e19bc32646e599da01bc62142278a965814357850f0b1e225c40086e509461c145f485a5044d1c162a596050d5e143c2c78897236e1b9475588011cc239341da8705160631643e987cd9bfa0dbc0c9877782461c6639593fa8e0b152c2d28b628dcb2d7c2d28ca08d5f58142a58d93155e38242008897186a20047308cdf00de16aa356c03d0a96001c2c4856d0d5a070c0c386af0a1e163c44a8897235e20048db8dc10dca1ddc53b8cfb1cc2128c7fe8eab1952316c67f83eb01e209c49d1875d02c51b96547854b0ada143c2c78897236e20042c48e4d1cc21b94078870509463aac38c8a911eca2fb238cc0171a9d1c1665e8c130776005c4658d4a8dcb152c2b6850f0b1e225c4008e61236e16246a484a31ffa3aac6258f6518f11abe2b6854b1a7a2a242518e091ffa100444b8c71181e46dc1f580f11d56482c6a0869f002e39cc67b46ad8ada152c0dc86af0a1e14c42c78895112e46bc4008dc10dca1ab458f8e4d09463ff456e871915e51b962a585311446152c2b6850f0b1e225c8db853116b63aac382854b0a622d6c2518ffd15fd1abe0dc856d0a961abc5548a1d094638247fe889514b246cc929950514f51abe0dc856d0a961b943e6939f094638247fe8401112a46cc6488b4d0d5e494c60046e5837215b42a587d90fea38242008897120e2b94400806f0dc91fd60dc856d0a962d2c483939f0b1d1f662b6854b0fb2128c7048ffd112a225c57c91b31002238ca6d8e6112491f662a58b4b191e4e7c2b6858f2b5a28dc44b813d0e622004817893a82c7529c0b147d399e6329c0378c4883cf079c76043758a961f240a1925311a646cc2518d9106ea2aa23e6cb4d0a96163c44a91af07b63964a4394251a1e29ec06b869f09463ff42008c6111fe30023e4cd131a1e3acc53d47359b222aa44558c2e8dcb398458646d99b822c8201ec03d036a001c01e81bd1a7e35442a580e28a8b0454111827705aa03b479e4453800e34fa071c531165d00f601e800701c62a3c0dc8abd2c0a152c2298aab0a1e14c42c78a11112e46dc44886e51449038e01e800701c615142a594532aaa163c44b88011cc203c41f581872b0609c49058cbf1d020eec78983448a8b06e4071c03d0b12070c00396050db220842a286e5112e200472691b70a96114c07183d3189220ec10645459042225c4008e4d112a46bc2a585311b82114c56e854506020ecc73c8dd90f562bb236cc0070db21b961dc86e48db3114c0a646ad8a62370450b453187b637f201ec54b000e1ab42a58007007a14c40dc94532aaa163c44b88011cc2560c9b78cbe8a63152c29896050b561cd46888b4d1a7e494c405880128d62772298c54b0b561b644108895112e46cc4008f491cc22cbc2988b128db334fc368c3dd0f56345a01ec54b000e00f4356c6d90baf297c55585a5144500f6003803d0d5a1b442a5856d0bae164444a91af0e7e37040dc8cfc8e7f06e469f46ad8a96581435685ab8b562d8a356c6ad0e6b208444a91b3235e37047a48b208d5b34445a68d9524a646cc1ba403d8a96001c01e87350db21ab239ac54b029a208444b88011c9a0c24ac1883b188905364b18d94807b001c01e814d0db11c9e0dc8a928db306e4547414d829a1b460dc8d50829b15b42a585d70b221b4444b836f07b220048db8193194631dc73088a30246053462a45d78a9606e4aaa8d4f0bae163a368c56d07ce061c2c485911cea225c34f88011cc206e43d98d4f197e43ac18082970df100f62a58007007a1ab63568aaf14c6169451346ad944616f61ed8dfd155500f60039605007a16f45b1466d9376225a2dec0072c0a00f42a585ab994a365c2d2c3d71bf90c564dd8d98807b152c01e831510422d3218ac897100239840a0cb610c562c4a01ec5ab0a960f6c6fe875b0302324469f89ef1b2a0fe42d28375076223e4405889706f63774a1294db0352163c66d89dd0c121a8c09f814101b20af40b8816d1006201c42180fd11e60c542de92f3007a1f222d5c54b07b637f42c8889707f320044ee862b1b290d7642785ab05850c2e252859284530da4336419f879e0f345a3400f84ee0e0c2b0819f0fb203b40e94007861606d4368800f1e960c2c11480070b120d7435685b686bb1b441858229001e162435687b90fda361c1e786d918560d743938d83094a0fe2393c54d174636021aec00f045216243dc87ed1b0e0d7400346d9800e06142e5802b238a1652356c30b001e001c29987f71b0e30ac36883cf0616003c0038b430d5a213c1b482c319a60b9c2dc8bbc86bb15b41ae890716851b46114800f1a691ade2a7856f079a1b442c78f392ae51a6e7308cb68cdb0d8c65546618a9e3962185c007001e08a418580f1152a196e7a58d3488ef3d2c67a430ba73208a60dc800f0616001c11480f51b0e) (q (ReplayFast.packedGroup 6 0x2c42021c04309461252292c8a90bad082601e80070e7e08221c4c6a70f810df6346867b11ee1a9c387436794423984588420984120b0e161856f16990b0e2a5858f1c120ac6aaa93cb273d08262a588971002066c1048b0d11522872104c56f1c6e152c9e5893b041208e65568e6119b908267598aaa83372a247308cb8807b08240cd803d0a96001c6cb856b0a1e163c44a91b32bfe06d45b142098336082455e42238c66544c49088608413066c01e80070412365c2a5856b0a1e163c44b88010336393462340638ad6143c2c78897236e55b43ac88a10fae21ac44a83cb245e05d40b58062841308242e8420d8b26142c292420993da365c2a5856b0a1e0db455e858f112e200418083bb234e048c19581e317a9018e38e88cf0f7a1f443dd837d04120ac4031419b807a152c106850f16fe1cec298819b06ce08e411181b51641088e1b3803d0336083411c854b0a1e36dc45087d7112e46dc5bf87310a620f3c1c48f5b0586224417385450b560f9411192308b5706d457f45458f9a094c0da8ad487130d9c01e819b041a08e42a58531036a2baa11cc54b0a1e36dc44b880116fe1cec11c8f751c9a29fa177c39107060cba11cc54b0a1e36dc45087d7112e20045bf8731079e08e41778f5b17ae0b0c7268a5d05ce094c51942ef8a8a0e242a5850f16fe1cc42b6878f05de128c96f836d0b5623945bb43898a96143c6db8895235e400461f42398a96143c6db88a10fae225c40083cf16fe1cc411c8f5b058639341738a3504a6297a11cc6cf04721514177c3010a96143c6db88a10fae0f3c33f869f112e2dfc3988531061e1e3c1fa836d05de20e4468866904a60e245148b77219e0e0c6ec46698f1e152c2878db7112e46dc5bf873317ce55b43b586690e3908e611c8545877e152c2878db7112e20045258777234d08e61e7854b0a1e19fc6db88a10fae225c29883f10b121e3c1fa82b9047114ce3e1887684731ecc6228a4b15d61784079904a841b066c01e8007133a0d9c01e8007041a0ef411c8851236e30c44488d95026e1c6211cc20d06020f3c2998239192230c416182e702e61efc39895df257223e48db8891291a1ab211cc3bd030a0f3c2a5867f0d3e08e43ae8545192108e62a58db7112e46dc5bf8731079e08e412987d3058622441738bc6847308e45f0420d8f921f644278851235e2004aef820d0e620db43df47d98fb23244555836d02f21efc38b87311cd51f661e7854b16fe36dc39888971002083412987d9148e37d451747d99c9a1f4e1b68b708f93152c299885510d636dc55588d906451efe1298bc48a673d6c618419b83360d9c01e936f07e23da20cdc367007a001c0cd8533079e15b42a587bf0a1e14c45bf867f0e761a7c68f87c909463ff459191c918d11efe1b887be8f930e9496f8f568f7f15b41b187c88a670d9c01e819b000e14cc1b887bf0a96143c6db8897236e20041e7867f0d3e14c418083bb0fa60db43ec81e32a520cac8f18a608fb31ff48e48b8a8fa7143c6db8895235e40046d347bf8a96143c6db8897236e15b41d292df044a55b41b6865d0e2657ec44f8a328a670dc429946af84e20aea299c56d0a960db435788971b6e38249cf419b86ce00f400385330336152c2878b7f0e7614c43df854b1b6e225c8db836d1a46031cab687131d8606d456347bf86da152c2878db7112e2dfc39d8d230ecf46dc1d2956d0ed61c4c32e889f2bf628aa0cdc54b0a66143c6db8897236e2dfc39885310ece031c0cd87be8f9b06d458047bf836a2d820cdc3bb074a55b43b587130cba4fec41e82a7141a0e2c0cd807327ad1d9e2a58db7112e20041b6876707762aec5e983a3234e06540f18123014a4d423b3c3011b6e225c8db8b7f0e620eec1e783a52ada1dac389865d1cba538419695fb141e061c1f38ea117fa1c164c692308a672674382854b06da14cc35788970ece36da299c53319211c162a5836d0e0a1d9c1b886ae8ecf0f3c2b683f111f21e1c34f8bc50b121ecca49958e8e0b36dc44b91b70d5e031c38281e3239a1d9c6ca4705879e2f1c1d281b520ce2b32357d1b710020c041dd86af03c60cb41958713024655b48d38aac8d5f0eec5e389bb145d0d9e01e80070d5e0da44d983670a96143c1e78b7f0e7619fc34f8db711421f5c1e7854b19d232bc2518ffd17ae0db462a8bf72a522e5a1b3c54b0a1e2dfc39d85310a9636dc44b8801195e2c4c1b3830907a706d4538436796260f9c6db889710022dfc39883c30d0e1c1453883a3032a0d9c05283d28d5f00f42a580071366143c1b48b7f0e6e1ccc29886af0f7e06d458a47bf8a9636dc44b91b7074a08943b4865f0cd21c7446787bd036a24a2382c1b516251b960e481cb1d6a243a357c54b0a1e36dc1b4889716fe1cdc399856d14e233bc4d083a30bc23784112865f0cd22352356c1b5169d19be1b48cd88c9b1cec44045ab98823ff45f3458ba05e25f48f28073254252da256c72b17410f4e15382a5072209cc0f2886106ad08365f08e4d14b100f6106803d015f06f46a8403d841a00f400383d3015e06d42b6854b0b56128c071850f0a62162c58c937f1129038e5948f6719ed02be1e9820d007a001c0da854b0b56038c05741d785d2075a057c4a30ada152c59489c307b6238c7048ffd0fc639d43988895112e31c406b869f2366) (ReplayFast.packedGroup 6 0xac2071c6b701c61db441040e38d6e038c4558ae4828356e451d40ad8b0e251c35d80f11c7a0d443f04043804200f400380430a9605042b58209094607b40c383ef1eaa083452f8f550a96143c2b5858f06da225c40083c30e2e57141b18123014a08e40568b7d0e5622da11cce611eaa3152106c36d10920da41b183a314fe29c404b8a34841305042a5850f0ad6163c44a91b32bfe38cc5ad818707de0da41b6836317a233a404b8d1e8283501c0a08c910946152c1e582e513662aac1d1897b10920fd4091885110aa219c435820c828338cc6c740978786025a056c3c30e560c0415f8332812f0c048f4837c81031acc0d640638bda1bf2021c021007a001c0218063010215ac1f885890f7247f4651854b1b4e128c42483a3157502066c88aad280e128c1d18c9307960b941fa897b10aa21ac0bc859280c7001c01e80210086152c1d280630ad6143c96f858f112a46ccaff80810b1e225c8db953d0cba55b4389836306da1d9c44f820915a102062b583a525be0da46744063807a001c010808101e61f84021940700c60eec056836d012e259c5c18155029e19c2056c54b10a221548db886b192e2aa49cf85e10b250206021940700c6152c2c4808106ce0c041dd83f10f72173c0f8809710a246dc2e88c971551025e4398d8e80c705044288063012e313c47887d511522962031c8730cdd010e03180ad0a9615ac287858f112a46ccaff804316c102b607180b701530da466e406386ea0fc42c48239280e018c1b48a7080c7152c2b5850f0b1e225c8db953d0cbe20043ac8181234e571473080ad015204942368847096231542b5850f0b1e225c8db953d2ada177c1b1886b074a1d641e586e500c50dd61f88589136608e605b81c28413061c6fd82bf1ed9010e1b48cef008628120f6c3f12731058e2b5850f0b1e22548d995ff10a505062a58801236e24ec64b823881c72d3c35b8aac81032be435b8a588043008401e8007028207b404080e3036a152c2b5850f13fa163a071c3ef0a96303c0da8a891c9a02c4401880110d2225c6f58374810307b40718081165e152c00395550ad6163c44a91b31d9a33f2040c14101020b6410440e3800e07b401e8081028208240b180e305b30c04a46420983da4e62040c1ed02820084003803d0102143c2a5856b0b1e225c8db820905860fe456f82d906de37f21fcc5890f72152c44891fd0a490b6660b92df182508262a5849481032ca46078d410ade22441d792df010107b60dc803d0282008410493c5037a00f41fc854b0a1e15ac2c78897236e225443e82d9028a07b4229882883db152c2d2850f0ad6163c44b91b703d90b66158853b0dcd08260a08021007a4f1401e8007037a4f2c5a68735094615bc61889bd08022ab20a0c141036a00f40a081bd05b20824279c71f1162066c90f42098a96082224aca0912ae224472c8ade88a71cc427942d9828206f4229419b81ea085416c41638ace0f14594854b0f3a387c8f985f30b9e555472c8cf6810323c443580808283008401e854b000e05040dc81630ad6143c2c7889710022fb424a8a6482c7058c2a5819b1512303c4018801016221a444b908f06eb34f42518e0903cf199c8d041418b1205040e141638a96058c2b5850f0b1e225c40091b717da29020b1ca89181e22ac6a04141804200f471b854b000e00f49e581410a1e15ac2c78897236e20040f38dfd06de058c55b92df1575058e3838e61021e2d9a0a0ce370a96050439a856f1c12225c40091b702c63aac47742b19422224451241638e0e2ab2040c54b0562163a021c2bf0b55008602183710102010c010803d27320fbc0c3875f000e0dd413880f102c61f821bac007007a4e641dd82cf0a8a078c1ba88168a8b33f41b28bac86eb4ce413040e38a96038c2518d3c804306f40dc803d280e00f49e283750a96143c2b5858f112e46dc1fc80211dce288c7558b5a87f34f2c01e4375837200f400393cb278a0d9e1ba8b4c83cf152c287856b0b1e225c8db880106ce128c0f386e88043152c287856b0b1e225c8db88952366169401041419696287458685a902810dd62b783748283079c5a74081807a1d7c2c480430602020403791c5132206140e1408180860dc40a08043000e020469f437d86020fa41fc4081807a0204395837d29b10206161854b0a1e15ac2c78897236e0eec3af85451daa0afc139830101020caa2e8d1b710023cca2a2c54b0a4a15147558c750b4a2cb215fc1e3057d16ae3af83bb1daa09cc1f48301030e47a404083330e4a1cb477c85c50d663bc2040c1390262218404042bf8ebe0eec76a827307d20c040c391e903e207bc2e288611de20afc3f0454594aa169450c452598f2169459843f99cba081c3a3821d24610b0e1f48dea828306f402182c30a9600f40038e3711ce06e41fc85d70a96143c2b5858f112e0c3c0a043f98a96143c2b5858f112e37f42d2836f07f2298496f8a5c87f30eec4dd8ca2858700f400381bd1c6e06e41618007112e0fe45554097991e29647558c928087010ca03803c8087001c02181bd0a96025c0da820998ee16945974097837a34fa021c2090086025a24ac8a9151d025e2a5856b0a1e163c44b8801151e398465f40438372152c2b5850f0b1e225c8db8801007a001c71b854b0a4a0ed4287854b27c6010c2d280970946))) (q (ReplayFast.packedGroup 6 0x2dc07f42bf86020afc1dd85d08567564400380211ae6082601e889710020dda00ec01d273107b65a095ff1a65079e5a295ff1a6d058eaff85a518dd050669a95ff168502b665b95ff0ca100760dc9591000e008407f8d73007a225c8db801d060202b40a08aa31436083c2d28a4500de295a0a0c301076600f444b80211bb23612056c3b32b2200f444b80ad1bb22a7c50d87a529de169452b40ad9b062d143d294ef0b4a322200ed591000e008407f8d73007a225c8db8801112a46cc3288dfd0b4a398c1b782f101ae02b40a081631cc2065466a80a5041e1dac75b801c82c700845504141ab222a847308cd081ff00846c380cd81fe03340b18021000e079c2878141028e342467a81ed036a29e20f6c3cf0ada00842a783a3249619fc42682eb0d3e317c8e48bfe828f143c2b683d50e76051c29189608283143c2b6802102820dd4291854f2c0e0da40f68209028e2c6c7a4814b2366213c7768e6d018e2ffa104cb41029634220f6cb0b029632aa0f3c1e71a5d058e07f81ed019a058c10481b500420dd416c802106fa00841b48b0b028a3d2495c922d23661cc4350884f189a39b41b682b311ca2dba1bec36919a10dd6287856d164e05147a485310563203429182b084130084066816303da001c6978021000e0da416c8ccc82c7058c104423984722c9a0b1c0cd03da03fc01085890f6e223c0b1854f064b3dc45434163807a252c8f68162841303340f6875d01fe00840038d2f153a1adc1b48b3d199a061c1f383bf06023b54a6c872b0caa0cb414b921281c7157c3959472819b06e40108007019a35cc010850f0ada05042918209028e2c6a066c1bd03da03fc01080cd06ea0c940718531007a225444b91af100240043288af700de11721bacb41153e0c262a7853083db07b47af81ed036a001c01080ff03da35cc01e8895235e370444b91b70a1e0dd46c2837d19ea0c24684437da36e20040c38d812002083c1848a8702c631bc6068301238a0eec01585d086eb06e40f6c0210ada001c0f685230a9a510c6ba81451e92143c1b3c80d05631f3c27741ed804203fc0f682b10a1e14c401e8b41168a225c8db81bd164e0c261e785292a7a1b5433f42b1804203fc0038d75167a35c41ed82b11a5e0edc2948ba306c632041768c251a0a54ac5dc42b1837a07b6ac880ff004207b40718531007a2d045a28895112e46bc40091b71b8219444458b1b15c60eec3e341edab2200840038a9d1aea2cf46b883b10d6e34bc0f68625041b15b43ff8801100e46bc44b88f3284a53f42c841ed8762395c11286a1136e540c64040ff81fe07b401081bd1a6a252c16c8f4a8413052c685414d999a0da40a641ed9e8a07b20a3cdc1028e19320f6c007004207b46bb80ff007a22548d982091a7257fc0da8b46841306f407f41ed81fe082401081ed041a03342878b7f0e760b64685420d83da00844a542098042001c104820d1aee00f444a91b32bfe2d1c0da80fe841b082407f8021000e083211cc369161508361e783f1030a16243d98d730a1e14c401e8b7f0cfe225c398873b0d3e46dc5a18d851a160da4ab6953d07ce334c389865d077a0c0437a832d29c21c149eb4209841200846c3420981fe07b60108007029a14c40da81bd164d05360de8d2e81ff008419280211542001c010814d01fe35cc01e88971002469c091836306ee05962568d0a81ff2a846b98d871b5a00f41b18897100239848db850f079e2dfc33f836d0e661cdc0f68d851a162ef40b28769060203fc61541ed9332335411287690c9e26b20f3c3631a0905961e7856d249636dc11288971002392a0a6c021029a06e469a41638d362a1a0a6c021064a03340108d87028314c45a140e3954a14c450d40cd800e00846b940638a5e32143438db102ca018c2e240ad9bb63172021c803105e0a4201ec56b1105008602181b50086008401e854b000e033405680e30ad6143c2c78895114246cc3eb95ff15d63d6c1b68aff1176066c56940e381c6152c6188b4d1b1e0e8425182eb23a9038e1e285670f3a24048f98e990e12187414340ad830a152c74180ad0ad6143c2c78895236657fc1b68ad313d222ec1f48096815b501c2a58b4d1b1e32442b784a310920d8c1cf8d1106da02b2066c0210a9605042b5850f0b1e225444b91b3236e57fc066854b01c50506021802107e200f40038589029a058c3dc91fd028230c20b1c007007a0084021814d186205041f68deb136505360638d95169a0e942b7836325be34446c783e9090e3a5c35c86f70e8e1d0477b8752828336544d18c9081c7143c2b5858f112a46ccaff816316c102b65e2908919b5010e0568043004200f42a5800714962aac2b5850f0b1e225445091b310fa1f5caff8f5b1446079c52f40ad804202b4021803d0a96001c071856b0a1e208444a8897114221f440087d71c9a398438b8363024605040f6814d03cf36e4414813d08a5053625984ad17b1050638b81230a963ddc256830881c7152c071908f18623934058880310d2363c25181e70801038e35b8b4c815b010c01083f1007a152c003858901c60534555856b0a1e163c44b88a1236e1f5c1b187cb041205040568c7c84133d6c525414d81c60fbc0a6856b1042225c4008e4d0a96311429d8deb0611038e2a580e3155615ac287858f112a225c8d991b72bfe) (q (ReplayFast.packedGroup 6 0x3e20e5c2291a62199c11481d71516072c1d68e4d1bee200c639882f033610045d441d785b203e60eb8d5501f1075e6aa822903ae158c3ae8a8b030a0f14064854b17b9075e11481d71aaa30420ebc22909e6164c0eb8d550b21075e11481d70b27355465d41d79aaa06346988667039639346fb880318e620bc0cd81d7175116461b08cf889e72acc11481bd1a8908a66cd822907e2164c1b48f6517e50e261df94d90e56254c2ca8388845313cc32d865f045219342c844bb88be49dc2a384bb0d8519362b1875d05870fac3ef86248453197c32d82c3149213cc2c985910ac60fc411483c98c9a0d0607985850ce108a61e4884f10a22004114856306821a54052868781e61a1a34ac18f2c2e04a42908ce7109a3142343c585268e19c66af932486830bac55a8a5b068229f2337d5650ac61cac09c84192481164e2c985630cbe196c3ae866f01e616da337c3ef0c49164e2c9865f8cb613cc6bd85630cbe19a60788a950b0a36e422f849d02aa053c71492b70fb6486c20889fa8cc314446b1465f8cb613cc6bd85630cbe0f9c07985852746117c24e8155029e38a46af93468cbf196c2798d7b0ac617de1f380f3274605540a78e290bed196e1618e008ca31064244464d877e2932319c45f0bad18962c2862487930f245eb46319b4615c464c4625830e117c07993a307fa151a2fbc7e52435175e51685d1a4ee357c2158544871b0efc2bf85630eba117c2db8a2d01d603bc7148025268e12246da804f0cf201441c688250d2a1e6c3b795a88b6f15fc2b1875d08be4c9451681f9085638a42458db5053a209425d8e4111d90f464a985830ac64c940fc86c507a20a740e69523002116ae2c180f529a116a646081ac8b2b19e434585c48a8b38a49a342c3987215142d481b516aa159c1e281b523822f5c42791b317ba1d744da82c305b63434a6d8d8c8587159c1e28bdd0eba0b0c16dc57d0b290b0e1e281b523822f5c42791b3136a46bc0648bdd074236341618ddd284a536c61187310d3e04f406b87db05b6545410f8bc113620dac66b45a989e616a40da8b3e8b5315142798d7f079e0e841f885751cda0d8c426884f1a0e320c8d989b50b6e35ba2cac0c9030a117c90c459389e616461b18d068a8b15141e28bdd0192159c0c2875d0a97117c2c192188a8b13cc6bd453b8d16378a292d4fb156513ce6cd8c3909e604cc55981b516a913ce1f884f320490b0e1618c8c89e7217c1b482d919c501261e2856728360122259c7b7114d0b0e6c682c31b1103ee1c8830501f512c60778024880337fc174875d03ae100414744ad8d420b948a943ff87220ffa13ac27524f1128e1f4923127ae20543cd449584e20fb41e18017020e03b417c91d71d5e26a44ea874f044238fa243c1f1110a520a1c6c6bf0e5e0a74412838c88ef09cca09445d88ca233222ccdf71931114e198876f1d59072e60880b1151507260e481cb1085100665d826d077e04521fcc6a11cdd09061df824087ab397c24e43b7876218c21cfc1e3239a3b0c22c8a4286fb3a143ff428981620a2472642098aa208221bbc5532b890dd63ae870b246d0d9e9e894e8864b0f0c34685ed0ef90bc68ad917108763f4a161c57510990afe8e6810b1e2d0ace13883e513d508e676383911e1d082616e83cb117907b63a488de83cf04f446f416586963cba00ec01d02c600841b18d34803b058c00e802108ed058e05682b3029902b6010800702c605946b981b51efa02b20b2c1bd02c70074010865b037256440038021003a35cc2878d0b1cb22d0a0a6c01d0042001c0a681b503720bc40b18229196d058e56b8a7906be2a1a0a6c14d037a0074458414d803a001c0108d730a1e2d0c0a683611a150536655866114d105062a6953c803b05040da801c8283050400e82d902ca050400e818501fe1d7c0108007029a058c59e8b27168a510c5a0803d112e22848db87d7041e21cc57191c515ed058e0a68165003a03fc01080070b1235cc63e81632366213c44a803d0a9a55a46168ea682cb06f400e414d82820b0c07f41418042050411c8007004203fc0a082f1028a0534291850f02ca20a43988527079a34d20b2c007004205041788145029a148c287856b06ce058eaff94851369053601081410472001c010814105e200f444a91b302c603fc27981418282007448680fe8283007401081bd0282001c010801d02ca05340de803d112a225c45091b3236e1f5c0f381ed041e08245938ae310e6165457b4209807a22548d980ff0042162463e816282cb008400380b705e202b40a0c54d2ad20da466a40ad807a22548d98140803b03fc0108007003a02b41048aa11ae6208444b8801057e469c091833702c90afe69a875f077e3b543d0905d12b619643a385c5040e1ca42fb8f6c8413007407f80ad0b0e008400382bf064a153c10482f1936634ba15fc85d01fd02b600e8589015a070c159d3c501fd02b600e80ff0042001c0568a9d143629a41b48a87056615244bf42b394d20da454387a10b4a47f452b40ad8042001c2a782b3057e00f444a88972366200473080ac857f34bc35b8b3c8567153c00e80ff0042001c3d08d73007a225c40086510b4a47f417840b7a79603fa00ec02115425644003802101fe35cc01e801d056602dc6c28897057e225c8db8c2b1116360205bc2b3003a) (ReplayFast.packedGroup 6 0x18920e5c1870809029e0e580a685fb400468f8dc11551072e17e83f10b12072c00e42fd877e00742b1946f030e03cc2c286b08567158c358946e814f029c056818701e616141599324838f03cc17e40a7836a029c00e80f327f2292c34f83cb1eb6213c8d789031579017e2c280f3079606840c3845f093a1a7c02f81c705ca0b14621405f8a9e0f2c16e826f1eb625ec42788511066049440092ad2b8a024c018805e814f0f2c07980a7188e02b417ec2c50d3e4fe2163c41f126d0b162a7867f120605e4b0a41c78a9e0fd4427885110aa46bc400886b2b8a0294481882113e630d2053c54f0796068416e826f1eb625ec427885110662004ae28031014e049402f869f27f2007202fc2c5058e071c02f42fb8a9a153c53942db828e348a168c54f13a1036e2ba875b07ae09bc1d38e4d0ffe46cc8d7884329b6308c17b82fd05f604f41ab87310f121a9435182b901b50b3e874901c81ef1d1c3a0823101ed0afe1cc82d28567186414cd553002219f214bc45f0aba48cc94c921a83e7103c0f9925685170f34111c555174507ce230848f29860de20b3c56505b503de2479233082e25ca04bc0a1012d039e00a801302cd02860508ea305e10286219843f08823f3204bc5a71fa1022603a815e80c7022404280248087010c765806280e701cc0bc817b1f2901ce83d81751fbd01963308d8a80c7010c1e1875d00c602840c3806504e2433c07883eb1b7a3c4c3b982d121ce030c0e8861b042e01cc4ea80f706ce14acaf04065814206e40324023a12e008c82c81711f15019694b8063111e010c031936f0086018c0508097030e0f0c3db83e1059e161ca6c806505323c4c0f982be80cb1cac0f183c3239a0e4419981390262039c9468065021907ce9a989d4812f061c1f3809722090286031804303e601bc031888f03e6088c3d587a116aa34646d180a11b35088e0218063060207cc1ee83c30e565364196865d004e0a5a0f9c1c300c60dc40214063aa3206e4671950f00865464031849507be09c400b80ed16f60f0c1598da3135207cc110932316a9018e02195192a42018ca8c8223051632b46708ce703720284587428b80c6543a111cd552a31018e02195192a4254640dc8ce300c654640de8d7b19322d546cd8da31566154c1119426844f004c09d4063808654643d080631561037e07a86c305a9017e02f822701bd088ea9988f88087010c14585b304450ffe8d983ff1bce308c10d80d71c524d7401242d9973a070a111cc390516010ca358d450516223c81282d908b2010c0da818705160efc3ae830107ce3b542598c9901e249fc13b8223252d12ce1e782dd0a4a35ea22cc0430f3a368a214c8f910162eca16cc2d920490e2635e8ed685b30b641454313877e496a148c6850f3a14bc189891b06fe1acc3ca86110de50a262af829083b303a4a2c40db84de0e9c2148289184619ac0ec80db01b226fa174c57d145a38a2145c2e905160e22200d2fb29b50ba6200804305d22e740dc81bd1c6e0d845368b0f199e53946734401851634621c4cbf306c2300a174c28b05d2497c65d42e986d20a2c2c842918d0a1512145c0430da25462114c0f32745010e0218d9a840f03d42be84ba84070c04ad886451bde18444be41d7993a34741018bce8397158c1e44043808606e41148d44808730e40218b5481f3009c1dc875d022a0c04364826d04f20a42021c1cb00861d7407c81d71a32052c3ef8d8a83af06f468c92f5101620045598e4d1af503e607c8da281434bd440788fd284e3262021c0a10602075c021943501c5010e0e580a103ae06f407c8ab5071235fc14582e9179e0c046e283ad07721d7407a82bb0d9209b413c82071bc62eec196865d024607543ef8e31021a0294021818e85170e246bf83dd037a2ad41d68e7906020ee43ae872b29b2038c5dd94e10cba08540918131004e0a2c723883104ee1f54012818f010652f4052908d1dd10e261ee81bd156a0eb418083b90eba199c72680b1004e200c723927f01ea20bc13686c905230a4410388dc83af072c05080f903ae06f41c483dd06020dec416845908020b7c64c44599e9246c431844018ac60ee43ae8401075a1caca6c865d004e0a2a200c57514b62a9c22f826f0d4215f422c8e2c8713072c0de83891565075e0e580a106020f741dc80f90eba327416f826f27ba06f455a83ad1bee35fc2b181d710561caca6c832d0cba50ba0ebcc9d2366068c4da80d71b1a49dc35585d0814303e40508ce31b4650d41b58bca814302840e580f91b46244420040a18396075c07c8da3080212cc1ee83b91af60e9c2ba81830eba199c01380a1073a0bdc4258c988967333c6288df714d910061ed875b07ba060c64c82df04de1a84a13922d11f223ec09e8145106a335c162947104020bdc1a940ef81d603bc71486510049075e0de81cb81f208a43ae8b2b1a8e072c2008cf925ea202c40081d715163934698814b0fbe34ea0ebcd470296075a200c1cb05b30b640e141cb845232ec2c8822901f2351c0e584010385116606b85d688030f142b3875d09660b6c5ee41cb965632ec69d8f49101e23f42ba83db0f0e1e14a13836b0d3e1cc46399437175103e611480f903964f1460841cb81f24f140e5438988b235ea0e5c1cb2049075e2c68d3a839703e41df81cb0f423fd20e5c1cb0712))))) (q (q (q (ReplayFast.packedGroup 6 0x16243dc846b01e206840c382ad0366414c80d8f5322f236e40d7807504560b0c00292b70a5a1fbc9a7843123e221b425481f32336123c36e8449232d07ce7a9847b131245a48169196836707ccac74151861e02740a8815781e20fac0c38271077647240658f130ee5054617e80070b12147c207855d061e027407883eb1b7201d48468e290262047c272938d04aa530a003c30f013a03c41f580072802055c0a88e2905b606cc27d81ca85fb00743ae830f013a158c161c66905850b6e13b935c839712d490040ef8aba117c07740ad9c6a3e7a04ec0ad039602d402f809c817f1d7c2c19358813b007428783b309d2162404e83d7028a1694291854d0a9e149c39882db07ba0c0418a948327f61cac39287c11cf21ebc55d8ec5017d0b6e287809d07ae05142d285230a4e1cc42a6801d09d216240b082fd173a101416d8daa880b0ecc1f187a51d1242bc78a87970a3e1acc29b8ef524ae08c47ff8f1285fb16942a7854d003a13a42c4827d111e1e8417e894d09d90bf61eb89b5101e23f42d2854f09d20bf455e427d837a2aea04ec01d013a58442028301003a02745ce83b309d202fc208803d16c204de44b8dd9144502fe286830107660614776813721c63f8c05f87b50056391c9bb8fff04fa171c99e902f12fa263437b450d8f4a39e2202c4e9003a02745ce8589279606f4208803d16c2225444b82b3235e1b64513409d803a1624202850d013a253412c409d8a1a101400e84e90b12027412cc7af1cf10276180855d07661d74a6c872b12a651cc32e867917760cb404e8b952542006413e80271c8d02761ee83b30436096410e81ad24123c4c7ff809d0219143620284f39642051c5b144eda1c604dc77683b329b21cac4a98485066207ec2718bdf0a3d1016202854d007a225c00e84e90b1213b476282b3144513b62a6803d112e46dc5ad820f15d510169e28b60862b0f5c27485a5028a148c293873127ae57f49184313880a2d3c50e8315003902b605a805f039612cc056831309e602dc9e5850d003a0f5c2b784050a560c54ab9813d1b3239644b084ed1a2514362598313155513ce05b8405143a02dc00e8b4f11ce581418ac5890a560acc9354313837a072a056c0b500be072c2598313004214945a680ad1ae236440de8aa90a5615342b783b30cda163a056c525169a15bc1d9801d037a032c20284f30a1a0c5405690011ffa23e425289bb125902b62858d990a2602b218ac58f17020c5444b450d955e2e04289850c89e706f420283d709e614aca43957301ae04f42b781bd080a163c44b83e3076626ec1fd8e5908be160c689849d0f1640ba292cecb0039008623580208627017c05a81cb09662d3400e84f3062614946178969186603642858513134a306a292c52b0a9e15bc2c78897100246dc29296170eea3642292c54f07ae2e0429289f501b23662295c50b2b1e26946ca45258a9e15bc2c79487112e035c4009617014a117c2c18297852e1272189c4f30a9e158c1898c2f06462e044bf8c348627158c279854f0ade0c4c9cf858f1cb2225468783dd060225fc80e8d968627158c4bf82df075a09bc2b781831b2e400442588f905ee20b4447831329b114368468a9689e706f455544bb894a39f2259c2c7000d12563af87de845308a4003442990a210a49174459900246dc3cc44118a9a153c51244058a9a24d21fcc665075e0fe2102c0cb054903662a783d70ade55cca43858f00ba036444b91b7111608121ffc57d0eba158c2db863287cf0f9c17282dd15d10f9e59682df15bd0f4e36d86e11cdd0f267368be4816f2e7405b40b5816a31520e3c3db07fd02d602f81cb037a2bfc52f854f038e32942988c91016a107c78d40b58ade39642c78c67016a22520e3c163037a297c1e48f1b038e15743bd81b119450f260de8a5f0a9e2bfc2b783b31cb2163c9e28c67112e1f1c6514229830a029a0e5c05f003a0c849cc40cd8a9a430a02fc05f019a06e463b41c78a1e3242066c1b9019905362e494f4819b0534066805f0396008465b414d8372033402f8cc3038e0f642b680ff045233042a681b5029a2992114c0cd00be03fc66181c7197a400447e886b036a2994410822919710efe22f8ef4871b05d40b7906286673e9c0b58f96819b03340e5801c8567157440091b72742224c4518b6702460294389865d091614f415941eb83d6565a159c55d12b2139214cc50b2956563a144cd3f0a1a34b2066c05f019a06e40da8a8e838f0f8407f40f3a0022ada066c0cd003a16240dc8563077e061c079858505660f22066c0ff00be0f8406681b907b215b42a7814d8aba0d0411586872aa61a7c0528981296503360c3838d030e06e42c2822b0c320a641158d4d1aa603343328865014a0a5a066c1b91831029e205841f006d017e053814d0396017c0538c59019a0a241e781c6851306d4528405f814e05340e5805f014e0f4a02fc0ff0b0a03cc99286190746061c1bc829900bd08a62b1875d0b0203cc22f8a2d08560a242e840a7803a029c163833307c23294648814718ce0f9c0798585068208a4992861900ea053cafb86cd1c5219642479413082221821f7d5cb0262047c2da43e1830e0e36079858527f20de635a845f0022174c11884171e3d02b64d28d60814f029c00e8333071a02b40e5c1cb06670fbc3af855d0bee) (q (ReplayFast.packedGroup 6 0x225c8db84e9016e001400e8589061237f42d2836f016a1dac35d865d0df21e941598a6486134f2c5834291816e0a4407d800519dd02de07d81f5016e0c240de850f0ad615342c788952366001465f80052bfe2c4a184c0fb0a1e15ac05b854d0b1e225c002801d09d216241598a70816f02dc00e80c901f600141af8cee816f03ec0fa8005066602dc58a8a73061233ca199c0fb03ea001413e8b0719860c24532427d81f607d40028a710d6e2c4a0fac01d03ea03ee00e8335019209f41d5854d0a1e15ac2c78897236e1dac32e889523660ccc0da81bd08d60da459785a501f631da19ac33304fa0eac2a6850f0ad62b5c2c78897236e1dac32e83eb066a1e9437c86bb07df288c2d28a5e87d706e419a433384fa0eac2a6850f003a15ac2c78897236e1dac32e8e2104fa1534287856b0b1e22548d98ad70666288c7a48abc871b2b5c1c68ad70a62288a148c29100390e361b48a9284fb2b5c1c680b704f90e3619a838d07a70da46a7438d803a0d9e064835f8d0a26545d284db12090cd656b8369151d0cce1f0801c865338646f84247817212c209bc3a50a9a15bc29481370fce091a0abc3ed02ad080e1d98202864f0e441b340a18a16028205fc55d017d0276187809c817302e423b431b8a9e2042189c9c901450a5e2c1845f0aba02fc0778296850b0c4cab082851c710c4e87a88f5228109562b782550b1d036653a89ab01b233b209bc54d026d0c0e1e294170cf2273217ed4250d3e3a1a144c54f0512163c44b880108b2585c05294191a9d0b86386876a85b7357c07242d38a6a15044aa40038eb60f6c0e48002853b0e14008829d082e1a2c9c74299a76e21e213bcbf518260d7c60241f5a42a017a0f5c2eb0a5106be13781810635064e55088911495039e073960f242e035205fc189097202fa0a8c65d004e11ea07cc0f501f104fe2b7858f120e0e842b7858f2562280c1758d1e826f0f4c29440fb8d7634d446291f90dee123c4a385ef0b8a2094abf4003a9b6000c61140f98d964dca078c4c108f503a626782d2801b0c9c3f840058b120c3c04e8005001a01bc493400d803a0c8407481bd01e2153400680fb026e142c28980f911ce04fc5258a99157a0ebc3d391b706f504fe180850b076637644d2837b2bd503e609b85130a1603ec078854d001a2e7407c8a4b14fe2a641d7899310121e9a07cc55d0a26143c285854d0a5612d40d883b701f2340a09bc0fb0ade03c42a6800d061e02741d9858f112a225c8db81370602239c73c95051bb202ec52784cb0e262eeca708131004a087ca0894bd00ce1bbc7dd8269147104de00683b327c60c3c04e83df01e203ec09b856f0a9a163c44b8e5908b22a0a09bc56f0a9a163c44a91af2366225c72c818307b614c4a9294db184625d4a128ddd04da04fc06b82c9026e49dc53d41378c1246dc4518701236e1d641d88b671146229442185df0c9e14ca07dc0f1000a03ec28782e1144606c45a640fb81e21534006830f013a0ecc00280fb06020b1c2b481370b1d03ee006830f013a0f7c6f5800d173a0c3c04e8005058e15a4279831281e306f400683b327c605440068b9d061e027407d80bb01e2064c2a78aba81e3143c0788d9483270c042b783df0766163c44a88972a0a200455f8c490396585c09180a527f61ed4a41872500560d14a5e808b1e5608845ca82d5027a035c14940fb801a001416381612b960c3c04e83df0d7a03ec19440f18322109c07841918a2635a20a8c00d173a00145b040f99016264a074c0052731038e8da8e6c801b003400e40df82c2572a006c005061e027400685890642001c0e140b3a23e02ca006c3210b120544002830f013a070c1ef80df0602003407c87af01d21cac071850b0532094c1f784b7266603ea07cc30107be0ecc07c821504a64e4449f81eb02ca03b607682f881f30c041ef83b301760c0c199878b0e821d1ca5e8e29011600940fa8f2a81d31624187809d000a0c840e180df001a0c041ef83b30f5e5814a6c872b12a6038c32e93fb066a085412993910246073c718826905aa1cc48ee813d093e1a7c05280e91af20644291854f155e293c278852710fe0dbc41680f88323163cab9889706de2004416819301f2293a074d60501d204062a78a2281d3163c44a8897235e20043c08191144d003618083df076602ec16d8ef3001a0c1436081af141502ee13b80e908c602ec91040df86420014187809d0b12070c1d983df05fa16ac06f40fb83b204047148025083204e404395a281bf05443d7875112a603ec74d80df01c50b6e0a887af29b21cac32e802701f6038ca70832f073a04c413b802501da020c10b82db05a903eea6c865d004e254c1c880fb01d203b4083866e81bf037c36182190b510cce18083b30b150c568f294b685fb0c3c04e85ab05f90c16363874524750bf62c48151061e02743d7856305fa081c0c4842b1c52022a17ec5bf0b8214ea16dc41f1dd10456180811500560cb2162c3cf05890b4e71193aa84ab53cc44b41f3871a0cca0e5c3ad0a9e064a0d9c6390c7e06b20d7d4e103ea3a4a0abc391060a1d3c16941518ebe1d743d7400583720012078c519298e072c062c1310049001e1d994ee800b0074187809d242a007417e8007061e02740ab8151000a031405d8db9045627ec03a92b728fa047c08b94c4800b) (ReplayFast.packedGroup 6 0x2a6054803d01fe0f8404e40a9813a06e401e80ff0152027402f818701a62b5c45483690ffe46bc80080a71a79034e05a809d007a03fc05483d900be068411583410d3e186448186cd11fa1d8c4358369151a0fac1df850f06162a12054c09d0372027402f80b501520da401e80ff013a061c07940a980be00f456b80a8816b06d404e40a983ea2a4a04ec0a915fe02a404e8b13003a02a405a82c7020202a45a6836f016b02740548b13016a034c1d5801d1c42036432e850f0449034e05a80a906d20074710865d019242340de83d90ada2cc459283671d962cb41f384a5279102d600e80a9013a00f458b82c716a22b5c51381bd06d22cca054c0d3015202d40d8854f15ae22a44008373192106c60548a5f003a0b1c06980a9016a06f4064908d032202d40078369207a31d42528c6c83230da463840d3815200f400e80d304520b1c64a40d3807a02d40de836918f502a604e80a901a606442a6853107ae15bc00e82c70362116444b83c70b1d06c62a68531076215bc45481290ffe201c6d9825511e6050c28585130f4e0ca4680419181a602a404e8191003a06c4163854d0b7906c62a685310eca00740c281bd1c42036476e80a70cba4ad41708cb8832302a4069809d0a9a14c42b78191036229bc5358ffd083e129453341b1803a06140de80c91c42029c846865d04fa32e20c8c54d0a6200741d580d9058e2aa435083f91cde269c52340d9803a06140de80a706d234fa069c0a9013a034c06c800f003a00f40c88121858e337a06cc0d3013a003c00e803d0242007401e8185037a029c66f83691a85034e054809d01a615342d2818d003a00f40c88cdf01b206c42898cca832300741d8854d007a22a4094880704aa23cc28585130f4e00dc3ef8d6081a702a42a683d7013a169400e803d01a604861638aae81a7007401e8185037a388432e80d306d203ce0538d4281a7153401e8cc30bce33b2054c09d015203cc06986b7001e00740908191058e33720c8c54f075222a409487ff04aa46cc0b994da8243003c2b7801d173a1a1476582e9181e0efc14440d38322153c04e80d30242398466e8ceb083e3ff42528cc882431ffc40091af06e6509c6c840d3813a00740698cdb11521ffc8d7942705f503ce054803d024236ac007801d05d203ca090c54f013a00f40c8829d19e636641d4812904aa107c090429d803a034c079c03d1b2d02a6054801d01e6003c191801d0b120b62079c29d0152007407982b106470b1c55642b18eba00743ef8aaa81e7367c40788fd01e50a76054803d1579034e05383ff031203ba054c09d01a6061400e80c906ce06f4007829d014e02a214ec4250645034e158829d013a034c00e8565019206142b79347014e423432e836904fb336466284a5118d034e0de809d003a0da46cf8145236648b442786a11eb609f40698bf4853b06142b7801d053a029c00e8565019206f469e8d41268e4234069865d1a5212ec607429d8ade0a742984323a8323502158c1bd030a027400e803d05620c8c1b480a719bd03de06480f6864700f46a9946d1a850ac62b785a5053b367c0a2850f056108a605a803d15ae298a0b1c12904a900f6002803c819f3964654403d82c600f400780cf06c6336c97c8cae82c7033c0b18cbe807b0c8c067805f016a0a7400e809d07a22c441148b150a9a21cc42a886b007a125458643d1819e02d414e809d0452058c2c487b919d21adc00e83cb019e0b941b18a71019215947108db50cba173c6fc8cb0853b033c0b1809d197d033e0678229803a160c05f822901de0a7499240f7a4ae118c07b4229817e03bc1e840cf819e06d41f740cf87de08a420c83ef06d2033a213c65d1c41033e2a6801d02c6162469f8b2f0b4a033c63b441982c60f4a07bd4c7084e074a067c1850ebe160c71d91fd10521b2c3dc84ff019e03da202c53f026a1c0a1f7c369003a058c5478ad7092a34fa1f5ca892a6228620b1c163064716ac00e42fb95ae363a067c0cf12e106462a785a482c7058c282801c82c7058c04e81bd0322017c05a82fb064628542d2849514d50f1e2858513134a3312191c163037a0c8c1e3849519b50f1e2c484e910420acc44b432385f62c542d2849519b906460c883c702c606f424a8aaa832306441e38163279606e4454880711e62d9c32e812901fa1c4c1d5854d07d6222c1f784952aa60c8a1f7c129171a09542528b4d295a2ce21f5c54d16b6363c1f5851304a906461e381bd03222ab424a81628323058c0dc81290752153c1f782550322107c6ca43ef892a2d321e3c1b907de06f41e343ef95ae06f453081b90a1e15ac51283d70b4a051415889b487d706c46b240118022108474f43c78a9a0dbe56b83ee86bf18541ac43359002271a199c109094d0ba62b1875d2832117c21582e8862f03d418b430992ca070a16bc2c303850a4670c838884fb352c1b48cea83eb0da402f40fb8aba19a205bc6db0a51020606586910786475a007c01d0a1e03ec0fa8005016e0a442a6827d019206f40408b07028a39646fe85a5052632a41e380b501ae1aec00782d68103007413e8565019203ec0fa850f0ad60a442a6858f112e46dc44a91b3016e00141b195ff255654f458287130cba0fa486391f90916105c29e846101ee150c040879a84fb09f407d81f50a1e15ac148854d0b1e))) (q (ReplayFast.packedGroup 6 0x8960028b54842f00145a94213800a34aa107c0051a8908360028bf283eb001466741eb800a335a0f3c00519c507360028ce48397001460141b1800a30ea0d0c00515cd06460028c10830f001461c4163800a253a0acc0051725051e0028b8482830014567413f800a2f3209bc00514d904d60028ab2825f00145e7412b800a28c2093c0051795048600284aa8203001464140ff800a31ca07dc005193103de0028d9a81e700145ab40d9800a2d62069c0051afd033e0028da4819b00146d140bb800a327205bc005187902ce0028d62815f0f6c2ba892f11f2202c6ee81a70e62079a054c01908ce106a050c5eb26c102763b087630359025e1bf92c681032efc913405f89264b9a024c00516922d642b88afa807b1364427402191562364651401d812e028400e82f1086e458a00ec4432b91003e2bc8546800b001402f801d00420c5c010800f016d008604081b9004200f4040801d0092017c115869f058a157416386691972051c654403d810206e4024805f010200f4661803d003a0d8c07d8cb28103008400e804900be0274059856d01762c440408b15076202a473d8225094a142c4d28b088153197433280af15b5020605d80b3013a12cc010804900be00740408adb075a0ee42a78589161a051c4108b05112e20040e58195024602944a980f5015102ee25980210a9e02cc29880b78092336a059c09d00420074024803d19da2c5c05980b7112e208409040b78042012402f803d100246dc449820f16ce029475b8bfa816712cc010803d0092017c00e8cf301022fec1d683b90a9e162466f850f1042051472c8255112e0a4c65981231002035c0ca8953014a02a62b1875d08be1b249a3908d05a619e428f81cd0b6902760108049013a15b405980a916222c1c18d80b7058902ce0248021013a15b400e805f01522c445838b15079e02041628adb0d3e03d4175927705a2143c58640a98042153c00e80490d6e14c41638cb8813b00f466186b7162d0086024802114e1012602480a9013a02cc00e805f062e007428589a50522017a059c09d01520074024850b0a1e144c4d282c711520ea42a7803d1ac2356c1b4820d1a5206e459a409d813a0124287801d058e365204ec09d003a017c1dc83df01520ea456b88a90ffe0b1c00e89530ac61d7402f803d1b2e15b41618b4d01760d0c68840a9803a0124010850f0169027600e85630eba008402f858905ad012604e856d009202ca04ec09d01522b5c1b0801d007a0b1c68a40a98152008401e8a270e4e008401e809d09f902a605480b30ade060c02f82ad0a9e0ea412a858f0256049c44a889700060cd2059c09d00420d8453f40a9813a02a42a783a902c502a6010803d06c22a0a04ec09d0ada01240544003a366000a054c0b3015102be06591e68153008402f80a9015e056451140a9815200841b48a88815300742ae80a9013a017c01080cd0cd2008401e8411071903361b48ddf0a6102ee1ed875d07ca46cc8d795250f0a25d41c8839704f21cc41108f2b039a1a9a05ac2c7155502a605480b3837202740598021144502ce010805f286a0dac51a40a9803a158c02f8669015102be010939a815300849cc409d803a017c04e854f0aba22a440088970b1e0b1c00e803d0cd2581204ec03d00422af2024c54f1b8e163a010c03d01fe001402480210a1e06140538cda804306d405780b30152033c0108049000a027456d8b1103d62c5204ec02101520f3c0678049000a00f407f80b5013a15346758bd7109e0b1c8d995ff19b902d605980a9019e0084024800517ea04dc5fc40b38152033c01e80ff0192017c05d80490aca00140da853f0b9610146f480b3026a074c9f2865d042e02d416a854d0d3e2c549988cb08153033c0248005007a33cc2a680a9036a0332054c03d01fe159402f84050151033e01e80ff019206f402f80bb0b1224141b387eb025e244c3db8302819b0014024802100be00f45fd8cf3162e03341e695572ae60b9c05480d7027a544c5cc40b5804201240028db7112e46dc0a08b151cb232c2054c021000a00f44fb409d80420e841e7856d0092001402f813f24960bac5884021837a0124002803d01fe02a40de8049000a0084660854d007a330c2b680ff0192017c2c78895236646bc05a92b5044a19740da8fe9013a2c1a05ac1bd007a03fc2b281b5080a033c5834021837a0124002803d01fe0084054c50f0a2632e407b8cb48043001402f803d01fe0d9c0de80210b121edc05488b0815f00f407f805f01920c5c846829080930da40de80af0091027601b803d01fe061402f8bbf12e9012604e8049075600f407f8427044902ce1e091d6809300f407f8185009202cc05a800f009102d62128d40816700f407f8367009302cc024803d01fe0614053836119ed02ce0248021007a03fc0c2805f0b121edc05780a9014e3502054c0c901760cdc0c682ad0606387ca0b89050c02088438984db09a604d40e98055015102be01e80ff0a26555407b8d2c815345a480d8dbb20a6024c01a80b3042501261b08cfd06c2143c0028021007a03fc02f82ad0b121edc1e98e1f282e1fcc18183c500921c4c3008221017603245ee81d309a6136c02a901b21ee36ec8b480350bd2414204ec03d015d017e04e81b9016a00f407f80a9013a017c0c380a70322017c56b81f514a9) (q (ReplayFast.packedGroup 6 0xf9468142e79aae02cc0df8a99278e35a42aa814b1ad6072459c857503060844696875b100246dc2f090eb108e0ddca9e9227095e11d43138557076d099ea788cc684230704059414b8166084454c82670f3e052a133c211153202cc0e08d2d049a052e0a58d68849b0da44478cc6829702cc0f0814b1bad078660f82411156355a0a5c0b3038234b41268d6502960782126c0b30382267c3d18c7f049a18ac4058d9f1aba1fb497e424d9a5a0da466341e19a5a0f346ab88ab183e1d940c6866303c238541268bb505ca029463f839f0d5e50e2120c0b302960704696414b8166375c1088a99029635ac24a82111532052c6b583cd016635741b18369136a340c66391b306da0fa41208bb51ad20d744648c1e842306fc059414b83922ce41e680b30746099c6b48ecb058e084460f8d5d109e052c1fa8f5b1cda340c1738c7f1aca1d5c5da426783922ce413380b2868b14b476c432f837e2a6218ad2e908390afe24883bc849b35a44328a9883e31a0c0f8872d242108861d987b4843f1c043278739135908362aa83f9068107ee02182e883b30fb43a782be837309aca018260801b070400641b7813a3caa0cdc3b523d1045608a820c82b3061c33280f6801b00340ac812b82560dac0934159837208940cd9435019904fe8a386d3229104b62ad8042825705641b581e6822b07343328ce8801f156422f800e81db07341068137115607d2006c3e507660c040de8e790382010c0768123001a25f4129821f025a0b2408a871324ba16b4095824d0216022c93f89a90e5a4a0a096c00d12fa088409f902e801b04b41a883cf025a085410f80ed024607040218e79037a0ecc03783e50f160b2408a871324ba1c242d6812b0fba1ebc12683450216010437f800d036e06c407e8a4a822b087c180832d17de0452096c0ed0382010c0dc8e7906020ecc03783e5272204b40ec878b062a407c71891e5065a1ebc3c586ef0e9a09a42e181fa862b0f9431d41d9860206e4076813f025b185c3a594bd254103b60dc83b300de0f940ec80ed0c2e187c16a81090c220c52076c3b3060207641978709290604b41f28f2b07320f1c076950c862b0c043a5861f272209a418a41d987661ed4096897d205e087c11092091c8e0b2409fc301297a0ecc1e38301297a06e41f281d9254204e4505412b827e03f409543cf860252f41d983e503b22e5411083c72b96400a1e3c30107ca04b43da832f290648243928f2a878b24f44ae804f1c090ef62ab9318875b3e840b68f908327064c55d40018c1a00021d2c6371e210e563ad8759019d09b63458e7084730eec1528239054100c61d8826d0061083e229888e807b0e8c1fa803d041d0e3650d95ff15390c2e185836d17a10c2e1858baa86831a84a13922d25a6123447c40318aea1d6c0184329a1663f840b4907c86170db46a441e1874a0782184c20f17590aa62ad8324851f047c0af426d8aea38ba109c36d06ca33f2107c36d06c62e7a104c5f91cb507866ce838e83230f0c33d82a881ff03fc0c882e5061503fe16f82eb01fd07260dd81c907e200820e7c1b9004107260dc8212838f07bc76340318302198c01841b5808606c20cbc7a90c6904962f9832c81570eb40cb828e8007222c432850711d202ac0928002834716fc9d341658ab24e320adc15b20be05d47d1415b82de05ac7c940ad815a05ec0bc8f8882ab19cc57186651689053e0f08b40825b0e54015832a817f02fc0778e0680430ca41a0820f06d2079c0ad820f06d2079c194814f0682061c0968757061203ec09a818700860ba41078f5b00420acc428412d841e010c1748301030a49bc1de81b5044a04b49c5826d02ca055407d416586021aec10a8dc504a61fdc0b282d5039e520a0aac3e91eb6082416e884f05b224cc0d1412d860249bc02182e9041e03342dc80fb1eb6082442782d9038e04b41c6414f81ee083c1b481e706520d0402182e90f7205540ad8187029e08941e6828b174604d42a8832105b1056e02182e9060239741dd81e321121c4c3da84090269053e07b836903ce0bac4c3814f024605e40ad80fb04a63f1c8a2808d1009056e02182e9079608245d182d90aaa0e3409a4155841e0da40f3804306820c04194817502de05546e281c901f5055602182e901ee053c1128b69078a061c144815302b60f1a0a7c04305d203dc0aa814f078e061c3328507036a04d21e3c04305d20744844839f02690f1602182e90ae60f345b48db3030e422409a43ab80861ee21c6c3bd17b9008616c820f026a00840c341c9841e1ee470980f68353198c283411186720432018c3b11d56141c43288e9006246cc0e481a7022206a21c0c6df1d921b6c371919c842f03cc13c82171d56095219ec381269901960658689091d000619e87010bba1cf400088e126be394a002c00500c9075e00281d6808700140214373800a34321b7c00515610d9e0029548868700146134341800a409219ac00527850ca60029296864700149ee431b800a25aa18bc00513fd0c2e0028be28607001457d42fb800a326a178c00513f10ba60028da085c300146be42d9800a35ea16bc00513c50b460028514858b001463142c3800a29f2158c0051a0d0a760028d188527001468d4289800a362a13ec0051b1909e60028a1e84ab001459f422b800a2c72114c005161d) (ReplayFast.packedGroup 6 0x77c086844708ca007c0cc92a90af216140e1401f8c4201dc23281f90b9a04340568e43003e174c6df849d0dee15e414387b2803f07240af801f01aa06fc07f80f6813300ac0288c1d0102027c2fe862103be043422380770d5238a424281910132125c24140bd8056014460e8081013e17f431081df021a01641558447035a02f47088e9b26b64a441a7815d015902f625b802b052a0d2414d8543186e136c05640998236047c0564059813e00ac0288c1d0102111c02c85fd0c42077c03b8215017a066c04c82c9059a047204cc5fd00a200ac60e8081013e02f40cd8059042a18840ef807703920434240829f083e026406f80c08133307431081df021a072410a844700ee039c06a95cb013205f48c3819d8af2070a0cdcc1d0c42077c242810c823b04340ae8051023a02b20aec0510bfa00ac18f819903fe04ec14d881c817b00ac2fe8051183a027c31081df021a057401585fd00a21aa460e808100b2027c10a819b059a0b24223862103be01dc056831f03fe0a6c40e80bd0275057601585fd00a21aa460e808100b2027c10a819b092e05740ce84830a020ff20cec02b00a230742fe809f0c42077c086415d805617f402886a9183a020402c809f042a066c16682c90c42077c03b811d80560724086811d02ba0e7400f829b0339066e2238c1d0c42077c03b86f7027e03dc2ab85790b4606fc0e4810d038205f400f819101aa502401e87b0832304fc0c8417d804a057404d92a9015904fe1c08ec9036604fa0bbc5010a0611ea04fc02b00a230740cd817d0056014460e8081088e17f431081df015a00ac0288c1d033605dc60e8077004a395404f84b52601066e07a802b0bfa014460e862103be020422384d70aae13542b0852d015a0aac0288c1d0c4217f40d5834703724a440e18711177606b40cd81fe83730b2c1a682aa83673b2436b86dd2299064637b8e4901ed05f62648338815b09c40564177823e0ce202fc59d00bd05c624d86fa82db184c09cc05f085d021e0438083004904660f091c50e85025e3908ee080c7018c0bd95b280a7570c029816d02ee3e72029d07320b605c47c6401d803a116c00b403d807a030c04b81e503220a9404380430af204b41e1813900a605f43bc81190b42137422d84b7036505f609680430ede134c2d14139807a105408cc03d012e07940618043010e0a9434693c70371025e021803d018607043a181ef0272083a042c4a1002d00f61578421008615e40be8951025a168c08c8085021a0abc04680b9007a4f1c1e180970efa1a3412384dc812f1dc41e1875d0ede0a9404b83270bf64ed43918ef8848f091c03584bf00490abe021857902fa04b42d18119010a043401e81c1017206fc15784dd09be1dbc395889d054a025c5c788b10d3a0d4a157c4b91ba505f6021812d078616848f987790cf61a3428b888f139a130c269872109d6010c08c80850b42142c0868579038202e40df806b26c61884012879305aa0b6c09e82d300864f1c76581c102320214105810d00f20abc094817d0ff21fec43e88011cc21484291855309de35ca16dd38111610b4e16a81db14bd091e16d86c301c9021612381190ee204b43ae8084855f315465f84ad19e109c60b5817302de3e3a105cce906d23522104c2ef2ac904661058043025a0f0c08c91f3007a02e408585a10412108c15780248417010c09683c3023247cc72d803d0af202e43ae810b041210842118b7b004a046c38585468413010c9e3812d002e0b4c19282708233042c104804302321a3401e80b9278e0b4c21180250236082a169c017046a09c2104c119008615e409683c30411046633d803d00860f0c08c810b1316273430982a19c4a005a08cc75d025a010c9e38579007a1a343cf876f023109c62d0801c846b184c32141198cba009c27282350a7a091c08c423589721392105c0430af21974013875d025a151c3b785a11ec108266f685a28233255416d403d85ce1d740218ecb0d1a04b49e383c3041214744a8898b0ede0464083820b007a045c03a81d084171384af182d305b500f61e180431d9608240e080b9007a108c11a8742807b0f0c0218ecb04120b9c08c829f007a11241354119807a0b9c32e8027025a1d740868247010b12e419c40639fa205cc7ce403d85ce0f0c0218ecb0412262c3b7851d12a206ec0e080b9037e4f1c0968085011a018c22b810b0972138409881170232541c150838b04e2082c78e8bad15a62f545e88a3517123d74172803c85cf010c2bc83c31d96082472d87210bf210840d6837508463752104d24f0412107200ac013002a26e2133c1cf0385093673c836e848315242aa8553190a0b82118c0a703e9084e3408231013a546a108c29d06c2079a0f0c213061101fe03f8016839306ec0e7414b89823aa2059c1bd0041005e05982111a5a005c60f82411aae052c6b28133065d052e059814b1ad21ea4108824d1a59052e059832f03c2005e0a58d6b03922ce42ba82111a5a02cc0df8a990746005c63f884d1aca4f1c6b48429016606fc54c814b1ad6072459c8575042234b41d1801718fe21346b293c71ad21554b088d57100246dc173889308da54f200bc2111a5a099c07a8d69002e393a133c14b1ad6072459c80b3037e2a641a888cb0776099a1a8c8f9101650946ee8c2329b61a7c06b833f2416)))) (q (q (ReplayFast.packedGroup 6 0x124456440299fae06748bb40178bde17ac2f6863d0c7e00e40d88d81002e03dc2378029033d00269b18008805300a407b4017807218f407b85ef0bda005c014c95d0fd1005e31f863d0bda17ac2f785f10072081400b80f70052017c87885a12285017e07b815d037600dc117824721c2410478385e305720ad4143910d09220ef470c40298c7e18f42f685eb0bde00e40d88d81040a05740148107203100a631f8e5f007218f40d88d8101ee00dc2f785eb020e00a402f42059f9e03dc2d08fcb02aa25746c741bba262168489541b18bd617bc31e803902ca03da0cfc08103023f942d08fdc807317bc2f5938f007218fc04282d9033e19943708c2b037e3bdc55080a5037615541d88b43036234d491495c4836318fc04281c105b1067e31f808505b200e42f785eb033e30ac0df8ef707362a820cfc08505b2070404282d91a6a0bac897808122a216848a040398c7e02140cf803900860b8201cc1c10071067e2f785eb271d00e631f80850be217bc2f580390086073c6a782e101e6123c8638205271a0f340528135036215244ed8bd6807318fc04285ef0bd617b40b281c9053e34d40b281bf0af2361401e937d1cb61e7c11385a105360e0c0cf83f50072504c42780870fd212f414a429f8bd617bc0b2863f010a34d41758c2b007a361214dc5a1021600e214cd1af05f905a60a78168852b361c7068b4282d341e40b490aa85273c8c0a78f3e845b3fc423990b0840f36d41034193844e0fd442891b703260a4ca7d822d1b010a4e13c8c3e850f3f7c8ba814f03024654982916684fb0f2c7ac8a1311562b6213dc36d15a509e66158e1b188909c61d1959884af352460a86671a69091e0c0815d22c900b6051802d00763f22116cc2b1b0a088c550422b888e134418a842e844f0e8c1d08a4a841f45cc2ff90a4839740e481b8081207500e601c912b226606047e141b39cf2070a0bfc17f01ed06ae1dd848682ff0d0c34c80ff22a10416082816b839e0892082c16b0286073c082804302f60dcc283865d0cc6199415881cb01960e1c3b8840a82f703cc0a1829282db0e6c1cf41058586050c13c40dda5b20d5203ec26f05be230a02bd047032240fa01fd009202206448074039807205740408fbe80733f040ce9128806b00f4769402f806a3eac017817b21a100d601c844b2182433402b80a3007200bc868803508e200fc03e405789d20cca01fc887035500e6051802f21a225247488081029243342d790d2805f0414866816d089e3eac017803921a6176c01f80dd115900fe01f817f0072434c08290cd0bb6028c0b6849b1fda435c30181b2807f05fc08290cd02da113c7d5802f0072434c2ed80a3204600fc02b40dda3e203720bfc16d089e3eac01c825721a504160b68455020a3eaa0b6c03921a605b47d5814f014505b601c90d31d22028c0be90cd099e01149b1806b21b2023c86d8701045e098c3028e190c4238ac274811d210a17d419f90d50e7a1b7443d817e820b13440ba90648073028c8789085089a083c87890850c2611343f4936309d2436c01c800b0c964364117825d0e0242fc19d860d10c6018201cc7e90072252474881050b3a2daa082ce9100722524035844d020a05b42cd90dc820b435c9b190db00721fa487890852046041412e90bf05aa0cec1ac934a820b168479040398c2643c422689491d2208ac01c9023020a1fa42d7806b09ea091c1139373045a1262123c2470146113407b808505b1091e08287e912923a442054105814643c4842844d041d00e605190f1210a1134107844d1cbe3a444a4840b12923a442d790cd0456436c226849b21ae182403880a30c2604149678649269243642ea85eb20ca1c0486a80390c9e11bc16b8298820b252474885af219a08ac86d80a321e2421412e833b06b20ac423881051fed08b686b90db210a035c93b822d04ba0cec1ac90bf05aa0b04162422d81ae028c7d58181219a0fcc025810c8457113427c851e844f1bbc86e420f9f5606040b490cd09a241920ffc19b171107e6315880a809f007402780ac83df08ac1b2814083cb0cd409341e1816e22ac06941a198520c6c05b83410341036613e80d91b3e02ea0efc045062906e61dd82a6836710c431741ab8862101a03ec43105a1005e03e8016833b10ec00b419b8c52005a0ccc43d002d064621c8016830310dc00b417d886a005a03dc07b002d0576220801682ab144400b4153888a005a0a7c443002d052621f80168023160c00840018466000209bc6ef15f9047e1d9832a823b02740ef40978abe025a050c6eb0141046e491804281cf04b4af040df809e10742648b9081b7060c16740c18302036a05ec36d1779027e5a68d8f1a7e30c46cb8675155630c40998d728137006c11340998c1a0382040c433002d01de1d887590292222a02cc059044a03342ba829d05ea079a02cc2c306c204da028c155029d007e02885fd005601dc3108c1d0102077c223809f00b20aac08680bd003e0a541a480c70536074461b8307015a0d5cabb822d038615e423292a8803f026405e802b00a2307404f85fd0c42077c08680590556384400f81bd1c8e09ec06a401f80b238442fe8051013202f404f802b183a02043548c1d0c42077c08682ab00ee007c25a8a9501be0094060809b033a4aec0e140df82a6572a00fcc1d0c42) (q (ReplayFast.packedGroup 6 0x2c2039c1e5005a0084101812a80db192c0008642800b0014016806d0002023411a406d805a0014228864a800b0014010402b805a03dc0e78043005603ca026d4db2aa6034a023c02d01ee073c0a08163028e0834097402f805a03dc0e7804301e605ec015c0cf0e2a0bea002c1bd005a00141ef83e307ee07ec026826103aa00ac9fe836e805704d401680f7039e068407d4005805e06f409a802d01ee073c0218127000209840158005001a01b4a96804703c60ecc0f48eff12fa4e440d991dd266617143c680c108d23d3c2328397093a041ca4481f7260a113424782091c8601cc1a18713016e1b6c07e81751fa9030632e8655004e4e2a023c005005e049c036952d000203041da80470f821c3c13a834b0cba009c8f4404781820ed4002802d037a00bc0938261005600041a980e30722011c06d40c1800a00bc093826100da0004016943301ce030407180db889a02b2060c1cf1e624792036c02d00861ebc1264005805a010c00287af07f60ecc1b740058422010c17481bd005e049c13081e303aa04d41d98001005a03dc0c381591852009c28380fb0246055c03680052b0e06da017c02d008608bc11f802f07ee1ebc2f8926d265a15fc19a802d039e080c1ac91e503f902de01680f7008606d416f82fa800b00340e78639060a147c1b9800502c242b2036c02d0086068c4e281d8805f01b405b802e80db094403640b78466092c7d940a78c5a22bc4388120805b054c066802d02d5016644f865d02d900b6010802d014e07ec0e7818d00b20c3c178829d25ea050c405880f245a46dc47e88a316ce087c6ee40ab8d4a1a8c46a40a780860ba401080a7037a04d41d98301039e376409b8021014e0c041d981bd026a054c6ec880b001a036c0e781e1058e0362053c04305d2008405581bd026a02dc32e8027039e2d9c47491b3018203b41148f49014e07aa076c0b70cba00840de892b026903060a980cc815702dc32e802102a6036c05580b3026a073c021800d01f60c8c058c18f01d902ae0da802d008607341d3800d01f609bc0e780f305c2033c0588553025206541be80aa816f054c0e780430042003407d832307ba036c059813503ce059405b818f01e60c5c0da80c105c1063e16c81af030d02de0e783230086033c05b81af01a505960a980cd039e0894059813503ce0ea41638129276202940c787ff23663d2414440db81b6054e9e5802081b7073c06d83710386036c1b88135039e07ec31580cd026f0dec11240db839e010c010800d01f60c8c1ca80cd2c2206f40e78225001a03ec09a824103ce0f741d48e610ffe46cc8d78c23284a0af406d410f88be15f410940f9a1ca004c94d404d847e049a023c81d02760134023833c81cf0984134804d286502d62ad87a90b4502563d18095236603e44278873079102561e695ff012a088c5b4813d0286039a04ad5ff0eca30c405a86cb105216ac20f8699012a04fa05ac3cd0eca2f941728873016a064a07cc80b2366213c736838f06d23dd45258bf716ea0c04a0e8dd881cf29fc0f68aaa816b214411d80b481c702541af8642812b192c00091dc80fb01f404a8f2702a6372204ac15d0292374203ec2931b9900c61ed803080c30f3407181a6805b06f409a4029805202040c89134805344a40a4912c802f0afc95b40098dee04fc07b40018c7a17b42f585f1002e000400480290bde0594016937d0146462475e828300c2227c1058cef0cc6334a030cc2b03623112016d37d1da23ac48c48ebd021d00a62f880010bda18f40108ed106dd002600080172279000600085a10c7e17b42f78017000216fc4ae87e92bee018a000c0010c7a0eac00481bd026a010c00b85f10bde17ac2f6863d01464e340148343230a0c6411381e6805306f42f785ed0059002631e83ab005206f409a8001002e17c42f785eb0bda03e4004802d9dee1d54061810b09c61a740314009814603dc117802d226e00241408186805b010c9c78342801345748c2871b030e01f407d40018c7a0eac2f88017014618f407b80290bde17ac2f6822f0002002412e802d22be44ec88c82870daa204c8c588570f16463c03090f1214d00b6004800100521e842f88017014618f407b85eb0bda18fc0168331063204540e683b50546198c28f8397046100b62f785eb0c7a13349c6834302163bda004c5f1002e17bc01685ed00123f5c878816f214d00262f88017014608bc04a881b244a17c400b80a30632000401487a10c7a03dc2c1863f006e17bc2f585d505d2198c102819f0eaa3c040fa8ea91c7500062f880170146142c2f585ed0c7e16fc8c280011faa05bc107400184ba44548778001001100a614f81c10052005c2f885ef0bd617b431e87b10eca08bc051915d0e364612014c63d005216842f685eb053500a614f863d052a17ac2f7829f02ca005c01485ed0c7a18fc0738e5b05521eb41c188b1057604dc153815504ae25744d942a7861a44ca14fc5eb0bda18f414dc7af0f6e0ee4a6b40298c7a03dc2f585ed005233a4073829583821ec2014c63f0c7a17b42f585ef0be2005c14a80f70146059418c8d8122be11d4014810b20290a562d080f6850f00ec262809522760a0c8c2424786fe468a113c0430be217b419881230a0e0ba2102c63d0377056417441b18cc630fa0cfc03b0819017e27b93168073) (ReplayFast.packedGroup 6 0x39400a80170ded039602c804d008503368cb916902fa45e2060c01d021643b205dc613026a030406380bb01fa005437785ed006e12d403b8009009a10ac22e81ad0e4a1c242848413022e022ca7b8110818304d4004804d0c2643943f48e5f00b2030406680190026275c37780d5093a03947b080f30bda4cf404d8e9b0ea504d6309806c825f002c05d412b9efe3ebc1468fda824f47946178d3d05ba008a092c185070a0e5c37f82a32c1d01e603c8f09029e0ca2015c0c71c3210bc95b90e5016e00ac09f82d503b6327a082c07105f20ce207dc98501f500be0388138802b04145db806b024a005432e8027005e00d40038037096a03f4a5080c500120774a8f4105802a041401a8007006e049a092c015020a00d40038037024a049e03e801d2636131c0884125802a1dbc0178035000e197401b806b176e10bc95b814d004e031408480e4818b151ca5080f308ce031200ac105000e00542df85f5003a01ac05d842e823f11c401940dd807e45c4899904505fe4442027cd4f182a2a3c4558d34802b041401a8007023e1bb406e8125003a493c00a804e824b2edc08480e509b9047e0828007022a007492780dd002600ac217411580d60424015842f022a00f434b85cd1dc5045634993610ca5041630986f100d9040e016848f09121bc429b804282031b8c370919281ff00b40c591d281fb12d407940cf819e187408e401f84d2007c13540b5805244fa001c0b50005025604a800281f708ac0014017802e000a07bc1df000503ce968800281db065c001409f813e000a00ac0150005039e1a2800281c70c5400140dd878a000a06dc3bd0005003e007800281b3399c00140af815e000a069c9830005033e46f8002819b24e400140cb9c16000a064c9970005031e41380028187262c00140c1a67e000a05dc95d000502e64a88002816f392400140b38f06000a058ce45000501de2bb800280e71474001406f8a36000a02cc579000501362ab800280931e8c00140478af6000a021c5a3000500d62cf8002805f1664001402d8ab2000a015c035048500862cb8002802300dc078400d8382000a004c1bf0005001e2d08002800b145c001c007000600b407b81cf016604d4010800d01f6001411283d703f600240f58d9f101646dc75582b305b100260fd855518420a22002c0b3026a000c002812903cd001605982c70086000c09a8009039a00142834009826a00b407b804305b2154c730880711e63aac174400780060842002c02d01ee198c16382d88007000c1b88267001200b40218259037a0024003802f000a04d402c8007005a03dc0e780431016203c8db88fd1d56085c080942701a500160048007005e06f409a8003005a03dc082801102da011c00282ab00de536c05d81d700e5004602c8003005a03dc0e7865d0cc6013412a40058012001c001813d000a06f401581350c5623e4405804900ee01640088003077600b40218301141606aca7381c6809300b407b81cf0092536c06c4077800604f4003802b0c56202c03794db019900160088003077600140f18e9525b2021a037c1cf03dd002603781e500ee01bc1f181cf000e001473c80b11de64794004830100b2000c1dd802d0086197406080270d26040c09240b18f221e2c251407780de001c0f28ae1172901ce171909480df004400183bb000a01ba02cc01100060eec002805900df078c74a808725b2572a02cc0590642099a02cc1e50006032c3b880070776001401680f7008639e418083dd0f5e47a42c184a30f161714347813e802302e40014007800601bc0104003802200b402187af0006073c05981c3000e0dba008c003000a00b402186cb0b561a640044003805a03dc0e78043030e01cc09a801106060bec001866510ca22ac05d80a5052e0402008c1cf00e60d9c09a8059030e010c17482250162048c094801103cd01ce0de8059805a03dc02180ff00b1000e1d7802d01ee19940c1800280b30eac133817f01921594002802d229603dc0218e21243644f494c86d722a5004601680f707ae01dc61482f703aa047a002c00500220842002c02100e606f4002813503f60e7c02c80a51761001605b81bd026a001409180b0800b0014039825b039e00441d980dd04ba18540168331015a146400540b7800a01cc12d81cf00220ecc06e825d06e602dc29c80c320b205d47cc40c3800a01cc12e802d01ee010c36d86e102b626247d2817520c102de09181bd026a02c6016804305d206ec2834011800a01cc12d804300220c0401081bd0766088409a832d02461c4c07e82e88023073c00881c300e6001410a8011005a03dc05880ff04ba02dc7e3804302fe086c30a8001013a073c0b78175213241b40b392a0816f004401683aa816301cc002821b04b600b402180b10782031c4af89e104e6074c5ee40b184ce004603980050436185401680f7008606f409a806d03f602c41da8b7b1fea1ebc05b85070022198c16c40b7816200b403981bd039e010c1128005042a03ec12d813503f643ac40580b907ae0ed47fa87af04362dec30a806d024600444f089b50252030c0e881eb14164fa2058c1fb00e6001410a804301f600b430a806d037a04d40e7822507ae02c428c80b7025204540f591db16cd02de01680f70a0e19940c340b181f600b4002861500da0f5c09a8043134a))) (q (ReplayFast.packedGroup 6 0x1160398005007e001c012c06b0049010637e865d004e36fc37d804d02e21d0c24892b70c32043400c801301aa1a0c21689431d3500fe003800d00e600fc0208d49008a066c5d6404580e600fc003864b23010106006830b001a00dc325913d1e76460417682eb05ca07fc08c8b74807f01cc006830b010a02f469a4011804200340208073006e13040088483007e1d0a020c393070a4fac3a1403f89a2133c07482ef037100ce37e86fb0cba009c1bc40258fd24adc37d402380d62dac95b401b80964a6c0a58482801f003c9c7401780d6011407d400f8982003a00acd511e922cba001c017002a042400189df016d000e00a8003008a005c20e85bf06b5005e00a8003002e0b1c70e40178006005400b82c701ed005e00b8003002a011425a806b0392023c01b801b244e098a00dc07700d60c74022841701fe033c505920c802f000c00a804500d2023c00d8215039200cc9068219063a2e3c08e85f526864ecc006810b0fb60a9401b8025002e04c409f80231b020a14189814902e608b2019c003002a01a400d831d01ee00b40858037040d008e09f86f704ed006e001801500d20c7400d80f7006e2efa00dc01500060114034808f063a01dc00682ab043a047401b85f5002e02a409f86f7004a04c4105401580060054086800900964c6c02c803700361f7c215922701c64a6c20e841b0152124406a82472416008c1358ae08047000c00a810d0096006c02c80370fbe038c215841d0152009420d84912636489c098929b027e1bdc674800d04ca3eec7fc401b80060054086804b004610742df95f7015a005408680230012000c025841d0b7e10bcb07801b253601f470c922704ca016401b931b001a4aa409d84911d7204fc37b803302aa40cc0d28b86806709945e18d3d049e323a011ce1900060054086804d00b2010c01b81c9016e00cc044896d00060054086847d08d6016401b931b00fa4aa40298023007e04040b481211f0a3ee47ed886d10ae389a01fc14902ba0eb201ac1c9001a2cba019c1890972120a00ac49301ea03ac02c810700e2022c24d803303920034001804d008600dc2a392a901b648dc25c8e5f01de009400a84e702aa04fc37b8127191d00ce01a8fc31b9e37347e881070006126c0388fdf0db600cc70c8e5f1f7203ac15b812b244e48ac01dc4b9001d00ce01a8dcf1b9a00ca01ac071039200d40a7803b007e397c0af8f41009a12e4082403f820e01c40458003092600fc2f78e0301b500fe249810700e2022c7a080da807700d408380710116000c01d804d096a263a01dc0711cbe10bc0b485bf00b2037a01ac07f00f6041c038808b0936000c7929133201e45d401a911100b600ec7b58052807745cc792810700e2022c001803b018e05dc00a403b809a01c40e4828f020900d67928e190067124c06d400b8dde0392001c0330016000c02e810b02123fac0e59041208a11c48768d810dc2414c00a904e806700cc01a803a806700cc00580030102057401a8f830c2604bc72f4035807e00ce005801d006600d404081490212410a01ac033003a002c0848056806700740058945003a002c084904d02fa4102005c00b008203340208033001602d40018091006a486c00a810100c50246085805c80c740646c04033808200cc005913300ba080406b9171047a042c06e405d803a010600181348053262405b400b801600ec040815d0006007401481731f3500ee001801d00c600a6309812f2bed002e01d86130052002c01dc029007605e40514029807600cc020803f005201ac047822f00ba207c08b80250122024c0c8809922fd024e020806b022e0094048808f045e00cc8ad860701c1017601d805d02e6426a02ec03b007e06440b990a2807700ec01fc003022900ee01d8041029202040198f0d1e1601ac047822f021640340498daf002e45aa01dc149010202cc309800b8006002c2714033800600cc01d803f00ba02040a48115221d0176001803f2216064408a9112807f00fc885819d1f6d00fe040815d1f6900ee001803b007e0524040800300ba02cc30a825d2a02191a059c17920e10176034804101663c3478581731c32016484e8009017500fe01f806900ba386402c800902f2028c0208173183a010406081911e5202ec85140c180823c0c84d80bb8a021a7402680c4814741bc0c8907480bb000c05d403f800600ee07e801c8067000c06091111c32188406486211c32000c0978b8f1c323c8c792803b21421404007810b014644cc8b8824922b217a401f82f30066406400a80cc8077028c8999171049245642f4803b038a01740858311007e4994049881310361f149a79336818303040be81810206047c88e80b5171e43cc12281110216405a08fc0030182060408181158c2604bc3f441118bd20a0408f4103800600747dc80fd8c4204bc70c40c18006443470c862101820326097801c8183188470c912b00062e3c87080c122c61b8c06482ab021643b48058d81051a406415c8015022a459c3f6929e819344ac8b186e3171e4384156828d11710306001812e8177185412e80b30c8e0104a8040b380d24d5a001c0bb018200b4081800300ee02cc378938c80cb043c9c7400380ca03240838e1900b202c49c780b70712000c2f240bb8176030205ac0b502fa44aa060c01d00d60304085808b006e) (q (ReplayFast.packedGroup 6 0x1c00780010006010c00e8017001a00240e48d351396354469f855307b605146108f4900ae48b465f880b101e00f41dd91b711fa353c46588a316ce377463b85df0e0202aa007c00d00122a3a001c009001e000c0068a8e801f003c001801d002e0024009801115422aac70d88092bfd0046006801100261d943d880c68027000c004800f003a004c7368a4b007a2aea009c007003a213c8d995ff000600245554011800600240118abb000e003c001801700120724008884f10a246cc8db8e1b071900460018009001e007473688731496501c52f400f8006002455b4003801e000c0068d48801f000c00b800d001207240008d35001e013c60a95831bee1ffc63b91b301a6005420f809e801f005c00680031a6a0074000803d1a9e0ec4760803111d235448d9940718ee367c20f8d3e8007000c003c41f0001000e001800700260e8c00687b1007a00741b6836906c6003c00c8ffa801f00f400680090392027a003c0470042006c19b801300461d7c00e801706d2003c00395ff101646cc8db884f04f209c417280110c56386c669400f86da007400489b3178a003c6ca401b8026008c00e800d06c622c400d8a05000a3442011c04b0001008606580008027005c6c080130e2e048c1b48ce9001a008c23c4013803a0da467480210ffe20048d988512bfe09c46c7800d000201bc6d48479061602e40094023809222cc18540218efe00340008023187e00f40104023802e360400e800d1c9a23643ff8c9f08f20a64185401d83920024511800100e600740e4805b007a00d400b8b4316b604cc575401d800201cc00681c900b60074010c7b1018500760e4800100e6016c5ad81c9006a005c00e8021168a04cc576402183920004039805b002e00740288035001215545b3886511e602943eb836d10e60114046810d01ea005c00481c904fa2e8c56c401d8392005c5a181c9003a048c0d48b60803b07245b081c9000201cc02d80350cc63aac432850711e6029409487d706da0d8c439801d158a2c143578af0803b005c0e48239280e078c561401b86c6003400481c91a4622ec020828b14fd00660e482eb05ca2bac5ba8c4717ee301c2dc8be4802f006400b800100e6103c04b842104d900460088d228033000400c810b21190066000840f00e600a400e4017877e0002009cda711921d24129885a8023328c2dd8cee801f232404a400b97aa0db46a840078ae60514030400583f257fa001c0c30003000c0078003000e00040018007000a0a82000d0f10001001600180110016489c0018005002609940038e2b0001004e001800f800e003a005c013006e002a009c0210005002e00184c1001600b40038105005601d4000400b800a000c0038032800b4c142f78003002218dc04e80050982008400586f102a2072494d91e50001002e0018007260a000c00286f9001617bc010800f002218dc04e84c100760434241800301a20002007c01700060724007801301ce112c0794017889e000403384fb004a04240154013818e38c2007c0c3000300040848001018e01ac012802a8003000c0008623001e3f640be8fcf0026489c06380111c320992009cfd902fa3f3c6f28012801f188c0074013806e017c4cd400f8332053c00b91608003003c7f08613001e37947f08003006e01b4367801b00be031c00890e51cbe38641178019002601547c38fbd000212447f3860b1f8e16c445f8f8104fe002406a40018022000402683d50046151a00dc003001e3f840368de5006e006c02f8026803700b4309801b00be00bc992400f82de003a013c613005a4e3c22f86eb021e0f52011c4b70ba5006e02f8135005a1bac00d9346802f134403c400fa152005c0118039004e427c7448e8b0c2616bc7d3815d215e223401f86eb001d00fe0118613004e427c01c8e8b1d1216bc7d3815d215e017c44680f10df1008e01c802d08d6009c84f8e891d1642cc0a781491f4e42bc267936300a6008c85d90bd045e42e42ec86090dae029a01cc0730161009e01f8017005a009c2018e8903023e9c309803900ca01b201fc027089a00fa013c0c3004d00fe85780c30101005e07280c3002e3e9c0a781812166427c06380f8802f030c00b909f004e00fc5e4909300b2042c7f940598bd211c4090886f23e2067a01fd09900b21b3c37086db216e42e4050860f025a00fc0364057965e051402b401f803e007202dc05b01da2d8202dc0091446000c0068b2f134a2d0c4558aeb06d22c4c1b18b21119209ea02bd5831aa21004597405380d64daa025c0730171002e025800b00e61bbc004805321ca1fa404d81f280a7012c00595cb00a6002c00880730012386424d90e527fa3de2029c60f0022000404e80210106097c0858109010e022c0898a430662488439286570749012e878800a809319dc6c04045941e2b5456588ab1581010e0248047019501067ba8c14807f01cc0214029a71e43b406c8107005100e603592b7021202da013d0a902fa42ca008c039002200e48768039002200e4026938d00e6041c0038005004200e401f8033005601d401b810b0cba11fc0138ac91e120ca403c817d1f9d00fe3258291017e4c9411b938e807703bc0c4803a80730114039800d000e00140108009007e010472f861321ca043432480132c1e17ac2f883870df2049401c81f10e85) (ReplayFast.packedGroup 1 0x100e6001c0018043003a005c006800906da0da40078a35017a2e5c005811b17a602bc4558bc5000a2dd2007c00300020234320801e800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40189 : (runProg 6 (evenMask 217) (s40189,get4 s40189 0) p40189).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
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
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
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
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h28 h60 h64 h72 h76 h80 h88 h99 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s40189 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3452,(R Z6958 u64 64),(R u1 Z3 1)⟩,⟨Z936,(R (R Z4711 u60 60) u124 124),Z936,Z936⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5448,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2575,(R Z6072 u104 104),Z2575,Z2575⟩⟩,⟨⟨(R Z164 u8 8),Z3719,(R Z7291 u64 64),(R Z164 u8 8)⟩,⟨Z1107,Z5136,Z1107,Z1107⟩,⟨Z1967,Z5553,Z1967,Z1967⟩,⟨Z2772,Z6278,Z2772,Z2772⟩⟩,⟨⟨(R u103 Z345 103),Z4123,(R (R Z7570 u88 88) u104 104),(R u103 Z345 103)⟩,⟨(R u93 Z1281 93),Z5233,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u99 Z2230 99),Z5666,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u49 Z2895 49),(R Z6538 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4382,(R (R Z7807 u64 64) u104 104),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1485 93),Z5331,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2421 109),(R (R Z5811 u60 60) u124 124),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3232 u64 64),(R Z6730 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3500,Z7082,(R u65 Z29 65)⟩,⟨Z980,Z5069,Z980,Z980⟩,⟨(R u103 (R u99 Z1797 99) 103),Z5471,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z6120,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3764,(R Z7370 u104 104),(R u65 Z239 65)⟩,⟨(R Z1142 u88 88),(R (R Z5162 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2042,Z5583,Z2042,Z2042⟩,⟨Z2796,Z6378,Z2796,Z2796⟩⟩,⟨⟨Z455,(R (R Z4178 u60 60) u124 124),Z7615,Z455⟩,⟨Z1342,(R (R Z5255 u60 60) u124 124),Z1342,Z1342⟩,⟨(R u45 Z2297 45),Z5704,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u106 Z2978 106),(R Z6568 u64 64),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z724,(R (R Z4457 u60 60) u124 124),Z7844,Z724⟩,⟨(R u29 Z1502 29),Z5361,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u80 Z2480 80),(R (R Z5866 u60 60) u124 124),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3294,Z6773,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3559,Z7130,(R u65 Z63 65)⟩,⟨(R u28 Z998 28),Z5091,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1836,Z5504,Z1836,Z1836⟩,⟨Z2673,(R Z6166 u64 64),Z2673,Z2673⟩⟩,⟨⟨(R u72 Z284 72),Z3821,Z7491,(R u72 Z284 72)⟩,⟨Z1167,Z5193,Z1167,Z1167⟩,⟨(R u106 Z2164 106),Z5606,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2828,Z6422,Z2828,Z2828⟩⟩,⟨⟨(R u12 Z517 12),Z4254,(R Z7668 u88 88),(R u12 Z517 12)⟩,⟨Z1375,Z5281,Z1375,Z1375⟩,⟨(R u109 Z2324 109),Z5741,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3038,Z6632,Z3038,Z3038⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4519,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1534 93),Z5403,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2507 113),(R Z5982 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3320,(R (R Z6821 u88 88) u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3637,Z7184,(R u1 Z102 1)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5113,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u109 Z1905 109),Z5526,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2743,Z6214,Z2743,Z2743⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3857,Z7524,(R (R Z323 u8 8) u39 39)⟩,⟨Z1206,Z5212,Z1206,Z1206⟩,⟨(R u106 Z2185 106),Z5643,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2856,(R (R Z6462 u88 88) u104 104),Z2856,Z2856⟩⟩,⟨⟨(R Z561 u76 76),Z4330,(R (R Z7747 u64 64) u104 104),(R Z561 u76 76)⟩,⟨(R u28 (R u12 Z1416 12) 28),(R (R Z5310 u60 60) u124 124),(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z5778,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6670 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z908,Z4599,Z908,Z908⟩,⟨(R u93 Z1582 93),Z5425,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2528 49),Z6022,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3353,(R Z6873 u64 64),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3460,(R Z6993 u104 104),(R u1 Z12 1)⟩,⟨Z955,(R (R Z4726 u60 60) u124 124),Z955,Z955⟩,⟨Z1735,Z5452,Z1735,Z1735⟩,⟨(R u49 Z2586 49),Z6082,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u72 Z180 72),Z3729,(R Z7312 u104 104),(R u72 Z180 72)⟩,⟨Z1116,Z5142,Z1116,Z1116⟩,⟨(R Z1972 u104 104),Z5557,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2776,(R Z6290 u64 64),Z2776,Z2776⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4133,(R (R Z7577 u64 64) u88 88),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1293 93),Z5237,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2238,Z5676,Z2238,Z2238⟩,⟨(R u113 Z2921 113),Z6544,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4402,(R (R Z7811 u64 64) u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1489 93),(R (R Z5337 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2435,Z5853,Z2435,Z2435⟩,⟨Z3237,Z6748,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3506,Z7089,(R u1 Z36 1)⟩,⟨Z985,Z5073,Z985,Z985⟩,⟨(R u103 (R u99 Z1808 99) 103),Z5477,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨Z2647,Z6132,Z2647,Z2647⟩⟩,⟨⟨Z256,Z3774,(R (R Z7376 u64 64) u104 104),Z256⟩,⟨Z1146,Z5179,Z1146,Z1146⟩,⟨(R (R Z2053 u8 8) u39 39),Z5587,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R Z2811 u39 39),Z6386,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R u12 Z471 12),Z4201,(R (R Z7644 u88 88) u104 104),(R u12 Z471 12)⟩,⟨Z1353,Z5262,Z1353,Z1353⟩,⟨(R u45 Z2312 45),Z5711,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2990,(R Z6608 u104 104),Z2990,Z2990⟩⟩,⟨⟨(R Z748 u16 16),Z4463,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1506 29),Z5368,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2492 49),(R (R Z5870 u60 60) u124 124),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3304,Z6793,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3595,(R Z7148 u104 104),(R u65 Z67 65)⟩,⟨Z1002,Z5097,Z1002,Z1002⟩,⟨(R u99 Z1847 99),Z5508,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R Z2678 u124 124),Z6182,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u72 Z288 72),Z3827,Z7497,(R u72 Z288 72)⟩,⟨Z1187,Z5198,Z1187,Z1187⟩,⟨(R u106 Z2171 106),Z5615,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u103 Z2832 103),Z6430,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z524,Z4277,(R Z7674 u88 88),Z524⟩,⟨Z1401,Z5298,Z1401,Z1401⟩,⟨Z2329,(R (R Z5747 u60 60) u124 124),Z2329,Z2329⟩,⟨Z3044,Z6640,Z3044,Z3044⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4538,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1554 29),Z5407,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2512 113),(R Z5998 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3327,(R Z6840 u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3675,(R Z7207 u104 104),(R u65 Z117 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5118,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u109 Z1917 109),Z5530,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2751,Z6240,Z2751,Z2751⟩⟩,⟨⟨(R u72 Z329 72),Z3873,(R Z7541 u104 104),(R u72 Z329 72)⟩,⟨Z1214,Z5218,Z1214,Z1214⟩,⟨Z2189,(R (R Z5647 u60 60) u124 124),Z2189,Z2189⟩,⟨(R Z2866 u64 64),(R Z6470 u88 88),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u12 Z567 12),Z4345,(R Z7753 u64 64),(R u12 Z567 12)⟩,⟨(R u28 (R u12 Z1425 12) 28),Z5314,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨Z2382,(R (R Z5786 u60 60) u124 124),Z2382,Z2382⟩,⟨(R Z3181 u64 64),Z6680,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z923,Z4615,Z923,Z923⟩,⟨(R u93 Z1592 93),Z5430,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2532 49),Z6030,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3373,Z6887,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3467,(R Z7010 u104 104),(R u1 Z18 1)⟩,⟨Z960,Z5058,Z960,Z960⟩,⟨Z1751,Z5459,Z1751,Z1751⟩,⟨(R u113 Z2603 113),Z6090,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z194,Z3741,Z7318,Z194⟩,⟨Z1120,Z5146,Z1120,Z1120⟩,⟨(R u103 (R u99 Z2015 99) 103),(R (R Z5574 u60 60) u124 124),(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2780,(R Z6354 u88 88),Z2780,Z2780⟩⟩,⟨⟨(R u1 Z408 1),Z4143,(R Z7605 u104 104),(R u1 Z408 1)⟩,⟨(R u28 Z1309 28),Z5243,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R u12 Z2251 12),(R (R Z5695 u60 60) u124 124),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2942,Z6552,Z2942,Z2942⟩⟩,⟨⟨(R Z693 u16 16),Z4414,(R (R Z7816 u64 64) u104 104),(R Z693 u16 16)⟩,⟨(R u93 Z1493 93),Z5342,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5858,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3245,Z6758,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3533,(R Z7099 u104 104),(R u1 Z40 1)⟩,⟨Z990,Z5083,Z990,Z990⟩,⟨Z1818,(R (R Z5496 u60 60) u124 124),Z1818,Z1818⟩,⟨(R Z2652 u60 60),Z6146,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z267,Z3797,Z7383,Z267⟩,⟨Z1151,Z5183,Z1151,Z1151⟩,⟨(R u45 Z2095 45),Z5596,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2817,(R Z6398 u64 64),Z2817,Z2817⟩⟩,⟨⟨(R u106 Z495 106),Z4219,(R (R Z7651 u64 64) u88 88),(R u106 Z495 106)⟩,⟨(R Z1357 u92 92),Z5266,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2316 109),Z5720,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2999,(R Z6616 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u80 Z758 80),Z4470,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1510 29),Z5376,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2496 49),Z5956,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3312 u124 124),Z6800,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3615,Z7154,(R u65 Z71 65)⟩,⟨(R u28 Z1006 28),Z5102,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨(R u99 Z1854 99),Z5516,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u113 Z2708 113),Z6194,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z292,Z3843,(R Z7505 u88 88),Z292⟩,⟨(R Z1195 u88 88),Z5204,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u106 Z2177 106),Z5621,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2841,Z6438,Z2841,Z2841⟩⟩,⟨⟨Z551,Z4297,(R (R Z7681 u64 64) u88 88),Z551⟩,⟨Z1406,Z5302,Z1406,Z1406⟩,⟨(R u45 Z2337 45),(R (R Z5751 u60 60) u124 124),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3048 u124 124),(R Z6651 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4546,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1564 29),(R (R Z5412 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2519 113),Z6006,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3334,(R Z6856 u104 104),Z3334,Z3334⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3691,Z7251,(R u99 (R u65 Z127 65) 99)⟩,⟨(R u93 Z1070 93),(R (R Z5124 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1937,Z5536,Z1937,Z1937⟩,⟨Z2757,Z6254,Z2757,Z2757⟩⟩,⟨⟨(R u72 Z334 72),Z3878,(R (R Z7545 u64 64) u104 104),(R u72 Z334 72)⟩,⟨(R Z1225 u8 8),Z5222,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2212,(R (R Z5651 u60 60) u124 124),Z2212,Z2212⟩,⟨Z2877,(R Z6478 u88 88),Z2877,Z2877⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4358 u60 60) u124 124),(R Z7797 u104 104),(R u12 Z574 12)⟩,⟨(R u29 Z1470 29),Z5321,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2394 45),Z5803,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3198,Z6684,Z3198,Z3198⟩⟩,⟨⟨Z927,(R (R Z4683 u60 60) u124 124),Z927,Z927⟩,⟨Z1606,Z5434,Z1606,Z1606⟩,⟨(R u113 Z2552 113),Z6048,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3385,Z6926,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3493,Z7017,(R u65 Z24 65)⟩,⟨Z969,Z5062,Z969,Z969⟩,⟨(R u106 Z1756 106),Z5463,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6106,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3760,(R (R Z7342 u64 64) u88 88),(R u65 Z226 65)⟩,⟨Z1131,(R (R Z5154 u60 60) u124 124),Z1131,Z1131⟩,⟨(R u103 (R u99 Z2021 99) 103),(R (R Z5578 u60 60) u124 124),(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2784,(R Z6370 u104 104),Z2784,Z2784⟩⟩,⟨⟨(R u65 Z440 65),Z4155,(R Z7609 u104 104),(R u65 Z440 65)⟩,⟨(R u28 Z1322 28),Z5247,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u106 Z2270 106),(R (R Z5699 u60 60) u124 124),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R Z2967 u42 42) u60 60),Z6560,(R (R Z2967 u42 42) u60 60),(R (R Z2967 u42 42) u60 60)⟩⟩,⟨⟨(R u80 Z708 80),Z4433,Z7825,(R u80 Z708 80)⟩,⟨(R u93 Z1497 93),Z5351,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u80 Z2471 80),Z5862,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3261,(R Z6767 u88 88),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3546,(R (R Z7110 u88 88) u104 104),(R u1 Z44 1)⟩,⟨(R u28 Z994 28),Z5087,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1832,(R (R Z5500 u60 60) u124 124),Z1832,Z1832⟩,⟨Z2664,Z6154,Z2664,Z2664⟩⟩,⟨⟨(R u72 Z276 72),Z3813,(R Z7394 u64 64),(R u72 Z276 72)⟩,⟨Z1158,Z5189,Z1158,Z1158⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5602,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u103 Z2821 103),Z6410,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4242 u60 60) u124 124),(R (R Z7663 u88 88) u104 104),(R u106 Z505 106)⟩,⟨(R u28 Z1363 28),(R (R Z5274 u60 60) u124 124),(R u28 Z1363 28),(R u28 Z1363 28)⟩,⟨(R u109 Z2320 109),Z5724,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3017,(R Z6624 u104 104),Z3017,Z3017⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z4502 u60 60) u124 124),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1530 93),Z5384,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2502 49),Z5974,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3316 u124 124),Z6811,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3620,(R Z7176 u88 88),(R u1 Z90 1)⟩,⟨Z1018,Z5109,Z1018,Z1018⟩,⟨Z1864,Z5520,Z1864,Z1864⟩,⟨(R u113 Z2720 113),Z6206,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z314,Z3850,(R Z7509 u88 88),Z314⟩,⟨(R Z1199 u88 88),Z5208,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u106 Z2181 106),Z5639,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2847,(R Z6446 u64 64),Z2847,Z2847⟩⟩,⟨⟨Z557,Z4306,(R Z7741 u104 104),Z557⟩,⟨(R Z1410 u92 92),Z5306,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2357 109),Z5759,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6658,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z900,(R (R Z4578 u60 60) u124 124),Z900,Z900⟩,⟨(R u29 Z1568 29),Z5418,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2524 49),Z6014,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3340,(R (R Z6862 u64 64) u104 104),Z3340,Z3340⟩⟩⟩,⟨⟨⟨Z141,Z3704,Z7272,Z141⟩,⟨(R u93 Z1083 93),Z5129,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1948,Z5540,Z1948,Z1948⟩,⟨Z2768,Z6270,Z2768,Z2768⟩⟩,⟨⟨(R u103 Z341 103),Z3882,Z7552,(R u103 Z341 103)⟩,⟨(R u29 Z1255 29),Z5229,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u99 Z2223 99),Z5658,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6486 u88 88),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z4373,(R (R Z7802 u64 64) u104 104),(R u28 (R u12 Z581 12) 28)⟩,⟨(R u29 Z1475 29),Z5326,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5807,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3207,Z6704,Z3207,Z3207⟩⟩,⟨⟨Z931,(R (R Z4697 u60 60) u124 124),Z931,Z931⟩,⟨(R u80 Z1648 80),Z5441,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2556 113),(R Z6056 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3432,Z6949,Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3455,(R (R Z6974 u88 88) u104 104),(R u1 Z7 1)⟩,⟨Z941,Z4715,Z941,Z941⟩,⟨Z1712,Z5449,Z1712,Z1712⟩,⟨(R u49 Z2576 49),Z6074,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u72 Z173 72),Z3722,Z7307,(R u72 Z173 72)⟩,⟨Z1108,Z5137,Z1108,Z1108⟩,⟨Z1968,Z5554,Z1968,Z1968⟩,⟨Z2773,Z6280,Z2773,Z2773⟩⟩,⟨⟨(R u103 Z346 103),Z4126,(R Z7571 u88 88),(R u103 Z346 103)⟩,⟨(R u93 Z1286 93),Z5234,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u99 Z2233 99),(R (R Z5669 u60 60) u124 124),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u49 Z2901 49),(R Z6540 u104 104),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4383,(R Z7808 u104 104),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1486 93),Z5334,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5812,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R Z3233 u64 64),Z6738,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3501,(R Z7083 u88 88),(R u65 Z31 65)⟩,⟨Z981,(R (R Z5070 u60 60) u124 124),Z981,Z981⟩,⟨(R u103 (R u99 Z1798 99) 103),Z5472,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨Z2628,(R Z6122 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z244,Z3765,(R Z7371 u104 104),Z244⟩,⟨(R Z1143 u88 88),Z5163,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2044,(R (R Z5584 u60 60) u124 124),Z2044,Z2044⟩,⟨Z2802,Z6380,Z2802,Z2802⟩⟩,⟨⟨Z459,(R (R Z4179 u60 60) u124 124),(R Z7617 u64 64),Z459⟩,⟨Z1343,Z5256,Z1343,Z1343⟩,⟨(R u45 Z2298 45),(R (R Z5705 u60 60) u124 124),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2979,(R Z6602 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4458 u60 60) u124 124),Z7846,(R Z745 u16 16)⟩,⟨(R u29 Z1503 29),Z5362,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2482 u104 104),(R (R Z5867 u60 60) u124 124),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3298,Z6774,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3589,Z7131,(R u65 Z64 65)⟩,⟨Z999,Z5092,Z999,Z999⟩,⟨Z1837,Z5505,Z1837,Z1837⟩,⟨(R Z2675 u124 124),(R Z6168 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u72 Z285 72),Z3823,(R Z7493 u104 104),(R u72 Z285 72)⟩,⟨Z1169,Z5194,Z1169,Z1169⟩,⟨(R u106 Z2165 106),Z5607,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u103 Z2829 103),Z6424,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u12 Z518 12),Z4258,(R Z7669 u88 88),(R u12 Z518 12)⟩,⟨Z1376,(R (R Z5282 u60 60) u124 124),Z1376,Z1376⟩,⟨(R u109 Z2325 109),Z5742,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3041,Z6634,Z3041,Z3041⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4529,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1535 93),Z5404,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2508 113),(R Z5984 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3321,(R Z6822 u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z113 u35 35),Z3639,(R Z7187 u64 64),(R Z113 u35 35)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5114,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u109 Z1906 109),Z5527,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2748,Z6218,Z2748,Z2748⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3861,Z7525,(R (R Z324 u8 8) u39 39)⟩,⟨Z1208,Z5213,Z1208,Z1208⟩,⟨(R u106 Z2186 106),(R (R Z5644 u60 60) u124 124),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2859,(R (R Z6464 u88 88) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R Z562 u76 76),Z4331,Z7748,(R Z562 u76 76)⟩,⟨(R u28 (R u12 Z1419 12) 28),(R (R Z5311 u60 60) u124 124),(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u109 Z2363 109),(R (R Z5780 u60 60) u124 124),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6672 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z920,Z4601,Z920,Z920⟩,⟨(R u93 Z1583 93),Z5426,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2529 49),Z6024,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3357,Z6876,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3462,Z6994,(R u1 Z13 1)⟩,⟨Z957,(R (R Z4727 u60 60) u124 124),Z957,Z957⟩,⟨(R Z1736 u42 42),Z5453,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2588 49),Z6084,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z183,Z3733,Z7314,Z183⟩,⟨Z1117,Z5143,Z1117,Z1117⟩,⟨(R Z1974 u104 104),Z5558,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2777,(R Z6292 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4134,(R Z7589 u104 104),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1299 93),Z5238,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2242,(R (R Z5677 u60 60) u124 124),Z2242,Z2242⟩,⟨(R u113 Z2927 113),Z6546,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4406,(R Z7812 u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1490 93),Z5338,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2456 u64 64),(R (R Z5854 u60 60) u124 124),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3242,(R Z6752 u88 88),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3527,Z7091,(R u1 Z37 1)⟩,⟨Z986,Z5076,Z986,Z986⟩,⟨(R u103 (R u99 Z1809 99) 103),(R (R Z5478 u60 60) u124 124),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R Z2649 u60 60),(R Z6138 u104 104),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z264,Z3793,Z7377,Z264⟩,⟨(R Z1147 u88 88),(R (R Z5180 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z2054 u8 8) u39 39),Z5589,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R Z2812 u39 39),Z6392,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z476,Z4202,(R Z7645 u88 88),Z476⟩,⟨(R Z1354 u92 92),Z5263,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2313 109),Z5712,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u106 Z2991 106),(R Z6610 u104 104),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u80 Z755 80),Z4465,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1507 29),Z5369,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2493 49),(R (R Z5872 u60 60) u124 124),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3305,(R Z6794 u88 88),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3596,(R (R Z7151 u64 64) u104 104),(R u65 Z68 65)⟩,⟨(R u28 Z1003 28),(R (R Z5099 u60 60) u124 124),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u99 Z1848 99),Z5510,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R Z2679 u124 124),Z6184,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u72 Z289 72),Z3829,(R Z7500 u64 64),(R u72 Z289 72)⟩,⟨Z1191,Z5199,Z1191,Z1191⟩,⟨(R u106 Z2174 106),Z5616,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u103 Z2833 103),Z6432,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z531,Z4278,(R (R Z7677 u64 64) u88 88),Z531⟩,⟨Z1402,Z5299,Z1402,Z1402⟩,⟨(R u45 Z2331 45),Z5748,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3045,Z6644,Z3045,Z3045⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4541 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1555 29),(R (R Z5409 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2514 113),(R Z6000 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3328,Z6841,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3677,(R Z7231 u88 88),(R u99 (R u65 Z118 65) 99)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5121,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1924,Z5531,Z1924,Z1924⟩,⟨Z2753,Z6242,Z2753,Z2753⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3874,(R Z7542 u104 104),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1216,(R (R Z5219 u60 60) u124 124),Z1216,Z1216⟩,⟨Z2199,Z5648,Z2199,Z2199⟩,⟨Z2867,(R Z6472 u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z4349,Z7755,(R u28 (R u12 Z568 12) 28)⟩,⟨(R u28 (R u12 Z1427 12) 28),Z5315,(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u45 Z2383 45),(R (R Z5787 u60 60) u124 124),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3182 u64 64),Z6681,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z924,Z4619,Z924,Z924⟩,⟨(R u93 Z1593 93),Z5431,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2549 113),Z6034,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3375,Z6894,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3488,(R Z7011 u104 104),(R u65 Z19 65)⟩,⟨Z962,Z5059,Z962,Z962⟩,⟨(R u106 Z1752 106),Z5460,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6092,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3756,(R Z7319 u64 64),(R u1 Z195 1)⟩,⟨Z1121,Z5147,Z1121,Z1121⟩,⟨(R u103 (R u99 Z2016 99) 103),Z5575,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨Z2781,(R Z6356 u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u1 Z415 1),Z4146,(R Z7606 u104 104),(R u1 Z415 1)⟩,⟨(R u28 Z1310 28),(R (R Z5244 u60 60) u124 124),(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨(R u12 Z2260 12),Z5696,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2946,Z6554,Z2946,Z2946⟩⟩,⟨⟨(R Z694 u16 16),Z4422,Z7818,(R Z694 u16 16)⟩,⟨(R u93 Z1494 93),Z5347,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5859,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3258,Z6759,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3536,Z7100,(R u1 Z41 1)⟩,⟨(R u28 Z991 28),Z5084,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1829,Z5497,Z1829,Z1829⟩,⟨(R Z2653 u60 60),Z6148,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R Z269 u8 8),Z3799,(R Z7387 u64 64),(R Z269 u8 8)⟩,⟨Z1152,(R (R Z5184 u60 60) u124 124),Z1152,Z1152⟩,⟨(R Z2107 u42 42),Z5597,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2818,(R Z6400 u64 64),Z2818,Z2818⟩⟩,⟨⟨Z502,Z4231,(R (R Z7660 u88 88) u104 104),Z502⟩,⟨Z1358,Z5267,Z1358,Z1358⟩,⟨(R u109 Z2317 109),Z5721,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3011,(R Z6618 u104 104),Z3011,Z3011⟩⟩,⟨⟨Z776,Z4471,Z776,Z776⟩,⟨(R u93 Z1527 93),Z5378,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2497 49),Z5958,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3313 u124 124),(R Z6806 u88 88),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨Z87,Z3617,(R Z7157 u64 64),Z87⟩,⟨(R u28 Z1007 28),Z5103,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1858,Z5517,Z1858,Z1858⟩,⟨(R u113 Z2713 113),Z6196,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z293,Z3845,(R Z7506 u88 88),Z293⟩,⟨(R Z1196 u88 88),(R (R Z5205 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u106 Z2178 106),(R (R Z5622 u60 60) u124 124),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2843,Z6440,Z2843,Z2843⟩⟩,⟨⟨Z554,Z4298,(R (R Z7684 u64 64) u88 88),Z554⟩,⟨(R Z1407 u92 92),Z5303,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2338 45),Z5752,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3049 u124 124),(R Z6652 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4547,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1565 29),(R (R Z5415 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6008,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3335,(R Z6857 u104 104),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3694,(R Z7265 u104 104),(R u65 Z128 65)⟩,⟨(R u93 Z1076 93),Z5125,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1940,Z5537,Z1940,Z1940⟩,⟨Z2762,Z6256,Z2762,Z2762⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z3879,Z7546,(R u103 (R u72 Z335 72) 103)⟩,⟨(R Z1226 u8 8),Z5223,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R Z2214 u35 35),Z5652,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R Z2887 u104 104),(R Z6480 u88 88),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),(R (R Z4359 u60 60) u124 124),(R Z7798 u104 104),(R u28 (R u12 Z575 12) 28)⟩,⟨(R u29 Z1471 29),Z5323,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2395 45),(R (R Z5804 u60 60) u124 124),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3199,Z6694,Z3199,Z3199⟩⟩,⟨⟨Z928,Z4687,Z928,Z928⟩,⟨(R u28 Z1611 28),Z5438,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u113 Z2553 113),Z6050,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3388,(R Z6931 u64 64),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R Z7021 u64 64),(R u65 Z25 65)⟩,⟨Z970,Z5064,Z970,Z970⟩,⟨(R u106 Z1758 106),Z5467,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2614 113),Z6108,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3761,(R Z7354 u104 104),(R u65 Z227 65)⟩,⟨Z1138,Z5155,Z1138,Z1138⟩,⟨(R u103 (R u99 Z2022 99) 103),Z5579,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2785,(R Z6372 u104 104),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z441 65),Z4167,(R (R Z7611 u64 64) u104 104),(R u65 Z441 65)⟩,⟨(R u28 Z1323 28),Z5249,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨Z2273,Z5700,Z2273,Z2273⟩,⟨(R (R Z2969 u42 42) u60 60),Z6562,(R (R Z2969 u42 42) u60 60),(R (R Z2969 u42 42) u60 60)⟩⟩,⟨⟨(R u80 Z710 80),Z4435,(R Z7826 u64 64),(R u80 Z710 80)⟩,⟨(R u93 Z1498 93),Z5353,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2473,(R (R Z5863 u60 60) u124 124),Z2473,Z2473⟩,⟨Z3263,Z6769,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3547,(R Z7111 u88 88),(R u1 Z45 1)⟩,⟨Z995,Z5088,Z995,Z995⟩,⟨Z1833,Z5501,Z1833,Z1833⟩,⟨Z2666,Z6156,Z2666,Z2666⟩⟩,⟨⟨(R u72 Z277 72),Z3816,(R Z7396 u64 64),(R u72 Z277 72)⟩,⟨Z1160,(R (R Z5190 u60 60) u124 124),Z1160,Z1160⟩,⟨(R u109 Z2121 109),Z5603,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2822,Z6412,Z2822,Z2822⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4243 u60 60) u124 124),(R (R Z7664 u88 88) u104 104),(R Z506 u76 76)⟩,⟨(R u28 Z1368 28),Z5276,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u109 Z2321 109),Z5738,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3018,(R (R Z6626 u64 64) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z4503 u60 60) u124 124),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1531 93),Z5386,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2504 49),Z5976,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3317,Z6812,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,(R Z7180 u104 104),(R u1 Z91 1)⟩,⟨Z1019,Z5110,Z1019,Z1019⟩,⟨(R Z1870 u104 104),Z5521,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2731,Z6208,Z2731,Z2731⟩⟩,⟨⟨Z317,Z3852,(R Z7510 u88 88),Z317⟩,⟨Z1200,Z5209,Z1200,Z1200⟩,⟨(R u106 Z2182 106),(R (R Z5640 u60 60) u124 124),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2850,(R Z6448 u64 64),Z2850,Z2850⟩⟩,⟨⟨Z558,Z4314,(R Z7742 u104 104),Z558⟩,⟨(R Z1411 u92 92),(R (R Z5307 u60 60) u124 124),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2358 109),Z5775,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6660,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z904,(R (R Z4579 u60 60) u124 124),Z904,Z904⟩,⟨(R u29 Z1569 29),Z5419,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2525 49),Z6016,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3341,Z6863,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3706,Z7274,(R u12 Z150 12)⟩,⟨(R u93 Z1088 93),Z5132,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1956,Z5541,Z1956,Z1956⟩,⟨Z2769,Z6272,Z2769,Z2769⟩⟩,⟨⟨(R u103 Z342 103),Z3884,Z7553,(R u103 Z342 103)⟩,⟨(R u29 Z1260 29),Z5230,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u99 Z2224 99),Z5659,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6488 u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z4374,(R Z7803 u104 104),(R u28 (R u12 Z585 12) 28)⟩,⟨(R u29 Z1476 29),Z5327,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2411 109),(R (R Z5808 u60 60) u124 124),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3208,(R Z6708 u64 64),Z3208,Z3208⟩⟩,⟨⟨Z932,(R (R Z4698 u60 60) u124 124),Z932,Z932⟩,⟨(R (R Z1654 u88 88) u92 92),Z5442,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2557 113),Z6062,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3433,(R Z6951 u104 104),Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3456,(R Z6975 u88 88),(R u1 Z8 1)⟩,⟨Z944,(R (R Z4722 u60 60) u124 124),Z944,Z944⟩,⟨(R Z1733 u42 42),Z5450,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2577 49),Z6078,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u72 Z174 72),Z3724,(R Z7308 u88 88),(R u72 Z174 72)⟩,⟨Z1111,Z5138,Z1111,Z1111⟩,⟨Z1969,Z5555,Z1969,Z1969⟩,⟨Z2774,Z6284,Z2774,Z2774⟩⟩,⟨⟨(R u72 Z380 72),Z4130,(R Z7572 u88 88),(R u72 Z380 72)⟩,⟨(R u93 Z1287 93),Z5235,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2234,Z5674,Z2234,Z2234⟩,⟨(R u49 Z2907 49),Z6541,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4386,(R Z7809 u104 104),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1487 93),Z5335,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z5814 u60 60) u124 124),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R Z3234 u64 64),Z6741,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3503,Z7085,(R (R u65 Z34 65) u97 97)⟩,⟨Z983,Z5071,Z983,Z983⟩,⟨(R u99 Z1799 99),Z5475,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2640,(R Z6124 u88 88),Z2640,Z2640⟩⟩,⟨⟨Z247,Z3771,(R Z7372 u104 104),Z247⟩,⟨(R Z1144 u88 88),Z5164,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2047,(R (R Z5585 u60 60) u124 124),Z2047,Z2047⟩,⟨Z2805,Z6382,Z2805,Z2805⟩⟩,⟨⟨(R u12 Z460 12),Z4183,Z7625,(R u12 Z460 12)⟩,⟨Z1350,Z5258,Z1350,Z1350⟩,⟨(R u45 Z2303 45),(R (R Z5706 u60 60) u124 124),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u106 Z2982 106),(R Z6604 u104 104),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4459 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1504 29),Z5363,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2490 49),Z5868,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3299,Z6775,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3591,(R Z7145 u104 104),(R u65 Z65 65)⟩,⟨(R u28 Z1000 28),Z5093,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1838,(R (R Z5506 u60 60) u124 124),Z1838,Z1838⟩,⟨(R Z2676 u124 124),Z6178,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u72 Z286 72),Z3825,Z7494,(R u72 Z286 72)⟩,⟨Z1170,Z5195,Z1170,Z1170⟩,⟨(R u106 Z2166 106),Z5611,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u103 Z2830 103),Z6426,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u12 Z519 12),Z4270,(R (R Z7672 u64 64) u88 88),(R u12 Z519 12)⟩,⟨Z1380,Z5283,Z1380,Z1380⟩,⟨(R u109 Z2326 109),(R (R Z5744 u60 60) u124 124),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3042,Z6636,Z3042,Z3042⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4531,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1536 93),(R (R Z5405 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2510 113),Z5990,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3325,(R Z6823 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,(R Z7203 u88 88),(R u65 Z115 65)⟩,⟨(R Z1038 u88 88),Z5116,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5528,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2749,Z6224,Z2749,Z2749⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3866,(R Z7539 u104 104),(R (R Z325 u8 8) u39 39)⟩,⟨Z1210,Z5216,Z1210,Z1210⟩,⟨(R u106 Z2187 106),Z5645,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z2861 u64 64),(R Z6466 u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z563 u76 76),Z4334,Z7749,(R Z563 u76 76)⟩,⟨(R u28 (R u12 Z1421 12) 28),Z5312,(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u109 Z2364 109),(R (R Z5783 u60 60) u124 124),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3158,Z6674,Z3158,Z3158⟩⟩,⟨⟨Z921,(R (R Z4609 u60 60) u124 124),Z921,Z921⟩,⟨(R u93 Z1590 93),(R (R Z5428 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2530 49),(R Z6026 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3359,(R Z6877 u64 64),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3463,Z6995,(R u1 Z14 1)⟩,⟨Z958,Z4731,Z958,Z958⟩,⟨(R Z1737 u42 42),Z5455,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2590 49),Z6086,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u72 Z186 72),Z3735,Z7316,(R u72 Z186 72)⟩,⟨Z1118,Z5144,Z1118,Z1118⟩,⟨Z1975,Z5572,Z1975,Z1975⟩,⟨Z2778,Z6350,Z2778,Z2778⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4135,Z7590,(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1304,Z5241,Z1304,Z1304⟩,⟨Z2247,Z5693,Z2247,Z2247⟩,⟨(R u113 Z2933 113),Z6548,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z671,(R (R Z4410 u60 60) u124 124),(R (R Z7814 u64 64) u104 104),Z671⟩,⟨(R u93 Z1491 93),Z5339,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2457 u16 16),Z5856,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3243,(R Z6756 u104 104),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3528,Z7092,(R u1 Z38 1)⟩,⟨Z988,Z5079,Z988,Z988⟩,⟨(R u103 (R u99 Z1810 99) 103),Z5479,(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨(R Z2650 u60 60),(R Z6140 u104 104),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z265,Z3794,Z7378,Z265⟩,⟨Z1148,Z5181,Z1148,Z1148⟩,⟨(R (R Z2055 u8 8) u39 39),Z5593,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2815,Z6394,Z2815,Z2815⟩⟩,⟨⟨Z491,Z4211,(R Z7646 u88 88),Z491⟩,⟨(R Z1355 u92 92),Z5264,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2314 109),(R (R Z5714 u60 60) u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u106 Z2992 106),(R Z6612 u104 104),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u80 Z756 80),Z4467,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1508 29),(R (R Z5370 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2494 49),(R Z5907 u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3306,(R Z6798 u104 104),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3613,Z7152,(R u65 Z69 65)⟩,⟨(R u28 Z1004 28),Z5100,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u99 Z1852 99),Z5512,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R Z2680 u124 124),(R Z6186 u88 88),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z290,Z3830,(R Z7502 u88 88),Z290⟩,⟨Z1192,Z5202,Z1192,Z1192⟩,⟨(R u106 Z2175 106),Z5619,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2835,Z6434,Z2835,Z2835⟩⟩,⟨⟨Z538,Z4279,(R Z7678 u88 88),Z538⟩,⟨Z1403,(R (R Z5300 u60 60) u124 124),Z1403,Z1403⟩,⟨(R u45 Z2332 45),Z5749,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3046 u124 124),Z6648,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4542 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1556 29),Z5410,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2515 113),Z6002,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3331,Z6842,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3689,(R (R Z7237 u64 64) u88 88),(R u65 Z125 65)⟩,⟨Z1042,Z5122,Z1042,Z1042⟩,⟨Z1934,Z5532,Z1934,Z1934⟩,⟨Z2754,Z6244,Z2754,Z2754⟩⟩,⟨⟨(R u72 Z332 72),Z3875,(R Z7543 u104 104),(R u72 Z332 72)⟩,⟨Z1219,Z5220,Z1219,Z1219⟩,⟨(R Z2210 u35 35),Z5649,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z2868,(R Z6474 u88 88),Z2868,Z2868⟩⟩,⟨⟨(R u12 Z569 12),Z4354,(R Z7758 u64 64),(R u12 Z569 12)⟩,⟨(R u28 (R u12 Z1430 12) 28),Z5317,(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u45 Z2385 45),Z5788,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3183,Z6682,Z3183,Z3183⟩⟩,⟨⟨Z925,Z4679,Z925,Z925⟩,⟨(R u93 Z1594 93),Z5432,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2550 113),Z6038,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3382,Z6903,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,(R Z7013 u104 104),(R u65 Z21 65)⟩,⟨Z967,Z5060,Z967,Z967⟩,⟨(R u106 Z1753 106),(R (R Z5461 u60 60) u124 124),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2605 113),Z6094,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3758,(R Z7320 u88 88),(R u1 Z206 1)⟩,⟨Z1127,Z5148,Z1127,Z1127⟩,⟨(R u103 Z2019 103),Z5576,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2782,Z6362,Z2782,Z2782⟩⟩,⟨⟨(R u1 Z421 1),Z4147,(R Z7607 u104 104),(R u1 Z421 1)⟩,⟨Z1316,Z5245,Z1316,Z1316⟩,⟨(R (R Z2263 u42 42) u60 60),Z5697,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨Z2953,Z6556,Z2953,Z2953⟩⟩,⟨⟨(R Z695 u16 16),Z4426,Z7819,(R Z695 u16 16)⟩,⟨(R u93 Z1495 93),Z5348,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z5860 u60 60) u124 124),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3259,Z6760,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3540,(R Z7106 u64 64),(R u1 Z42 1)⟩,⟨Z992,(R (R Z5085 u60 60) u124 124),Z992,Z992⟩,⟨Z1830,Z5498,Z1830,Z1830⟩,⟨(R Z2654 u60 60),Z6150,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R Z270 u8 8),Z3800,Z7390,(R Z270 u8 8)⟩,⟨Z1154,Z5186,Z1154,Z1154⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5598,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u103 Z2819 103),(R Z6402 u88 88),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u106 Z503 106),Z4235,(R (R Z7661 u88 88) u104 104),(R u106 Z503 106)⟩,⟨(R Z1359 u92 92),Z5271,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2318 109),(R (R Z5722 u60 60) u124 124),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3012,(R Z6620 u104 104),Z3012,Z3012⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4474,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u93 Z1528 93),(R (R Z5379 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2499 49),Z5962,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3314,Z6808,Z3314,Z3314⟩⟩⟩,⟨⟨⟨Z88,Z3618,Z7165,Z88⟩,⟨Z1008,Z5104,Z1008,Z1008⟩,⟨Z1859,(R (R Z5518 u60 60) u124 124),Z1859,Z1859⟩,⟨(R u113 Z2714 113),(R Z6202 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z298,Z3847,(R Z7507 u88 88),Z298⟩,⟨(R Z1197 u88 88),Z5206,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u106 Z2179 106),Z5623,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2844,Z6442,Z2844,Z2844⟩⟩,⟨⟨Z555,(R (R Z4302 u60 60) u124 124),(R (R Z7686 u64 64) u88 88),Z555⟩,⟨(R Z1408 u92 92),(R (R Z5304 u60 60) u124 124),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2339 45),Z5757,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3050 u124 124),Z6654,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z883,Z4551,Z883,Z883⟩,⟨(R u29 Z1566 29),(R (R Z5416 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2522,Z6010,Z2522,Z2522⟩,⟨Z3337,(R Z6858 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3697,(R Z7266 u104 104),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u93 Z1077 93),Z5126,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1943,Z5538,Z1943,Z1943⟩,⟨Z2763,(R Z6262 u104 104),Z2763,Z2763⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3880,Z7547,(R u103 (R u72 Z336 72) 103)⟩,⟨(R Z1227 u8 8),Z5224,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u99 Z2217 99),Z5654,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R Z2888 u88 88),(R Z6482 u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z4362,(R Z7799 u104 104),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u29 Z1472 29),(R (R Z5324 u60 60) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2398 45),Z5805,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3205,Z6696,Z3205,Z3205⟩⟩,⟨⟨Z929,Z4689,Z929,Z929⟩,⟨(R (R Z1630 u16 16) u64 64),Z5439,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2554 113),Z6052,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3390,Z6946,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3496,Z7029,(R u65 Z26 65)⟩,⟨Z971,Z5067,Z971,Z971⟩,⟨(R Z1761 u97 97),Z5469,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6114,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3762,Z7356,(R u65 Z232 65)⟩,⟨Z1139,Z5159,Z1139,Z1139⟩,⟨(R (R u103 Z2027 103) u104 104),Z5580,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2786,Z6374,Z2786,Z2786⟩⟩,⟨⟨(R u65 Z446 65),Z4171,Z7612,(R u65 Z446 65)⟩,⟨Z1327,Z5253,Z1327,Z1327⟩,⟨(R u106 Z2279 106),Z5701,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R (R Z2970 u42 42) u60 60),Z6564,(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨(R u80 Z711 80),Z4447,Z7833,(R u80 Z711 80)⟩,⟨(R u93 Z1499 93),Z5357,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u80 Z2474 80),Z5864,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3292,(R Z6771 u104 104),Z3292,Z3292⟩⟩⟩,⟨⟨⟨Z61,Z3553,(R (R Z7117 u64 64) u88 88),Z61⟩,⟨Z996,Z5089,Z996,Z996⟩,⟨Z1834,Z5502,Z1834,Z1834⟩,⟨Z2667,Z6162,Z2667,Z2667⟩⟩,⟨⟨Z281,Z3817,(R Z7397 u64 64),Z281⟩,⟨Z1164,(R (R Z5191 u60 60) u124 124),Z1164,Z1164⟩,⟨(R u109 Z2122 109),Z5604,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2823 103),(R Z6418 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z512,Z4251,(R (R (R Z7666 u64 64) u88 88) u104 104),Z512⟩,⟨(R u28 Z1369 28),Z5279,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u109 Z2322 109),Z5739,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3023 u60 60),(R (R Z6628 u64 64) u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4507,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u93 Z1532 93),(R (R Z5387 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2505 49),Z5978,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3318,(R Z6817 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3633,Z7181,(R u1 Z99 1)⟩,⟨Z1025,Z5111,Z1025,Z1025⟩,⟨Z1871,Z5522,Z1871,Z1871⟩,⟨Z2734,Z6210,Z2734,Z2734⟩⟩,⟨⟨(R Z321 u8 8),Z3854,(R (R Z7511 u64 64) u88 88),(R Z321 u8 8)⟩,⟨Z1203,Z5210,Z1203,Z1203⟩,⟨(R u106 Z2183 106),Z5641,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2852,(R Z6454 u88 88),Z2852,Z2852⟩⟩,⟨⟨(R Z559 u76 76),Z4319,(R Z7743 u104 104),(R Z559 u76 76)⟩,⟨Z1412,Z5308,Z1412,Z1412⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R Z5776 u60 60) u124 124),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6664,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z906,Z4583,Z906,Z906⟩,⟨(R u93 Z1580 93),Z5421,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2526 49),Z6018,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3351,Z6864,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3716,(R Z7282 u64 64),(R u12 Z156 12)⟩,⟨Z1091,Z5133,Z1091,Z1091⟩,⟨Z1957,Z5542,Z1957,Z1957⟩,⟨Z2770,Z6274,Z2770,Z2770⟩⟩,⟨⟨Z343,Z3885,(R Z7556 u64 64),Z343⟩,⟨(R u29 Z1261 29),Z5231,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2225,(R (R Z5660 u60 60) u124 124),Z2225,Z2225⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z6490 u64 64) u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4378,(R Z7804 u104 104),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1483 29),Z5328,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5809,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3209,(R Z6712 u64 64),Z3209,Z3209⟩⟩,⟨⟨Z933,(R (R Z4699 u60 60) u124 124),Z933,Z933⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5443,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2558 113),Z6064,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3434,Z6952,Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3458,(R (R Z6981 u64 64) u88 88),(R u1 Z11 1)⟩,⟨Z953,(R (R Z4723 u60 60) u124 124),Z953,Z953⟩,⟨(R Z1734 u42 42),(R (R Z5451 u60 60) u124 124),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2579 49),Z6080,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u72 Z179 72),Z3726,Z7310,(R u72 Z179 72)⟩,⟨Z1114,Z5139,Z1114,Z1114⟩,⟨(R Z1971 u104 104),(R (R Z5556 u60 60) u124 124),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2775,Z6288,Z2775,Z2775⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4131,(R Z7576 u88 88),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1292 93),Z5236,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u99 Z2235 99),Z5675,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u49 Z2908 49),Z6542,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4387,(R Z7810 u104 104),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1488 93),Z5336,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2424 109),(R (R Z5815 u60 60) u124 124),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3235 u64 64),(R Z6747 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3505,(R Z7087 u104 104),Z35⟩,⟨Z984,Z5072,Z984,Z984⟩,⟨(R u99 Z1800 99),Z5476,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2644,Z6130,Z2644,Z2644⟩⟩,⟨⟨Z255,Z3773,(R Z7374 u104 104),Z255⟩,⟨(R Z1145 u88 88),Z5178,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R Z2052 u8 8) u39 39),Z5586,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R Z2810 u39 39),Z6384,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z465,Z4187,(R Z7629 u64 64),Z465⟩,⟨Z1352,Z5259,Z1352,Z1352⟩,⟨(R u45 Z2305 45),Z5707,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u106 Z2989 106),(R Z6606 u104 104),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R Z747 u16 16),Z4462,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1505 29),Z5367,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2491 49),(R (R Z5869 u60 60) u124 124),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3300,(R Z6778 u64 64),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3594,(R Z7146 u104 104),(R u65 Z66 65)⟩,⟨Z1001,Z5096,Z1001,Z1001⟩,⟨(R u99 Z1846 99),(R (R Z5507 u60 60) u124 124),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2677,Z6180,Z2677,Z2677⟩⟩,⟨⟨(R u72 Z287 72),Z3826,Z7495,(R u72 Z287 72)⟩,⟨Z1172,Z5196,Z1172,Z1172⟩,⟨(R u106 Z2170 106),(R (R Z5614 u60 60) u124 124),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2831,Z6428,Z2831,Z2831⟩⟩,⟨⟨(R u12 Z522 12),Z4274,(R Z7673 u88 88),(R u12 Z522 12)⟩,⟨Z1400,Z5284,Z1400,Z1400⟩,⟨(R u109 Z2328 109),Z5746,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3043,Z6638,Z3043,Z3043⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4535,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1553,Z5406,Z1553,Z1553⟩,⟨(R u113 Z2511 113),Z5992,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3326,(R (R Z6828 u64 64) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3672,Z7205,(R u65 Z116 65)⟩,⟨(R Z1039 u92 92),Z5117,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5529 u60 60) u124 124),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2750,Z6238,Z2750,Z2750⟩⟩,⟨⟨(R u72 Z328 72),Z3868,(R Z7540 u104 104),(R u72 Z328 72)⟩,⟨Z1212,Z5217,Z1212,Z1212⟩,⟨(R u106 Z2188 106),Z5646,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R Z2864 u64 64),(R Z6468 u88 88),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z564,Z4335,Z7750,Z564⟩,⟨(R u28 Z1424 28),Z5313,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u109 Z2365 109),Z5785,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3179 u64 64),Z6676,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z922,(R (R Z4611 u60 60) u124 124),Z922,Z922⟩,⟨(R u93 Z1591 93),Z5429,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2531 49),(R Z6028 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3372,(R Z6880 u64 64),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3465,(R Z7009 u104 104),(R u1 Z16 1)⟩,⟨Z959,Z5057,Z959,Z959⟩,⟨(R u106 Z1749 106),Z5458,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2602 113),Z6088,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3739,Z7317,(R Z191 u76 76)⟩,⟨Z1119,(R (R Z5145 u60 60) u124 124),Z1119,Z1119⟩,⟨(R Z1976 u104 104),Z5573,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2779,Z6352,Z2779,Z2779⟩⟩,⟨⟨Z406,Z4137,Z7591,Z406⟩,⟨Z1307,Z5242,Z1307,Z1307⟩,⟨(R u12 Z2249 12),Z5694,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u113 Z2939 113),Z6550,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4411 u60 60) u124 124),(R Z7815 u104 104),(R Z692 u16 16)⟩,⟨(R u93 Z1492 93),Z5340,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5857 u60 60) u124 124),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3244,Z6757,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3531,Z7093,(R u1 Z39 1)⟩,⟨Z989,Z5082,Z989,Z989⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5495,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2651,Z6142,Z2651,Z2651⟩⟩,⟨⟨Z266,Z3795,(R Z7382 u64 64),Z266⟩,⟨Z1149,Z5182,Z1149,Z1149⟩,⟨Z2083,(R (R Z5595 u60 60) u124 124),Z2083,Z2083⟩,⟨(R u103 Z2816 103),Z6396,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u106 Z492 106),Z4215,(R Z7647 u88 88),(R u106 Z492 106)⟩,⟨(R Z1356 u92 92),(R (R Z5265 u60 60) u124 124),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2315 109),Z5719,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z2994 u124 124),(R Z6614 u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u80 Z757 80),Z4469,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1509 29),Z5373,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2495 49),Z5954,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3311 u124 124),Z6799,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3614,Z7153,(R u65 Z70 65)⟩,⟨Z1005,Z5101,Z1005,Z1005⟩,⟨(R u99 Z1853 99),Z5515,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u49 Z2682 49),(R Z6188 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z291,Z3842,(R (R Z7504 u88 88) u104 104),Z291⟩,⟨Z1193,Z5203,Z1193,Z1193⟩,⟨(R u106 Z2176 106),Z5620,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2840,Z6436,Z2840,Z2840⟩⟩,⟨⟨Z550,Z4293,(R Z7680 u88 88),Z550⟩,⟨Z1404,Z5301,Z1404,Z1404⟩,⟨(R u45 Z2333 45),(R (R Z5750 u60 60) u124 124),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3047 u124 124),(R Z6650 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4543 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1557 29),Z5411,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2517 113),Z6004,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3333,(R Z6847 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3690,(R Z7249 u104 104),(R u65 Z126 65)⟩,⟨(R u29 Z1044 29),Z5123,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1936,Z5533,Z1936,Z1936⟩,⟨Z2756,(R Z6246 u88 88),Z2756,Z2756⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3877,(R Z7544 u104 104),(R u103 (R u72 Z333 72) 103)⟩,⟨(R Z1224 u8 8),Z5221,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2211 u35 35),(R (R Z5650 u60 60) u124 124),(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z2871,(R Z6476 u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R (R Z4357 u60 60) u124 124),Z7761,(R u28 (R u12 Z573 12) 28)⟩,⟨(R u29 Z1468 29),Z5318,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2386 45),Z5802,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3195,Z6683,Z3195,Z3195⟩⟩,⟨⟨Z926,(R (R Z4681 u60 60) u124 124),Z926,Z926⟩,⟨(R u93 Z1595 93),Z5433,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2551 113),Z6046,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3384,Z6918,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3491,Z7016,(R u65 Z22 65)⟩,⟨Z968,Z5061,Z968,Z968⟩,⟨(R u106 Z1755 106),Z5462,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2612 113),(R Z6100 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3759,(R Z7336 u88 88),(R u65 Z221 65)⟩,⟨Z1128,Z5151,Z1128,Z1128⟩,⟨(R u103 (R u99 Z2020 99) 103),Z5577,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨Z2783,Z6364,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z434 65),Z4151,(R Z7608 u104 104),(R u65 Z434 65)⟩,⟨(R u28 Z1321 28),Z5246,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u106 Z2269 106),Z5698,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z2964,Z6558,Z2964,Z2964⟩⟩,⟨⟨Z696,Z4430,(R Z7822 u64 64),Z696⟩,⟨(R u93 Z1496 93),(R (R Z5349 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u80 Z2468 80),(R (R Z5861 u60 60) u124 124),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3260,(R Z6763 u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3545,(R Z7108 u88 88),(R u1 Z43 1)⟩,⟨Z993,Z5086,Z993,Z993⟩,⟨Z1831,Z5499,Z1831,Z1831⟩,⟨Z2661,Z6152,Z2661,Z2661⟩⟩,⟨⟨(R u72 Z275 72),Z3811,(R Z7391 u64 64),(R u72 Z275 72)⟩,⟨Z1155,(R (R Z5187 u60 60) u124 124),Z1155,Z1155⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5599,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2820,(R Z6404 u88 88),Z2820,Z2820⟩⟩,⟨⟨(R u106 Z504 106),Z4239,(R (R Z7662 u88 88) u104 104),(R u106 Z504 106)⟩,⟨Z1360,Z5273,Z1360,Z1360⟩,⟨(R u109 Z2319 109),Z5723,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3016,(R Z6622 u104 104),Z3016,Z3016⟩⟩,⟨⟨(R u80 Z806 80),Z4479,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1529 93),Z5381,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2500 49),Z5966,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R Z3315 u124 124),(R Z6810 u104 104),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3619,(R Z7169 u64 64),(R u1 Z89 1)⟩,⟨(R u28 Z1009 28),Z5106,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1860,Z5519,Z1860,Z1860⟩,⟨(R u113 Z2719 113),(R Z6204 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z300,Z3848,(R Z7508 u88 88),Z300⟩,⟨(R Z1198 u88 88),Z5207,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u106 Z2180 106),Z5638,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2846,Z6444,Z2846,Z2846⟩⟩,⟨⟨Z556,(R (R Z4303 u60 60) u124 124),(R (R Z7687 u64 64) u88 88),Z556⟩,⟨(R Z1409 u92 92),Z5305,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R Z5758 u60 60) u124 124),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3051,Z6656,Z3051,Z3051⟩⟩,⟨⟨Z894,Z4574,Z894,Z894⟩,⟨(R u29 Z1567 29),Z5417,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2523 49),Z6012,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3339,(R Z6860 u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3699,(R (R Z7271 u64 64) u104 104),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u93 Z1082 93),Z5127,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1945,(R (R Z5539 u60 60) u124 124),Z1945,Z1945⟩,⟨Z2764,(R Z6264 u104 104),Z2764,Z2764⟩⟩,⟨⟨Z340,Z3881,(R Z7551 u64 64),Z340⟩,⟨Z1254,Z5226,Z1254,Z1254⟩,⟨(R u99 Z2220 99),Z5657,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6484 u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u12 Z580 12),Z4369,(R Z7800 u104 104),(R u12 Z580 12)⟩,⟨(R u29 Z1474 29),Z5325,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2409 109),Z5806,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3206,(R Z6700 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z930,Z4691,Z930,Z930⟩,⟨(R u80 Z1642 80),(R (R Z5440 u60 60) u124 124),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2555 113),(R Z6054 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3430,(R Z6947 u88 88),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3498,Z7054,(R u65 Z28 65)⟩,⟨Z979,Z5068,Z979,Z979⟩,⟨(R u103 (R u99 Z1796 99) 103),(R (R Z5470 u60 60) u124 124),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u113 Z2616 113),Z6118,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3763,(R Z7361 u64 64),(R u65 Z233 65)⟩,⟨Z1140,Z5161,Z1140,Z1140⟩,⟨Z2041,(R (R Z5581 u60 60) u124 124),Z2041,Z2041⟩,⟨Z2787,Z6376,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z447 65),Z4175,Z7614,(R u65 Z447 65)⟩,⟨Z1341,Z5254,Z1341,Z1341⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R Z5702 u60 60) u124 124),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R (R Z2972 u42 42) u60 60),(R Z6566 u64 64),(R (R Z2972 u42 42) u60 60),(R (R Z2972 u42 42) u60 60)⟩⟩,⟨⟨Z722,Z4450,Z7835,Z722⟩,⟨(R u29 Z1501 29),(R (R Z5360 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u80 Z2477 80),Z5865,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3293,Z6772,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3555,(R Z7129 u104 104),(R u65 Z62 65)⟩,⟨(R u28 Z997 28),Z5090,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1835,(R (R Z5503 u60 60) u124 124),Z1835,Z1835⟩,⟨Z2670,Z6164,Z2670,Z2670⟩⟩,⟨⟨Z282,Z3818,(R Z7489 u88 88),Z282⟩,⟨Z1165,Z5192,Z1165,Z1165⟩,⟨(R u109 Z2128 109),(R (R Z5605 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2827 103),(R Z6420 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u12 Z513 12),Z4253,(R Z7667 u88 88),(R u12 Z513 12)⟩,⟨(R u28 Z1370 28),Z5280,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u109 Z2323 109),(R (R Z5740 u60 60) u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3037,Z6630,Z3037,Z3037⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4511,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u93 Z1533 93),Z5388,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2506 113),Z5980,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3319,(R Z6819 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3635,Z7183,(R u1 Z100 1)⟩,⟨Z1031,(R (R Z5112 u60 60) u124 124),Z1031,Z1031⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5523,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2742,Z6212,Z2742,Z2742⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3855,(R Z7523 u104 104),(R (R Z322 u8 8) u39 39)⟩,⟨Z1205,Z5211,Z1205,Z1205⟩,⟨(R u106 Z2184 106),Z5642,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2853,(R Z6456 u88 88),Z2853,Z2853⟩⟩,⟨⟨(R Z560 u76 76),Z4326,(R Z7745 u104 104),(R Z560 u76 76)⟩,⟨(R u28 Z1414 28),Z5309,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z5777,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6668,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z907,Z4587,Z907,Z907⟩,⟨(R u93 Z1581 93),Z5422,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2527 49),Z6020,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3352,Z6865,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3718,Z7285,(R u12 Z161 12)⟩,⟨Z1095,(R (R Z5135 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1960,(R (R Z5548 u60 60) u124 124),Z1960,Z1960⟩,⟨Z2771,Z6276,Z2771,Z2771⟩⟩,⟨⟨(R u103 Z344 103),Z3886,Z7559,(R u103 Z344 103)⟩,⟨Z1278,(R (R Z5232 u60 60) u124 124),Z1278,Z1278⟩,⟨(R u99 Z2229 99),Z5661,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z2893,(R (R Z6492 u64 64) u88 88),Z2893,Z2893⟩⟩,⟨⟨Z618,Z4379,(R Z7806 u104 104),Z618⟩,⟨(R u93 Z1484 93),Z5330,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2420 109),Z5810,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3211,Z6724,Z3211,Z3211⟩⟩,⟨⟨Z934,Z4701,Z934,Z934⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5445,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2574,(R Z6070 u104 104),Z2574,Z2574⟩,⟨Z3451,Z6953,Z3451,Z3451⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40189 ok40189)
