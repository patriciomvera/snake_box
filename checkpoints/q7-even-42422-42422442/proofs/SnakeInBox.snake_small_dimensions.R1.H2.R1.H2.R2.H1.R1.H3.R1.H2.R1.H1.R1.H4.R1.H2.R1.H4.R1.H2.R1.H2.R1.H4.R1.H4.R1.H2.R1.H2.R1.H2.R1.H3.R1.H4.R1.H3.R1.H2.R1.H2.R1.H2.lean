import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s28706 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116558836293662) (lf 57349) (lf 57349)) (node (lf 103364630364308) (lf 1071941932593037320) (lf 103364630364308) (lf 103364630364308)) (node (lf 581699) (lf 1130534362313244752) (lf 581699) (lf 581699)) (node (lf 909359) (lf 127556503011396) (lf 909359) (lf 909359))) (node (node (lf 1122313) (lf 963856091828633616) (lf 1122313) (lf 1122313)) (node (lf 127555161325704) (lf 140747891392526) (lf 127555161325704) (lf 127555161325704)) (node (lf 128107668971721) (lf 1044909887320424456) (lf 128107668971721) (lf 128107668971721)) (node (lf 17248821441) (lf 7969885242734605287460) (lf 17248821441) (lf 17248821441))) (node (node (lf 96216999387271) (lf 123159530635288) (lf 96216999387271) (lf 96216999387271)) (node (lf 4362477585) (lf 16846094424) (lf 4362477585) (lf 4362477585)) (node (lf 135804250415303) (lf 96766553096206) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211577) (lf 9076843033735778336848) (lf 3211577) (lf 3211577))) (node (node (lf 7822230220957885309074) (lf 1008911881190506540) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 499755) (lf 972874286937866288) (lf 499755) (lf 499755)) (node (lf 1925283) (lf 9002749780780306956310) (lf 1925283) (lf 1925283)) (lf 3441023))) (node (node (node (lf 1204363) (lf 900815587817930787) (lf 1204363) (lf 1204363)) (node (lf 319523) (lf 792718755963994124) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 1130533264412213352) (lf 1630279) (lf 1630279)) (node (lf 1990771) (lf 130855843250256) (lf 1990771) (lf 1990771))) (node (node (lf 10268778629) (lf 1008900884195016720) (lf 10268778629) (lf 10268778629)) (node (lf 59926672416781) (lf 936833944576983060) (lf 59926672416781) (lf 59926672416781)) (node (lf 14966988999) (lf 1153052355618258952) (lf 14966988999) (lf 14966988999)) (node (lf 3293449) (lf 1153051257985663012) (lf 3293449) (lf 3293449))) (node (node (lf 44531361898509) (lf 123157517402166) (lf 44531361898509) (lf 44531361898509)) (node (lf 12282388627) (lf 1130500274499485732) (lf 12282388627) (lf 12282388627)) (node (lf 123709622509781) (lf 7305649321597894688782) (lf 123709622509781) (lf 123709622509781)) (lf 3227973)) (node (node (lf 118207768879251) (lf 1008923975952810030) (lf 118207768879251) (lf 118207768879251)) (node (lf 2056363) (lf 114359611818040) (lf 2056363) (lf 2056363)) (node (lf 16443580645) (lf 1153055655092715542) (lf 16443580645) (lf 16443580645)) (lf 810727102260609040))) (node (node (node (lf 9463472261) (lf 123158390014004) (lf 9463472261) (lf 9463472261)) (node (lf 12148056197) (lf 1130537656284774412) (lf 12148056197) (lf 12148056197)) (node (lf 57729796874311) (lf 140754334695542) (lf 57729796874311) (lf 57729796874311)) (node (lf 1103514964915290292) (lf 135255903092846) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 24740152582149) (lf 1008916277358034960) (lf 24740152582149) (lf 24740152582149)) (node (lf 26941189349415) (lf 792718756635082774) (lf 26941189349415) (lf 26941189349415)) (node (lf 1712273) (lf 114358605185036) (lf 1712273) (lf 1712273)) (node (lf 3162391) (lf 8707800048277673082928) (lf 3162391) (lf 3162391))) (node (node (lf 114908697043081) (lf 7084333437505344225310) (lf 114908697043081) (lf 114908697043081)) (node (lf 846776247694688404) (lf 1107975678689460260) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1728667) (lf 96766955749396) (lf 1728667) (lf 1728667)) (lf 3318163)) (node (node (lf 7896026205551489900690) (lf 1008923976489680950) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1564735) (lf 1044942876092203076) (lf 1564735) (lf 1564735)) (node (lf 7449927751) (lf 107763280150566) (lf 7449927751) (lf 7449927751)) (lf 810737553325326360))) (node (node (node (lf 2617368583) (lf 116561655914568) (lf 2617368583) (lf 2617368583)) (node (lf 127005875364007) (lf 137998239203342) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455614661) (lf 9127264264) (lf 114912455614661) (lf 114912455614661)) (node (lf 17248985321) (lf 1153018272636338212) (lf 17248985321) (lf 17248985321))) (node (node (lf 10537246853) (lf 6641611576436974796824) (lf 10537246853) (lf 10537246853)) (node (lf 7010555477762724118670) (lf 140754333909014) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 134704738771093) (lf 9076536751577721241612) (lf 134704738771093) (lf 134704738771093)) (node (lf 3227943) (lf 7674737355146901635140) (lf 3227943) (lf 3227943))) (node (node (lf 10182836929063844724740) (lf 963886879093735454) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135801968320663) (lf 1130531060959739942) (lf 135801968320663) (lf 135801968320663)) (node (lf 843877) (lf 96767089967126) (lf 843877) (lf 843877)) (lf 3309941)) (node (node (lf 84122774184073) (lf 1130493675550572552) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819226783) (lf 1130531063107223622) (lf 12819226783) (lf 12819226783)) (node (lf 1908841) (lf 134152230699056) (lf 1908841) (lf 1908841)) (lf 14228414620)))) (node (node (node (node (lf 286727) (lf 878297596391964716) (lf 286727) (lf 286727)) (node (lf 1288063580368977934) (lf 1130538755527983112) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1613893) (lf 1130538760359821392) (lf 1613893) (lf 1613893)) (node (lf 7449976937) (lf 17181474884) (lf 7449976937) (lf 7449976937))) (node (node (lf 9739988966106397196292) (lf 7084261372214724771856) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7181017131) (lf 16845537300) (lf 7181017131) (lf 7181017131)) (node (lf 8560226109437932765320) (lf 8560172030501967134728) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 3195139) (lf 9076689887159191650340) (lf 3195139) (lf 3195139))) (node (node (lf 11745239183) (lf 963857192145567774) (lf 11745239183) (lf 11745239183)) (node (lf 12953460911) (lf 16846258284) (lf 12953460911) (lf 12953460911)) (node (lf 118211661586583) (lf 114358739402766) (lf 118211661586583) (lf 118211661586583)) (node (lf 3473723) (lf 1153052360986968152) (lf 3473723) (lf 3473723))) (node (node (lf 1237015) (lf 1008923975818592300) (lf 1237015) (lf 1237015)) (node (lf 1548467) (lf 1062946279485440048) (lf 1548467) (lf 1548467)) (node (lf 1876069) (lf 7305658333195195957270) (lf 1876069) (lf 1876069)) (lf 95668450910254))) (node (node (node (lf 7158066364012550996100) (lf 963865988708352046) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400995) (lf 1130511268005314572) (lf 1400995) (lf 1400995)) (node (lf 98531217821732469624815622) (lf 1130538761970434152) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577880275) (lf 129756868477016) (lf 16577880275) (lf 16577880275))) (node (node (lf 110511187435657) (lf 7895990169053459496976) (lf 110511187435657) (lf 110511187435657)) (node (lf 90673421238059478307651596) (lf 1130531059751780372) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040730767) (lf 81373255860236) (lf 16040730767) (lf 16040730767)) (node (lf 3293453) (lf 1153029267886997542) (lf 3293453) (lf 3293453))) (node (node (lf 26939175837705) (lf 963880281889751112) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339638579221) (lf 1130511269615927332) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101272279) (lf 9002749776382260445198) (lf 15101272279) (lf 15101272279)) (lf 3162439)) (node (node (lf 100615582834823) (lf 1008906384169156660) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362575925) (lf 138004279394360) (lf 4362575925) (lf 4362575925)) (node (lf 15906676933) (lf 107763145932836) (lf 15906676933) (lf 15906676933)) (lf 878307490117713936))) (node (node (node (lf 10000375941) (lf 116560447692854) (lf 10000375941) (lf 10000375941)) (node (lf 125906229502117) (lf 140754333827084) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259986953) (lf 78074452492296) (lf 57729259986953) (lf 57729259986953)) (node (lf 13798700558169410289718) (lf 17181884534) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1206988890464952324) (lf 900805697582202904) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 61026184060943) (lf 1130512368188047382) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027399313) (lf 134149814779916) (lf 14027399313) (lf 14027399313)) (node (lf 3408159) (lf 8707908134668730171440) (lf 3408159) (lf 3408159))) (node (node (lf 7674638247921714299016) (lf 1008901984646184990) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 9002857884217955877012) (lf 792724804284579878) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101321375) (lf 127553281785876) (lf 15101321375) (lf 15101321375)) (lf 3309923)) (node (node (lf 1253401) (lf 123159530963008) (lf 1253401) (lf 1253401)) (node (lf 532543) (lf 1130534361507938372) (lf 532543) (lf 532543)) (node (lf 6912794663) (lf 129753513033766) (lf 6912794663) (lf 6912794663)) (lf 116558433640472))) (node (node (node (lf 4765048839) (lf 117661971955779) (lf 4765048839) (lf 4765048839)) (node (lf 15637733541) (lf 936833944174329870) (lf 15637733541) (lf 15637733541)) (node (lf 119311039013063) (lf 118756383326216) (lf 119311039013063) (lf 119311039013063)) (node (lf 140753999134952) (lf 1044925280483213348) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 1171471) (lf 1008901984243531800) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715618958) (lf 16845684774) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1098997070630109332) (lf 1153030365653811212) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3309867) (lf 9076734940747651481668) (lf 3309867) (lf 3309867))) (node (node (lf 117108525670547) (lf 7084333445201925619756) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107986125593821334) (lf 1098969578946330662) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 843843) (lf 118757322850326) (lf 843843) (lf 843843)) (lf 3277175)) (node (node (lf 84122707067016) (lf 85221278416904) (lf 84122707067016) (lf 84122707067016)) (node (lf 1441187619047702584) (lf 1098987171132375110) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1908937) (lf 13288128568) (lf 1908937) (lf 1908937)) (lf 15033720988)))) (node (node (node (node (lf 1138821) (lf 900814494413422636) (lf 1138821) (lf 1138821)) (node (lf 122606218043535) (lf 698139315498287116) (lf 122606218043535) (lf 122606218043535)) (node (lf 11953940559313576148996) (lf 1130531064315183192) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449944113) (lf 129755660517446) (lf 7449944113) (lf 7449944113))) (node (node (lf 9740205143287027277830) (lf 1008893187613507600) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15772000427) (lf 792718756500865044) (lf 15772000427) (lf 15772000427)) (node (lf 14027366541) (lf 8560181037701221892104) (lf 14027366541) (lf 14027366541)) (node (lf 3318163) (lf 9076770951952484466724) (lf 3318163) (lf 3318163))) (node (node (lf 96217938911367) (lf 123156846313516) (lf 96217938911367) (lf 96217938911367)) (node (lf 106114751766673) (lf 16846323828) (lf 106114751766673) (lf 106114751766673)) (node (lf 9076798002144061571270) (lf 130851414065166) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3375425)) (node (node (lf 30238650327059) (lf 954863188238057518) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564851) (lf 1130537658700693552) (lf 1564851) (lf 1564851)) (node (lf 7047258149) (lf 7674728322658879438870) (lf 7047258149) (lf 7047258149)) (lf 89620667826192))) (node (node (node (lf 2483101701) (lf 123158389964846) (lf 2483101701) (lf 2483101701)) (node (lf 55528894341157) (lf 972862741059141644) (lf 55528894341157) (lf 55528894341157)) (node (lf 14430036103) (lf 140754334613612) (lf 14430036103) (lf 14430036103)) (node (lf 7852679221) (lf 17181638744) (lf 7852679221) (lf 7852679221))) (node (node (lf 1138699) (lf 1008905282241593360) (lf 1138699) (lf 1138699)) (node (lf 130303739076749) (lf 1130537656821645332) (lf 130303739076749) (lf 130303739076749)) (node (lf 130856783577286) (lf 6051207673089068548108) (lf 130856783577286) (lf 130856783577286)) (node (lf 3326223) (lf 1153051258119880742) (lf 3326223) (lf 3326223))) (node (node (lf 10035244958226898321416) (lf 6420241643651337650206) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 64325255864357) (lf 1130522264732368932) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564368537) (lf 1153029266276384782) (lf 14564368537) (lf 14564368537)) (lf 3293511)) (node (node (lf 118208171532435) (lf 1008916279773954100) (lf 118208171532435) (lf 118208171532435)) (node (lf 499765) (lf 138005219033144) (lf 499765) (lf 499765)) (node (lf 15369543845) (lf 127554355527716) (lf 15369543845) (lf 15369543845)) (lf 123156242235408))) (node (node (node (lf 13221666949) (lf 123157516673078) (lf 13221666949) (lf 13221666949)) (node (lf 10847144912193109418018) (lf 16845488142) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57730333745221) (lf 6124994647185017716744) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577650871) (lf 7969741127546529169444) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537246859) (lf 954849992621932568) (lf 10537246859) (lf 10537246859)) (node (lf 91277957943850287122169894) (lf 1044920335768289302) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14295916691) (lf 738667308461096972) (lf 14295916691) (lf 14295916691)) (node (lf 3178789) (lf 1153052358302613552) (lf 3178789) (lf 3178789))) (node (node (lf 1204243) (lf 7379517371482252951582) (lf 1204243) (lf 1204243)) (node (lf 31339772796951) (lf 1130511269750145062) (lf 31339772796951) (lf 31339772796951)) (node (lf 123710025179345) (lf 6125057704176870785044) (lf 123710025179345) (lf 123710025179345)) (lf 3260777)) (node (node (lf 31337759301641) (lf 698136016694919176) (lf 31337759301641) (lf 31337759301641)) (node (lf 4228243487) (lf 1130538759554515012) (lf 4228243487) (lf 4228243487)) (node (lf 15638257831) (lf 17181229094) (lf 15638257831) (lf 15638257831)) (lf 86871888125982))) (node (node (node (lf 13355786375) (lf 6420151563962208682000) (lf 13355786375) (lf 13355786375)) (node (lf 11879620745) (lf 1044920335231418382) (lf 11879620745) (lf 11879620745)) (node (lf 119310502125705) (lf 135249057988616) (lf 119310502125705) (lf 119310502125705)) (node (lf 2056435) (lf 1107975676205924388) (lf 2056435) (lf 2056435))) (node (node (lf 25840603750407) (lf 7379517368183718068248) (lf 25840603750407) (lf 25840603750407)) (node (lf 26941189365777) (lf 2056248) (lf 26941189365777) (lf 26941189365777)) (node (lf 65426915254343) (lf 1153055654421626892) (lf 65426915254343) (lf 65426915254343)) (node (lf 3359023) (lf 1153055658179723332) (lf 3359023) (lf 3359023))) (node (node (lf 117108525703317) (lf 7379508371979579588652) (lf 117108525703317) (lf 117108525703317)) (node (lf 31339772813337) (lf 140754334040102) (lf 31339772813337) (lf 31339772813337)) (node (lf 1876163) (lf 6125057705276382412822) (lf 1876163) (lf 1876163)) (lf 3219847)) (node (node (lf 118757524684936) (lf 891797947497889800) (lf 118757524684936) (lf 118757524684936)) (node (lf 141300197744817) (lf 140750777180230) (lf 141300197744817) (lf 141300197744817)) (node (lf 1941613) (lf 15838576696) (lf 1941613) (lf 1941613)) (lf 783715955963707422)))) (node (node (node (node (lf 1138823) (lf 123158389948460) (lf 1138823) (lf 1138823)) (node (lf 999903581552459918) (lf 16845471756) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 13490495621) (lf 1130537661385048152) (lf 13490495621) (lf 13490495621)) (node (lf 7315529777) (lf 17181491270) (lf 7315529777) (lf 7315529777))) (node (node (lf 10268778631) (lf 7084324422609508073488) (lf 10268778631) (lf 10268778631)) (node (lf 24741897609229) (lf 882790749048438804) (lf 24741897609229) (lf 24741897609229)) (node (lf 13960249484) (lf 1153035862943596552) (lf 13960249484) (lf 13960249484)) (node (lf 3547567) (lf 9076843009546522525732) (lf 3547567) (lf 3547567))) (node (node (lf 6420178585566483398790) (lf 900818891990171700) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3691421747) (lf 2097403) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 6125057700878335901710) (lf 1777753) (lf 1777753)) (lf 3522881)) (node (node (lf 84022336846697872777953286) (lf 1008911881324724270) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1466539) (lf 107762541953080) (lf 1466539) (lf 1466539)) (node (lf 7852564549) (lf 8560226081394077073430) (lf 7852564549) (lf 7852564549)) (lf 774698305241579536))) (node (node (node (lf 4630618117) (lf 900818892459933748) (lf 4630618117) (lf 4630618117)) (node (lf 10773348927598900822020) (lf 1062934733606715404) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 48933166964805) (lf 140754334629998) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443662517) (lf 130857722298476) (lf 16443662517) (lf 16443662517))) (node (node (lf 11476787339) (lf 7379562399781945344016) (lf 11476787339) (lf 11476787339)) (node (lf 8707709976289488486540) (lf 738675561106538518) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 96766418878476) (lf 1712209) (lf 1712209)) (node (lf 3457297) (lf 140749299974192) (lf 3457297) (lf 3457297))) (node (node (lf 97316511015053) (lf 954857689606094878) (lf 97316511015053) (lf 97316511015053)) (node (lf 93091568025198314593337380) (lf 1071946881670430756) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1827027) (lf 1153055654555844622) (lf 1827027) (lf 1827027)) (lf 3359063)) (node (node (lf 118209782210711) (lf 1008911881861595190) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953559197) (lf 936856485035114564) (lf 12953559197) (lf 12953559197)) (node (lf 7986815079) (lf 135250937036836) (lf 7986815079) (lf 7986815079)) (lf 85772108062744))) (node (node (node (lf 1543577607) (lf 123158188548160) (lf 1543577607) (lf 1543577607)) (node (lf 11745419399) (lf 1130494775464869902) (lf 11745419399) (lf 11745419399)) (node (lf 48933703852041) (lf 8559964864919107715080) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577896665) (lf 9076545771971115532324) (lf 16577896665) (lf 16577896665))) (node (node (lf 95118293082253) (lf 6641602569237720039448) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318524477583) (lf 1130534358420930582) (lf 97318524477583) (lf 97318524477583)) (node (lf 119311307530437) (lf 8560027917512914272268) (lf 119311307530437) (lf 119311307530437)) (node (lf 3309861) (lf 1044942872669356088) (lf 3309861) (lf 3309861))) (node (node (lf 14161191059) (lf 1008911880250982430) (lf 14161191059) (lf 14161191059)) (node (lf 65424633258007) (lf 1130517866820010022) (lf 65424633258007) (lf 65424633258007)) (node (lf 1153045214564909264) (lf 1153035863748902932) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3457393)) (node (node (lf 48929945329673) (lf 1130485978969063432) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953575599) (lf 1130517868967493702) (lf 12953575599) (lf 12953575599)) (node (lf 16577781959) (lf 114361021104176) (lf 16577781959) (lf 16577781959)) (lf 100066498150454))) (node (node (node (lf 11208417415) (lf 954846693550129168) (lf 11208417415) (lf 11208417415)) (node (lf 96768164659336) (lf 1130534357884059662) (lf 96768164659336) (lf 96768164659336)) (node (lf 114912455598217) (lf 1153012773199069192) (lf 114912455598217) (lf 114912455598217)) (node (lf 210014640652350) (lf 8560172045895129923620) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 87420906365067) (lf 1008911879848329240) (lf 87420906365067) (lf 87420906365067)) (node (lf 3288719377) (lf 16845946950) (lf 3288719377) (lf 3288719377)) (node (lf 1540279456911376406) (lf 6051207674188580175886) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 3408183) (lf 1153055658313941062) (lf 3408183) (lf 3408183))) (node (node (lf 117108525670533) (lf 7379517379178834346028) (lf 117108525670533) (lf 117108525670533)) (node (lf 1405154423445291032) (lf 891809493645049904) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1892547) (lf 7969732112650693017622) (lf 1892547) (lf 1892547)) (lf 3473789)) (node (node (lf 1269907) (lf 1130522262853320712) (lf 1269907) (lf 1269907)) (node (lf 140750441922748) (lf 1044949473161969744) (lf 140750441922748) (lf 140750441922748)) (node (lf 130307833233580) (lf 2097208) (lf 130307833233580) (lf 130307833233580)) (lf 819741998096760862))))) (node (node (node (node (node (lf 90117) (lf 123156242350110) (lf 90117) (lf 90117)) (node (lf 103364630364300) (lf 1130534357481406472) (lf 103364630364300) (lf 103364630364300)) (node (lf 1614019) (lf 1098992668690514000) (lf 1614019) (lf 1614019)) (node (lf 16040943791) (lf 130855037943876) (lf 16040943791) (lf 16040943791))) (node (node (lf 13745036271623) (lf 123155772473360) (lf 13745036271623) (lf 13745036271623)) (node (lf 1400875) (lf 140754333843470) (lf 1400875) (lf 1400875)) (node (lf 119311039013001) (lf 140746615619592) (lf 119311039013001) (lf 119311039013001)) (node (lf 17248813248) (lf 8560181053094384680996) (lf 17248813248) (lf 17248813248))) (node (node (lf 9731956871) (lf 1008923974476415000) (lf 9731956871) (lf 9731956871)) (node (lf 11879702701) (lf 15570526312) (lf 11879702701) (lf 11879702701)) (node (lf 119311441649815) (lf 9529917454) (lf 119311441649815) (lf 119311441649815)) (node (lf 3277113) (lf 8781713142954398154832) (lf 3277113) (lf 3277113))) (node (node (lf 7822230218758660702340) (lf 7896107278036934131756) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 417835) (lf 1130522265537675312) (lf 417835) (lf 417835)) (node (lf 1990851) (lf 9076536757075279380502) (lf 1990851) (lf 1990851)) (lf 3473791))) (node (node (node (lf 1335435) (lf 900815593925050414) (lf 1335435) (lf 1335435)) (node (lf 352291) (lf 85221546852364) (lf 352291) (lf 352291)) (node (lf 12027736550504451858498) (lf 1071984265065775208) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7986913395) (lf 135253889826896) (lf 7986913395) (lf 7986913395))) (node (node (lf 110511187370117) (lf 6715398548333900709904) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926403915789) (lf 1130517865612050452) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040730823) (lf 1153055654153191432) (lf 16040730823) (lf 16040730823)) (node (lf 3326217) (lf 792724797640802342) (lf 3326217) (lf 3326217))) (node (node (lf 26939175854089) (lf 900825489059938368) (lf 26939175854089) (lf 26939175854089)) (node (lf 16308920467) (lf 90170355810340) (lf 16308920467) (lf 16308920467)) (node (lf 119311441764553) (lf 7969732108252646506510) (lf 119311441764553) (lf 119311441764553)) (lf 3260741)) (node (node (lf 87421443301511) (lf 7084369478396991160372) (lf 87421443301511) (lf 87421443301511)) (node (lf 2056347) (lf 138002668585016) (lf 2056347) (lf 2056347)) (node (lf 15638241477) (lf 91270471270436) (lf 15638241477) (lf 15638241477)) (lf 819744752043212816))) (node (node (node (lf 10000343173) (lf 864791194952532022) (lf 10000343173) (lf 10000343173)) (node (lf 15369412773) (lf 1107970729880502284) (lf 15369412773) (lf 15369412773)) (node (lf 44535120453641) (lf 76974940848136) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023543) (lf 17181818990) (lf 2023543) (lf 2023543))) (node (node (lf 9887652990688889487364) (lf 963886878154211344) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941189349391) (lf 137998776074262) (lf 26941189349391) (lf 26941189349391)) (node (lf 14027399313) (lf 118756651761676) (lf 14027399313) (lf 14027399313)) (node (lf 3277079) (lf 8781587024572645507120) (lf 3277079) (lf 3277079))) (node (node (lf 114910844559497) (lf 7379481342685233922078) (lf 114910844559497) (lf 114910844559497)) (node (lf 1098981675319574692) (lf 1130538757407031332) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 137453853360282) (lf 9932570644) (lf 137453853360282) (lf 137453853360282)) (lf 3514795)) (node (node (lf 7896026202252887867526) (lf 954873085050814528) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362592311) (lf 1130531062973005892) (lf 4362592311) (lf 4362592311)) (node (lf 7449927719) (lf 108862791794726) (lf 7449927719) (lf 7449927719)) (lf 819744752580083736))) (node (node (node (lf 4764852231) (lf 963880277192015939) (lf 4764852231) (lf 4764852231)) (node (lf 8486322024707295297670) (lf 882790748645785614) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119310502125765) (lf 107761266884616) (lf 119310502125765) (lf 119310502125765)) (node (lf 17248985305) (lf 882795691481956388) (lf 17248985305) (lf 17248985305))) (node (node (lf 11610988677) (lf 6715398552731947221016) (lf 11610988677) (lf 11610988677)) (node (lf 8781505959783715651750) (lf 11007123492) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 134704470204565) (lf 1153011673955860492) (lf 134704470204565) (lf 134704470204565)) (node (lf 3260711) (lf 8560181070686570725444) (lf 3260711) (lf 3260711))) (node (node (lf 86321931657363) (lf 123159530684446) (lf 86321931657363) (lf 86321931657363)) (node (lf 855784546461073558) (lf 1130533259983028262) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 942181) (lf 10066788374) (lf 942181) (lf 942181)) (lf 3342709)) (node (node (lf 119307280507029) (lf 747682759421771784) (lf 119307280507029) (lf 119307280507029)) (node (lf 1581121) (lf 1130533262130511942) (lf 1581121) (lf 1581121)) (node (lf 1621353597059760200) (lf 135251742343216) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 14228357187)))) (node (node (node (node (lf 548871) (lf 810742501865848876) (lf 548871) (lf 548871)) (node (lf 157232243326990) (lf 140747891343368) (lf 157232243326990) (lf 157232243326990)) (node (lf 1459221259681833026) (lf 140751448268880) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 7449976913) (lf 114362497499206) (lf 7449976913) (lf 7449976913))) (node (node (lf 79791760533807327459983364) (lf 7379409277394614468624) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90068884478223274941366282) (lf 738675560972320788) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8560262142083443769480) (lf 9076680864566774104072) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 3219847) (lf 1153030367264423972) (lf 3219847) (lf 3219847))) (node (node (lf 96217938911371) (lf 123155906789406) (lf 96217938911371) (lf 96217938911371)) (node (lf 11879702673) (lf 15973179502) (lf 11879702673) (lf 11879702673)) (node (lf 135804116164759) (lf 118756785979406) (lf 135804116164759) (lf 135804116164759)) (node (lf 3506491) (lf 1153055659521900632) (lf 3506491) (lf 3506491))) (node (node (lf 30238650343447) (lf 954862088726413358) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548459) (lf 1130533260654116912) (lf 1548459) (lf 1548459)) (node (lf 7315726437) (lf 792716001547780118) (lf 7315726437) (lf 7315726437)) (lf 684626310546522128))) (node (node (node (lf 1089541) (lf 123156979630115) (lf 1089541) (lf 1089541)) (node (lf 1466531) (lf 891797947766325260) (lf 1466531) (lf 1466531)) (node (lf 14430052551) (lf 140754334580840) (lf 14430052551) (lf 14430052551)) (node (lf 16577880243) (lf 130856380121176) (lf 16577880243) (lf 16577880243))) (node (node (lf 13490069641) (lf 1008901983706660880) (lf 13490069641) (lf 13490069641)) (node (lf 90673421238059478307602444) (lf 1130533258775068692) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16040845511) (lf 6051198665889813790732) (lf 16040845511) (lf 16040845511)) (node (lf 3162383) (lf 1153030367398641702) (lf 3162383) (lf 3162383))) (node (node (lf 44531361882121) (lf 123158725361736) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325255864371) (lf 891802896575283236) (lf 64325255864371) (lf 64325255864371)) (node (lf 14564384921) (lf 9076536752677232869390) (lf 14564384921) (lf 14564384921)) (lf 3211591)) (node (node (lf 118207768879239) (lf 1008911881727377460) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362575917) (lf 138004547862584) (lf 4362575917) (lf 4362575917)) (node (lf 15906676901) (lf 108862657576996) (lf 15906676901) (lf 15906676901)) (lf 900809545336029200))) (node (node (node (lf 11074117765) (lf 963870386754863158) (lf 11074117765) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 698140415144149006) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852101) (lf 1152999579059339272) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577880247) (lf 747687701855387684) (lf 16577880247) (lf 16577880247))) (node (node (lf 86321394720907) (lf 963856092365504536) (lf 86321394720907) (lf 86321394720907)) (node (lf 25841409253391) (lf 936833944711200790) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101206673) (lf 135249326424076) (lf 15101206673) (lf 15101206673)) (node (lf 3440927) (lf 8781695110963702595632) (lf 3440927) (lf 3440927))) (node (node (lf 936845489248256140) (lf 7379508364282998194206) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1098981675319459988) (lf 1130500274633703462) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1827031) (lf 134150351650836) (lf 1827031) (lf 1827031)) (lf 3342691)) (node (node (lf 13745439023113) (lf 1008923977160769600) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228309039) (lf 1098986071620747332) (lf 4228309039) (lf 4228309039)) (node (lf 16040927463) (lf 130853024677926) (lf 16040927463) (lf 16040927463)) (lf 123156242300952))) (node (node (node (lf 9597689991) (lf 15034122307) (lf 9597689991) (lf 9597689991)) (node (lf 11879637129) (lf 1130517865209397262) (lf 11879637129) (lf 11879637129)) (node (lf 128107132035271) (lf 127552476479496) (lf 128107132035271) (lf 128107132035271)) (node (lf 140753999134936) (lf 1062939679261130788) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 17043571204107) (lf 7379508360984463310872) (lf 17043571204107) (lf 17043571204107)) (node (lf 8781505959233624260750) (lf 11812429872) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098995421161226388) (lf 1153035863212032012) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3375405) (lf 1153035866970128452) (lf 3375405) (lf 3375405))) (node (node (lf 117110136283283) (lf 7379481350381815316524) (lf 117110136283283) (lf 117110136283283)) (node (lf 1107989974220062870) (lf 1130537658029604902) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 106994141370981130044981282) (lf 127553416003606) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3342711)) (node (node (lf 972861642219094152) (lf 137997836550152) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1441187619047702576) (lf 1130537660177088582) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7449976939) (lf 13959299128) (lf 7449976939) (lf 7449976939)) (lf 15033663555)))) (node (node (node (node (lf 1204357) (lf 900827139401121836) (lf 1204357) (lf 1204357)) (node (lf 855771350710796430) (lf 1130484879725854732) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1459221259480481796) (lf 1130533263338471512) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449747505) (lf 130855172161606) (lf 7449747505) (lf 7449747505))) (node (node (lf 9740205143287027277828) (lf 6420241635954756255760) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 11745452171) (lf 1130500273425743892) (lf 11745452171) (lf 11745452171)) (node (lf 15906513037) (lf 1153030365385375752) (lf 15906513037) (lf 15906513037)) (node (lf 3350935) (lf 1153040262869221412) (lf 3350935) (lf 3350935))) (node (node (lf 10671480967) (lf 900815593455288366) (lf 10671480967) (lf 10671480967)) (node (lf 12953460881) (lf 16510050422) (lf 12953460881) (lf 12953460881)) (node (lf 8191327264458147414166) (lf 134149948997646) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3408193)) (node (node (lf 47830836371475) (lf 7896026214343152943150) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564843) (lf 1130538758212337712) (lf 1564843) (lf 1564843)) (node (lf 7852630117) (lf 8560172038198548529174) (lf 7852630117) (lf 7852630117)) (lf 85771571191824))) (node (node (node (lf 4630585349) (lf 819754099167117364) (lf 4630585349) (lf 4630585349)) (node (lf 10773132750418740527108) (lf 1130522263121756172) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8486466154191170060422) (lf 1099009161364930670) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564533) (lf 130857453863016) (lf 7852564533) (lf 7852564533))) (node (node (lf 1006739467) (lf 7379517363785671557136) (lf 1006739467) (lf 1006739467)) (node (lf 6936768500368374268044) (lf 1130538756333289492) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 122059750949006) (lf 1153003977374351372) (lf 122059750949006) (lf 122059750949006)) (node (lf 3375377) (lf 1153052357631524902) (lf 3375377) (lf 3375377))) (node (node (lf 10035389090457605750792) (lf 6715389548831227346974) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 64325255864341) (lf 1044925283906158628) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101272265) (lf 1153035863346249742) (lf 15101272265) (lf 15101272265)) (lf 3342663)) (node (node (lf 118209782145171) (lf 123159530864692) (lf 118209782145171) (lf 118209782145171)) (node (lf 499757) (lf 17181139000) (lf 499757) (lf 499757)) (node (lf 9003074085041038983332) (lf 129753378816036) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 123154966536208))) (node (node (node (lf 13221798021) (lf 900825489529700416) (lf 13221798021) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 738675560569667598) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166948361) (lf 7231799291609604079624) (lf 48933166948361) (lf 48933166948361)) (node (lf 1112522164304265398) (lf 8560036937906308562980) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 86321394720901) (lf 7895918115857467949080) (lf 86321394720901) (lf 86321394720901)) (node (lf 91277957943850287122169870) (lf 1130531059885998102) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430134419) (lf 7231862344203410636812) (lf 14430134419) (lf 14430134419)) (node (lf 3195173) (lf 1153055656837546032) (lf 3195173) (lf 3195173))) (node (node (lf 1543675923) (lf 954863187164315678) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 891803996086911014) (lf 31339772698647) (lf 31339772698647)) (node (lf 141302345490649) (lf 7305649324896429572116) (lf 141302345490649) (lf 141302345490649)) (lf 3309929)) (node (node (lf 48929945346057) (lf 1130481580922486792) (lf 48929945346057) (lf 48929945346057)) (node (lf 516143) (lf 140750642962500) (lf 516143) (lf 516143)) (node (lf 16577847527) (lf 11811618864) (lf 16577847527) (lf 16577847527)) (lf 94568940011564))) (node (node (node (lf 10134610055) (lf 6641512492847125954576) (lf 10134610055) (lf 10134610055)) (node (lf 15637815461) (lf 1130531059349127182) (lf 15637815461) (lf 15637815461)) (node (lf 128106595147913) (lf 17180983304) (lf 128106595147913) (lf 128106595147913)) (node (lf 2056427) (lf 140748494667812) (lf 2056427) (lf 2056427))) (node (node (lf 81604190059559036492267526) (lf 954863186761662488) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3288719405) (lf 13154607172) (lf 3288719405) (lf 3288719405)) (node (lf 48934106488855) (lf 81373390077966) (lf 48934106488855) (lf 48934106488855)) (node (lf 3408175) (lf 8560226107782356140102) (lf 3408175) (lf 3408175))) (node (node (lf 99516071190661) (lf 954862088592195628) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953558553) (lf 138000520904752) (lf 35737953558553) (lf 35737953558553)) (node (lf 1876131) (lf 738672806019235862) (lf 1876131) (lf 1876131)) (lf 3375485)) (node (node (lf 118757524668552) (lf 1130512367248523272) (lf 118757524668552) (lf 118757524668552)) (node (lf 141300197728433) (lf 140754334302278) (lf 141300197728433) (lf 141300197728433)) (node (lf 892973) (lf 15972810808) (lf 892973) (lf 892973)) (lf 810737553727979550)))) (node (node (node (node (lf 1204359) (lf 810743601377476654) (lf 1204359) (lf 1204359)) (node (lf 8191210140077751713934) (lf 738675560435449868) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15369674949) (lf 1130538760896692312) (lf 15369674949) (lf 15369674949)) (node (lf 7047094321) (lf 118761215164496) (lf 7047094321) (lf 7047094321))) (node (node (lf 110511187370119) (lf 7379472327789397770256) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926403964965) (lf 1130511268542185492) (lf 59926403964965) (lf 59926403964965)) (node (lf 129756332327052) (lf 1153040260990173192) (lf 129756332327052) (lf 129756332327052)) (node (lf 3178761) (lf 1153049058962374692) (lf 3178761) (lf 3178761))) (node (node (lf 1187857) (lf 123157383184436) (lf 1187857) (lf 1187857)) (node (lf 12282405043) (lf 747687708499165220) (lf 12282405043) (lf 12282405043)) (node (lf 48934106505241) (lf 6493992582353198022670) (lf 48934106505241) (lf 48934106505241)) (lf 3547567)) (node (node (lf 84023517546404981246148614) (lf 7896107279136445759534) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1466523) (lf 138001863180344) (lf 1466523) (lf 1466523)) (node (lf 7852564517) (lf 1153035863883120662) (lf 7852564517) (lf 7852564517)) (lf 783715955024183312))) (node (node (node (lf 2483200005) (lf 900827139937992756) (lf 2483200005) (lf 2483200005)) (node (lf 12148121765) (lf 1130533258238197772) (lf 12148121765) (lf 12148121765)) (node (lf 57729259987013) (lf 1130538762775740532) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547861) (lf 134156257230956) (lf 16443547861) (lf 16443547861))) (node (node (lf 765696608578928779) (lf 7896071233846752313360) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 8707709974640019669132) (lf 1130493676490096662) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436416017) (lf 9395699724) (lf 5436416017) (lf 5436416017)) (node (lf 3522833) (lf 1153029268558086192) (lf 3522833) (lf 3522833))) (node (node (lf 97316511015049) (lf 7895981169550786134046) (lf 97316511015049) (lf 97316511015049)) (node (lf 93091568025198314593337364) (lf 1130534359360454692) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2056415) (lf 82473304375316) (lf 2056415) (lf 2056415)) (lf 3424599)) (node (node (lf 118209782145159) (lf 7896107283534492270646) (lf 118209782145159) (lf 118209782145159)) (node (lf 12685058221) (lf 1130517868833275972) (lf 12685058221) (lf 12685058221)) (node (lf 7047274567) (lf 17181212708) (lf 7047274567) (lf 7047274567)) (lf 711652308504789016))) (node (node (node (lf 2617319431) (lf 123158187761728) (lf 2617319431) (lf 2617319431)) (node (lf 12282290311) (lf 792718756098211854) (lf 12282290311) (lf 12282290311)) (node (lf 57729796874249) (lf 1153003977105915912) (lf 57729796874249) (lf 57729796874249)) (node (lf 17249001705) (lf 1153012775078117412) (lf 17249001705) (lf 17249001705))) (node (node (lf 10537279629) (lf 6715389545532692463640) (lf 10537279629) (lf 10537279629)) (node (lf 131403519221927) (lf 1130537656955863062) (lf 131403519221927) (lf 131403519221927)) (node (lf 117112149942421) (lf 8707601870102859120652) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326245) (lf 140750642249784) (lf 3326245) (lf 3326245))) (node (node (lf 14161207443) (lf 954873082769113118) (lf 14161207443) (lf 14161207443)) (node (lf 65424633159703) (lf 972868789379727398) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709958062288) (lf 1153040261795479572) (lf 123709958062288) (lf 123709958062288)) (lf 3482023)) (node (node (lf 48932092846101) (lf 10402988040) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953575583) (lf 972886381565771846) (lf 12953575583) (lf 12953575583)) (node (lf 16577781927) (lf 118759067680816) (lf 16577781927) (lf 16577781927)) (lf 100066027659318))) (node (node (node (lf 13355901063) (lf 7895891089861657165840) (lf 13355901063) (lf 13355901063)) (node (lf 127555161342116) (lf 1098963530759962638) (lf 127555161342116) (lf 127555161342116)) (node (lf 128107668906181) (lf 1153018270757289992) (lf 128107668906181) (lf 128107668906181)) (node (lf 25636552766) (lf 9002893903664964468772) (lf 25636552766) (lf 25636552766))) (node (node (lf 96216999387275) (lf 954873082366459928) (lf 96216999387275) (lf 96216999387275)) (node (lf 35737416605713) (lf 13959913552) (lf 35737416605713) (lf 35737416605713)) (node (lf 1540295949585793046) (lf 1153003977508569102) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 3424567) (lf 1153040265822011472) (lf 3424567) (lf 3424567))) (node (node (lf 117110136348821) (lf 7896026213243641315372) (lf 117110136348821) (lf 117110136348821)) (node (lf 1405158271937331224) (lf 1130512369932877872) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1892515) (lf 8560027923010472411158) (lf 1892515) (lf 1892515)) (lf 3359103)) (node (node (lf 1269899) (lf 1044920334828765192) (lf 1269899) (lf 1269899)) (node (lf 140750441922736) (lf 1130531063778312272) (lf 140750441922736) (lf 140750441922736)) (node (lf 1957999) (lf 108864805060676) (lf 1957999) (lf 1957999)) (lf 864780749256523806))))) (node (node (node (node (node (lf 155653) (lf 123155906060318) (lf 155653) (lf 155653)) (node (lf 846763051944411276) (lf 1098963530357309448) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1630403) (lf 1130537660848177232) (lf 1630403) (lf 1630403)) (node (lf 16040911023) (lf 134153572876356) (lf 16040911023) (lf 16040911023))) (node (node (lf 40133315338247) (lf 6346391609265000529936) (lf 40133315338247) (lf 40133315338247)) (node (lf 3154485291) (lf 1130485979774369812) (lf 3154485291) (lf 3154485291)) (node (lf 128107132035209) (lf 7305793433487435923464) (lf 128107132035209) (lf 128107132035209)) (node (lf 3162371) (lf 8707755005684329529380) (lf 3162371) (lf 3162371))) (node (node (lf 96217938927759) (lf 900806797362266142) (lf 96217938927759) (lf 96217938927759)) (node (lf 106114751783085) (lf 16846225512) (lf 106114751783085) (lf 106114751783085)) (node (lf 135804250415255) (lf 107761669537806) (lf 135804250415255) (lf 135804250415255)) (node (lf 3359035) (lf 1153052360450097232) (lf 3359035) (lf 3359035))) (node (node (lf 7822230220957683957892) (lf 1008916279237083180) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1414164371881738282) (lf 1044931880975925296) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1990819) (lf 1153011674626949142) (lf 1990819) (lf 1990819)) (lf 3506559))) (node (node (node (lf 1597579) (lf 900815587818102830) (lf 1597579) (lf 1597579)) (node (lf 1351843) (lf 137998104985612) (lf 1351843) (lf 1351843)) (node (lf 12027664485213765386246) (lf 1130534363923857512) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16577896691) (lf 17181573200) (lf 16577896691) (lf 16577896691))) (node (node (lf 13490004101) (lf 7084333429808762830864) (lf 13490004101) (lf 13490004101)) (node (lf 90673421238059478307651620) (lf 972862741596012564) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027382927) (lf 78074720927756) (lf 14027382927) (lf 14027382927)) (node (lf 3195149) (lf 9076590809066900946982) (lf 3195149) (lf 3195149))) (node (node (lf 44531361898505) (lf 123158188490816) (lf 44531361898505) (lf 44531361898505)) (node (lf 1482805) (lf 137999715598372) (lf 1482805) (lf 1482805)) (node (lf 14564384981) (lf 8560027918612425900046) (lf 14564384981) (lf 14564384981)) (lf 3293509)) (node (node (lf 100615985504407) (lf 7379517383576880857140) (lf 100615985504407) (lf 100615985504407)) (node (lf 9224227824150015983770) (lf 118757658394680) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15638241445) (lf 96768029491236) (lf 15638241445) (lf 15638241445)) (lf 819734301515366416))) (node (node (node (lf 11074084997) (lf 900819991971561526) (lf 11074084997) (lf 11074084997)) (node (lf 15369281669) (lf 1130538755796418572) (lf 15369281669) (lf 15369281669)) (node (lf 57730333745223) (lf 9076428662987640897544) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986896983) (lf 135256305746036) (lf 7986896983) (lf 7986896983))) (node (node (lf 1206973497100812292) (lf 123159530569744) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 26941189316623) (lf 882790749182656534) (lf 26941189316623) (lf 26941189316623)) (node (lf 15101206673) (lf 127552744914956) (lf 15101206673) (lf 15101206673)) (node (lf 3424537) (lf 1153035865627951152) (lf 3424537) (lf 3424537))) (node (node (lf 792713258540826760) (lf 954858789117739038) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1098981675319574676) (lf 140748495478820) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 15101321431) (lf 107762072190996) (lf 15101321431) (lf 15101321431)) (lf 3162467)) (node (node (lf 7896026205551489900678) (lf 1008916280579260480) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362592303) (lf 1130533261996294212) (lf 4362592303) (lf 4362592303)) (node (lf 7986798663) (lf 114360350015526) (lf 7986798663) (lf 7986798663)) (lf 864780748853870616))) (node (node (node (lf 2617434119) (lf 963880284506996808) (lf 2617434119) (lf 2617434119)) (node (lf 11879637157) (lf 1130511268139532302) (lf 11879637157) (lf 11879637157)) (node (lf 128106595147973) (lf 108860778528776) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443580633) (lf 891802890870915108) (lf 16443580633) (lf 16443580633))) (node (node (lf 11611119757) (lf 7379481339386699038744) (lf 11611119757) (lf 11611119757)) (node (lf 8781442908838841073806) (lf 16845668388) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1098997070630109380) (lf 1153012773467504652) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3309863) (lf 1153030369411907652) (lf 3309863) (lf 3309863))) (node (node (lf 117108257235091) (lf 1008923974879068190) (lf 117108257235091) (lf 117108257235091)) (node (lf 1107989974220161190) (lf 1071947981182058534) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 827427) (lf 108861718052886) (lf 827427) (lf 827427)) (lf 3162487)) (node (node (lf 119307280507017) (lf 1130494775062216712) (lf 119307280507017) (lf 119307280507017)) (node (lf 11806208975238779568176) (lf 1071965573368102982) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1908967) (lf 17181311024) (lf 1908967) (lf 1908967)) (lf 117658684194902)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819749701120606252) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 157234323775510) (lf 140754333794312) (lf 157234323775510) (lf 157234323775510)) (node (lf 1459205866317692932) (lf 140754334384208) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 7449976881) (lf 118760544075846) (lf 7449976881) (lf 7449976881))) (node (node (lf 9740205138888510980100) (lf 954849992085061648) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11745468587) (lf 1130493676355878932) (lf 11745468587) (lf 11745468587)) (node (lf 8560262142083443753096) (lf 1153029265873731592) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 3285391) (lf 8560262117887677497380) (lf 3285391) (lf 3285391))) (node (node (lf 10671480971) (lf 900814493943660588) (lf 10671480971) (lf 10671480971)) (node (lf 12953460909) (lf 16846274670) (lf 12953460909) (lf 12953460909)) (node (lf 135804653068487) (lf 127552879132686) (lf 135804653068487) (lf 135804653068487)) (node (lf 3522875) (lf 8781713156148537688168) (lf 3522875) (lf 3522875))) (node (node (lf 47830836387863) (lf 1008905284254859310) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548443) (lf 1071953478740197424) (lf 1548443) (lf 1548443)) (node (lf 7852597349) (lf 9076590800270807924758) (lf 7852597349) (lf 7852597349)) (lf 684626312694005776))) (node (node (node (lf 872488965) (lf 123156980588590) (lf 872488965) (lf 872488965)) (node (lf 1351717) (lf 1130512367516958732) (lf 1351717) (lf 1351717)) (node (lf 13490512007) (lf 1130534364192292972) (lf 13490512007) (lf 13490512007)) (node (lf 9224480056519836713138) (lf 134154915053656) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13490135177) (lf 7379508356586416799760) (lf 13490135177) (lf 13490135177)) (node (lf 97318390243469) (lf 1071941933398343700) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966907023) (lf 1153002877862707212) (lf 14966907023) (lf 14966907023)) (node (lf 3244303) (lf 1153035864956862502) (lf 3244303) (lf 3244303))) (node (node (lf 44533509398541) (lf 15034122396) (lf 44533509398541) (lf 44533509398541)) (node (lf 64324987412517) (lf 1130512369127571492) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101272277) (lf 1153011674090078222) (lf 15101272277) (lf 15101272277)) (lf 3227975)) (node (node (lf 118209782161559) (lf 954873084245508148) (lf 118209782161559) (lf 118209782161559)) (node (lf 532541) (lf 138004682096696) (lf 532541) (lf 532541)) (node (lf 16443547845) (lf 114360215797796) (lf 16443547845) (lf 16443547845)) (lf 900827137522073616))) (node (node (node (lf 13221601413) (lf 963877534855512118) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 1130485979371716622) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 1153002877594271752) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781975) (lf 7231871364596804927524) (lf 16577781975) (lf 16577781975))) (node (node (lf 95117487743115) (lf 123155772538904) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026049777679) (lf 972862741730230294) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430150867) (lf 17181016076) (lf 14430150867) (lf 14430150867)) (node (lf 3473695) (lf 8781713125362212110384) (lf 3473695) (lf 3473695))) (node (node (lf 936845489248256136) (lf 954862087652671518) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1499191) (lf 137999849816102) (lf 1499191) (lf 1499191)) (node (lf 14967038111) (lf 135249863294996) (lf 14967038111) (lf 14967038111)) (lf 3178857)) (node (node (lf 31337759301653) (lf 1008923977697640520) (lf 31337759301653) (lf 31337759301653)) (node (lf 4228309023) (lf 1130537660042870852) (lf 4228309023) (lf 4228309023)) (node (lf 16577798375) (lf 134151559610406) (lf 16577798375) (lf 16577798375)) (lf 123155503407128))) (node (node (node (lf 10134560903) (lf 123159664312387) (lf 10134560903) (lf 10134560903)) (node (lf 15637815463) (lf 972862741193359374) (lf 15637815463) (lf 15637815463)) (node (lf 114912455614601) (lf 129751499767816) (lf 114912455614601) (lf 114912455614601)) (node (lf 135256306680024) (lf 1071946878650089508) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 25840603766799) (lf 954862087250018328) (lf 25840603766799) (lf 25840603766799)) (node (lf 1450033) (lf 16845766704) (lf 1450033) (lf 1450033)) (node (lf 1098997070629994644) (lf 1153040261258608652) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3391789) (lf 1153040265016705092) (lf 3391789) (lf 3391789))) (node (node (lf 86321931657349) (lf 7895990184446622285868) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653868811560468630) (lf 1130538757541249062) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892581) (lf 135249997512726) (lf 1892581) (lf 1892581)) (lf 3449251)) (node (node (lf 118757524684948) (lf 882790748243132424) (lf 118757524684948) (lf 118757524684948)) (node (lf 1441187619047669808) (lf 1107994370387132486) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16040960235) (lf 14496235576) (lf 16040960235) (lf 16040960235)) (lf 15033983132)))) (node (node (node (node (lf 1335429) (lf 123156846370860) (lf 1335429) (lf 1335429)) (node (lf 999886538786652302) (lf 698140415009931276) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 14295834821) (lf 1071975468972752984) (lf 14295834821) (lf 14295834821)) (node (lf 7315726417) (lf 134153707094086) (lf 7315726417) (lf 7315726417))) (node (node (lf 9731907719) (lf 6641602564839673528336) (lf 9731907719) (lf 9731907719)) (node (lf 15772016811) (lf 85222083723284) (lf 15772016811) (lf 15772016811)) (node (lf 15906414733) (lf 8560226073697495678984) (lf 15906414733) (lf 15906414733)) (node (lf 3449251) (lf 8707908128071660404772) (lf 3449251) (lf 3449251))) (node (node (lf 11745222791) (lf 963865988238589998) (lf 11745222791) (lf 11745222791)) (node (lf 864788446912544912) (lf 16846340214) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9076798002144061571222) (lf 135249460641806) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3440961)) (node (node (lf 30238650327047) (lf 1008906383766503470) (lf 30238650327047) (lf 30238650327047)) (node (lf 1564827) (lf 140749300785200) (lf 1564827) (lf 1564827)) (node (lf 7315693637) (lf 1153029266813255702) (lf 7315693637) (lf 7315693637)) (lf 711647910458277904))) (node (node (node (lf 1409392645) (lf 819754092724666420) (lf 1409392645) (lf 1409392645)) (node (lf 10773348927599370608674) (lf 1044920335097200652) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1646665) (lf 1130537662861443182) (lf 1646665) (lf 1646665)) (node (lf 1675403390463279156) (lf 135255500439656) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 2885804043) (lf 7896026197850478526480) (lf 2885804043) (lf 2885804043)) (node (lf 8707709976289488486564) (lf 140747891441684) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130856783577230) (lf 90169349013516) (lf 130856783577230) (lf 130856783577230)) (node (lf 3408145) (lf 1153055656166457382) (lf 3408145) (lf 3408145))) (node (node (lf 10035389090457605734408) (lf 7084324430306089467934) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 64324987297813) (lf 1062939682415673380) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101272217) (lf 1153040261392826382) (lf 15101272217) (lf 15101272217)) (lf 3424585)) (node (node (lf 100615985488007) (lf 1008923976355463220) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953559221) (lf 891820488761327684) (lf 12953559221) (lf 12953559221)) (node (lf 1892455) (lf 130852890460196) (lf 1892455) (lf 1892455)) (lf 123158389719056))) (node (node (node (lf 1105927) (lf 900827140743299136) (lf 1105927) (lf 1105927)) (node (lf 10847144912192639614982) (lf 1130493675953225742) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259970569) (lf 7305586267904576503816) (lf 57729259970569) (lf 57729259970569)) (node (lf 17249001717) (lf 8707610890496253411364) (lf 17249001717) (lf 17249001717))) (node (node (lf 95117487743109) (lf 1008893188150378520) (lf 95117487743109) (lf 95117487743109)) (node (lf 91277957943850287122137102) (lf 1130533258909286422) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16309182611) (lf 7305649320498383061004) (lf 16309182611) (lf 16309182611)) (node (lf 3227941) (lf 1153056756349190192) (lf 3227941) (lf 3227941))) (node (node (lf 1234013787166769171) (lf 1008906382692761630) (lf 1234013787166769171) (lf 1234013787166769171)) (node (lf 65424767508519) (lf 1130512369261789222) (lf 65424767508519) (lf 65424767508519)) (node (lf 141302345490641) (lf 7969732111551181389844) (lf 141302345490641) (lf 141302345490641)) (lf 3285391)) (node (node (lf 48932092846103) (lf 698139315229851656) (lf 48932092846103) (lf 48932092846103)) (node (lf 516127) (lf 140754334285892) (lf 516127) (lf 516127)) (node (lf 16040911047) (lf 107763951239216) (lf 16040911047) (lf 16040911047)) (lf 95668451639342))) (node (node (node (lf 11208351879) (lf 6715299469142098378768) (lf 11208351879) (lf 11208351879)) (node (lf 15637717129) (lf 1062934733740933134) (lf 15637717129) (lf 15637717129)) (node (lf 119311039013061) (lf 1153011673687425032) (lf 119311039013061) (lf 119311039013061)) (node (lf 7852630077) (lf 7305793448880598712356) (lf 7852630077) (lf 7852630077))) (node (node (lf 9961376916589078724614) (lf 7896026202248525037592) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 35737416622097) (lf 16845930564) (lf 35737416622097) (lf 35737416622097)) (node (lf 65426915254295) (lf 6051198666989325418510) (lf 65426915254295) (lf 65426915254295)) (node (lf 3457327) (lf 1153035867104346182) (lf 3457327) (lf 3457327))) (node (node (lf 117110136316053) (lf 7896017206044386557996) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737953542169) (lf 882802294390292528) (lf 35737953542169) (lf 35737953542169)) (node (lf 1925351) (lf 7231862349700968775702) (lf 1925351) (lf 1925351)) (lf 3391869)) (node (node (lf 1286299) (lf 936833943771676680) (lf 1286299) (lf 1286299)) (node (lf 106115624304816) (lf 972891879123910736) (lf 106115624304816) (lf 106115624304816)) (node (lf 15906726061) (lf 16375513144) (lf 15906726061) (lf 15906726061)) (lf 810734798842003486)))) (node (node (node (node (lf 1335431) (lf 819750800632234030) (lf 1335431) (lf 1335431)) (node (lf 1335331) (lf 747682759690207244) (lf 1335331) (lf 1335331)) (node (lf 14295801989) (lf 140751985139800) (lf 14295801989) (lf 14295801989)) (node (lf 1657385143260282928) (lf 127557308317776) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 13490004103) (lf 954857688666570768) (lf 13490004103) (lf 13490004103)) (node (lf 26941055082509) (lf 891797948303196180) (lf 26941055082509) (lf 26941055082509)) (node (lf 15839395980) (lf 9076842994153359736840) (lf 15839395980) (lf 15839395980)) (node (lf 3211529) (lf 9003074047650059616292) (lf 3211529) (lf 3211529))) (node (node (lf 9346855575561) (lf 900819991501799478) (lf 9346855575561) (lf 9346855575561)) (node (lf 12148170899) (lf 1130494776941264932) (lf 12148170899) (lf 12148170899)) (node (lf 1549287205854838808) (lf 738668407972724750) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3178821)) (node (node (lf 87421443301523) (lf 1008916279371300910) (lf 87421443301523) (lf 87421443301523)) (node (lf 2056371) (lf 108862053597240) (lf 2056371) (lf 2056371)) (node (lf 6778560549) (lf 1153040261929697302) (lf 6778560549) (lf 6778560549)) (lf 783705504496336912))) (node (node (node (lf 4630683653) (lf 123157383241780) (lf 4630683653) (lf 4630683653)) (node (lf 11611185285) (lf 1071941932861472780) (lf 11611185285) (lf 11611185285)) (node (lf 40136939708425) (lf 140753864188020) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547829) (lf 135255768875116) (lf 16443547829) (lf 16443547829))) (node (node (lf 1155085) (lf 1008911879311458320) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488437388) (lf 747682760361295894) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712329) (lf 107761535320076) (lf 1712329) (lf 1712329)) (node (lf 3391763) (lf 1153030368069730352) (lf 3391763) (lf 3391763))) (node (node (lf 114908697059465) (lf 1008900885134540830) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702859460757) (lf 1098968479434702884) (lf 134702859460757) (lf 134702859460757)) (node (lf 1826971) (lf 90169885884436) (lf 1826971) (lf 1826971)) (lf 3490135)) (node (node (lf 6715326495144419672198) (lf 1008916279908171830) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12685058205) (lf 972885282054144068) (lf 12685058205) (lf 12685058205)) (node (lf 7047274535) (lf 96768163708966) (lf 7047274535) (lf 7047274535)) (lf 774708756306296856))) (node (node (node (lf 4764803079) (lf 123158390112320) (lf 4764803079) (lf 4764803079)) (node (lf 15503646887) (lf 1130500273023090702) (lf 15503646887) (lf 15503646887)) (node (lf 57730333745161) (lf 90169080578056) (lf 57730333745161) (lf 57730333745161)) (node (lf 17249001689) (lf 7305703376888051138596) (lf 17249001689) (lf 17249001689))) (node (node (lf 11611021453) (lf 7379472332187444281368) (lf 11611021453) (lf 11611021453)) (node (lf 131404458762415) (lf 1130538756467507222) (lf 131404458762415) (lf 131404458762415)) (node (lf 134704738771141) (lf 8781388846397831544844) (lf 134704738771141) (lf 134704738771141)) (node (lf 3162407) (lf 1044949469739221048) (lf 3162407) (lf 3162407))) (node (node (lf 7748434236364146507923) (lf 7896107270340352737310) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93694038668630720082395158) (lf 1130522264866586662) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 140752589668568) (lf 90170020102166) (lf 140752589668568) (lf 140752589668568)) (lf 3195253)) (node (node (lf 48932092846089) (lf 16845438984) (lf 48932092846089) (lf 48932092846089)) (node (lf 12819292335) (lf 1130522267014070342) (lf 12819292335) (lf 12819292335)) (node (lf 15503777959) (lf 129754184122416) (lf 15503777959) (lf 15503777959)) (lf 105564056289344))) (node (node (node (lf 13356032135) (lf 1008889889078575120) (lf 13356032135) (lf 13356032135)) (node (lf 127554490237064) (lf 1130537656418992142) (lf 127554490237064) (lf 127554490237064)) (node (lf 119310502109321) (lf 882780298319167496) (lf 119310502109321) (lf 119310502109321)) (node (lf 25636487230) (lf 9076680879959936892964) (lf 25636487230) (lf 25636487230))) (node (node (lf 9731956875) (lf 7896107267041817853976) (lf 9731956875) (lf 9731956875)) (node (lf 4362477613) (lf 16846028880) (lf 4362477613) (lf 4362477613)) (node (lf 119311441748167) (lf 90169483231246) (lf 119311441748167) (lf 119311441748167)) (node (lf 3506487) (lf 8707908152260916215888) (lf 3506487) (lf 3506487))) (node (node (lf 6641530511650192507012) (lf 1008906383632285740) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1405158271937314840) (lf 936845489918836784) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1990891) (lf 8707601875600417259542) (lf 1990891) (lf 1990891)) (lf 3383707)) (node (node (lf 103914386137229) (lf 1130531058946473992) (lf 103914386137229) (lf 103914386137229)) (node (lf 140750441906352) (lf 1130533262801600592) (lf 140750441906352) (lf 140750441906352)) (node (lf 909419) (lf 114362363281476) (lf 909419) (lf 909419)) (lf 900809546275553310))))) (node (node (node (node (node (lf 90119) (lf 783720904101576748) (lf 90119) (lf 90119)) (node (lf 1302559) (lf 1130537656016338952) (lf 1302559) (lf 1302559)) (node (lf 1728707) (lf 1107999867945271376) (lf 1728707) (lf 1728707)) (node (lf 131407344877742) (lf 135253084520516) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 40133852274697) (lf 6420178585559972954128) (lf 40133852274697) (lf 40133852274697)) (node (lf 3020251147) (lf 10403086356) (lf 3020251147) (lf 3020251147)) (node (lf 8560262142083443769540) (lf 7674728314962298044424) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 3187075) (lf 9002902910864219226148) (lf 3187075) (lf 3187075))) (node (node (lf 10671497359) (lf 116558837022750) (lf 10671497359) (lf 10671497359)) (node (lf 97318524526737) (lf 15838961772) (lf 97318524526737) (lf 97318524526737)) (node (lf 135804116164807) (lf 108861181181966) (lf 135804116164807) (lf 135804116164807)) (node (lf 3391803) (lf 1153055658985029712) (lf 3391803) (lf 3391803))) (node (node (lf 7822230220957885309060) (lf 123159530799148) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564861) (lf 1130531061630828592) (lf 1564861) (lf 1564861)) (node (lf 8929278100447367282850) (lf 6494001593950499291158) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3539327))) (node (node (node (lf 1335443) (lf 900827139535339566) (lf 1335443) (lf 1335443)) (node (lf 1368227) (lf 882790748511567884) (lf 1368227) (lf 1368227)) (node (lf 12027736542807803314182) (lf 1130537662458789992) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443662547) (lf 127557845188696) (lf 16443662547) (lf 16443662547))) (node (node (lf 10268844169) (lf 7379481334988652527632) (lf 10268844169) (lf 10268844169)) (node (lf 90673421184014633310388236) (lf 1130522263658627092) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14966988943) (lf 1152999579327774732) (lf 14966988943) (lf 14966988943)) (node (lf 3244301) (lf 1153018272770555942) (lf 3244301) (lf 3244301))) (node (node (lf 44533509398543) (lf 116561655595080) (lf 44533509398543) (lf 44533509398543)) (node (lf 31339638579237) (lf 882795697320525860) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441764505) (lf 8781388847497343172622) (lf 119311441764505) (lf 119311441764505)) (lf 3342661)) (node (node (lf 118208171548823) (lf 7896026217641687826484) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548349) (lf 138003205521464) (lf 1548349) (lf 1548349)) (node (lf 16443613413) (lf 11006312484) (lf 16443613413) (lf 16443613413)) (lf 864780748316999696))) (node (node (node (lf 13221568645) (lf 900827140072210486) (lf 13221568645) (lf 13221568645)) (node (lf 99517413499013) (lf 140747891376140) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166964745) (lf 1152998479547695112) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986667575) (lf 17181868148) (lf 7986667575) (lf 7986667575))) (node (node (lf 9887652990688889487364) (lf 1008923973939544080) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 61026184060967) (lf 1130511268676403222) (lf 61026184060967) (lf 61026184060967)) (node (lf 15101206729) (lf 129751768203276) (lf 15101206729) (lf 15101206729)) (node (lf 3359007) (lf 1153040263674527792) (lf 3359007) (lf 3359007))) (node (node (lf 936828446616682632) (lf 7895990176750040891422) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1098977826827436180) (lf 140754334023716) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1843423) (lf 118757188632596) (lf 1843423) (lf 1843423)) (lf 3195235)) (node (node (lf 7896026205551422750854) (lf 963886881375436864) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362592287) (lf 1071964473856475204) (lf 4362592287) (lf 4362592287)) (node (lf 7986798631) (lf 118758396592166) (lf 7986798631) (lf 7986798631)) (lf 900827138058944536))) (node (node (node (lf 4764917767) (lf 123158724673603) (lf 4764917767) (lf 4764917767)) (node (lf 11208532105) (lf 891797947900542990) (lf 11208532105) (lf 11208532105)) (node (lf 110514274869385) (lf 114358336749576) (lf 110514274869385) (lf 110514274869385)) (node (lf 17248887001) (lf 972867685371543588) (lf 17248887001) (lf 17248887001))) (node (node (lf 6346382602072256233604) (lf 7895990173451506008088) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8781505959783715651726) (lf 11141341222) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 972894631594852500) (lf 1153018271025725452) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3326247) (lf 8560226106682844512324) (lf 3326247) (lf 3326247))) (node (node (lf 99516339626131) (lf 6715398563727063498796) (lf 99516339626131) (lf 99516339626131)) (node (lf 1107989974220161174) (lf 1130534359494672422) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 942183) (lf 114359276273686) (lf 942183) (lf 942183)) (lf 3252619)) (node (node (lf 119307280490633) (lf 1130500272620437512) (lf 119307280490633) (lf 119307280490633)) (node (lf 11806208975238779568176) (lf 1130534361642156102) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1908965) (lf 13153894456) (lf 1908965) (lf 1908965)) (lf 117658213859395)))) (node (node (node (node (lf 1106053) (lf 864785697394393132) (lf 1106053) (lf 1106053)) (node (lf 157234323775502) (lf 698136016963354636) (lf 157234323775502) (lf 157234323775502)) (node (lf 11953940559313576148996) (lf 1044953871208480856) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449944145) (lf 127556637229126) (lf 7449944145) (lf 7449944145))) (node (node (lf 9740205143286557491204) (lf 7895918111459421437968) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11611234443) (lf 1130494775867523092) (lf 11611234443) (lf 11611234443)) (node (lf 15906513093) (lf 7674737322161552801800) (lf 15906513093) (lf 15906513093)) (node (lf 3293443) (lf 8781623046772594769956) (lf 3293443) (lf 3293443))) (node (node (lf 11745222795) (lf 116559776546860) (lf 11745222795) (lf 11745222795)) (node (lf 11879686289) (lf 16375832692) (lf 11879686289) (lf 11879686289)) (node (lf 135804116066455) (lf 129751902421006) (lf 135804116066455) (lf 135804116066455)) (node (lf 3350935) (lf 1153052362329145452) (lf 3350935) (lf 3350935))) (node (node (lf 47832447000599) (lf 7379517380278345973806) (lf 47832447000599) (lf 47832447000599)) (node (lf 2056381) (lf 1130534360165761072) (lf 2056381) (lf 2056381)) (node (lf 7047258181) (lf 1153018271696814102) (lf 7047258181) (lf 7047258181)) (lf 878285499884830736))) (node (node (node (lf 1409359877) (lf 123156979802158) (lf 1409359877) (lf 1409359877)) (node (lf 29140078338053) (lf 936833944040112140) (lf 29140078338053) (lf 29140078338053)) (node (lf 15503909063) (lf 1130537662727225452) (lf 15503909063) (lf 15503909063)) (node (lf 2007157) (lf 135254426697816) (lf 2007157) (lf 2007157))) (node (node (lf 7379382255801213173892) (lf 7896017190651223769104) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130304007577765) (lf 1130534358286712852) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040648847) (lf 82472767504396) (lf 16040648847) (lf 16040648847)) (node (lf 3293455) (lf 1153040263003439142) (lf 3293455) (lf 3293455))) (node (node (lf 44533509398537) (lf 123159664885846) (lf 44533509398537) (lf 44533509398537)) (node (lf 31339638464533) (lf 972867689868099620) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307448473) (lf 1153012773601722382) (lf 119311307448473) (lf 119311307448473)) (lf 3260743)) (node (node (lf 100615985488019) (lf 7896107282434980642868) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094074925) (lf 138005084799032) (lf 4094074925) (lf 4094074925)) (node (lf 16443547813) (lf 118758262374436) (lf 16443547813) (lf 16443547813)) (lf 116559172468752))) (node (node (node (lf 11074183301) (lf 123157517459510) (lf 11074183301) (lf 11074183301)) (node (lf 10846928735012479320070) (lf 10403037198) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120437257) (lf 82472499068936) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781943) (lf 7305658340891777351716) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731940491) (lf 7379409281792660979736) (lf 9731940491) (lf 9731940491)) (node (lf 91276186993368266130636814) (lf 1130522263792844822) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16309199059) (lf 6125057699778824273932) (lf 16309199059) (lf 16309199059)) (node (lf 3490079) (lf 1153051258790969392) (lf 3490079) (lf 3490079))) (node (node (lf 936845489248239752) (lf 1008905283181117470) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 31339772796967) (lf 882796796832153638) (lf 31339772796967) (lf 31339772796967)) (node (lf 1826975) (lf 17181081620) (lf 1826975) (lf 1826975)) (lf 3211625)) (node (node (lf 48929945346069) (lf 698134917183275016) (lf 48929945346069) (lf 48929945346069)) (node (lf 516151) (lf 1107993270875504708) (lf 516151) (lf 516151)) (node (lf 15638257863) (lf 135251071254566) (lf 15638257863) (lf 15638257863)) (lf 89620802142238))) (node (node (node (lf 11208302727) (lf 6346364587667236257808) (lf 11208302727) (lf 11208302727)) (node (lf 15637733513) (lf 1130522263255973902) (lf 15637733513) (lf 15637733513)) (node (lf 128107668906183) (lf 134149546344456) (lf 128107668906183) (lf 128107668906183)) (node (lf 140753864818904) (lf 1098968476816965668) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 25840603750411) (lf 1008905282778464280) (lf 25840603750411) (lf 25840603750411)) (node (lf 35737416622125) (lf 1269816) (lf 35737416622125) (lf 35737416622125)) (node (lf 1761367) (lf 1153051256375050252) (lf 1761367) (lf 1761367)) (node (lf 3457325) (lf 9076843027138708570180) (lf 3457325) (lf 3457325))) (node (node (lf 99516339658901) (lf 1008901985585709100) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737953558581) (lf 140748629696550) (lf 35737953558581) (lf 35737953558581)) (node (lf 1925349) (lf 17181098006) (lf 1925349) (lf 1925349)) (lf 3187075)) (node (node (lf 972861642219094152) (lf 1130511267736879112) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1441187618913452080) (lf 1130538759688732742) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1126030764565946538) (lf 15570108472) (lf 1126030764565946538) (lf 1126030764565946538)) (lf 774708756708950046)))) (node (node (node (node (lf 1597573) (lf 123156845584428) (lf 1597573) (lf 1597573)) (node (lf 999903581552459926) (lf 10403020812) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15369576645) (lf 1130534362850115672) (lf 15369576645) (lf 15369576645)) (node (lf 7315726385) (lf 135253218738246) (lf 7315726385) (lf 7315726385))) (node (node (lf 110510650499207) (lf 6715389541134645952528) (lf 110510650499207) (lf 110510650499207)) (node (lf 1417261) (lf 137998641856532) (lf 1417261) (lf 1417261)) (node (lf 15839396036) (lf 9076734907762302648328) (lf 15839396036) (lf 15839396036)) (node (lf 3482023) (lf 9003056033251550101540) (lf 3482023) (lf 3482023))) (node (node (lf 11745353871) (lf 123156980531246) (lf 11745353871) (lf 11745353871)) (node (lf 1466419) (lf 2097307) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 17181032462) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3473729)) (node (node (lf 47832447049751) (lf 7379562416274619760686) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056383) (lf 140754334122032) (lf 2056383) (lf 2056383)) (node (lf 7315693605) (lf 1153030366324899862) (lf 7315693605) (lf 7315693605)) (lf 774708755769425936))) (node (node (node (lf 2483134469) (lf 864790095440904244) (lf 2483134469) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 1130531059214909452) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120453701) (lf 1130538762373087342) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443662549) (lf 17181769832) (lf 16443662549) (lf 16443662549))) (node (node (lf 9597722763) (lf 1008906381753237520) (lf 9597722763) (lf 9597722763)) (node (lf 8707655931444491223180) (lf 16845553686) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130856783495310) (lf 91268860657676) (lf 130856783495310) (lf 130856783495310)) (node (lf 3440913) (lf 1107982273275691056) (lf 3440913) (lf 3440913))) (node (node (lf 79724190736521) (lf 7379472335485979164702) (lf 79724190736521) (lf 79724190736521)) (node (lf 93089501971846011145191444) (lf 1130533259848810532) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14564270233) (lf 1153052356020912142) (lf 14564270233) (lf 14564270233)) (lf 3539273)) (node (node (lf 118208171532423) (lf 7379562420672666271798) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953559213) (lf 1130512371275055172) (lf 12953559213) (lf 12953559213)) (node (lf 7449944167) (lf 134151425392676) (lf 7449944167) (lf 7449944167)) (lf 89620667891736))) (node (node (node (lf 1006706695) (lf 116561117995072) (lf 1006706695) (lf 1006706695)) (node (lf 12282355879) (lf 747682759824424974) (lf 12282355879) (lf 12282355879)) (node (lf 57730333810761) (lf 7674521149379438624776) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577896681) (lf 9002758795676143108132) (lf 16577896681) (lf 16577896681))) (node (node (lf 9731940485) (lf 6420241640352802766872) (lf 9731940485) (lf 9731940485)) (node (lf 97318524510375) (lf 1071941933532561430) (lf 97318524510375) (lf 97318524510375)) (node (lf 8929188018558074372242) (lf 7969732107153134878732) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 3260709) (lf 936856480001851448) (lf 3260709) (lf 3260709))) (node (node (lf 10134659219) (lf 954868684722536478) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508503) (lf 936839992360697894) (lf 65424767508503) (lf 65424767508503)) (node (lf 141302345441489) (lf 8560027921910960783380) (lf 141302345441489) (lf 141302345441489)) (lf 3375473)) (node (node (lf 31337759285257) (lf 1130484879457419272) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953575607) (lf 936857584546742342) (lf 12953575607) (lf 12953575607)) (node (lf 16040911015) (lf 108863462883376) (lf 16040911015) (lf 16040911015)) (lf 98966986522676))) (node (node (node (lf 13355835527) (lf 7379382255796850196496) (lf 13355835527) (lf 13355835527)) (node (lf 15637815433) (lf 1071941932995690510) (lf 15637815433) (lf 15637815433)) (node (lf 128107132035269) (lf 7305658325498614562824) (lf 128107132035269) (lf 128107132035269)) (node (lf 208914994790460) (lf 7969876235535350530084) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 9961448974183116652550) (lf 1008906382290108440) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 4362477615) (lf 13288824902) (lf 4362477615) (lf 4362477615)) (node (lf 65426780905495) (lf 82472901722126) (lf 65426780905495) (lf 65426780905495)) (node (lf 3391797) (lf 1153040265150922822) (lf 3391797) (lf 3391797))) (node (node (lf 99516339626117) (lf 1008905284120641580) (lf 99516339626117) (lf 99516339626117)) (node (lf 1405158271937331252) (lf 1130511270421233712) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1990887) (lf 7305649325995941199894) (lf 1990887) (lf 1990887)) (lf 3416479)) (node (node (lf 1302683) (lf 1130517864806744072) (lf 1302683) (lf 1302683)) (node (lf 1153027620231151792) (lf 1130522267685158992) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15906676909) (lf 16509747256) (lf 15906676909) (lf 15906676909)) (lf 819744752982736926)))) (node (node (node (node (lf 1597575) (lf 864786796906020910) (lf 1597575) (lf 1597575)) (node (lf 303139) (lf 1130494775330652172) (lf 303139) (lf 303139)) (node (lf 8412670170696942895236) (lf 140754334449752) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1657384043480219696) (lf 129756331606096) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 9731907717) (lf 7895981161854204739600) (lf 9731907717) (lf 9731907717)) (node (lf 59926672416805) (lf 1130512368053829652) (lf 59926672416805) (lf 59926672416805)) (node (lf 15839297676) (lf 1153051256106614792) (lf 15839297676) (lf 15839297676)) (node (lf 3260681) (lf 9076861023945032040484) (lf 3260681) (lf 3260681))) (node (node (lf 26939175854093) (lf 963870386285101110) (lf 26939175854093) (lf 26939175854093)) (node (lf 16308936883) (lf 792723704772952100) (lf 16308936883) (lf 16308936883)) (node (lf 189121973256216) (lf 7231862345302922264590) (lf 189121973256216) (lf 189121973256216)) (lf 3195205)) (node (node (lf 100615582834835) (lf 123159530815534) (lf 100615582834835) (lf 100615582834835)) (node (lf 1400987) (lf 138001997414456) (lf 1400987) (lf 1400987)) (node (lf 15906709733) (lf 1153051257046138902) (lf 15906709733) (lf 15906709733)) (lf 878297594512916496))) (node (node (node (lf 4630814725) (lf 123157382455348) (lf 4630814725) (lf 4630814725)) (node (lf 15369347237) (lf 1098963530625744908) (lf 15369347237) (lf 15369347237)) (node (lf 48933703852103) (lf 140754334679156) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443416757) (lf 17181802604) (lf 16443416757) (lf 16443416757))) (node (node (lf 24740152582155) (lf 7896107262643771342864) (lf 24740152582155) (lf 24740152582155)) (node (lf 1433647) (lf 1130494776001740822) (lf 1433647) (lf 1433647)) (node (lf 1843409) (lf 108861046964236) (lf 1843409) (lf 1843409)) (node (lf 3277077) (lf 8560226095687728234544) (lf 3277077) (lf 3277077))) (node (node (lf 97316510998665) (lf 6715398556030482104350) (lf 97316510998665) (lf 97316510998665)) (node (lf 134702322458773) (lf 1130537657895387172) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056403) (lf 91269397528596) (lf 2056403) (lf 2056403)) (lf 3277145)) (node (node (lf 7895918115861830975622) (lf 123159530881078) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12684992669) (lf 1130522266879852612) (lf 12684992669) (lf 12684992669)) (node (lf 7986864231) (lf 11140530214) (lf 7986864231) (lf 7986864231)) (lf 783715955561054232))) (node (node (node (lf 1543626759) (lf 116561654906947) (lf 1543626759) (lf 1543626759)) (node (lf 100617059360903) (lf 85221681070094) (lf 100617059360903) (lf 100617059360903)) (node (lf 99135164195684672269221896) (lf 91268592222216) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577798361) (lf 8560081973902582349860) (lf 16577798361) (lf 16577798361))) (node (node (lf 95118293049477) (lf 1008900884731887640) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403384938639) (lf 140747891458070) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311307415701) (lf 9002749775282748817420) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211559) (lf 140753461166136) (lf 3211559) (lf 3211559))) (node (node (lf 1220629) (lf 1008916278297559070) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 1044926383417786406) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 140752589668560) (lf 91269531746326) (lf 140752589668560) (lf 140752589668560)) (lf 3277173)) (node (node (lf 10330573028832560988180) (lf 738675560167014408) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12819292319) (lf 1044943975603830854) (lf 12819292319) (lf 12819292319)) (node (lf 9076870068535266164902) (lf 130853695766576) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 109964250284104))) (node (node (node (lf 7305658333200028598407) (lf 900805697045331984) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 127555161342088) (lf 1130538755930636302) (lf 127555161342088) (lf 127555161342088)) (node (lf 128106595131529) (lf 936823494652919816) (lf 128106595131529) (lf 128106595131529)) (node (lf 210014640652350) (lf 1153029267752779812) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 87420906365063) (lf 1008916277894905880) (lf 87420906365063) (lf 87420906365063)) (node (lf 3288702993) (lf 14496784472) (lf 3288702993) (lf 3288702993)) (node (lf 119311441748119) (lf 91268994875406) (lf 119311441748119) (lf 119311441748119)) (node (lf 3178809) (lf 8781695128555888640080) (lf 3178809) (lf 3178809))) (node (node (lf 7822122132367603810436) (lf 7379562415175108132908) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 516157) (lf 1130517867491098672) (lf 516157) (lf 516157)) (node (lf 1925315) (lf 8781388851895389683734) (lf 1925315) (lf 1925315)) (lf 3408255)) (node (node (lf 86321998758028) (lf 1130533257969762312) (lf 86321998758028) (lf 86321998758028)) (node (lf 565315) (lf 1071971070926241872) (lf 565315) (lf 565315)) (node (lf 909415) (lf 118760409858116) (lf 909415) (lf 909415)) (lf 900806791725080606))))))
set_option maxRecDepth 524288 in
private def p28706 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x403611082531f86023a805c5bd00ca09526b4c22102a607341a982551a8f066c37186c38eaa1b0a1a5c4c51ecd0d1e1a58389068d34ee2a5842b0a2107160b884e88383071400d81c0839f073c6a38ded039a35a20e7c1cf1a86075469d41cf83b6073c6b1500982ae05f2803c02101a23cda377c7790eb61bba802c5bb0bc5400e2d8824aa0030a8c4b94fff89b6150a7fec5d71ff717b43034ff9821a00a27fbc5fb0961098e1ef83e104c53fd61ee83629fe716140144ff182ae06fa7f1c56d0ade181a3c1c78305a51bb67f186ec9fdf16a47aa4fed8b7a01a47f5c5e31fd31a1c3a64237843e00dc15182369fcf055c0c14fe582f60d12761c0b702313b062a585429d7f3b0476186091d7d3f8e3bb877e9e8f07dc7a385429fc3089c7efc5db04c53f7618683fa842f153c10b470d8f0e0e1438d870c9fb70d7c3c086fb8eda1bea10cc3e10431080e0fa82029fb30f643034fd78a92156a3aec7710eb93f56114828f00513ede02e8fb69fa70d5412a4fd18d361a1e3438729084d3f3e00e85869f9b1724213c401084d0b7616e86069f97100403484289f931b5c3afc7550ebd3f1e11385d70b0d3f1612a8fc39e5a1a6a27fc15b09fe135a7e0c54709653116096812f18893efe26c8faa9f7b0234369c6d31f771dc434e4fb99e5a1d327dbc401084e3ed60468fb38e521dbc34d4fb188b611044f94faf851a0b827d6cbaf065e2ac27d5c40308fa3ea6023841e9f4f161c33886290a853e961e283e69f470eb433b440f87fe103a7d0c40108453e7e3b787289f3b001c0634f9b843e08da7ccc06d015d3e36035807109653e2e1d886768c4f19c43134f7d87fe163c226840e9ecf151c2ad46278c4e150a7b2c32f0b2200ec11c4f338b1e11442f14deb86f2342636e876f0dfd02e614680b902313306660812d023e3422660cca5024e33026ebc15702fd37160d3854d0435357e1ef8f328ea3105424c46c5879a062c106468b878a3e321fec1f7042d061e34a86ca83030604009818687f70ff41c383fa8d13003434586888d1b0c147a840838eda1b12004c05900b6017402b811b010a020c0948d5f0ea2341c6b28dd71b860b6434685b500111c0e2c88236801309b47078009000209946d587031bd11a3602a826d1c1e089c004800104c637a413283611b56385c2c885b90d191d46095805900ae1d446b384a519ed34162028f7c8ea304ac02e80570ea234146848f671c4134163a88057094a128c68847519abe04a40958083010a046c02d8057001200046828dd91a12371416c826d1c3a09942db8deb1b5a1c0e2c8868d8bc61d3c3a8868b0d1a1b4c381823706f60a5c1f183149a0b016c02b8f651a0a3e2c13684a51a193416042805b00ae3e2c20280550bba12945288a4f1a0a10cc2508f618a12150a682c4611ec234127cbc50108653e5631f866c9f27101423585cf08653e4618d83649f1f01440c14f8d875a0faa7b9cf7f0e01384e3b7874c9bab1d543814d5f8252016402d805700aa0d347098dd519ee357c6b082d91ec5384e1a681290256021402d805d00ae015400480011c16341c6eb8dc305b2089c13185b50bae17441328e131c1e36ac2c88f610bc63dcc3a7868b0da608dc151848f1c213756095805b00ae37546e28f8b894a33fa6eac34d025204ac02b80551ec637546ec82d91a11375602a834d1ec61774202812900b6015c7c58dd508c210cc2a58509094a294452785429f170d3402a8f63010a015c7b282db05b209b46888f611a193d96094812b00ba015c7b24f898806089402980289f0f13342a147619f06178a348c6910ec13e1653c8a770a853e0e7bf874e9f031d043924f7f8ee21b4a7bec50308d210ca39fc1570db7013c19f81828d271a4c36d40bb83f602ea39dc7550e7d1b1e39d86c69ef712fc24c4f79847a00a27bbc4a509460b9a7bac5fb05cd37566828dd505b237027b9cdfb1ec637027b8c22704c53dbe0ab81bc9edb0efc1004f6b82f205a40144f6982da00a27b3c4a9095e382a7b2cdd91a0212946eb42198a9e07dc08b82189ec7089c2ee82628e431c84353c7670d4d3d862db800a9ebf07d47af46bf8eaa1afa3a1c7710e3d1ce63be87388e7b1ddc376473b8efa1dca34ac6950e751bf639e87430df93d7e1dc82029ebb0c241fb4f5b8e4a1d0436c400b801600042c7840f0bc63d6638f87710e9d3d5e18082f7114d3d562f685f89ea70c241fa47598eb218723bdc28d05c51d663bd877d0ead1a5e34b87589ea30edc1fa436d86da0e641754f4f81c2080a7a6c22904560e9279ecf3d07cd3d2e11d83bb05653d2608882189e8f056c10b46f78eee1bda3d6c4070a851eae3d687ab00513d162f982a89e870c6c7a0c28d07760e9279fc2fd0602226a79ec7750e253cee1de8f3982de0fb279bc20303fe0ef40c14f3582ea07ca799c1f7034a085a798c5ad083d3cbe3688f2d8ede1b7238cc78707ce1a6634c87188e8b1a1c3a2856a8f0719f43c186f58eb61bd2378c77d0de13cae0ab80289e5307dc10c4f27899a13a23bac7770ee93c9618083c707d6083c791c7111e431df43634f1f8f0a1b3e3a186ce9e3b1acc78dc77d0ef53c661fa838906c93c5e1da83f49e2b0fac789c77b0efa1c421f7c1f501ca0efc101420183ea05c410043ed83ea08021bfc3ef06fe0fb2788c0ad03e5) (q (ReplayFast.packedGroup 6 0x406613b826f20313a3e22084371cf123f60368e8f11fa09dc137901b203333f46d58da31b4a3a460318e909cbf397c7e648fd9d1e01b46d688fd03ca02bc8549019216336c430d8da4a03301b4135813f19fa410c6d58da3196a018c0a88157080208847e680b31a7a1cac01a868891fb3a3c0368dad215240646d78cfd1b62410c6d580630b76055c2138d3d1f3e076c3a688fd0eb613c46db8db90caa36ea80cd0a9039236bc67e8db11b56018c80c50a980da10cc2ea9059a0b236c2840c15720853a3e84090a91d1d42be2f3865f0cca18b42c350ad8a7212ca855c3dd06c942a63338dbaa10336b40369081214f09ec80e90999b6211046d5508180da09dc6d884411b5610cc2ea90598c1e36d2747c06d1b5a3a3c82c9073a03641b66d7843f1b55416613d901d1d293a3e036827704d63a5483b8e8f08ae36c2823c0cb005140962a48f28a02f03dc80b82529d2b409474084411d193a467e685c9058a397e39986e704a5397672e8441086e397c73c84950c323a5272ece5d0c363a0a747cd231d1a394474880611d1e024a821c1bf03860f7c2a78f28a06b19841fd4e8f8b7a0184372870b1d1e3a042208426a04b115c21f8e82a03b1774219501b8b9e10ca077c0ef0d1140662dd84270e5e147e39d851e9d1f10cc2ea860f1d1d403603990189e93016c8064f458892406a79bc1f51e6d351e2de90988eef1704821477180b6411a3b7c0691a8d1db603490348ed30ecc7a2475b888a42023aac05721051d1e1aa87468e97016c839474980b641122b2c0650ac91d0620190248e6b01a482c47318802407238dc06920d91c0e10f8702846b087c11a4233843e08ca11cc21f0471102e1ff840a881b0ffc206441387fe104a127c221049d10a6200842884a70884129425184420942387c3e11e911aee38d86ba8d631c3c35846a38e1e1a8a347c7410d1d1c2e3a087308d5f1d0435746a98e821aa235cc75b0d711c263b687348d0b1ddc34241558eee0552383c7550ed11a963b886a4801b1dbc006456b8e9615aa374c7490ad50e1638583848d7b1c241c246858e0e0e12145c6e90515055635e8154801b1a14006468f8d1e003282bc06320ad404e03d9012a09301a4824436b880a0daa82ac44720a9098e1138262a007089480142378b2e08da27fc40709fd3f360348fcc9b8b07dc6e2468d87b21a32682c07b1a0905760fc815c8c5b19c431641ff83ea07fa102c1f50409092e112824a8bdf19cc2f74433880a10ca26bc40709ad08560fb8214843707dc10d421383ee084a83bc5d920ed3d8e03e8f62a05f0e641c98364884716ec200902f0845426e0ce8028857b114484d42558b7a088484b8254856f0adc1c582bca14b114420850a3816603da850c5b9212e407a709c471080a14041b546dd8b761b7470990049e870f747a14729864a060a373c70f0dcd1b7611084010dba1ca412a8429069a13bc0e1476781b61272356c7670d5a03d284fc3e306f942762dd8fe8a13700f47998f590821426604990979f72178a84ac58f0b763faa208c3ff0b1e1042849c22704f942162009084a123088412a5061844216f483050438442415c1669042a11f16ec7e8508d823a02327efc079044e0d847ef508b8b76109a844c02f03b2023a843c10f005142162798428a057088481550838b7a4112840c58d200941fe7dd808ea0fb3f0c044507b8dce15ac387874aa02301ec8085079895a150a83bc40500f6143c2194d6980ca35a23a3c05b0e8d41d61eb8366a0e7075c1999046a0e3166431a504786aa37ac04946ab8ede1aaa6a3c35b09ee351c824477d8b461df23b1c6e70c6a1c3c3b1477d89be411a382c77d0e0a0e12837c5e70b0d41161109044a06b13cc81a44258d461c3c3998401084940d620085c9206a41b61a99048a0d7079c02180aea0d317a4057503f80d240fc82447478b8e024c31186490e8e1b9a833c65106d141961998872a0bf01a482f506380d2024c81fd03f0dcd107e201841ea06b40d4214505381ee4054396471f8e3e1dc403490528d831dbc36045658aca1584830c35304a9417e81e90350125417602e9041a082023a049c2210125085e10b8ec2a023173c202846f2021416e2bc857b00514166200835b203a412481ad0350e613e5e20285cd08de3e5a82bc5c1084d415602e903c8ed715847db47478e1e1daa392c7710e8e15aa348c6910e491d963b78764a0a71cac7e64005800a066a7e9c22100b6024e2e38fd2812302440008092a0a30ffc0198410a08f100c823504f8b923eda826c29507493eee7dd871ea09700cc814504780a2411a824c2210b920952823c47b083d3f1611081d106a63f140485045858a094a821c731206a094a820c6a3207f1c3c3998fcca07b10042e284f1085140ee3a985e2a0730d4c199900b9bd6402a81bc7430e5540d63a086e48d0f1a1c38e50338afa181a818c58b0bc540be2f1902d9f3e1d32815c2c704a540a61ff859908213ea620284671f51409e2668514a04b18942d68586a04716b426e8faa9e63100c798502180b2066c002808ea03f0d6c805501d8b8a13dc214501ba00a01743a9808f0d431d04350436b8bb201c4219436986d20e441b54f65843e3d92805c221201540660e181c10026041c05750178dc240563b386aca027160c2bb90118a0610ca807c00f037d) (ReplayFast.packedGroup 6 0x360c6ba85d91a4e0d3482c86878956150c314865281eb1b9c05684350d0e03d43b7872d1c9e393403190948e5b42d4030878b0e5a42423c5c6e51e5a1c2c3a68fcd1cea1ca62c785e281eb1a1c07a86e7015a10d4394876f9d06394c81f872d869a42e2394cdad0e52125430a8e6a8e5310d43948e4f00c616ec2138f9f0e9a40c424a8e548e5342d439446ad892a1ab2394c435092a1ab41aa87290e9a178c818858d1d3e3a7432a8ea08e5336b47cf8fcd0c2a3a12356c06104aa42442c586e51d0a1c2c7e646878dce0274056843508e2119c6d88da300c21a1c73b8d27069a070c0e0815b0a9e2cc459785428d0f16f40308da91a4e0af41a681c302ae34f20a8c6551cfd03d6373809d015a10d46d688790e5233440a8872d01ea393c3438e4c81eb088407a86ad07fe39d2396ccd5199e334c7e6858f1f3e1d3480246ad8166018485a80f51cea00e43b74151886a02b4394809d0156029423e878b02a2076c3568cd5199e32ac0ab8d1b207d1ab609080b319ae393c6a880630b76109c7f8872d040e1ab266bc0f51b5533467328e4b01ea33423c5ce811ca203d466b47299d06394c07a8cd882a3054466a8ccf00c6417c2dd8fcd0eee40fc6708f9f19ba0d342e9874d03861d6c818802719be336c2f6874082a304843c6887b0f1634ac03090b501ea05440ab81c3069a0954848858d0dc63a1c6ea84e30e520de2695ce4f00c613c42dd84271cb23e7c72d874d0caa1d6c72b41518166018485a80f51aa600d4695834d06aa070c74481510d1e1d4c2f1858d1d1619547434d2b806a42d403080b30242424436f868902a206fc10390c681eb018405981211f9a40fc396834d202a070410380f490f31b9c04e80ad015636b4238846710f1349e2c782548edf1dbc38e8f2d001a42440a88d1b869a070a43cc879210234f46d381db1b5d21e6864904302ae056c27388788dcf1b9c13790b10dcd33e62c685e28edf00e47be46e78dce1dbc839901892bb33e44ae818b137533e60c7818d12a123f630d8dac8dcf1b9c69288fd0ede36b467c8d191a4e438a67ac4df083d1b9e853876f11fa36b437390e11b551b9e6bb8d7b1ae235cc03187771f9a40fc2e48d7f0e6643442e986e704a60afc30a8ffb1af91dbe6d68d1b0ede3464037901d04de42ea3b7c8fd1a3633e46d68d551aba41cc865877d19ea054c6908d1d039a1dbc6954d5da1763494693c071217e349a68dcd5d04de3574037901d1a3636b47478047015e09ac6d6901d1cba052a6aecdad11fa41b484c82771a3635548328d5d029643546d284950c3236ca832c1271b4935766ae90d520461df41a38da71a7a41946db50b58b7a17247415065839a419284ccdad20da426280bc2c5202d41b66d688fd1aaa01c480d90cf00e2406c85f843320b215b48118fab09be42dc86c81cd1a7941666bd860f1afd35566d6906d00e2406c85a4d1ba186416447e8d551b5a43941378d2504d6186c68d50e599f23464871cd2121b63472695c65f1a55430e86190591aaa23f487181e7039209bc6d580631aba34f46d38da302a60d4c7e6872f0d86066c27b865f1b71438e87190b19b5a09ac85850e39b563574870cda721b6368a86ec3b907d9430e82c8d5511fa3f0486189cca1b70d4c81f4d278c1e349a869c31d02b9416603890bf203641626aacdad1aaa434c86a8dac9aab36b486d8d5503ce41b26aad0e121ba355402085a30a62107a870d0db213236b286fc32102b9437647e81eca1b735540208dad00e2406c219856d083e14c485a50d99b4e36c46d18d3d207236da6aacd550931435e2b0840ea1ab36ac21b8da8a1a701c480d90cf9b5211346d84cb1996235ec6bb8d750d0f16ec03180390d0e3df2853c071217e41626c1cd7b1ae635d46c18d710b1e01846a35059a0b236b26aacd55214e433c0f390231b5a432413b814b21a5433e8538d551b5a432483988fd04ee052c86750a79aaa429c0f390231b5a432405390d3868e22b46d38d3d066636da853d0a71b5a43246aa88fd014e433e45f90c39b5636bc2798d5ca17b35dc7418e651c9e3a1c02f83530b1a0952859c5a909393cc62718f30a14f011c03884330ada107c29888fd00e20dac219856d008e429c20f507380e2406a6aac0991aaa011c2d1841f0a6235548398dac9aab36b46aa8071213142a65958b2d0a850db61ee836ca14f07b474ac4e30cd935566d68d55084242626abc54f042935566d690a7008e23f46d6826b1aae10cc2b6841f1aaa14c48594d57839235dc74a8e83217a393c0f390231aa640e47434d559b5a432402388fd08660dac85f85b50af615b420f826b014e011c2018d55005202ec14990d49aab09ac053815102ca14c41b490a91aaa430c0598035219d35566ab84571aa9433e03090d3219e35cc1ad8e70a1ab0da46d38da321a2228c1668db4a1a7018486790d186a60d546c150cf84421e9484890cd8d1e1b92865cd21086e347a864ccfd024232d247ec06d11fa004c05090429d1f3a3c741844d1ce9431e03080f5202a1b8484890490b7a3a0a862cf210419430e66c845719ad420e0309082a18316f412950bf8baa10ca85ece690882399285dcd250882348285cc1c10a9e12ca85bce690882399421985d50c1e39b247ec8fd1b4d42d66d884571b5d42ce69184571a4942a672884571ca5))) (q (q (ReplayFast.packedGroup 6 0x44b6254849ca257186451751299f860232890c3c707d129d61c6839f057207e40fd9121005228e41128b35053a127426084a90f2e047c53a5127827a0462892c1f903f6089c891c0292243100c24f511f8b763eda88eca3d0c222882404c1f903f620244038028a2370a7c50d5119811e3e8402e8a0f094a28aa88bc407080a144a0dcc54d0ca206e428a51158ce6150a889c229044e0b820dbc1b1036e00a2888c33f05d13bce1ef854d03720ff2773c3df034a084a1c0c54d034e0852155c3df036a084a153c2ab07020a9a64acee7192a10f4779510f812a0c2c0a6510d8a8a14a42ad510b898212622bec5a70bf215f432042e98b5e092a172c2e907260b92884c17103fd43de1de90f6a20f095c1b45105a05e0b8a789cf130cf5440e06d81fe9ea70f647a95101886212ca87fc4bf0ab543f61da83f8a1f7180487cc3d50cf943de0b78204a06715dc81950f5850a39f2879c62909ad426617990989eeb03a47ba50f18e0a1bac15246f98d0a1be41ae50ef87724222876c0db1ebd43ae14282f3055143a6040827c9ed3029c0f8814503e6055c03980fb1ed1439e29a834aa1cb0f2433d50e387ae0fd2870c52d0695436608482e0a1ab13142af50d18996156a867c23b0681432e300867ca19303f405d4f35814e3cd2863c499218716a420f50bd8dfa0d7a85dc0dd029d40de1df9036a17313440ae50b7813207c285ac16f068942c611d8342a14f133428950a58a320d2a850c075005142663008758a11b151c2ae47598eb219f2844c3d707f142161ea867b1e3e083a83fc399056941ce26684e4a0db05ec1f650658a8a14a42ae50618c8e19ea82cc68120a714b42ae503b86260fea81bc0d9040536260c4864306cd31de12b82e098ab1ae43664c519b123154034806718a131566c48c7700ca31526c4c05900b601746c4502b80b6111c2e4808f1f6610a280cc59d1aa9405623990729fd735ec19886be9f43015c09180889f33075c6a986d301213dce01f8d7b1eb640a2795c0731e553cc609780909d4317241294e9f9aaa04a47de4e9d8ac2094a74dc6a1012121e603a887885a71644018869d0d363dfc7968703047243041d7828505a53a6601881291f7a399274bc1dd0d7b023c004809085a716f402d90c121220c641e582d30dea1af2747c03303ba41fc8144e8d805e42247dd90a49d13046c7db4e8780663d12742c5bd0bc53a0e2de8f329d0302cc127868981e606443444e7d8e0a1bac1544e7b8946127273cc02f08a6103a0ccc7050ee619da077c69b0d823cb434e82211a560d4c0a98569049e03bc0cc4e7788aa1ca273ac32f0465394e2d88e529ce7166c19a80891ce31b4c11c4e6f8b3a32c2736c69f1baa0de2735c6a1011133d62318cf49cd31634733c02f03ae3d12732c5911aa9398e1eb8f169cbb00b47db4e598066023a72bc02d00ae423272ac50308c64072729c053083d39467ac840e82c3058411c4e4f8d4240ea726c1cb011d392e25385429b0701447984d818b3635526bfc5c3205535f614e80c69af70cc42cd82389af316742074d778b8200b40958fb69aeb08e435fcf7306f1058635f81609ae7170c1294d7183ca3e626aec427206e103a694c0611a51355601b829d1f35354e01e8d51865e08e2695c06506a64242694c0b3023e405a692c0690b7a163c21d8fea9a3f00fc21d8d1f0471348e66b874e9a430f6478b4d1f9efe1d3c8024d1d899a3b0268dc03f0b3a103c19787270d2608e268cc72d0da133861978f651ee60df266fc8bf10ee06344454cdd8e1a19e266dc5bd0ec33d942c8876099b3152c25a4cd79efe08e266ac54f07f91afe35f86d699a70d4c6934cd1877a0fb2667c5bd0e5132c601f840e9957016c84448f58b9201a41638e5e881b00f4206487985be175c7b8419982a607340cc46ad8d5a3e8243ac06721091e2e03190570592414a39dc1571f1d0a5614a85868e5f14e425a47238a7a12ca07ac0f50e4609bc6d847239b5a186c07a826b1b491c862ca80b300720a840638721081d1b9e27281828d5b1cec39746878716080a28fc06520c105462c790a081eb1b9c2f486e7086a03d40a88e531cd2436c7418e69015a10d423884671d1a39e40ea86870ac2147c391840a8d0f39a472983531a4a017c84886df0e863a6c3c586870d5a3a623c5c18906d21ab632a8e970b32102a0a8c0f50dce10d40a88d191a3a01942de906106a61b943858255086a16342c78d291a3e408c2338d23210a34820a8c0f50dce36b40a88da28d0f07541ab887482a31ab40a88e630b1e2c9459185bd00be10d42f1825521421d341a68e711e5a3e7c1298fcd059a399473685d90d0d05462de805f015a10d483083530dca3cb4385874d1f9a05443c584711a4e39d20a8c18903aa3ccc0a883691cfa21d627a88f48f17349c73b41518bc616342c781511cf51ab605680ab086a119c23e86ad1cca399c39a8fcd1ce23e7c3a6875b1cde195473946ad8b7a017c0c4906106a61b943858fcd1d0242f40ea86ad19aa048474588750caa0da207ac0f519f91dbe3a6872d9f3e3f3207ac6e7086a36b407a8d7b1ae235cc2de872d1aee3f347cf874d0ede1e2c3948d748f1710d481884951af91dbe21a8d771f9a3e7c3a6903f21a235ec658847d1af21d6c6c086551b091cb66bd8d7100c22ae455d843508ce) (ReplayFast.packedGroup 6 0x12948a489cf1e7e25fc17f88b8939f046c5898af71d2e2bfa4c5c061202d13ae57589f10692167c4e785f903f607e42c0857f005213ac3308a0a89d727b42758269140a166401c89df1aaa1b647c0841289d727b4502859914020e7c1c68395073615044f182e3058e2e344e88061227a013c4ea84eb068a262c4f4513d93c6277c6aa8f2f1afd262e199898a93e30d242f689f1215e44f28a4d149088e10f45de5149976a114c5ed5143806200b450d513d800e2c0a888c04f222127c600389f116053a5e02e8fb520a927c62e583490bda0e341cf82b304d20e7c1ca860709520b82003c349000e3a5c8a4848f0187128c4f884550892030a4f8c9f1087627b289dd13b08aa116c5dc513b93ea11344f64e9795d61c863088b0a800f2bac74b914922861c8401681292276001c88f913c800f44ec74b8aeb000e45248a1872103f607e411284050052013c094839f072a12947bb914d0d363cb4360915108d2184453b80570eaa2d942ee901d1a0a13bc53b8aad15ae1d540a981cb16ca066c1a68f70a2a3184460a514f80ae01645368d051495453601686bd1cae02340e48a6d00b244bc525513d8c222f9289dce972292450c390802d03f607e47c4913b0186163c25484a314ce395c34e8743081d44ee74b8aeb2292450c390812922791c860fd81f91f122bac5139139147a00cc2518a2b223e1c8489d514b8c3628ba8a4c1fb03f2450c8a3cf89093145168978ac4a28717841405141825e04a4517513f8252285a89ec02d223d44ee0918129141d44e63088aeaa26714f42584e9795d63a5c3088a008f1702cc08f878a9d2f3a5c4f68aeb2266186c4fa5133894627c4254909500c6274274bc9cf15d607e40fd9132800f2bac0fc81fb1d2e001c4e789ed22673e244ef8e650c223dfc500874f03f607e47c489df0b2240148994007800e2bca061c4a31769001e575834903f207d40fd8f89000e286c2c8803122721d3c3a98f7f0d4208e406183250392074c0ec8a1514220144804513983f607e47c48a1b0b221844802861b147a28ac2518a2e800f001c0fd81f91f12186c2478daca23300b435e81dd1645030e88c9138800f04a4016829d1cca3a6436a8007018544e604886bd025e28ba74bce9715d544de02e84289d2f2bbc2c78e970bc61d3c3a987430d4244dc4e78039081d44d619f81849d2f16dc2dd91350d3a3a5c89b913393e2186c89951358e8644d289bc03303ba024435e812f223228ba74bca01147a00cc74b51358b7616dc2c7861b20a228044f89133894627d25f8c5ed1f8d2fb65f68bf10caa2fa2898c225044e09ea897c1f903ee140c0df512d8b1e16445ba8053163d3fce2dc85e28b0707e40fd85831fe544ae02e912783ba023a857c59f0bf1416e1988355106539e60fc81fb20b5005e00a8017073615042f690ae97671b4c044497392e608da1a4caeb06922c1a51cc05903960222404c0b3023e031a1a4c809069228e44ed4b359e5e08da51cc047093d165657b843b16050d2659a83490b2a28ac251912a8b2b0d2459a88091766283c30b8a350b2a111c5188667148d165601581230c2e28d402e808d0d3a1d0c7bf85951436165c51c4595805607e40fd8f89009e289c50885951cf240a45188a3f8cca28fa5d9c02b0e42185c51a84a9145e110c02e808d1f6e1a742b085c91efe28741348a3994723e6c50d4721825e12a45174349966a20241a4849d17661c8430b84a914e11c8609482a1005602cc30b87211782014c599823722471b54061c6a701851c86094843d0e412ece251861717bd2ae622a840e953b116c2578bde92e71b6435086bc8693127455c85971aaa1b643508b35101200ac25183491d3e395c02e84a914cd0d2689185971aaa1b64350812900560d2402e843d088e02244b98bbd00a22a940eb8ba492e725cc0eb849f00a2199c55a49738cce2eca1a4c38d05420e7c15c83490cce2fc21a4cbe9045a0e341cd854117b6114c5da805106922a74274833512e5448e2cb8d550db21a8436a86a702520a8401580c7000e02cc74f80890cc2199460e844703ba2e742578a5e957307e40fd8ab92246020413c4fbb881e3eec0464ab9a24e2cd409482a1101200ac134912f14a602cc8968ab8a25f12a430c8dac9573015c015808d15723e82896c69d0d4a031a59ecb450cc22cf2893c26916452ffe2528bfea24b075c5914ab983ae07740e88a8b165e2ae40289011164e10f4595511b80b635fa5c4c1fb03ee449a59ac60d161520260fd81f92246202253aca430cae28fa51ccb35223628e2404cb8914ea0e341cf82b903f20e540fd849d093e100c014822705c62e3473d8809166a44c451c4b35853a0a8459a4e7b9cf60b241628b649cf714f42a08a57058e3e125c6c1fb03ee39ea5c4ca75071a0e7c15c81f9072a07ec0fb8b8914422e3458f82a3093a127c2018029044e0b8c5a48809059a296c73dc4c1023129d61c6839f057207e40fd8a75171228848928b1f0546127424f84030052089c5a48e7b046e2de436885c900d23cb412981f70fde12a42608a5b01da1e5a892c1f903f6448a53ac1f903f629d4891cf89093d29d61ca838d073e0ae4892912d05c229d40fc81fb226244bc8915131943a283c50d82c5053e2022897c395071a0e7c15c9125225a0b8453a849d0542202417c84c10f2d)) (q (ReplayFast.packedGroup 6 0x6460e8809081e707e40fd89d4801b08843558f2d04a6093c079856903220032390c4431539165679183e88b071c4c1f243498a360634566423d888e1db2052c1d309e640aa01cc00715d6285c08f8129149e01ac4ed4007814a001c4fd8039090a2bac50b8721023e12a452740a5800e00e405580a515d60e7c0fc838d03f608f401482250566277c3cb423d93f6001c01c846d0692123c05680ab090a10d4575878f142e2bcc5818af70b1e2e241c6839504ce2b9c1fa8aef00d21ea41b9825480730d2400389fb091e0e7c1c6839500720acc11f823d047617d411282751cf2160c2c384050b2a0fd45e781f903f61eac41d885515de029c1ba87c68b2b0d2400389fb091e0e341cf8039056608f473c823f044a160c2fa8587080a09d4575839507ea2f3c180885480730d2400389fb091e2bac0fc839503f600e411285ab008a099c13a824b005210142ca8f17179e215417d88128b2b101424781f903f616545e787aa8b2b0e7c1ca813d149e0b8478b8bcf15ce0b144cb4039869227ec2478af315d6001c4fd8349091e285c5c4839f072a00e4571829d20321b5435388090b292e265718af313d300fc4f44595949e2e2425484a505c609bc2ca47218e422c0a5d9cbe9176610ec2288bda97d32ed45e0844517792ece5d98bde979f16545794bb38872303a5cec441089a2ed25c6c029080a12ca5a0c1ad11b1277e4ef8a1696572d7c3088b6494f729c41628b5e942b2c6c1628a5293f70e7c1c68a1505660d244fd8a3f8ae616042fc49fb800e12644fac1f903f6100c023802893bf0a7457149d5844a0114014489d873e0e540fd81f7023212bc171486f884244ca0a2cbb31ce9001e0a289df13ea21bc5eb805d13f62bac8a08a2f000e275429e84b1147e413c5ab8269113a36b251fc14510de277c5eb89f515d6001c4ea8349073e07e41c681fb087a286c5dc8f890565289e8278b4e93f707e40fd91431f1213aa4efc14503f207ec4fd8a27228e277a513c86f028a14f4258838d073e08b41598aeb0692001c0a2886f13aa286e2cf8f5493f70d245758007028a21bc4ea859f073e07e41c681fb13f6110c2278bb51f120acc50d8f5517c9286e29e8ff693f72bac0a29141000e21bc4ea89fb145601740fc81fb147e286c7c484eb144e1dae046869d0e861dac2074a3f8692167c575839f071a08b415986131eaa28f24fdc145093227ec51f8403071a0e7c11682b315d605148a081f903f629ec014814f0f2d29ee1c6839f045a0acc0fa8419121928fe5758145000e21bc4ea8349073e0e3429e854114f60acc854859f1aee28fa53dc02d15d605148a0800710de27540fc81fb1f1229ec5da826916a62e7402d808d0d3a1a6c3a18f2d081e024c2cc8bec94f705140168aeb228201747da805d028a07ec0fc8f89005a2bac8a0800710de2754046869d0e8609a47e6842721ae2d3a4fdcaeb053a0a5c0a28349000e21bc4ea859f13f635dc50a8a3f9eaa2ce250ac1f903f6451a4fdc29d03f207ec8a38b2a93ab28d44fd8bf917be45040fc81fb13aa451c59949d580ba110c016889d8ed63a7a437c145000e2bac4378bf9113a184c611489d828a1264003886f146a07ec0fc840513aa089c014814515d60e7c1c68f8905662ccc14e89fb228210742578149113921be4ea8349073e0e342cf886f0bda09a415985f8940328045de844f17e928062298459177121be0a2886f093123965cc81dd17792366328836690df07ec0fc840513aa089c014814515d60e7c1c6853d1f12119402882b3096a28048a0886f142a236483b81ef147e29ec14e8dad0c262ce246cd01d0a7a150428a88d91ec60d340d68a3f14f60a74597911915162c8c34f91251baa2394177837a94f707d44864a3f871a0e6c1a08a1b1422288c0eb832f11d523660fa88d8942b11942ee81f5140a3dc446cc10910fd21be575814513aa0e341cf81fb03f23e241598a0122821014113802900a200ac4378a2f1436284422c8a312022285402c81cb1ce628fa437c53d08ca12d480e81fb03f21014113802900a23e24015838d073621bc6d68aa1053a29ec5fa81d916820d045d0832f112a236408481ad1ec52d0653d8bf503b214f42a08acb0a2a01647398657180529ee8088acb00b2072c7398665180521be232901d03f607e42028227005201447c4838d073611644378f63068228145978aa5174a0a740eb832f11b206b40f74a05872a0e6c7cb901106cd21be232901d03f607e47c481090c262ce45028c15053a14ac4374a0193ea184c5004a75811a3f0c6bf4a05982a1df48088aad03962b5a4f8c05b20fa35fa4eac14513aa12624f4d0191eb635e24eac1fb03f23e2413c4145800e2c0c4ea839f13e20e340a282b313d222924f6ca1d16ca2d4c3c58a5693d308940fc81fb080a3de24eac38d073e051415989f1072a09a41718b8c9173289c5158a31209640f453a44eb805a00cc513414586922bac24784eb227e27c41a4848f09d612f4575839f072a051417182e704d2450c4ea88b9162d278e579843d15ed22e6333865b117105160a289d5871a0e541fa48a58a7a12da0a2cb8d15d60514449c89305ee0bcc44c489391260bf4452499792d60bf44cb49d197d230cc82b8a7a8b8317047db49cf94462e745cc8b2300ba167474f497f94862f3c80c8b409173) (ReplayFast.packedGroup 6 0x2d5c38f878a8f1f01743c78a2693a307ec0fb82df00ea04624e7c12f14cd1dae02e8dad164e04bc3b5497f803e3f3a344c0b30d1122e6003842100fe2c1c500886f160e01fc21080071402017401c808d0d363cb4575848f146a27b402e808d0d363e7c1348c330d3a3dfc3a18421139e35ec4e886650cae22e44bf90191d2e2ef24f6c42113da39ec7504a3580ba00e4046869b1e5a001c03a8b0b1afe2b9a500c39f072a17b42e58607140212a47c44a018a7a28043034a21960e07d40fd80e7052e0ac458f859d141f103c7ad8f9a940b14f47fd8a01822a12ca390c2b104f1005e00b8aea810b0afc2374017801e001c00b8085141d1a4e3338b16810b2c1c03f800f010a001a237c5c91cbd030e061843d089e2f5a061cbb508862ee200bc081002e093406140e38d260232042c59f0bda038c2fc401780fe003c003804b009201341cf853d072a15040428ae7002e11ac7c984a51eee3d8c3288a050a2a139c0d6846f001e001c0248a8688df11bc500812314d911be0ec88fa802f02140078007009601240268017025e11ba00bcb0700fe003c0038049009602145738017009a00ac3908a0103b2024434e87431efe28845cc8d79164528860078007009a012c0158a21164e40a459e4a218eaa35ec5e5866117a528065de8b2f174a23862ce8f988eab16746a9472180fe003c003808515ce2c1c024804b002e2a9454a800f000e012c0248a8b009a2a6401581dd01221a4e34e87431af111be5dc8aa11b5a346c5d040178b9e003c1c6853d07363e5c808846f002e12d41a08a051ec60424349812f154236b46038acb17420cbc1ab89a48d2707d443f40c3801e001c0258278810b01fc00780070096012402680810186021413c845300fe003c21a901b000e012c024804d00560e7c1c6839507361a4c25184a51eee3d8c3288341140a0d9c5368b2f154a30545d281ad05920cbc0eb88e08d27113c5008aa11b5a40442ce8acb174228e43698d52810b113c583849315420214043844f086a406c2778a011b5a3e5c808859d180e2b2c0a98ba11aa60d5c0cdc6d10d82066a061c00f000e01240268a99169e1a4c061812f02461d545dc469383b228d45de40c3801e001c025804d164e012454c807f00560e7c1ca80c3140212947bb8b9914c63d8c1978fa1069a39b2061d011158a01647398665179501fe0408b0700fe1a4c24a8c0f0e42115489d80c3144128d60e481cb22891c86349807f160e12545e0844f09262fe2349cb0300fe2c1c390869300661e2a510c611178d1d562528a628d2728d439086931442128c5ab805b15a2128c2578a69024644a43aa4a21946a1c84349807f14422df453ac493160d288653a8e7b1442015c5488aad82460232548c69b1e5a43045954a7581d228863088a20946b1c843498a3515d62a440918a74952312bc2518b7d14cf048c5344a3580fe1a4c20287a900921c8451a8a91154218442518aac946b1a4c03f8721160e28d434e874314cd2b462518b7c946b1774046809100ae076451a84af14eb44e45104a3580ae453c5344a218a7a15045ff8f848e43186c575469380fe2c1c51087210d2628ae019849515e51a4e58381f503f628ac30d8a350236124c0738a67052e0ac439386931b5928d630d911f1469299e208878a946b2c1c2498bd694572c1c00780d714561d0c208861b0f1528ae515872b21162bda515c1fb03ee017402d805716a6299c16f81188e432c1c5bc805d14561c84046869d0e86124c24a8b7d1efa2dd2515c05d160e1c8408d8b0703ea07ec515849301ce12545be829705622dd47be8b1f0e4e1a4e3498702945701345ba912d0b763572510c07f141f2c1c29e849309611e2e249849517711c86019849516e901fe003807f00ea1c843c58b2b16911e2e003807f00ea1c845838c031f021e2c507802d2239283e2de800700aa00e4046869b1e5a430450782c71f6e2de2507c5bd00723edc5f2478b800e015401c8b85146a2d7c611802d14e91c8603f84a9000e01fc03a8c0300721c843c58bdf146a2d7c016904e8f17300c03f872100721e2c2dd8fb7005a452c510478b98062de430d8bd68e431c845fc844917ad01fe601800700aa00e4583807f17be2de45338a2b01663de472b869b1e5a1aac8418b5301ee0afc1648ffd17c901fe0038055007201fc22485bb1cba16ec2248a0f1fa22fb203fc00700aa00e45838b85146a29c40168d77011a1a6c796807f15a201e45af87498b921d2203fcb07170a29c451a80071aee1e2c6118039180602040c4807f0bae3e3415f8ffa9f1b2c1c6bb8055005a023434d86ab21453e2612c82e09f033e042248d779aee110c5fc4f8197be3de622d845517ae123c5da4d77889210f42478bc09867294c82b8b38981f2e1422a8b7494b7170c6bf8253059a296a601c00700fa020413f485594d22b2c5178b5717da00b405982c510a92fb672b8a1697d317b42ea860697132d5c1628a6895df12f425949ed93da2d22571c33311d91a46348907085b30b6425b4a9d826e04ec00349fb8a66156a4efc06b0e45275629e8f8d000d15d62ba85f8932f138c89a41618b360cd40b04855801a1a6a41dc2c503a20d4c7d08fc3049d204e3698f648f8f3cbc7cd47ab887a109a38fc71f1af11ea60fc81fb044e01f4014478f8b3a00fc2b4cfbd1f35)))) (q (q (q (ReplayFast.packedGroup 6 0xe65838085003e00e404a882103f214f40fd8007092612542ad80f3080a1ea40148afb15e60e541cf82e108962e045368b5b058a20b2079c0f317b62f5c2258bb481e703cc5de843f177103ce21c843717e9030e5798aff08722bda01cc01f10422c1c0fc853d03f60254003849301562e345758a4f072a089c8898823058a2b9a00fc821160e07e40fd8039000e124c24a801f044e00a4202826f01e5007e41081fb03ea00e400380e7052e2c1c24a84b7003e10d40fb80c31d86227415f872101c61daa061c039000e208458384b7003e10d424a868903f607d4073829709260e7c0fc839505c2030c07a8a150f361e7c01440f5803e10d458388210072001c24984b7092a07ec0fa80e7052e1a2424180e308e61ddc5e040c3881e038c0a44039813a007e0428b07073e14f41ca85410186001c01c807100de01ac03682e10a26007c07a846b170a2de45608b81069213cc45f446b810a030c0038039072a01bc1cf806b05c203d400f80710a7a15040368513160e07dc53d834908d6026466f446b957a0b1452543499766123c235844108ae2f6a07ac0710a7a1504036851303ee229c454888701320d24438401f8186001c0388b07140201c400f40c390420214583853d0a82124c25b8495018639e4038806f00d601b428980f509062ecc2e588a4890707ec0fa80e7052e2c1c25b868901c61e3a061cb071042125425b8493018603cc20287a904f503ce58381fb03ea039c14b84b7010a2ecc344878b16662f04071c59d0e3d030e4108b0703f607d407385f50926030c0718a012265038e0428b071042124c25b849503f607d407385f5018609bc0fc838d0a7a0e541cd854103ee02bc58b86610cb613941a1851106ca06140e381ec818709bc1cf853d072a01c444e82e10c0e12d2042c0850186208403884711cf210cc071852b015d038e061808500e2101441087a901e6001c583849301c614f409b84b51606037450d40e38bc209ea04bc3671ec5021600b89db012e2c1c410808501c6001c24a8aeb0d26120c0038b070a7a12cc08484b70f151a4e0fb853d03f612cc54e811889072e745eb843b1771038e4ef8085810a1a4c583839f072a123c24980e3000e01bc03582e1104a120c575482580d6293a241c06f179e2b9c1628095114d025e3498b02810b1a4c29e8435018611f42418821012e2e145ef8825010a2d7c259853d153a27442584085904a07ec0fb80691d2229c454e808502312096037806b16be3a445384821801e010400340979042025c42a44b783ea07ec4124097812e12dc0034855960e07d40fd89d5104b0ac4073482193aa10d425b878b0d111e3e5da8b4f1d22298a3c5c1f503f6039c14b87770b1e1c7c47e47778c362ee23b5cbb508de2d3a390c53d0a8242a458d846f80d211ba38fc03f141d1a2658f8b75007e2882275c0690eed12de29e8137096511ae5c48b7c881f2ee40938a62829336b40938a528187005c4ed407f807e16747cd401f8a7a01ac25b4017960e007c00b807f0292103c29e80c300ea12da207ca010187001c24a849301850526583807f002e02040a48a0114361c840034149802e44cc583801f002e123c4f140e3892600e200bc01700fe2c1c1cf853d072a10143d480e3000e01dc170871f096a101400b87a9160e01fc00f848f02922d3c2298b5b0cce2dba0a4c07f15d6007c20280170f52038c01c800700f601dc5838395073e0b8438f848f0ed6052402a8693081e114c5e388e513e1103e566883b1749052652b8a77149627c40e88a5e81c7101400b87a9010207e40fd80e300ee00a4112827881c72c1c20280170f5201fc2e7839f072a0b847fd853d14ea12d200fcaeb002e2c1c03f839f03f20e540fd801f0ed6038c20287a908d6129417084a31cf6208c014805500f6124c1ca839f05c239ec4108825073600e4046869d0d363cb4355814914b6287452b8abd0d120d8c4c741498a7a150451e8b651f0a3a0456b401f803e038e2758af6803f007c5758017160e10143d484950f16103c44e811b0f1e2bcc20287a903f607e40148225029200cc046869b1e5a35fc25780e28f1f016c573440f880a005c3d4840f00b6015c52b440f872a101400b87a9073e0b8457589cf03f607e43c58029003e01fc5838495081e298c5a782c50bd2208a207c225160e125420280170f522bac019808d0d3a1a6c3a18f2d029235e42078a151d391e2e00f807f160e125420280170f522bac1cf839500aa01ec03b89cf05c21c7c73d878f0066023434e869b0e863cb4207878b0ac219841298b6e8f1f2b145a78bc71732170c7e2478b8066103c2b0859904a62da238fc5cf1ff5038e59c80e3178d052658d8b4f01c700c4071401f802e2bac27580070072052402a801f17ae1ea403d807710a90526003801f00722bac00b8b0700fe02041cf83950f161c7c2e787a900ee0b840a488a71ff639ea38fc00709d62bac03f8b0714021c7a3c5c499000e13ac575807f160e119438f85cb14091c7e3098be489d72bac03f8b070842017438f802d005e1dac3c58007007213ac5088a2f0efa28c451181dd01221a6c7cf903d148617343098a0514791e2e5838a2b0e3d1dae247849309d51c7e58388b9092621bc45c842115d62c1c03f859f0a7a17b42fc8493092a0a5c15880dd0ed612cc4e8878f025e) (ReplayFast.packedGroup 6 0x3ca2124cdbd1a020b346ef40b9869e0b2a050cb0317da0eec050829104b60fd44cc885910ba046c2d08959017203b452782488b430eec58183f510b221740fb8248814308ec14883bb07ea266405082810ba23dc403a80790426256407682f91a0102861dd83f5137208ec148899910b2217408d806f014223e42d08959017203b40c58cf7174206f22d0ccd50c4a08ec1dd8ba117b615342d08f288c4b08ec1dd804300822ed22d0c1b71faa2b32050c29100de2f5c1378f6307760fd44dc89990236028405689c51646256405c80ed1a0e34546868d0306ae111467b81e51a150a461dd83f510b2217411d827904f61c844dc831b06ca0d8c51983410b9a2e8403686250b42010c014858703f60a42390c3bb07ea1c844cc4cc1808202ba591c85910ba2e02390c23b04f617a44e282f90976374c6de8dd906aa378c32b87211646124c7a54cab81da33fa603cc07132931de5e988d498671b3c3c288fc9847190c3354c15932a26844a48c0f87aa289c0cb8b68980f2fe44aa42cb87960d541658cdc9703153c1fe8b811e51300e0e88c9a97ff25645fcc3d117a52fd629581f097db0c345ef4be58bd209f25efcb0307de24925edc06d03852f3e14682e10ef603a42fd8bcf041d192e1ed8f168c7310d42f14249863628cc1dd82490c72192a5ebc06f1fc12f4e3008acb179f3c7c87c464b8522161c325825d06c92c0e1f18b0297971a0c6fc4b0387de2c0a5e3c0e505652f0606f82b2977b062c1af4bb983120ff25dacf4b07320d02130c31b04923d0c338826087870f0c1b983e896072c0c3418173173a37e2581c31b160628ca5d9cfc90c692e963418a8a97430c740ab8340973b23341b9892097330eac488426186363d0c1ee867304c12e3629581a703d92e262a589e282eb18fc0ba8346970b17ec33f4b81833a044a5bec22d06852a96035807303d505ce79d8aa506360c040b983ad04ae23943bb818912160f1c1f58b79a18a1c42552c30102e60eb41e4868307d61c4478d8921144e24bc5528df9114e242a54cca990f0d2dd647e8b699e3e08325abc8fd1b1208325a9c22b15fd2bae87c8f75041d2a960d388a494db0e441a042d595d63d0a0b9c11b0d060c0455283bb02e62d4c48b417387763ce41e48301075a0fac3888f2115963c6c3418a6d160628cc0b98b5712aa18046fc82d506aa19e20b9c3ad160605cc1158391063a0f241f587111e3624843f68a27125e044c6e242918ce60a441d242498776092431e834294db0f1417a83ad07d61c447908f1b16ea29b45b44b7586360f7c0d283670c8619ea5b4c20f12152d960d1909a96bf1da449e4b5b8be60a141524b57877629b45a9c16f169f03941024a6d921603b448b42d5878a0b54536868a9693067485c411382263fe20e2c62f0a4e13340e24115822a421a088c1f9063a3d02085c111021505ce1238173068d2cf607683d1041d2ce60b3817700512cce1de8fe4965f0f141e38948965717a433642599c8638dc3048e3e813b096404e827c964f240c0cb88d496470e641c583428217042c0144b1f87fa3d1c0e149c191ee27040c68954963718bc31f86770be6261a348c69114212c2e4be837311bd2c0e31f892c95ff0c74014470f877a41b44f883ed0e1e00440b38028852b3d3414a83a495af0bd417d896e95a3330465c8dd90242340205cc0b91d863d2a566c0b71e952b2e076820e958b16543624ac19e460f9255ece250926080a314c6290b0d2a9618a8de48a5f105429784ec954305ec1024a9d85ea1a2a54cc69907d12a567979090952312f43a84a8b86063792543c3bd20d929ee0cb820c94ef0c6c12b836494eb105427642618b0e192c130836494e317cc71f464b8c96193c2c34a6d8de21c42077c06501dd29a61e9909894cf00ec7394a638876120a41dc05b1075297e02d912694b7111c8954973806e25ca52bc4511d19294e2ce8d1e949711446934a4388764252008c011200d273e31f89ce8f530f4c86541498f52052251ec58d1fe503ce2cd80f28f5701743d541018202443a51cc02f147128d61de90b48d7b00b435e4a33877642c2518c45d195528be01d8e7485170184822422384460a2a515c1cd2071289e1e79060917f151c45f44b7809612da511c5d31ff528860348ea0943b01ec8974a1588a6412a508c03d2051283e0288cf48e6301ec72a406780ce1cc2502c3db2049280679e8f8a93e307d47a7470f83ee1c3a4f6c3b9040122962a788a4856316ac15847a9880a1ea24f1c07d2039277e029900293b70f547908f1b11fa083432181890a2927561f68203016e3daa4e8c1790409273e18d8fe491fb0f5433d48e584ae3fd245fc4bf096922e61d582fb07c9229e7908f1b041a0d5c33d48a587c2045c10d489da1661262437c0db221121565198a310a85209618d83bb219d208e78d867c90430634106479f8a9e1e3e0838f288f170f7463b4777834a0f7c1b1476b85c60b9c05b90a08e430eec11d907f21611c7e25f849c8d131a2425a469380a23ffc86146899d8601dc25845f5869e0b3a158c04b0562092a241c58f200a00cc728446b806216447a2440f8e8639ba1a4d0150a96168c7c38fa88293168c232807d083e347480d40f580da055c0f081c281e70cd411c403986a6095200fc073038d005e00b89db003e00e4042c06b1539)) (q (ReplayFast.packedGroup 6 0x17b47364cd199be39f25b4c28507661cf4342832716b528d61f7811b16d233dc10c898113320c5451a4b6987722da2560c36f15812b36011801d02310d7e1b8835e8eaf1d5c5668e791cf63342562c3d51589334618180a10d062f7c6fc8cd119d63a34490836f12493a36181825707ba1682675c30112b1334618089aa8c5b0f2466844d589aa18b2096cceb025a04bc6234e81a0d209e2675cceb0252326273dc219159939e6566868d0ead39d6181828d022e1e2a72fc94f17f22632566ce5f159939ce1db830d21c5397e7398e5f17be0c0417c89989ce7245c72f82ed124a1a2c5ebcbd70e2139b62b686069cbf1d5c72ec30d07b63d4272ac18f166537662929026939310044e44dc581420db44a74d89888e17247a4436d87923c941f580e90e223c8478d820d11fa43e40c486430bf60db2386c29b0e1935e61ec8f5c9637173c2c34a7b87a60f3c4ca49c980d2433451047578eae242c56689c91242303c4978b1b0d062c6458b8a7a9637242c56689c91242244417f85f30612005c5768b1a9393244417f83d51aa627246bbcf211e36083447e81890c86441a6a9c3dd04ae0c246a986cf0f0a23f487c86430bf644126a9c30907aa05cc10680e90312354c3c54d5d929e0dbc4aa4d5387322392575c3dd15d5347e19088e49a1b086448b4d0b84ae0c241ed8f18973b0a143b4475784321d5a599c3cf0c8e3f6c513425f84be0b8216bc2d7205d18ee317863a95d73c8478d8b5707320f545754b1b981e24bc53dcd1d125919a61e68a7a8c7714c4335461d8c76161a165c04b00920d02141c3d5041905ce1ea820e81430b2c10c817305960f7430e80a104ae2c6c1d6868316322c5c67b831b11f219a4619893d077a1c4c2f98b330e7a38fc66e8282963723e44ac4669921619a45ab89c987661c4461989248cd326041d683c707d62d5c388461d82e60b2c1848e6282e705cc685861d12aa256446a837317951876685817301421a0c58d8df90c3a248433489b88c3b028430e8cf7173a2a1c1e683b3114e1c4461989c8973b2e744924d0b85960ed47a941739e7605cc68582cb06123c5a685c2cb07b205ce0b98924963733dc5ef4669875a0bb41e48c330e221c4c78d8775163619ec4df864302f619a413983469a030a4c06880ba99ef0c0417f898099eb063c0c5896489cf10542734cdd8b4e17e2668ca990cf931de114822705c51bbe377867697b716ac2fc4b338ce64132301c6030c0a161a585c4cd0a4610542724779836a06bc0144359879e23f41ac820c8de3134c2a1461d961626021fbc3ab07d50b3e79086f104120b3c0c4824d06c50b2e59983d318ee0fdc30e868307b60ef41fa82ed05960ecc2a78f29021a03a41488285014207d47af89f119a202f40b3877917b600a4647c22504560d0a5edc5710af215fc3d686070bf217cc5d0c60118591de6050866122222c6c3b987790de21ae45d042cb950e0f6c1de81f50142206440a8f3b13e200446688167059600a2599c61d07ee1a0c1ed8c77106220b41de854f1e5227c45998cd097430b3c098824d21d1273e31f8d008c3b028437a861d139d2df63178b7c939f31dc1de8ba1139e267a5d0c3f71292028437a83d50d0631dc60a8f3b17422f6c3178d0a96af0f547908f1b16ad2ed6249868887ef0fdc050811b062a208c6f24b5f87be0d92599c167022528d63008a351fc63b4256bcd1d13912b2e03d81c2946b17cc3008ecf1eaa3b421c2c3851595208e56b8c8f133117d65da8c3285070d0c1d2822d05060a921fbc0a118ee0ef45b486f507ee0bc414285f50c02208c3758cf516bd17d663b83bd16d2337451a83f707a62e8405085f50de90fde63b83bd16d233744a48b3307ee33dc60a8d0b933e34060bd8bec99ef0c6c47c826506852cce1c88b33133d33d605e8aa112c5337663b83bd16d2337467a80a118ee0ef45b486f50c5e2f6c2fac3f916d20f4c1eb8acb01da0a1417881c902360ecc603818b0bea340c6b180731d863dbc1024bdb87660f542f986770ee63c8478d86c5041a23f44ca81890c862f6a67acc77077a2da467a88e907a62e8267acf3b18ed1bd637a896e870b1b3c1c24cdf817a3d7a51aca35072243f266ec63f12c501be13d828100de3dc262acc550261323e17a82f1130131de0508757922e244430ec28505e20f4c30087830c020a141788bd70be61bac3ab861c90470f4c4114c3387920faa5ffc07303792fb62928f2697bf1a0c6f2461d8ed2048430e4bdb863641d25ebcf1b0f511bd65fc893c8beb1b2436686850dea17d25e0c28d06060ad25dacf2315952e8663b88e8848f0eec1238bc096d30f6c1fc4b038bae181a519cc330d8923e61ea831b06ca0d3c285c64303122dd2050c0a10a160f645818391146618fc4e4450b8a162c0c5b4899901420e441dd823b06822ed447c8ba104d61a0c5fc86011bf231cc4ac8e4303a2175c6b7807904c52e865818b6913321a0c17c8de48a172c0c5b4899901420e545d083df13721a0c3008df91ba2189472183531c9240cc2e986071ade153c329850b22292f3e0898d56976b05bc4924ba196062da45ff899896d302841ed8b2387de2b3648b8bf9121502860508bde8e430f545b490f88c4b37441aa8df88ba310ec64745a187aa2f3a050c68d01410d3e18d83628597153c148c3fd00e6) (ReplayFast.packedGroup 6 0x9cc5a24507983a2b7c0ea8c3d0a820904028804703de2ad42748ae2873310d41be8507073102e630080b8873305241cc450786fa10d425085cd001e10cc283854290130df4252843520ee12447ad86570cbe196c6768a4919e2291c6598ca70692075402f8c4710123394134826d0292338c67380510246299c65648098922197c32d8ced1eb610d41be907719660754523865719e229241268353073200ac0298feb19c50e6625090770bce195c2e6865f083e123c7ff8bed1f260074251839886fb12447ad86570cbe196c6258e8b04ea09dc24782b706fa33c46748ce319ce33bc67283310b36172414f82350da23cb4510828b194e04f41fd82f705f222621bec5e7086a3a2c023841f0922123c13a8277056e196c32f86571eb6312c68b8eb51d4e396c7588331006e0a7411b86d50dae1a9c6ea88091a5e01ac09e80af039205d41be83011129345e745827504ee011c21a8f5b0cbe196c75e8d171bc93e1669a81d519f5345e0e48dbb1c3238c401b829d0b9207543708d6f1a2e01b409e80ae9d7b3a2c13a865b1d7a00dc6dd4ebd9d1609dc32d86571eb63e147238de5066235ec36b8dd50ebe1b5435386d11e5a38641be806914420bd475e4f8584ea196c6dd4e8b9f0a3a2a7c4cd3509523c2275ecebd04a615847c3c5670c693e1632d865f1c62111c70c4ebd86fa0bbc0644e8b8cb631ca370c28b10121a9c3704deb9bd64122625c49104de09a41368e8b1f0a123c6258c7303ba38c2625cc4b006235ec36a86d90d4e1a8475e844700ba3b1c676812901113af60188ebd19d204a414e8c9f9f3a0222625cc7b188e327c11b829d006e1b547f586a7069a202462588790c1a32827c2cf0b1946111c77c4ef59f0a3bd477b84431df53bd622384591de93e1664d8c99087e324a7c0cf811936076c6264f8183ba075c6ad4e8b98ea3a4c2238e8a8bdf17bc77a8ee508963bda7bec45300663abc763883b1b393de677284531ded3d3e69a84531a613bae7758c8d1936112c64c4eeb9e9e11642298eea9e9f3bb42278efa9e4f00c47f546298c52326c21e8eec8c5310e42238c8c8bdf17bc77684371df517be210843f1e9d133e7938e92873313a45f685390a7e133c31485ef07320e4c1b186529eeb01ac0574f5d806202327adc65b1bf13d462e48fca9e9f3bac21c8ef49db73b6c7788e7f1b2a3aa40ea835306620de27a0c6350ace34aa79ecfc904713c4e1e48f131865320e64181dd08a63b6a641cc8d190610e40ea8c9320ee316a79cc43d03a23bdc83b8d9c9e4f3a2c21c8e7e94030ea417e85f3140114862908f269cab0c6472a4b4985fa0fda52dc03114b500460fa801089ab05945a440f3807603ca191c32309a90e7e1cf80170be20e3415c4c77806236b236ec0690db91dae63b876a801b017c0064f258a063a5a78fcf9120ee0d3a78ccd83068114de29b852b08653b9e26e83449da30f1c4104ea18a7612d274ec54b0a253a5e03d84328033006400780e69cfb17742c34e7b93c6394c13e4e5f8ada10ca6e2c391070e0d0a675c22519d5357627884229a3f14ec2584aa1877a2a8267ace53055a126a675c2290569334683b866c98670eb46194c238be2005a5a9c5a3083d09061208051068d2ce61de8b53068a0d0c1128b38982b0eb48904c07844a424a5efc22517bd2ffe5ff879b05de1e5a5ffc2fb05ea201a06bc0d700512f7e1138278977b369c1518df09773019401c4889910e22222bbc4330aee135a57fc07300ea0d3a4a0c3bd03ea3d3457f83a4926b0b241628dca911324d44a082f111112e9606d8202910f221c49882f51109221e17782fb110d2d3e2e18d689383041c1c04637820e3b9a30ec6370c391e3e87586ed8dda1ea2379c3df0f3d19fe2a783db0f1d0b463008319079e0bcc4dc82850efe1b24379867f041a0d6c16849bf937e2702599cf5b0ea9009656680250b0d2c9e12b902f0f152b5e0188d88914f0d4c6b7401f914e007a4e8c8a717fd26fe67a8b26914f008400d81188c531eb43148542804b25fc0128118890f12bc25484868eaf05b456b4719833e347a31dc719144d0db62a78bb8832f065c599433b808207a214cc3bf169d037e1df80df13a106661d7829906620c9c0cc42a987520cea05fc287017e0aa204ec36d0eae02741f180a11bf20c045d283c9075a0fac38887131e361dd410c8d5d114e23f44d4897d137e190c1ba85f311ee18ec33b4bb58a96276a19bc22d066d2b5e07081fe86db1d5c12b809d06020db41d682191b890db604e875707c637e4180825707520dd41b68bdf06060f241d483eb0e261dd43888f1b0432235449e89630be614c47c5862f1846439253dc22120f6094251ac98d06de26523abc09d07c60c045ef809d0eae0f8c08d83ef06290b06160835c939717647d349b9850a0ebc34246f586320dc45de409d8eae28d437a83ef12b207d404e89b9181e272c58c8ad6813b25645fc89990a160e2404e450b87ba095c1ea88e50a160d9204ecdf9130217cc71f885910ba02844d58abd04060fb425d80d1056227146dd85e9066202747238f6b0af91bd67ee8757077235e43ab811b0dea17cc73d8a7b180e334460a854b1c7e3d7c6758bb499a3397c18c86f505fe0ecc2f9828519a139ee87787569cbf028472f4e6d8eea19dc67bc73d0d0a0cb41524ceb9eaa))) (q (q (ReplayFast.packedGroup 6 0x2ddc5c5840b172118ae2de82250c5518a6138826704ea08943a68629170e2d2c5b985bd0c5733e45c8862b172618d432c8b828c6b16f467c8b910ce63a0c5bb90310e822e2c2e9848f171e183c5bf462b8b7a33e45c885e32062163c5c58b770b26408c2478b8316fe417c3078b7b0baa2e3a314c74d04e2099c13a85071609164e3398671044a100c2d885868817164c2054559858a12bc53945078ce619c41128507080a15642d885870baa185c308861b0bdf30b42478c008ab310143398671044a15642c385b50baa1ca42ccc611179115662d585af0a4216f430b8b628a43185c67c8c2e8a0f0e841cb85070a4215942ac82bf05c2166430d84a916b1166667c846f176e2fac7418bdd0cc62fca2acc5650ab22e7c5a6861b174612a47488a608acb16ec2de8b548ab319cc2ac85d30c0d156667c85590aca2f4461d8e831836159e3318c408acb0d54742858f207e2eda2accb5504822d42290c6730ce2089420185b10b0e16d42e985210c2e2d8c24785418c362d62290c5210a82185c30d855920be2f8c2478bd88ab338f42478c088a832ec47f9858b0c36133a290c61719f2148430d83988a43408c617848f0c363012283c5070a1b18445f345078c22185c61682411792123c30d8c00899f2eac2478ba28733304c2478bf6872b2f845e1843d13f90e362c7858d17990df614f8f9a8483163c21d900483df13c42e28648825b0ccc34840079a3a278a002c54907b60ff2001c65b000a000c1378dd08007000c21a8f5b0cbe196c0038c831dda3ce464d40078cb6197c00181ef1dd618a40028f5b0cae001c096826d1d5e114c63c41ef8c523de4649412d8cb6195c7ad8003000a197c3148eeb000e1294639803308a63d3c7858eaf1d8e3e84134869d1d263dfc6bd40079de23aa46468ee504d209b42528e7f1d7634c40188fa10da635ea002c65b0006382432d865f0cae3d6c0018005000e10d421c812d20ee3862096c65b0cbe195c7ad8003000a001c22981ef025a09d463941ef8cb6197c32b8f5b00060014003843908a6093477c8f071b42328c252835300ca075413b90151a723b4c2518651058a0b9412788e30dc6029c6ea88a306020dea096c65b0cbe195c7ad8003000a001c21c812d099e365c198838c825b196c32f86571eb6000c00280070b32114c096803f066235ec1c686d10dae366c62d8f2d0ebe129413b863519f6363c2b3828a825b196c32f86571eb6000c002824d168e36145a28dad18ea0d4c2528277202a34b473084a30ca20b141728d1d1321001e12684351dda3c2c77d80070c52326c77b80331e7241dc2528d9d1e9e0d4c7be8feb04e63a4a003c27504ee3a4c763803f1af61b44796800720ee3bdc2e48069051635fc7c440079af61b447968d9d0e360d4c0328ef71fd6093c25282c51f09001621a84b91dd617bc13a827704de405483b84ef000e00147768f0b1d263b1c6ce803f06a601946bd86d11e5a35fc1278f09058a12bc69a400588963bc473f8edb1b2a1bfc1a9806503aa1b040028fea800f3aa42258eae800710d47ad86570cbe196c003837d000604b40f78f0b1d5e09bc134826d1dea326c7498ec720ee0e640a481d1025e01640288a671ab507be0968435087e116412083950a0e41dc1cc81d503dd141e13a826918f1090677a826f1d5507be0f7826f16de0d220f7c459086a31e463a89e302920cc412080510ab207bc29088ec825b10d477d8f071d5a09bc134826d1dea326463b8dad1d8a41dc0a481dd1af60e6402686d900b204b47354003800e196c0018e24871b07541cd40038cb6197c718865b000610fc70c400386fa001c32b865f0cb60e541c68003181630745a2845904ea282a001c65b0cbe195c003837d072a0e3421a907707323d6c1a4800319363bec74981d11ca609cc763839b0666356c26d85430956184c78440038cb6197c32b800706fa0e541c6843520ee0e647ad85cd03aa141c22c8dad1ca609cc762839b0666356426d850d086601dc2a184ab1a663c14091883b0b86000c4c5450786fa0d2432d865f0cae001c1ca838d086a41dc1cc8f5b193231d4729827318f60e6c1998c4d09b6141a286c50d1ffd141e1a485430956184c650439b86a60de437f839b1e5a15921cacf0b1e0e30f422c834919450e367ad865b0cbe001c1be843520ee0e641a983310b360e541c6834907360de40ea8c0287371c0437f875d1e5a3d021cccd9b1b3a2b7c22c834918b50e562e686570bce10d41be824d045a3d6c1cc835307290e6612083471b8a0d0c78f841f09b60e6c31585430a1a194a1cacf5b066210d483b837d0bce197c32d8399202a141c20f908d135215042ac8fff07360e541b145599f0207bc47745418a9e253c4da818d03e223ba1cccf5b0662001c32f865b0ca214341cc4507805601447c08fea873315644d4437d800e100c21a8f5b0bce195c2e6865f0cb60e3c3388673183e30fc606858708b210fc1128227191e28345f98b4716e2405483b83310ca22b841a98832800f100c2f385cd0cb612441be84a51012001c1cb838f0ce20e843398a830946161c61c8225044e123c15d8b4716e20bac61882a3059a201a003c80906fa129421a907709223d6c32b865f0cb60e6461e8adf183a2a040ea850702922dbc2a08a0b04ee01c4003454186a600b441d8feb172a) (ReplayFast.packedGroup 6 0x90c4fc8bdd087a2efa121c24313de111c5db42438872114c4f940ab8ce619c429d85cd0ca6161c32f9116803f19cc1d1853b044a099c138801f048602ac15c840b0a1a10142ec89cb0b2616ac2a084a30a0d15063738bbf089a2fda283c50708a22ddc30b8bc48a1b102c1ce839706c619c429d853f0a26194c2e985410a1a2dea2a0c4450a0d102e70985410b260e741cb83630cba19342058b968a83156421d8540881719c4329865d0ba6102a15cc0ab0486007c21a827104ce09d41c78397057218ac3ae84cf11322fcc471c55711470fd4341489988762bd23aec53b0a7e145c022838f073a16c4729902309be0d1412582990eba2ec45b68add10132acc5158c3a8ebb0e3c1ce8345072e0d8c37f8b4d15862e7c1ad84f7123d1bfe2b286ff157e2d545478b6b06ae13dc19989a68dff0d5437f8adb150a2b242c683330c461d8c82446ff8a3e1b8c38386ff09ee2fac5158a9e8dff0d546b489a70c9218c4558462b8aca10d431a862b17ba394c5cf8b5515922fbc27a8d691d2a2a7a373c45108ae2eea1c6cb0108ae2bf215cc24304e20ae41c6464f8b62283a1c6cafd0c362bb215cc24304e2128c5768611161902ae00f843504ce01141cb839d00da02ac83b8365057207942818d7108e242fc0e0838d1d4116662518bba85730ae400f8435015641dc202824304e209d43398671044a19b42d785870baa166422885068b3316645bb42b98156090c13885930baa0ae4283cb830c22305a15cc3a104e202ac2c985d5003e10d402285b11f5241dc1218275071e115c327848f09220ae4283464f96fe184460045079f2a092a055c27104ce007c12185070c9e164c29d853f01561a4632685108c5318a457c40ab886a0114283864f1ca635c428284df0155193e57a843b15f1141e21a8045072e0e74283836501ea193c0f28d71038202ac1c684cf899e11042268bb6899f2f6421d8bba871b14ec1cb813d1e5102ae2b2804507420e3c1ce85b120460d1412580dd057217c42478691088230241c684cf01562d645518c0506aa188c84883330ec51a465bd861b17b1193e31a8af90c5711142208b830c2e0e62283c5070c6a18ac2c946358c6a10ec2228bbe8c6b2f742288bb68c5710d402283a1071e14fc2b6862917ba114422b864f176e2f6407a8e53091e124427482b90c7e092a314c4451601141e28385598cba2fca283c43b0882141c2c985418cba2f52283c64f0ba615b402283a1071e0e7407a865d0cb20d14125840b16ee2dfc243c48f09220ae21c6c58b0b1a0e34602848f185d102e3088c38848709d4582401f84ea007c205824317c1102e00f82750c52099c3968b608487007c13a86291e5a2ea41338b6104e22e1c1218ad30ce2102c53982c500c20a2c12780930b6a0d343488c28881709d41338271003e2e1c20286291e5a2ea45b08673074614ec11284af184a170c163825108160d544e58c28881730945c385ab0c1a3082121c0650e360d4c6bf8be1049e1564612401f8c523e7c796827104ce0e5c1ce862b0a0e1d3c3a1801f06c6090c2de9083090e102c0328d2b1afe29845d68ba710ea12bc5cf440b8ce214ec29f8ac3149a150456e840b1592144c03486531afe174c56c440b8ce60e8c29d8225080a17644e585930b5616bc5638ad508162b6a2a0cacf06aa417c31a4487a10616f42438ac3149a150456e8355209218d61288ac9058e12bc56c45419c263f3456444878b7a34ac80f8bb11c263f345cf424384ce2ba200fc26704e218a431585070e9e1d0c00f85b50b7a090c2b2401f84ce09c4314862b1e5a19c400f8487210642441a685410c6a1b062ec86918a1e194a31acf9f1e5a35fc848834d0ce218d432985d31f9a2f9a31ac4ef08522be22a0c6291e5a35fc2a08a61175a12bc3968b9e8a8318a47968d7f1f3e024c53f8c37095e3f345f74487803e099c3148f9f090e109c5aa448784ce09c4314862b0a0e1d3c3a182430baa1502121c39d072e099c2438365080a011433986710a7e08942c9858716a216bc1218b6b14222a3c07a81e102ae140c3734487880a19cc1d1853b044a17644e585930b5616bc5a88b6308162daa00fc27504ce09c4314862b0a0e1d3c3a18f2d0ce619c41d1853b044a000400f8635080a1764709850f20ee272c2c986530b5e0d342438b5120522daa243d08304a20b1c2438a65205229f2243c487161918d613382c8803f099c00f82c995f201a457440ab96b201a45ec401f84ce09c4314862b003e0b2405545418c222d9a164c4a50a821294164846d8c362e8a164c3550c363022055c01f04ce09c4314862b1e5a2ba48418a7f06aa298200fc39d072e099c1b282710c5218ac79683a1003e0b8405582c921060b1c53c85d50b26002c53242c994b20b245b385d50b26002c5a840ab84a2263c52c846d01562d6409388a2803f099c3148f2d003e0944574401f84ce2ba413382710c5218ac163839d072e0d94238853f003e119c69d84af01ea305c5e482bd155d007e13a8267057e0e741cb836508e2101402286730ce2089433685af0b0e1014217900d014e2e0400f462b9e5a2d2c5b985bd0c562e4c1aa8093209209440308b7b0c6a2972238c4710a0607948064635895e18045c7462b96e618ac3a787431f3e19cc1d1853b044a3f345bd84050bb2272c2c985ab0b5e)) (q (ReplayFast.packedGroup 6 0xae42e5824a85732dcc5a680ab049723d45d640ab8ce6181c15f846e809719cc3388225080a012c5d485a51635012e5a682250056007c4f5805b00962ec420285e104fe02ac2ea8151975a18242058baa8157163c2e3801f13d60ffc02d82210ce619c411285870b5616bc5d58baf1cee188c3a7874d0e4a3cb42f58253175a0afc303404b880a19cc33883a30a7641dc28785d9139610d432985890bce0d3412a8ba88057007c3388397073a0d8c0558273005627ac5a68ba91586016c2de804b176205441258b9b0e521d4c15c86a1173e17342ec81d30ca614045d342b98b7a016c3a687531e5a3e7c35090490852063c2e6424b8b26174c5d682731752183c11fcba30c12123c5d5415188aa11245cd8b9f0bb2164a025c01f005627ac5a6805b158602ac1398ba9071e0e7480f86e51e5a1a843a6804b02a210d422e845508922e9c5cd8b9f0c9e277c7738e5282a328f45d79111152e00bc726404b815609cc0158ba9055e012c30a8baa809702ac139802b17522d34561901f0dbe1d0c00f89eb055e0ab45d58a25009608fc2248151173d08fe321850702a316643048bac809700b42c58ab8805702ac139801f0ce619c411282b90c8605440158b6115a6016c7e981d10dbe1b9435085df17860ffc019808f01120e54227840517f61dc4192804b049608fc28b85868497171c11082e90496309c2c485ab0c46308439285eb09463092025c04b146e04742528a728bbf09cc5b08fd30dca1a840e886430b26145c4ef83250ee1145e1398b6100b60ab451b802d011204740958a7317f6129425485de805702ac28b802a8c5718245b145178c12102c584406796b22d442478b6280570ae40558151073a0e5c1b185b9081600ac5b18abf16ce162c30a805903a218ac2f1874d0ea63e7c35080670b9a145a315c4550892145e2cc8b548057102c2dc805b01263cb43a6802b15b22b54818861508aa11242cc8ac8881719cc205402b80b6024c796874d0dca1a842dc81d10ee20c9428b8d47011e1af481885890056092c15782ad1475145e0e88771064a016c04986e50d42173421a845b08ba11242ac85170b322f24729864f09ba2abc5158c348b3317542c985988a2f190c29d853f0a2e2edc72984df09ba1bfa2accbdd177e305c2ea859282a309cc00f89fd13ca27642de81510a1a280c2ea89f30e6a13dc315844513f11436339860913fe102e1578bda82a3407c796874d003e19cc33882250b2627bc0a88241089a27cc4fb84050b0e16ac4ff86090946280a15cc0ab04e60e741cb8363003e19c415c840b13fa27944ec8a090b7a147c2ec8f2d0b26194c3a689ef0a023ccc4fc440b880a19cc33883a30a7608942058b61157e2db402c81d10bb2272c2c986530b5e2d442808b6b0b9a2d742ac869c8817016c28685b50bb230a456e851f03a21b9479686a10e9a17345e8840b086a11747298c1b09be137440445cd88aa3962286c05b080a19cc33882250b26161c2c485af0a1a173436186530a021932361c03915b919362de805b0072178c5638adb159e15643a745cd8a1a19c45698c291786309c0e886530066023c280869d182215663a18a148a1b19c42868c291786194c229850118211436338845d08aa2f445df85010ca50ae60558273073a0e5c1b1801f0ce20ae42c985590b9a14341ca82430ca61594277864d089211545db464d803e18ac4f9455998a21b0c2ac89fd13ca334c4f745598d8619342ac46c38ce22b4c56e8ac9158e159432984ef085240b4120464d86a60744326871b0a3e2f82326c6710dc61b9436186a12042023c27780330ca62f422accb61157e2d545a881d10b1e3a1a15cc01f18a202ac13985b505722d844f28abf16aa2db422485d316ce156434d86a11f3e1d4c43a8cf916ba19645b5455983a2112435e808f143e00cc5a885138c1e12445ac42b98b6a007c62880ab04e60ae42e98c2914122b745f784490a3e07443728f2d0d421d34205c6bd011e33e4522802f18760ab48888ab2857316d400f8c51015609cc1ce839706c6177c15c835313b22b4c5648449213a102a15cc5b504e6007c29d853f21221b8c37286c30d421c2c15c84ef0a2619345f08ac913e635a40e88a9f204210d422a8559176d193600f8429086a18ac2248ad3072a35a472984df155118ae21a801f13fa276421d8d6913de275c2acc4df1ca50ae62da90911e5a1d343718dd50ada09cc00f86730ab2102c15c82bf060617e4315864d13fa280c30489fe8c5716d400f862b13fa40c44ff462b8ada16d40e88f490c560de22acc5b5003e2f842ac8cf917e619545f5455993e611742ac8bdc857316d48488f2d0e9a1b8c6ea827305da007c15c840a8c9b007c0e8844906f20e5419289de8c570c94015824a88172764569844919f22b8432a8ada85730ae421a90da85730ae43008a0303a23c4c1bd42b9931e264c27982b90cba304422489f8857330ac2248a0c8157007c13f85e5044a0e741cb8363003e09fc2d280ab0ce619c429d853f0b26161c20285170816199433385e9057214342e68bf30c5610f45638b9b179a13dc3a3462b93d627641aa84f7109917365048bef087a2f42286c9e516aa10f45a84507969a2b0c5cf87351761102e20282430bd20ae629d853f080a145c1ce839706c6211c432864717622db41a98adc8487) (ReplayFast.packedGroup 6 0x4bc01980591f7504b603e84b9090e122c1a2812d0c2a2ea2096c61916ee2e4c5c88a930c4604b2245c4b90915121e20281570052121c245c48d19a1121e29d83970a06078c7f8810d1e510e561208af8858f09040158225058e16c42408af8858f0e54163824b0056099424385ab178a2e2c290874f0e86122a243c395048200ac13282250902120e30d8b7a890319cc33884051cf90e56120802b04d219cc338822517c2308420285dd0b56161a163c02b04d2099416382410056099433983a30a7608941ca861b0b722dec5c98b8b080a16ac4e54395848200ac13282690ce22e1c5f08c210c2610142d58bf118490b1e30c8615170d092e120802b04ca09a400f86730ce208944fe89e713e610142ee85870b56185c4ff4241803e0e54015826913fa09944f3824b04821d347cf85bb058e27bc005908a8483090416389ee868b1414208424b805609a400f839513fa1084132838f073a10d421d8fb1088a27bc4fb89f91ca6137426f834504950e561ca8425805609a4582440b884a023a1cac02b04ca19cc33885bb08920e5420185b11f8e102c8188427090218442f744819716123c5bf44278c36183c5c7439588920e542418b9a872b01745218395179a109c0e481dd03ae07445df8a9b158e138439f4427872a2f34015826516ee11242dd805d084e1ccc351808f0d7a185c0178a29178a2a6c19f82b0882319c42ed83610ca50e5622485bb00ba0e52204c9f708ae27e2163c61b0c2e27dc24789fe8497277c1d0838f090d090e3a184108097123c71e402b809600ac582404b8bca08942d2806704e6092c025801f0ce619c42c98587058e2edc01984090486199c5f9440996f6102432d8bf288132d5402d8397073a0d945f78fd306aa1b9442386a114be02345ee812f09022f62163c53b072e0e7429f8409087a13241b282c70bd2211c1aa864716e221943338510858f2db45c983a1072e17a405582e3186e0b1c41344c9881210f429f86570cbe17a42728860881310245e8865b17a910265a88fd30dca1c2c82a8bbf0cce2f52125c02b0096007c11289fd0b4a17942c989ef00ce092c504865b1419092e4f989e506aa40fc20482430cce2832033c6730ce2101458d402b809600ac00f85e104fe019c12589e513de34944f984c900c2274c28684af1405132600f8d2513e616f433884c90e9a3cb4049909114120d3436044c9803e34944f9807b0b1e16f474189f90a0613245048d47086a143485f8a02899318e483b424b80ce007c2f0827f0496017452184490b7613ac205c44900ba4272125c067003e178413f804b005608942648b51176e016c1258fd31e5a1d34289845b1776128c5e486090815144e2de84eba062102e2058bc484972edc3388bd10496143c2ec90770b12194c21a834d04a9132600f85e104fe163c22a848b0e861d3c2f18e850b6e15942058b6716c6128c30a8b58891711542c7905085d339442f1424b8ce60e8c29d8bd1176e10144e540678096007c2f0827f00ce092c174848b005613240ab84eb0a2615642c5858d081630ba2acc02d08923a147a287530392077435086dd1cae01cc537448b8992138c24545138a26162c2c68a41092a30ba289c04b003e178413f806704960ba426484eb08923fb2275c59316ba13ac0168a1f055a44445b5875b0e9a3e7c82a8b6d0ba6144c5b344eb96ba07742758f45055e16348888b6a89931324547802f081613aa264c5c7089201742c984c9208211240178aa71546417c55985d30c1e2aba264c5c70ace12442ac448b8892017421085930b6a16c42f0801f0ce2394c320848b064a08ec19f8491091e13242ac84eb0b32171e0ee81d7154d16660478f490d3e0afc6ea8517a13e0c52275cb5d16c607742c58f4485d3019c125844900ba0ba42758b6b0cc62dc2275c5930b6a0e567f48cf885d3092c0338593003e178413f804b00560ba42e986590b2616d41c7839d09d60d144ef82af072a145a2b3c44920b91566016802f1425145e61a8e69155d0e5622483950a0f182461744eb8892164c2da815703c6137c72984750a0e300460284eb0b1a29ac03986dc8a0f1124396874d19f2183c61a42e980ce092c22485930b6a012c174856718760e563b78cf885d31124831424b80ce007c2f0827f00962794174824b0cc62832125c0690b26007c503858d072a394c26f89d70666092c50480930c461d8a1cac069086a11d46a389f71412183c2e98a0285d3007c2c989f9088a417c504824b8ba6092a029c053132d019e2c9801f0bc209fc03389f30baa092e2868a0280cf007c2f0827f0096164c204840b00ce2d545f1805b0b1618245f385d317de351c21a845d1ca6156426f84dd153e1d2c5f540678b2616c42018673074614ec11289cb0baa019c0a8cc370c1238f2033c5930baa10240338c2d16ce162c02d8d47086a117472985590c9e1374557874b1869019e20486090c1e019c5fe8fd3092211843728a3b1ca61a8401681511826193c26e8aab0e9630ba0a8c45d14bd012e00f804b1736164c1258b9f0b9e175413f81511751092e0258b9b0b26092c2f28ba88497012c5cd8593003e27ac5a6805b0bc21124125827e857300b4095808c849716d42058bab213a40c2025cb4d00962e7c1258ba9003e27ac02d8a428497007c4f5804b173e10f45a6827316e6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1db455b4067960a1eb413b80668bcf2e9c1988c188bcb1dec57842cd97d60cc45cf4067960a2c643d6806704da0b343308a06859b279400f89e113d619cc338838f072e0e74317833106860b3432d8a08859b02ac321835506ca20cc2f24067960a2c643338b050f5a2c64136801f0bce2cc403387470ee22cfa033c01f163a2c941d08397073a116422984471b5a2ca459684a50946168c32d806714aa0bac59d836516860b341aa881c8ee3007c58e805b164a14ec29f8e8f1652168c3b890a920be196c5a14771803e2c745928397073a196c033836516860d5442245e7960a1eb458c826d0062179c3a3865b10321dc460d8bb10fda2db23b8c0310fbe196c40c839d072e0d9400f838f06861dc45d38b5d06620d544d24771803e0e741c7834315e2077440483310ee120665d78c1916d630ec52f8fc31fa520265b583311ee620e45a885a300cd1f7e5808af100621f7c5f58b550fdb35ec3698a5e8fbf00c402e8a5b0d3a1a6c7bf8f9f1af640f432d8c3a8e8f2c143308b188bcf179c580844715f1179e58287ad163209b432d85e70ce2173c339897f203613bc3308af115d22c443a38b148f6b2e6c1988bcc8f5b2c1458c8397071e0fd429d87ad21fe1a0a3d6c66716311eae1b98ac48ef70cc4588476f803e1dbc5928b3f06662a323b7cfad06620cd454b45e58bca41ba3b1c01f16860cbc559475d803e0a023a5c06d015e050c09d83131e521a0c886855b038219741b2473f80b63d7239ac6110c2e305c6168451091e2f22394c01f15c90cb619689b90e25133e00f85910b1a2cfa204c40908b611745fb4097899e025a37fcb8716fe11045bd46e7961a1844582442796b2115c5ae424585da109c12246c38886144a360d02d0eb51a4e0558547021a1a4c1cb838f07fa27c479583ec8d2702ac25f81f50a8e150c34980e1022605660ac8f47070e0fb2349c1f5093a126434981fe873f0dd42b842cb893a1a4c24c425f953a3c8c59e411181560f74146831b1e8604440fd839f059600a457f825e81af02ac06780d68c9f02ac06990468c9b032c0be464b8026403a31cc2fb07ed17be18d8b568bbf0ea41ba83e8849303a412445d987b20c143bd45d39b9e39041668d14849324d412440d981b20aca2e8c3d51041172e65f8dab054638421c2c3d50709171e1dc90e2856b0e8415a44038882116c64240ab8156100a2e2c3c7169116be1e283ea8b5717e424b42b5803e0ad22d2ce851f7209422ccc01f07420e3c18282b48aff0ee47a94133860204ca2b8ced11e4644822b3c449190d127e1b98d6288071fb420183ad0762217487685668807127c3f6840301b6442a24fc7b50b32206417f8571013a15fc20185f9093e17cc05e8ddd0d061e3c18488308b330fbc3f645798626192a1e1c3ad078515a67168ded066236ba2b2c607174115561ec8fae8aa3024c1aa8d0906ed14f63418e30898f00c46bd41ef8616042459340c3a1b637da055c0c303de12fc05584c6880f14cc202c4bf1ecd02ae055840515f215a47b340ab818615fc2bc8405080e151c2a18d1f0966181c16f80ab15d1131e06181ef080e2c64209c5470a8507be0fa87df098e14f44fd40c3880a100c20981ef0aaa030c57b84370aa107be2028af9087607bc58245558aca101c2aa85990aa6150a2ccc40503de13822aac4070aaa150a2b2c413080a38642cc84390aa238c2209c413080a100c57a8e091bf62bcc21f85691bfd07be20281ef0b4a386433080030cce385470b8e0d1bd2188c2298c6504ea36ac19885648b4b07bc21e84390b4a38c463980030cca39247238df904ea09bc6dd8dd10c4a00fc8248f2f1af516960f78439087a000c330866718d238b47178ded0b8a09d41378daf1b8e00fc0348355152a35ea0f7c405080638246fd86610006199c7028e071bfe379c31185c5088e318c1378dc100d20d540f790908b3310142018e09086e38620f7c6e30e0e07ba2c9c4550ba1162e17b868a8aa3154457d8afd0ad23892209c58b0826100c2aa8af515e61eb22c5c4031bf915a62a987ac8acf1ed405088408aa3155c58b85570aa22c643d644138806382201ec03d0b3a2ccc20945658b3600fc79e90708ab30474044452180ae049422d808c8a1b0164286451380ba00c42b4450d8062074404744e189c2389c70d84411c1913ae2758d6509ea385a275c4f309e235b21bec59706f913862648e1d088a382a264c457087e383a245c60917cd121e8148f591e65120e031908a81eb0d3427780f4884b017484543998e9a3e7c1cac5bb0f550b1e02e802f03ae023a125c67305b62c0a096caf90892277204bcbe1178610dc5fd402b97ba30442208398803f0e841cb839d003e00ac1348265025a10d41ca85dd13c6164c12582c713fa113c2298bfb012e3042163c43513c617741d08397073a1154228844d13f2025c4fb424b886a278c2ee83a1072e0e744f78bc308b611745dd8bbf012f3ddc7928501012d04b60968394848301640e885cc825b089401584810b5604b4132826904822e1c5c58b7f0c12128c5c74241844a00ac24085ab025a09a412582410849092e5fd82458c2e2ff2120c6170c22128c616412d848200ac1328269044a04b42d7848109062f82096c24b00560994134801f044a0b1c1ca85dd0902164c2c48245025a18545c38bc315a6) (ReplayFast.packedGroup 6 0x178400f83a1072e14dc294803905023ddc1738109015e010424c4043803e0e841cb85b30a6e14a401c828105ce011c08480ae80730c24341402b808600e41138063090216b400f839d071e0d0c015824b083626b2125c227090216b40a8c5e50e51018e0558151008600ac01c822700ce178400f86730ce214ec29f824b215216ec16682e906a2176c2c387410b121dbc80280510e9a3e7c43a913708522aec4f0805500c63f7c1b0815703c229540858f6e86a314fc00f853b21520b34592866d1b062a340ed86ad0a390ba601c8151049614fc00f853b21520b340338043005617841c7839d05d2190c28889af1e3219b2174c0ab00720544125853f003e14ec85482cd00ce00ac11386730ce22d0c2ed85870b12108a166c01f09de13c42798b4308222aea125c0ab00ce00e4021802b044e007c3398671071e14ec1ce853f0b22092c2d68d830b0e0d042da85db0bc614443a78f7f059a26bc11c825d007626943238ab2859b02ac0338591007200ac3388673044e010c12585ad0b0e360c2ed8151059a35745cf832f153d0b363b18bb0849702ac03380390086089c2f086730ce2092c2d485870bb619b2125c0670b2200e40a8802b0bc2092c5d58be3185e16ec80283310e9e1d347bf8f9f0cda08e443a800115aa10a427784108497007c1ce838f0686019c2c8803902a2010c015824b059a1dbc2dd900500a21d3c3a687531efe3e7c350823710ea2bc405582270662296c5208adb140e01e40ab81e100521934057424b803e0e741c7834300ce164401c802b0be608d44b88f7f056a1d3c125900509150546021802b0072019c00f853b0a7e2cc45d3859102a22f74802874f1efe3d945538d831832179c6bd8235006200dc4fc885504d612545c1829f18250546033801f16622e9c021802b0072089c2f0838f073a12044f185a90b5a304c1a18c190bce19d433686510c8641dc7b189a5159e22945e083cf06a2252c4b8870d11f9010e015803900ce007c0218b31174e2efc0a882e90d3a1d3c1bc9077159e14344fc826b1706184460b84a30c362fda1bcc01f166216447f98c1a85d3007c2078b3082a3007c598859102a22f72021c02b00ce010c3948af515f20aee2c88151a00a1d3c3a18cb0808700ac01c8067003e010c59481511642184430d8b3b094636b211fc12701ed054600f8227090209ac4f08033003e092c59d85b70c12121c59b85a7167d010e01c8227090200ac033804302a2092c57a803f1ee6162411f85a7186a16dc174423f961a18245844151973600fc1258bad0b6e18242438bab0b4e2eba021c03900ce19cc0218b7302a218445818bac82a32dcc1d083971eee11b2037c5e10eb9010e03385e1003e0a040338039044e12042c489e30bba00ac58c806f02a200fc11f82391efe1d3c79985b7057618f402142bb972230d430d84a3180908fe033802b0072089c240806f02a2278c2ee8b19064a2c44021cd1b0b4e02ac339853b0a7e195430e8515047e0aec0218fe685772aac30b8a92847f14fc29d851503c22a220a8cbcd16ee185c1bc406f9ee62bd2015c03900ce00ac2a08635094601bc22e845113de09ac39a8b7680df18d42a084a3177e11544fc826b0e6a2e0a015cb1900ce00e4113806f005612042d48c1302a209ac30b8b8282a31024251823e8057178401586090c2e305c1258b8280df111422b806f17b2123c5f1848b0496185c5bd406f88ae117411385e1090216a40a882bb00de1024135861716fd01be03e89e30bba007c1ce838f07420e5c251806f14050aee61684a30e8d054611384810b5201f44f185dd08ba007c1ce838f0bc20e841cb860913fe1d1c037c04704d63ddc0a882bb00dd0de62d685a717890af67c18f6485772d04057423f8c12305a01cc0670bc2007c13e80670bc2007c01c827a82a30fd426286828073019c58c853b072e0e7411f87290b2200e42838b010caa05445b68b4d151e16e47b281db1efe33843a783e30bc61a0c25f842682a32bc41ce83970a7600e4283872916022a242de85911eca076c19782bd0dae3dfc6ea874f06f23a141aa8457088a19545f78c0917a2123c251815080731ca43398039174e2d74567851f0dbe3dfc7b28aa71b062efc03f829719ba17cc609403995d21ca45788ab70b2207541a980650a3e292c01c86df0dc6115c7bf8dd51eca0dec1f1868315ea360c25f8aa2847f019c58c801f0a760e5c1ce853f099e08fc5928b31163a0aec3b7850715760d4c0328a4b00722ca422b84451b5a42a4251848f1676182459b42bb803e2c9458e8b3105762aec0ea835320150aee00f8b31073a0e3c1a185e10a760e5c29f850709d226b4222866d20ee42a211fc067163208fc1c6853f073a0e5c29d850709d21dbc00f838f068617844d68cd10575141e02181e10e950aee00f839d071e0d0c1d0853b072e14fc31a8457088a011c5ec874b091e07845f184e9092228b415d9000871b178429d8397073a2e9c2f3866d20ee2f745298bbf008e1d2c0e481e1154e33841f184050d0508fe033862915e208fc2678ae917722ada11fc38d0972128c58084510a0e2eb411f8b9a8a0f141c5b38b51091e18aa283c50715b22b1c247860915a9141e2de81d506a634ac3718dd506f21ed4198848f0a0e30d23a3cc1308ae2ff2314c0670c522be45788b0115d2)) (q (ReplayFast.packedGroup 6 0x8dc3688f2d2092319480d8ef3012641dc7cb8c4f03aa31a2049c7ef044e317c115836518e20f740498807159a03c462441858182089c115818506ca0f041ef83dd0fde2f4c4034185818204640c281e3900e10d42c0857b044e08941a685e90c0e180471c8db51b9638cc2cb85bd09e6178a0c2c3090bd244c208cc643101e0c0478940c1844e08ac1a68119030a0d941b18a3f044a030405e811b002a00740f180af20ee172c2f98227044a36cc6e48c6d20921b7c3728f7f0d4235ec52d8e3b1c52199460341e383c6082a199c3291b660a746ee432985460a846d2420b8be612f470f41e3817a12e4095849b082a078c2f98c6d0fd211f420241e3802a009c79b4185817a046c1138015003a08941eb83df07ba2b3418a827922622b4424280ae8233089c11587770b661f3c08c8185069e3fd41eb87d504be1f720c2c22704561ddc3e7811b044a06141a0834303c22f7c13e81e30cae0d920f1c3d707ba0c520c2c227070e23e208cc5b3044e08ac3bb87d7023206140c481e103c60d9432187cf07aa2dd20f1c18503120ebc3e7811b07820f741068acd0faa1b2407682850d0a0ca46794185875e1f3c08d8227045608947fa8acd0faa03b41428cfd064e0e1208cc5b3002a009c08c81e903e214c40c24119818216cc3eb81e3044a089c13e8bdf04561ddc2c0818902320a8c1058c6f19ba31b2105c5e10f9e0474095820b0d9a1a5c176861e82331f3c08d801d044a008c62e811d19fa082c08c8f2106121c442e287dc83c70894113822b0eee072408d801d00460cc41998da318ba34f408e812b19fa36b408c84a5057e23946d581e31b1236ba2d9c5b3017a44240fa82270456072406080270b0a08941a68feb15ca16d41018c5d070e0474095836319fa36b40d684d71c9516d6113822b03fe080c0f0838706c516ce05e90f70ae6161488486410b0208946db82a30bf238ea2cac3d707723d321afc31906bd16262a5842b15dd161e2ca820c8aaf152486a4551878e0bd42fa4541820e355a28ec2ef1f4914562a384bf0abd00161dc8203000a0fb2288c54f05d33ca414882e88a0f008400d839c800b00142408a048a0310ac74e44f38e9e1d347bf8f2d1f36000484844f18062016c3e39090899f35ec31186d10eca1922245c35706a63a92051cd8d06aa361a04dc0a3013600a2243c033089e016c7dd40c78542031a240c0b7009202aa238cf2908db0e1c101442780ae2ab2212d0831f863e82125c5ed0baa092a211ce231a2a049463844198832038424c441b897e3f5c0fa85470a6614a429a802b0d26150c81284b31aae056c1ef8aca88230f547908f1b02e619f4204c0e90bf622fa1d0c4431e6102ae0558f2a873b02ac59c438d815625021bcc0ab0c390dde055877886cf02ac5b2436181562f3a1a8c0ab0c050d16055870e822b02ac08a41138156044a085c0ab02150a56055829484c302ac13042e981562752173c0ab0ed50b660558bf0836f02ac0db42d381563daa166c0ab1ed10af60558fd4849702ac2c34029815600a2122c5bd00b6164401882452122092c04783711a463a12125c5911c9d09162de8591212d088602d82d30e7d025e0388467086634747d4406f8b1a3e1c67c4067824a3eda021c15703c6140c565807b1fe20f7c3988f910085018e0318c650872318a031c453088e37ea021c4df03c61cea015c02b16321974037806300ce010c01585e11632007c13d839d072e0d9400f838f0cc60d0c26780970aae1a0c5748ae515e22c5458884a907c608842de85e506aa188c5868377106a17f43928700812f2ba4331839d072e0d945788b1104962bf403b845b13ba04ec238906b156e28ac544406f80ce010c01585e11632007c13d86630cba007c03783e315d22b945788a51162a1794030855080df0bb433184cf003e0e741c78343072e19741b28ae915ca2bc45288b15162208842de85e500c20d543118093134620d436f8c331efe1c943898d7b046a0a2439e80370ed1018e021802b00ce2c64031801f15d22b945788a510b2201846a3806e80c7019c02185e1003e018c13e406f8cba2c52031c0670086178400f827b00d600ac00f838f073a04ec835834115ca2bc41f68a89065e2462021c04300ce178403186e715d9018e03186731605010e135809700de2c64033802b0086198c3b782bd068a091215ec01f073a0e3c1a081e9156e23ac4ee81cb1511091600f8245173e2cb45f58bef153e0af451e4245899e007c802874f0e9a3dfc7cf842513c227ac7b289d6812f2c64015801f071e0e741358097025b198c1a140979632019c0158063012e198c021801f15f22b9457a85e514a5025e0218397073a014426f841f0ada025c7c7801b02ae3dc432e8366812f007c0e48af915ca11ac4ee406f9632019c015804300de09ac096406f80de018c58c80670056010c2f08673059a155c29686ff012e2c0c7d585a904890b361c7839707ea1a0c58c406f80de019a125caf908822bf2031cb1900ce00ac021853b00c60b6c16c4063963200ac031824b1632019c01580431a3d092e1c7839711c5018e033825700562c64021887900562c641c7853b072e238c2594043871e0e5c1ce85dd13c63c9428083671ec6010c16d85291145010e2f08663073a278c28083970bba3c941b38f6300fa089c24080430b52) (ReplayFast.packedGroup 6 0xd0c1ce8347076a039c0f08cb5196e02bc2cd84350bf2331c08c829f197209dc18a8cc5057e16f42d2400184aa1d3c0008cd680cb089c11580c106c6019403180810012202c0758ef30eee03c40c9881b05e204c435a873d10162e7440d419380ca030400480630102202c10c80ea81e3007401380e9208503ae11587f30a161fcc115881b01e20a141e882f102620b3c35940c180ca018c040800b0c5e002411283d707be0f746e288370fe603c440d880b05f6315459e406580c6002c3178009023600540138225064a019405680c101d6064c0ea83870592060c20a907283ab089c115865106c9064e1138015004e08ac291818305920e1c1b2850506c503ae08d82250012002c060806300ca18bc00a80ad064a089c00e8027045612f40ea80eb0326060c103841509ca06fc24b85391fea0da4511868883ab12f42c0857308fa16aa0c9c0150046039c0fa8325004e101407581fd03061054272853f1e9a0f7c40140eb8046005407381f5044e0074013858504561dbc164838706c606fc2a7854314ea135a060ccb5066232ea032c0630236089c00a801d045602bc3bb80c11ae2064c08d801d044e08ac0318015015e1ddc07580e9001603046b8806507ba0d94321908481d708ac113800b00c6046c00a801d015e1ddc0608d71035a0194112862f0ad208a411383dd05d617ec170830900c609dc176822b06ca190c00e857b0866046c00a80af0eee0204004850b0ffa1fec26483c90cf23c7409a4065844a046c566806501d603b40c9c405100503ae202882c8183089c11580630236005400e80af0eee002c2bd821d044a0d8c7fa83d7159a019406080ed01d6201c40f906705f610cc41481d5066208bc6df8d631bd2064c4e441d5844a0752060c2250016046c113822b1fea0d8c1eb83c10fde1fec3f8888901820cc40eac3151b4903066d3832d11710196681833119f9018e005800902360894113827905da09f4115834d0bd2019418a82bf07ba23941b290770c86197c060829503aa018c62f8dc7088e370a0eacded1bd2111c6304063844a018c6328dab1c1a07747934063844a412436f8f7f00c636bc2638c6880c7018c223843f0922319a060c227044a32d465b8cbb1986310c65f81dd15ad0196113801504560894011834d07ae0d941b1865b0cbe41dc84483b901ce32d465b8cbb1986310c65f833103ba37aa005c11b044e089400583d707ba078c060834d0012075400583d707be0f7408d8acd070e15ec2b98227002a00742c28023015e082c0ed836903da419c32b8d830866019417180e702de1902171ccb71976330c65f8caf198a32f4228876c83b7030408d8015003a02bc0e4834d0012002c1ef83dd070e15ec115822503c206b41a0843303b60b2465d8ca9197e32d41978dea8593005401183ed01cd076e08d8acd044e08946df8da319fe076c69f420b844e005432c8d7106d1030608d800b07ae0f742f48315226101961138015003a008c057820103c2039c6578cb7194a330c65e80650182292c65c82771989078e18a827883b70cbc078400b83aa002408d8227002a08a41158023069a0d941b1800b01ce286450b83a51976089465a80150cb2195c6618c07198a024c654833d03c24022049c32f1eca076c35f400b844e08ac1b183650012046c2b98015045200742c28023069a07d432886590cae44c460382ed03c60e341d286410416002c04982c88017089c1128435082a0b8c0058dbf1b4634fc68d8dc085c737bc6d88e011a363522164c081044e08ac1b1818906ca190c08d8015003a02bc1b58777052a138425c81350d661ae4790871718660a0c3fd42959e26214a005c5bd086a105414a800b1a4d0a566f38da90ec23512105c227002a00740fe81e109c632dc6618cc5015e32f42de84350016292a0f1c227002a0074112838f15ca2ba458283ed0b2216f40f080af086a095400582c908ce2bd20eac00902360054114801d045608940118cc9161e37d45888db701ce024c1ce81d51bc2078c1d281fd1a960cbc40582fb106d078e1138dcd07be0f7456680c11a2507560118015003a046c0048cc901ce0e7458880931bea0c541128db716222c3c2c08573045208ac1ee83a50bf207f471d8d4b065e17cc40540f18fe603b440d40c197fe0b1440f409383ea1652004c009012616042b982250bf22ef2004c0930236002440380c107be1fbc56680ed1a0503060048227012636fc1128da70b0215cc115834d06ca0d8c06086d11e5a41246f490770bf2078a060c0371f361c0c2cd8def0cae37d2004c2250126369c1138dbf0b0215cc115834d057e0f74472836500121b7c7bf82370bf237c2004d04904a2093c6f485bd001241dc6f7847318c1024e51f80c1044e08ac04987770fde03c41b283d707ba203c12f880681e3089c049822501e202b45f240f18182089c11580930eee1fbc321811b044a03c46d18dc9046e1b5c6ea81d5100e2b3465541d5844e2b9c574822b0eee1fbc0e4857b0ae608a42c2834d07ba239414a837b03120e9c1e3820d1e421b3c3888785170a0b8c0c2c2ed07d503c611580c1069a089c0498777003a15ec328843301e21fbc115850a81e31fbc08d8225100e2b340768d0f1a0e33f459a90488127030408d8227002a0074112834d0f7a0614057881104fa021c6368c5d18be))) (q (q (ReplayFast.packedGroup 6 0x41409680e304520894176818504930acc1df87dc830b03943ee40e3857e04141138229044a0bb42ec834f076e15542cc802b056610d424a84af044e08940c2846f163a038c5a84185965a038c5db412d820a08a411282ed00160efc5e340d9877e0362082c2ed059e0e12032c2271ba20614724806503120d6c1b4810480cb37e40c28e490002089c6e885c3044a36ec1e0835504a21b7c3718f7f0e0e04141ef83dd0fe2207c141812d1e4213bc03287110c921efc5a485df0ac608d2082c1851c92207442181050259061600082271ba2170c2bd8585030a0d3432982590492229a12cc0010bf616042b98f5b05ba38dc12c83330c222a2c2fc41858002061419a8332830b04b40c28651103906161d68001044e37442e185fb07820afc1f083dd020a39241248d6f05ba0d4c3fb88fd210a1e1c0748699030a0b9216ec0010bf60e1c7ad8e3704b2183c55e800a849313bc282850f1c6238640348a210dca1c2c2148003088a38da082c2270c8604141ee83e1075a0f041c387f704920a0c790871107d62d241768301101a0e9c3d142498a96190c0c48dd9109104b61138dd10af600740138585025a0f841ee81c70ca635bc724835b10961fdc0c684f509ee1f0c71885371c3104b61d68001044e37442e182251b760e1c41485fd025a3c4c17682e106020e9c3cd412d8f12089c32186470c8a207453d83df06d2165c2cd87f1031219dc3638282800304b47218225025a36d41138387045200041ed83d907e20b3c15983a7052e33ac5668495092634447018e210492038c25d879a800304b41c3868302ea09541f68325044a36d41138dcb045637cc1a186610cc619547198e2b1c820d54000843508a2360c701412d870e08ac112844b05ba1a0c12a812d0809112e2c0857b1fb10e9e114822501ba0aca16ec5810af60b741128dbb070e15ec00a8229003a0e9c14b82b319d6125406e84931c1238940718435089e112c21b8c731c62386429b80ae874f08946dd8de50b0215cc2fc82cf1c7e0a7c1c2c009101d0dee01b91231f350dae85f84b285930b24167435f878e2b0433442a986de0c64154434f87b20c14164433d86020be440f433587ba210a199c601103d0cb630087d484171804390417580161f72060c6330c6215aa031c4f511f900f6113822905da0b8486c82e28017018c3f48255001605d43db83ad04160dfc3888f1b09961f842968fd70f9e0f1c2b885870fca06242a280c1204d002e01e83bb0015082e3db822704560dcc00587d9070e0d943218f1282eb1fa403185810ae60054011825500160eec2fc80e70e3d04163128e48814709543414063844a1fa412a81750fc100f61768009859e15cc1138015003a08ac1128023007a0724098913117be17a41718009064a05d420f8063073a37141a381e106c61f64051865b1eb6000c7308ed31ee63aea031c227044a198432b8ea71cc23ae476a8ebb06aa167401f8d7480130b3c01e813122620b8c08280630011041632d8de480130b3c01e813122620b8c5ef8227020a07841b480a300121e8a082c2cf007a04c417182250209018e3308de4807b03c41998015004e0894196817d00c636ec6f28d4f0fa60a7414f8ccd1c7e1254704803d1bf1018e199832d2262082c03141cf8cc244c2082cda51bc2378c6a0859b0c460cd45d980f280c70b3c0318027002a05f400e82250cc2199c6e982e1020a06f46a181cf1b4e37d419a87c084170b3c013801502fa16042bd8227044a0d3489886610cb6082c1b482e10c0e06fc6a08ddf09de374c6d28de11bc600ec2df84ce865b0ccc16785810ae6089c0059131070e17e419e8dd31bca377432d8f910be60cb219ec00b070e0b3c113822921b20b82199c333077a2e94078433384aa08943e58815107a0dd46e98da7053e160489890af1be10ca61948cb5053e32e2082c22704520f8408242e385c60c0417e879685c71e9c17f880e80c7018c171432d901e1ef41b9880c85c720cc42183750f850b86170880705fa207a170c2f305ee203a167c22b044a0b3c1c382e1068640d489840a385c60cb40518d8a865b0d6c2458ea285c73adc2458d8c85c3095416783d907ae0f6c40a8803109e20b4168883c859f0b3c1c783f4859f0fd41dc87d30be60b3a082c10505c10b3e00b8f4d17be0ee41da8581044e00541148225004644c41fd82cf0cc242bc07381371bba37c46d98dc91c760b846878331058a206a167c581215e08946638df107f636cc199866110160cc471d42c9845208ac1db8ceb18460e9214ac68120750956164825505290b263f0825521c21e420dfc227003a009c11581bf16be070a14ac015004e0464202852d0306440c3d74255823608742028119002a00742998667015e301a10ec21d0a8e41940fa8119002a009c2c290530306135c1f6838f0a8508760f187e08013089c11280091bca374c6de8da50cc2196c6f0905b1bc5082e113822b2155078e2a3905283b717cc3f741d58be61f4a0c9c5f30c023c3a098c0a717bd046629a840481e3089c00a801d044a3a0489840eb8c8e0d7a060c64311f901960d6906680c7018c1b8836f0f89018e3e08373106d002e00a8027045608941a183410c7e05fa000c59100023a12004c11b0b0215cc1138015003a08ac1128023069a0024005862f00c603041b2836300ca) (ReplayFast.packedGroup 6 0x353410f8dcf04da378c01d85a304420a7c717847b04de31c40978df702760cbc0f484dd083e0134665829d04661b5436c86a70d42327a0f4cd4d1bee0cbc638822d1c8a0d1c533887300ba07a48088e16853f353410f8dcf044209b46f182df053e1464040812f08b207640f9887685bf14646a6822104da378c01d843508fe11946388e17025e07641d085c10d3a39047bf82df1e2237dc43882f3145d08861368220853f09bc6384221823612e46f18b1504de31c40a7804d092a052471e8e170b2e0a7c361421f801a378c13b8c71043e385c232901b095e12942778e411c46170c6fb82211ad211642418d6c843f00346f1827718e200ec10f85a316262c5420085c906f6388c2488477199612a4720837d20ba111c7178df7091e38f42cb82a3046e17ac27886d10e8a0d4c3108d6d094e11bc20e84ff0a850df60eb8df686f717240068de304ee31c41bd84431d110dee0068de3007e38d413b8c711bee0dec21a844308b2385c717901b095e1df428184ef1c8235345a78d6c86f700fc71a800d1bc609dc6388df7027600c402d808f0d3a1a6c7bf8d7b1c8a0dec6a68d8308ca0c8a1bdc03f1c6a00346f18df704ee31c4018805b0276023c34f8dd50d3a3dfc1978a2f04720a5c2b08f49057e145a191c72d1c2d08860068de304ee31c4018805b0276023c34d8f9f1e5a2c4c58a84ef1ea2385c25784ad1c82170c6958f611ad904ee0ee81d71c5e1df46a6403f807e332c24a80698c2a38f201fc0e9001a00fc638845b0256183c110403f8b7a16440068de300d604ec01f8e17088201a423e8e2f015a37dc3b687611ada35340ab86dc80d3011c0578df700d238bc8118d7120d639146b68a2b1a9901a62de876d0ec201a201fc047001a378c09d806b0b7a16445898b15095e119c72080af0c1638f46fb85a9007e38bc22b8761177201a66a681e11ad900fe7df9078801b2c4c58a80691c2e0034638803f1c0e0d242078e3484b3186c711424b853e38f20b0ce3500ff128c030c6111c8100fe01f80611c4500fe01f8d1500d2385c30984af1c81018601f8d1500d2129470b403f801a31c40b08ccb00820184162803f00d2385c03882591c46186c71a837b06fa01fc36886ab047e02c430c8e3d1c9203642cf866104960c8c014437d852e0a7c50d8e3c86f7388c3098e4084b30584665806100d2385c2518e411afe1b7c7bf837d092638f20b0c59d01870a7408f80b306f500360348e170062030c703840f1c6a173c12c8453089e38bc7118d05094a35b468a81610246003466542598186381c2ce803100b601a470b82591996058468a84a51c4604bc243416182460582207c0691c2e0a2e308861b01e63902061c05b00d2385c0618e35051635fc8418e41065312bc68a428b80621b7c7bf8e6506fa332c13cc4951c79030e018805b018609e468a82c5084e1a7434d8f7f1e5a0df41298e3d0ac212546aa8cca84f301a470b84a5095e388c2458e40818701a470b84650b46173c02d80c31a2a12942578e231c8204bc22c8d7f1c5e1b945078f250d42353451c8d6c818709e471784590186388a13cc0691c2e11942e780311e4a07366b6883b1bed05860348e170b3a05841be8e3d0926121c711416180b61b4436c8f2d0d4235fc2138e41089e03ce2518e22801b00fc16290190166003436840c380d2385c2528d150922332c06180c989463902061c5c31a5101a6116806905da093413c40698186103c2e480690192381c01f84370872388c7178df701e61b7c0a0cf7f027b35ec3328e4481e735fc1458e4109523452064c0c3081e17240a0811b027a388c21f8e2f20461df47228d4d007603cc36886d51e5a1a9c1458d15026e332c14e80c88283103c0618435008e0504711843f1c5e35c4811877d1ada37dc7228d4d0076054c0e681608283172403482ed045a123c2488e3d19960ca411b80370dc21b4468a8f2d1afe03d62548e408187103c2e4806905da08b424d8c710282388c09e84850186381c24784911c7a0adc6658329046e226c3688f2d05f2094a061c49b18e2108406180f51bed126e01884c71c46126c6658129209d131e018812f209d126e2488e070e5a1c74737440f85da08b4126827a8283050430d8e3482830504665872d0da21c747378e0708fe125471e859706fa0a7c6fb803b046a35341988d831c89050630d8e351c9219843968e450da2360209ec5c9028204f46658d15053a00dc37040f581ea346c6a640f58b9201a420786df0e56424407a8f508187385c0618d6c891704bc39f8fc32235120e2818e2e88e712046a640038cd6000c337446d88da084a237c41f085313642a141c38026003c0e143c1878e2de45a443a7861e42ea183c307051a1e2a1cfc3a9073d0e16226859286b70dc472a42dd85e60b721aac0130a0d0d162208482856b0e3c15a433d875e33da0ccc2a303310a461488b1e866b0bcc5b443339e760d12166c30b05990b961578cf485bb0ecc5ad4259806e3a7a128c3cd0de907ee2608d1d0e4607ec0fc843101ae00a4124c41d093106162608cd8825b13342918500820b0f1c31c40e38e22177a06cc10501c603641db82ed0452089415980e505da0edc3ea83a705f21e4206cc0e3020a04b406c82f7067a1e6a06cc2ed044a08a406c800a825b04140c2810504520894176824881c7)) (q (ReplayFast.packedGroup 6 0x3eda01bc0111c2e16ec1138007086a00bc589803b1c82175c16d82651bee36e401b80311c5e11d471180671a2a010c08d812b1996120410b82631d85010e018911e8077004470b803b1c5e00dc6fb403b800e11d407a403783ba11ac1328db88023001c2308e2301de00446fb40358c36378a008c00708c2388c2318e2f1626077430d8de304ca0b6c6dc8f6300620d347f58e4500d216b416c84ab0c4d001e01780511b0639142c68df7000e31c40088db9006235ec7bf874f006a430c71e86091c8200ec8028615006d00ee224845b006f03cc70b4035802236e46fb802f1b0639140038c71006235ec7bf874f0dae1d7c19884df00de11747174011805e360c2f08e5309be19b2003c011000e099c6dc4007806a38bc0088df7005e360c722858d16262c5401d80371efe1d3c3ad80071c2d00de0178d831c8a0cc46bd8235006e332c13584950496378a01dc02f00a2430c71e801104d6185c6f14035802200bc02884df04d6430c01a8de2802300bc6c18e451bee16346e7805909be394c6dc803b177209146b68c7103c2004201dc02f00b2137c7298db91b9e37dc6c18e45007631c422480311c2e35ec02186d11ada3cb428f403b9b9e00bc02c84df1bee079c0088d6d0a3e1b7c7bf803a8023014420f857302ae01b40088028807700bc02c81e71b9e137c7298db9001a378c02890c31c7a37dc6c18e45046e00ec66580af0922030a02cc5e1005e360c336403b84e204fc6dc8ccb006e35ea008c0510022375a017c03b1c2e031c02c8d6d012e37dc0178de300fa38d46a680931c8a399c515811f18e1024e063803b1c2e37dc049807d1c6a353481184dd18e2394c22482c7102636e2063c03b1c2e37dc049807d1c6a353421a847d18e20174063405980b2025e049807d1c6a16442c68db9012e391202cc03b1c2e37dc049807d1c6a35340928db91eca1b6435080591c8a408c6388449058d01666fb807d1c6a35340928db91eca3dfc3a7803b1c2e0164049802f1bc6399c67c8c710882011c6b881431c45049601d8e171bee00bc6f1807d1c6a3534733827118e100ee6fb8093005e378c03e8e351a9a2c4c58a8463007636e41328e531b9e137426c8e45145635b479285d50a86390425080f58c1e388a01dc09308c637dc0178de300fa38d46a6803b18e2011c8118e4501ea35b4515811f84d6373a07acd711e4a050c2ea8e2301df183c720403b80b237dc03e8e3501de373c01d824481df024c2318b13162a2e244f184fd0a8501666fb8093005e378c03e8e351a9a16ec2de85b71c2e373c720846304ca1cc44f1826b05b636e46b684ef18e23d8c7b280590396054c1a6819a807701f471a805b0892116c70b8e23091e38f401d82a30922332a01dc07d1c6a353401d824d0e061b447968253094612942e940c380e2388c2208e16812737dc0778e1700fa38d471780c318e211740178de31a9a03d46dc82450ec2024c6e785b7069a390416d8f6281eb01f471a8e2f018631c422e802f1bc635341328dcf0b7a28c43508753206238f4157848f1c46183c7f78e4081df353471780c318e201f471a845d00ba37dc063d08f058d030e71780c31b72031c0178de300fa38d46a6826b1b9e336c6fb40c780fa38d422284571c2e388c24784a31c7a182472040c3805e09c46f140b39f9a373a04bc4dd1ca500be0178d1500fa38d4045c61b1c46184407a402f805e36e403e8e3501160184665408b8b22030a030c495006b185c71e402f80fa38d46a6808b006a00bc6658c7104ce373c84186e50e16018470b83450922388a045c08b18e2099c0458c7100fa38d46e790830dbe1b94352870b00c2385c1a28e23091e124471e8ccb023e02cc063406180fa38d42d88b13162a025c2ea8060811701f471a8d4d06fa0226044808b1c2e118412c408b811210d47d0869b1f3e015c84540899f421a6c7cf84251b9e2c4c58a8e53000e385c30b83451c7a123c711407d9a9a2c4c58a81451a2a02246f1808b1c2e0d24638802f00fa373c0068db9043e01ec0e6407d962a2c4c1a48c71005e01f40a4821f009a36e4665829d1bee04ec51786d31f41022e0448de3028a34546a6808b1c461244665803501de373c2488ccb0166047c2478e3d018e1aa436c8269046e36e2077c491199617242478e3d05421b82045c0891bc6022c1378dcf001a09d46dc408b9a9a02246f181451a2a049c638802f0886413c6e78df7058e019c34e85611efe09a46fb8d511b7102260ec8d4d028a022c0f98e231a2a0494017805704e609b46fb8db91b9e04ec19780890d3a03bc7bf8d6d047240442b08e1700cf110c03341f38922332c6fb803504ee31c409d8273009636e2045c08b03b309dc638408b9c5e051468a8d4d0102015c01781d904e637dc0f98db9065e012c711842308b2022c0f4869d1c2e3dfc232823910ee165c13c81468097345402b84911996156434e8f7f046e012a0f4c05701161a6c7cf8fcd04da373a0a2cd4d028a01cc035807700ea35b46388e171b9e00bc05281e8828b05140f4ce2f0cce39220a2cb15162605146dc821f03d2385a110c2731bc5087e232901b1a3a394a0f4c1451b7209d463882691b9e35340ec802f00b6111c82041459a9a087c6e7826d1bc607a47118491094a332c70b829d007609bc638812900ba37dc09d814483d3) (ReplayFast.packedGroup 6 0x1c703803708d21294215842d1c5e345402b8a570b9a35340e481d3210235b201bc0071c0e0044638800d006e38d201ac057065100be0088c71001a38d40038e07006a00bc01bca631c2d00d60038e07002231c4019800d1c6a00c6121869c805f00bc71180071c0e00446388033001a38d42908d15095e03ba017cdf7000e381c0088c71001a38d4017874d0ea60e647968e170d4209046b684a3094a345402b85cd006a077424189e2805f001c703800d1c6a163c802802d8bc6385c00dc00d1c6a16dc0644011801a38d400d8e170022373c0038e0704ce0aec6dc401b8036378c0068e3504b2006c6f1800d02c1006e08f8011802236e41388de30036385c0168e911a2900b60068e35002236e4138808b1bc5006e0088db904e2378c006828b1c6900460068e3500621d3c0038ccf1c0d003600d8c71002200346e7401b9bee00446e7805b000e381c019802d00361b94350870b14be023c71781d11ada404401b402d805a36e40038e07006600446e7843d08a6113c70b8e2f1c4640442528273005e35b200dc0111b9e016c0038e070066006c38e87270d46297c0478e2f03a235b48088322805f378c41d8d14803700b46dc80111b9e001c7038033005e345400d8d6d1076088200dc0111b9e016c0038e07006600bc040801b1c2e00d42518423011a1a6c3558e231a2a00b46dc807b007610346a6403b844a00446e7804f02ae00a413980b11bc60b1411f402f8036385c0168db90022373c2578e412236088200dc02d1b7208940088dcf00b6001c70380330e3628848248d6d057e0d3401787330d46006c047808d1a9a072408d804f02ae00ec08989d0807700b46dc8d1502460882017c011016500b6016802f0d3a00c63a18030806f3f3470b40359b9e39042e98d728063001c7378e06805f00446e780071c0e00b40198a5f0a1a38bc6b690111c2e00446e78d19027900b60088dcf00b6001c7038033087a114c2278e171c5e388c80884a51ada19941a98e451af61b44796824f0946174a008c0071c0e09bc134826d18e236e46f18df70066004421e8453089e385c7178e23202212946b68d1503a23e840a0869c8023001c703826f18e200cc6fb82691b72004434e8f7f1af639143308e48802300446a680071c0e09bc63880331bee09b46f182691b72089c213850d1a2a35b424089e9199500460038e0704de31c40198df704da378c1348db903ae1d5436c86a11f42345400d8e17094a388c008844f11c1006e21e82c68023388c638812f04da378a003c01118e2001c71a801b04de373a00dc0071c6a0044638800d84ee09d46f1800d1b71001e0168db9002231c400384791c46006c70b802f0e9a3e7c1a28d15007e373c1358034805f00b46dc8591000e10d400d90051c2d00b6003801118e200bc0168e4509c6444419f83ef015a0602016c007086a006c70b85bb002231c423e8e2f005a35b43608874805b0044638802d04ce373a016c01118e2001c017815703c200b4722858d00da10d400d86dd1c2d00b627186da803700446388b13162a0d2423380071c6900465898b15002238d40188db9003635b40168e1700f6087a016c02f002238d40188db91bee2c4c028801b1ada09a46e781570efa38bc0ee8225162a111c01b8d1500e612040558ccb016200b435e902b0d3a1a6c27786a51e5a41241a681c704223ffc72984771c4604ac0624037806236e40088e35005e09a46e7877d1c5e111c6fb81dd04421d240918e9b0dc9006e01780111c6a1df471780311b7237dc00d8e17047a09a46e7401b805e004471a877d006236e4040818903e238bc6fb81dd00a22c4c58a8465043e05246c1801b1b9e39141cd832513be0fbc0be4031805e004471a877d1c5e168c0288b13162a00dc70b8465083e136c01d8d6d03a641e4018403b8b9e347474b4031806200ec0258e22807700bc02880111c6a2c5401b8e170292373c02d84651b063914018877d1c5e1164047869d1efe35ec6fb4037805e004471a877d1c5e111c02e8421006200dc6b684eb03a6102a01bc03b1b9e089c01780111c6a1df4717844700ba00c4040805102ae01e46fb802903ba296c01b80b10d3a1a6c72286a51efe1aac6c184771c46010c68a842300ce07a407b85611bc60bcc7cd4043844e09b42408de3199631146be403b805e004471a877d1c5e111c01885a300a22c4c58a80a50b9235b401d8e23092211dc2478ccb083e38f47ff8597046e0a8c4b986d109e2144c0e48f2d069a046c08e8a211a2a0afc10889d0807700c401780111c6a1df471780a50b9235b40338d1500e60dea01bc59b0062296c1988e70802300ec6e780111c2e001c21a80810086388c01b807500f237dc68a84231ada0d147d98190808712440038475082a00ec6e78081005e014401b801b00f207c479b817e807716f40038435005e37dc02182451bc636e411280530076332c15691111c8a163467c8bb90e9a35b47cf8481092210d404084231f9a024470b81dd08c638ba029c5bd000e10d4017869b0d423cb43a9851f19f235b4722815722220fbc029403b805a016c21a82b914be00ea021cdf70bc202041768061199609fc0168007086a004470b805d1d3236e401b807500f234546b681d1011100ee71184751c5d00de01b8de30022385c2dd8007086a0184665802d0252)))) (q (q (q (ReplayFast.packedGroup 6 0x2fb429289cf0c5e06e441f83ad10a20fa418c87130d0a1bdc3ba8299067219dc14d8816818b032c01840c389a606c40b390d2811b023405cc06f0fd501660cf81a900b102c6059846c811b023403780b110de21aa03ac203070e02cc10981a300ea0112059c0ff01f2002a058c08d00de1ecc435806f015727b404840a9954a084a052c3e1006e084a046c06f0f9a01bc3f5808d10d50246341809c811b01bc048808d1009023e1e78647031e023c1b88319217902460378a87107e0d6c42883df014a1ecc881817902d2024410982ab00ea012a048c0ff012102960378a87107e029442d835b10a20f7c1ba83c907de205c20088b90e221ce41b684f8814b0ee41ed800080c30ee41ed8060810301c472f8fa880df01bc05286810102152400290530fc502060548681080e100404087ff10021f4454383b913da1fd484487bb0ff2146c0c783cf01d61bf427c40818d02020429a908c81030f5405486810a8e020482987c88103063410686cb0d2a020428c855c81531a0405181e310d102361ea808d1041029642b852d0809028e2948404812f15dc2a1409181f200a4881406f80de439c03790a5012e1314886809101521f4204bc4c5221a02442ab8fd70cba001c3f386470145024e296855a8123024404980910236025a048d0a521c213148868869174a02441c3879f100101be03784048137194403e406f823201bc049c52d0f9101be28c80b1080e01bc3ff80910a52218a037c0ab0a320c042a38119080e12ec04380a501361cdc05e86bb026603a425f8f7b00de024c63340b181560464202840703ee151c015854300ba0c04203852d10be12ec3dc8519097e021c04d80bd1ef622747df8c66815f07dc2a388a5022e22fc03786051d2e1424056c02b0a8502ae08c878d01561e5402e87928157101c01583c908221c442e285df0f321e841dd8c330786162c17687a500b61e72054c7e701221ee2052c3ff0802021c22f40a38de61f6a04dc08707fe100409a845f0e121ada04bc34b0f19024e0238071015d024604081871da1023e200864709f5023636586950101022e05481468113104438840818802063427c407f84ae0f7459382d705d501ee0fa842b00f501f60fa8525099a34ec03dc02b1a3901e625f8fc080eb016434380ba80e7152402583fc80a7153c01c8073072e0e3c1fe805307d901ce0fa81590a8501be25f84b280db151c25f84b0800300042884069800207ea033c00109010196000809a80c30004174405d8002106a002c0010009016e000811080b3000432740578002035a029c001015501460008378809700041bb404580020d9a021c00106c100fe0008350807b0004199403b8002045201cc001022500de000810a806b00041304033800227d2018c001036d00a600082d2803b0004166400b800200a2004c3d30f05000600e80010012002c113822b044a09541de8f3b068609ec0788665004f132c7eb40098062216400583ef001100760008031001608ac112801d01460ef40e78342803b15cc2c0800b00020fbc2fc8031003a009c00487fb101e17cc76782e105c600f409883dd0f8a06f4421818b1b3d00c600583ef059d00060058175059e0a5c06c8aed05920d3c1968000805f0ef45d2402d87520d7a011c0db0a9e041c238400b80160c3c011800b0ae616042fc8175004b13043b340238626002a00ac0390139002e005817507de002c18a8025005a00bc15f801504520074011821d00ca2c641c6402f805a15cc2c085f91c7e17cc40a402d80160c5401c8025002a00740118255073a198c202402582ea002e00583b707720fcc2b985810bf2075471f400b8b0215ec2b9802d0612002c7a6860700560c342fc853b044e089425e84b1092e119c232827c801716042b9800b160e0c342fc400b83ee00bc1848207005a002c2c0857b0ae61614012803101da293c5288f4c806320b42c0857b0c0e22fa017c30d03b500b62c285730b020f6c2bd83d9004a112c1f8800b061a17e401687f103261fba016c02d14e2201a016c0ed0c0234da005c00b005a08ac11283410f2205ec3d7400b84520e3c0118387003a0054017800b071a00b2005c00b0f4d00be01783f307e216042bd857306120c343cd85f90f2e17cc58385651e9900be2c0857b0ae6089c2c2802d076a0fe422583d707b60f643d180250f3618047598d371dbe02e41d9830d0f2d00b612a87b080371334292854b085e1a42008c3ad0f55003613f804504f5001e0068e35000e381c008845518e21134711843b1c2e128c720801b1b7209c4016401b9bee00440038e07001a38d42268e230876385c00d84511c5e1154638803103ca079c6b68d4d1eca1b447968d2b1b9e09ac0178de2806337dc0088435000e381c0068e35089a388c21d8e1700361154638807108a238bc0178de304d6050c6e7906b015e35340098f650da23cb46958d6d0a061294821402f801a38d40038e0700221134711843b00fe385a016c6111bc500460038e07001a38d40088c71006600c40068007002200bc01684891c4631c471a8037006a03ba01bc00d005e001c008802d091212346388df71c0e38d41208d6d0a0600cc71185211a2a023c15c81c903ae332c0df8472805b004463880071c0e003471a858f006e1a6c3508f9f0ea60e540164037802231c4017800d1c6a) (ReplayFast.packedGroup 6 0x39416540ef837606cc00540eb992a0e142b38ee081cf3474548802a81c719440d6910681bf06ac85b407b834201ea00ac1a7002a2e32047c22f0462023a04dc16307d900fe04d8119007d0316052853902c6437a004c601001103060628f5e811f03bc07840538a9e1d5c0298d57011e11c203bc0e701c500fe01f80050136037c03b88e70432234c2088711060230ca03bc25f11a60174465403f800a037c04d80c1007e03d407582fb07920fdc38880f90136037c00280c1007e03d4075800505f60f241fb87130eea1c4478d85f31f4618bc07f852d00ee17ec33e40ff8822258203bc4bf00da22fc03b810f005213a4276841d01b103ae1d680ff021603ac388410b879230cc2ef82fb12ea010c49d40ff92f61eac49d403f800a026c06f80c1007e39d41e483ef075a0c041f5871101f31044484403f81be03e407f809b018215240fb84bf015e045c4528aef1596056c2a18671007e17dc20b849681ff037c07f80f9875a0fbc07c890881ff026c0608117117d03e63d5891e81eb086406040f386d622fa060c0f501be026c07980c112da251c044c0890b8903ce04d80f300ba245207ac0f307de2452079c0df01830eb4025400180020302078c0010dd103be000868e81d7104449d40e38e3e430c7bd40df81be02a404d40df813612fc2a38093138d036639784d10075026e04d80910009035e3ba833d1f4502de1d683c507ca1c4c2f98285067a280201bc0371a01026e05b83db125e0ee404d40b7800a024405b857f125d02de00289a117f22592024c20307da012403940b58be61e3a039c3df00e602dc81240ad8d921b2c34286fb058102a6340851480970f2417b80359e2a1ea2002c881000a0fbc44f4005806a223c4638881000a22ec1e48b4900961c42047c0d10089012e78d87a9043222a201ac03507de220201ac04b113e00d445d83d507ee1c4479081731e3619f407485fb117e231a01ac89f006a22a41d985f30f1e02f47af888080c30f547908f1b06b21c12025c0351152018402588bb006a0bdc454404b809622bc01a88a907aa0ec446190fb0c021dfc3c287210d9e06240b980e905861a1418b8319116a22041eb80df01ca0a641b1816904b6002c15e80ba809700d4454804b00c30bcc44f404b87760bb401a88a905ee180445d87210476220473188b5031621ec0b78a6d1e2d00d60308881006a227c17e88bb077235e434088c680870c6c285403580c2220401a88af009622ec746804306de22d2025c0e51ebd00d602888bb075a0bb444081f5006a22d43d5804b10f50186030808f115e22ec46383d5075201ba047c8c70d020c246f2407b82c607b2037c08907d501864408f3b10f6018445d8c33075a1eac38888b507ba17ba030d0dd02f6230a028c3051a41010e44082fd113e0bb415f8e8d116a010c457804b002221ea025c3bf04762f0414682471e9605bc1a3834107220c7418f85a70b420b641734043878e0ea418c862d2242161c2fe8711032a3c843828173016a03dc3578222807303a466c402d8cfa17ec25a401b8a9e041c26084b4802b058c021400180de21ac03787eb0002005440280610a32006c3e6820107120e1c88484d50eae034406280450151006e0378015100a00043f580610a32006c436851b10ce139c20a84bd09a2126420c80c5007210b4856401b80de1fac00081f517da006c02886731a390056000806f0fd6012c016806f00021fac1e380150f6602841f6883f071e0efc1ba8817117201ec3884015878e00b403780010fd600545508205107e0e3c071807b80de1fac0fa8f211da23474436402d80de1f3403787eb13da216c00081f500c21464543820122123db441f838f102e01ec3d982fb1a3a21b4016885103da067c046c1a9018901ee037886f0fd5012e86e885a802b01bc06d87ea800301bc3f5804b03fa05ec41f81710f9a05e40b48015100a00e4000808d07be01ec436401580de005441787eb0096036c5fc87b2802b01bc3f5804b02f620fc0b887cd02d207d4200801510a2023c4368d1d018a10c457c401580de1fac02581fd00de1fac06d87b3002a438c048404b80de1fac0258f5f10b501ee047885080970f2403787eb02f620fc0bc816902be07d4030851901ae2014025882f01b221b4266854d00f606e43d98851153a1c4c37b82a90c5e2c2c05640d980de1fac0b887cd00c2146c5488866809701bc3f581710f9a05e40b4803707c2340406c886d02f620fc04788510096084a06cc54d0062086a06bc06f0fd605ec41f81710f9a018428c85df073e1c4443684cd1769019e266858909ce019c3a840c99692031e6bb8710818b0344070800a80eb440c06d875702c601d205cc3b907b6026e4f8854f00a63ca2020c0b703d62a94020800a811b153426681f51e520e5c2a14083850a0022029c10d00a501ee2a680b3042a0314238406181720234037886d00c21f34435806f13da149c29e406180de018403d883f06e2214404d886a80f701bc4e7886a80c301bc030880500f6216c60a83ad0e2218b479085fb02e603a40378091030a1eca03dd0dd00de21ac03d84df1bd901ee1ff8de680c301bc2a6807b10b60184435407b8792031c0af854d00de0eb41f48715010621ac0b887cd03be0624292807b214d031e037886b0a9a01bc063806110b5031e266806f0792)) (q (ReplayFast.packedGroup 6 0xf1414281490161008e000867f043204c40478683004604d476785f300a902d605a80eb070a100a05ac0eb016a113c21b8c90816b32242218ee281670f2408e40ab899a134c0c1408f811e260417b896e812725dc46f898906b625f2047c2f305fa2662024c0931385006e00d804904322672024c6f3137a0f2c49580b9138a0bdc0248985050a17cc095802f136101261f7892a804f244c81b896a8037152426281070a82009c00d84b3080e1754792403d80aa023c01783bd075a0f8c01f804b01661524024803d015502ce04888a0811f01541d6808f1276012c498802f110a0c0478986430c8e02ca047c055005e0eb40258055007e303c00180b518661c447908f1b0ba2053404788d6816b0f8c18080d30086225a055c3e301a6039c4b3408f878e031c619405592220154296890e80ab1014488404184322242014c2ed06120c3418980a9115602741f98917115625bc2f981f50172252466f8f5f13e2034486e805511d200a40508041134226340a88b0900ce15f202ad0dd0006058c4d080c10a56037a020c8ab014223a401489a10082152c07f4029814226340af83d5076617cc41585d1031a1b24367899f0e421cf43ba80f70f0a00a42ff85fd054e02fc33b838311fa01543118155011d029625f854700f22fa425a409b8ada15d2046c3b9011a21f410088c4811b02e444888b7116223140a0835b0c8601f401f408b81960434309861b1e1901fe0a38df880c70c3c04f40458d1a3974591403b8232246c08c808b000200ec1e483ad1216012c48b810915d61c441838b49122100ee497890b024a248200ac03707de044c001803f0a5622c4450801511220f1c001803f007628040e288c480770bf41b7805f116e038c45540378122000c01f852b0809002641188bd11420bbc45540039e760464004857f000602444584003801215fc0488003011a002401b806280070234048800907de228401d862f118a05c4298852f11821a0c001403b8be601144488fa30ee63c6c38c875721f243942fd8643007601fa046c0911179018e4488125116d014e1e480c8801304640048053131a028445540538012014c4f68f3b1365014e02980091e7622c44a7825f135500260298063001202947b688870156026c046893e815705c40ff80bd1eda0ec40558bd7153902ae05a8884814b018c08c896280c702940048f6d07c60c5406983b10a62018a046c17103fe14c40464063878e376c1f580630e21029608c899f001202941d88550814b0464462408d814a02340f64009823200244ac89ed12c50026004899913da267a004c0e10156038407683ef0011038645e89ed118900260048986819b1304084854b019a03d40a540c581c20922034c06703f20e8c062806881870ea407c4041818600fa00ac381002a069c02040dd814e13041d340cd820604ea03ac0cd0245019617b80b6804b2e941c5910302c61d5c06d886f0982432403a80650049031626080fc814b067c0a140639e423c6c031828281370ea406e4041802605b402081fe808b0694062816d067607fa01bc7570136067401b804481370f8405283fd02c6026c29c8144818b357c0d280c481bb0dbc09340cf851a037205dc29301f6033c05d414d944e236a0a3cd4f03ae31ca07ec10301fa015c124800a827b1dfc87d4025804a036c863413b8a96130488040dd81ba3d2a096c1f500cf347401584bd00ce04b204fc09f029d04c606e810709820c3c0a5412f8a623cd2045c1070a9e27042a0819d034613042598057096a022c85f40e78c8e3c4a056c18b015a082416282c30df10006189800101ce04a6011892481cf0c3c18580e681ef0ec473640e7800226ac4ac82ed076226044cc83d100be2f2a000c30f06160004097407589824324094814680030c3c00080e706160dd417680f700ea23a409888de81ef24441ba80f702630f1434583350e2503de0988a3481cf000418582ed004604ea000c2ed061e0c2c000405f850a17cc0a68327033204f2000cb2f07520fac389815301ce00041ba8335133e21bc474400187522cbc1f587111e421c4c073811b0be6280405b80d710562524106820f0c5a0a24143805f0bfe03dc358800081cf036c0fa893d130e21bc46f80e7073e26220a9c3a9165e0fac389813b12220cd448b413b82a604ec4b74153816e245a0a6d0f106561bbc152414981ae1c4a0a2c38902b9050e1908165217103d607a8056828323f43c086fb04a104f617990f482772e640254135820e153c26084b517d212ca098cb990c6e012c474412f931a25dc1d5804a82570eb41b780d70b0504a6081800a824f0f2431d405980b207c2092c31906de065a045c4c30115048e14790c8812b040c04a411f8a92416208eca9921c904561da908881a7034c449411387560ea444a40b3816624ca088c3c91691043e12b827c80130a14178800882170edc18890e2812b02540a640678a46019a069c3010221032e30c810a818707d468e408188ce0202059c3dd14ed016e1dd805a807b07d401e403982e617ec01c40b187561472018c54d018602c406980cb016600c410a40b18a9a030c08980b1006202cc0874113877a05dc102411185f20bfc4b4410f9e520e4c05d410d9d7e042c77e86111e05042e30686171dfd03fe07a818281f30bd42d740f583f21bc2078c29903ea) (ReplayFast.packedGroup 6 0x1dc48b8029022e229412b8d0b0f1606d40d782930016027432d800c80ef1ea43bf873d0c0219fc00282f91ce6015414280830be61da40908a6880d302ac76040398072242a00ec68d12920be41e986010eb201fc548801c80b324840c5890a809301a449740278d1a2652010c0a91206008447b8027181e2352013c3db0a9e009c1fe402181520f5c013802119aa2352010c02101520edc08590e3000a00f65fc8028804302a446f83b30be6233446f8f5f017a1e3c2bf88e8802700840098076804f02a401e81c1119a0fbc1dc8f5f11be02f41d985f3004d00f605480b9119900de885889d1f56053a01acd531215000e001803e805f09fc14089e3009100b629685332185007600e895712c61a040168fdd127100b64b1801d12ae1a041d985f3120e3d7c06480bd0f1e251200ec02f003a2234180802d11a2258c01a803d00fe0f2461987110e2e3c6c35c867d081204ca01ac9630a660074446830118661c443898f1b0eea43947d186430c5e2caa017c5f3120e0fbc49c402d87c600744468037120d00764b18035011224e417e83c9005e25341d7896300ae251400e83e70e22151c26281091e3600b200ec02f129a022449c8057128a241c4b1836f06ea254c46880a70a6a016400e40578be60bf41e480570161022681b8906806b0a544ab402f805e241a000c001006a00bc496403586260004543892500460c2c59782ed061e000454380bb00aa0ecc01a40878766015200dc455003501fe25d801a80df113c00d4065889a006a031c4410035017e22d801a80bb03540314037823600da02dc3cb0159015e1d9805e8093394c0044043813a0012020c0a1000900f6043801a802b022c08680d3021a183c30a8ecc8013122405a801a800b00144418a871189001600283ef1105001601e88bd1162220c00a887d06ea0ea40048043000a15c40204043918a04b44414009914200f4004803d117a22c4441801510fa0dd405b88aa807b220c05c8891011a0ee445890e300520ec487d8f5f0efe02f439e83ef114217cc8754039927a15fc4a4828505e6337c3768768804f438c3c78028803700f4013801b017243b4460895f17f215fc4ce40278152006e00d89c5097e151c02440259e460a0a00dc03d00360094013803900ba222a01cc02b004a151c25f841101e21c4402b40278086019401c830118661c441f18025003600dc0fa80270822016a032c30118661c4478d80250036289c01f8043082207d402dc06712b5010e02e802480370094873805b0086006c0128089119d016e012803d008640dc46e834b0a6a0092021c1c9004a006c1a58529004e072401c81c112ba127a012c02507c6024446040258086009401e4043808600c402183ad139a0194059864700b5019602188ff06e6016e379803880870f2447f83ad12be1eac01c805b139a0e7c41089b11e42010c388858b1339016e4af83c9075a016c1f4862d0e2217ec790817301d2061202dc3ad11fe257c3d5803907c6032c18d850b0096267201ec03d124624ac02d8905023e249a02dc05b12520194607803880cb081c02d8929007a248c495868107aa01bc46485d1031a1b3c3c2867b0c86232401e892307ae016c08a83f907f635bc1c4864b20120d94135807e80b7028c495403d807a0eb4495804b00b6244c0578904807b0314032892b0072006c01e40c580ca00e41d6892b0a8a3bcc48285290096244c49384cd13b61c44746805680df04644954065875a24ac00d8905181e1eac49488c90a8a14d48684057878e0eb42c58c150b8a0fac4b5890d05da3cfc2658ba5220600bc02b838912e2055c0b1836f06ea2394478405b878e0eb4037887e807b0464013c02b004e233c01e888b0602016c38887131e36019449b890503ea256c0678943079219f42fd84bf0826031406c40cf8be6256c39e83ad078a0a1487580f7017a2a844a54065919e016c38986f70e223c6c01e888b060201943d4894280cb0c0c14683dd119e00ac03282d5129501961d68375120a07d414c83bf01ca057c1d282b3062e0cda02dc03d11160c04015858b02220dfc4a1893706ea0c0c02d894a807b241481b89370996440c017895b129605a41ba806512860c2c02b402780560eb41e380cf01be035c2c585c507d6177c01382ed01c200f44b840e1a06e016c48c40d7878e1c443898f211da224a481b8ba5130600bc1c483c10be60bf44d7818901ae0a14472899a81bf438447d40cf878e0eb401f80cf10ee01be180806e819f0f1c01583ad1da20e7c790871107d60bb41808f3f1eae016c456403981c226dc07180df019e00e406f84c51379038e00d80df81be26dc070c0a91379037e45989bd060230cc388841112a2017448e40cfa1ce26f201cc95111e20f2401c8375134a0eb406f895d05063c8438883eb05da012c2e28301131e25e406788b281bf44344de403992a223c41e483ad0ae20fa431689bb0e223c8401c40bb80022a1c48b408d811a220a022c0dd07de0114441409f929e02e448d40578176040402b809f0015034e764860b1d9503261dc8d788063032405c80910061032e47f89b106ea2712064c1f7017f019c4964031804607dc03388c4804719fc09481310cfe086404780230de600c41d680bf125e248409380c786e62334097892c817f00bc0114031804600c4034892c8163))) (q (q (ReplayFast.packedGroup 5 0x3792006cb530017000402380348007024400e8003004200440fa80671201000e005809102360044001852b17ea01ec04c80c0801702440068325023600441dc89ed00150036050802713560074477800d13da26ca013c09d07c61a0a00ec0910022028408d801d007e072405c802d007626fc0e080291ac20bfc17c8093181e009a014c01d017200ec050811b007e027c1ad8954803b00c400880290236010c34180390236010c341802d005207d40e480a10532039400e85f1056a0adc0278068805300a40088091007700b42e34029812200445fc80a1077200a403e857f133d00a60148643007605041fa83d9132900ee51989a8805b02a401e802c80173d7c86e89f101a2055c7f3800b0356000a01ac04d029d00b605c830d00710096631806518d5008e012802300de019464040259dae31fc00d8edc804731f402f8ed8802f36640378d928003000428a8001002e132c18780231ef6227438f85290a6600b47aa809b001e10cc0364023800204e4011830b0149008e0008547099604e4259813f002e125c23185290a5a199c73d4017880a0002008c0250046005c02a802501ba233401a890b001a24940088920806b003449283ad007600d41ee804b122d00ee2608024806b0094000801700aa00d404a807500ba002c4858041004a005c02a803b123620940b5892c80830c8407788d8806b1bcc012c00d0122001200bc01712360104000800d124a1a0c17e8de4802f005c0028035031200140068925075600940258d0c804b0034492890b004a041200bc00d124a005c4908023121600ec328805703de245a01dc325001a2494497803b073e233201ac035001a2494452891717ae030a01ac0171242003449283ab121615440298916802f0034492801706de246c020800d124a005c1b780c71235005e006892507560bf44968091000a049c024400d9cf2001400689170432242c01a80550002005a006c045123600d402a8e79000a0034490802305a2242a022ce79000a00041da83f50722011448583b5006a01541428087001a24840308082808b39e42bc8004806b01144668e79000a0034011890b00b200d4028820b122d00d60068045119a39e4002802312160004490891b06320ec41b88035122e016c6e94035801a248473c80050432242c1e68045119a01641ec891b06e20c6400086c50d961bec1ae824d0b41005e00689210be6303c00b80bf125d00360068077006a245a03bc00d12162fe4002800100ee022402a800d00fd02261db80050002438a03fc28505e617cc48583d100fd020e2f986eb0ee60b745be867680ff03dc09e40779cc6246a006c67f000a) (ReplayFast.packedGroup 4 0x9f4087825d09623fec0104007a186013c24e40018062000401e803f003a003c0208e530092199c32e8043000e192c0e08d71083e043c13e856f160612c2003c007001613dc7058e0f00be31940238f750009002e6b28d6b00c6359a000c001003a010400590c300aa003400780151fc600cc002400f807a010400e89e30102394c007901b04f9003e00e80411ca600f404089e3001e2d4c13e40138026005c00d805f1b2100460088001005d0156008800b083d00ce081803280a700dc24b401398ae314c0328c588007004c00140518826000a027c0730005012e03680028093145400140459ef6000a021c553000501062968002807b14a4001403b8a8e000a01cc549000500de25f8002806b157c00140318a6a000a016c405000500a60148071005900a6001802b080a00a47bd802d026e00c2019c003099600ac2a38001021203340794031a17e22fa016c003221604dc03c40298006132c0008547005201e409b8085085200da014c0030a8e01c404080330851009e0138029192e019464e4029803601bc78040279dde322c02f8ee880431c7c001401d8a66000a008c4c50005001603c8003804e000c00284c1003a0424000814b0006001406d8010803b008404786830039009e1f780108043000c00290ed0021007600180050002)) (q (ReplayFast.packedGroup 3 0xf400080050012278c020827d04fe007c172800d007601140298003003212dc04b400d83ea007401e8001000a00244f1827d003e004c018802300820114029805105620034013836906ae23ca006c03d008219641aa90f28017007401e800500820042002c00b00e201ac002400b8062000400e803d001600a4660400b80021262003c02303a200946334001806e0104018803d003a000400380390016003c729800d009a011c0e183fd07c2012c0108ffd04f900360208031007a007400080070056003c20f803905220f847f1804a800f000401c800b001e007402080068017199c01a4007800e011c02680391ca6) (ReplayFast.packedGroup 1 0xb401b80010cce0122000c001003a00f40188041000a00244f1800b0026001c001400b943a404c27f827d003e0142001c00b003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28706 : (runProg 6 (evenMask 217) (s28706,get4 s28706 0) p28706).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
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
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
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
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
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
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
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
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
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
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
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
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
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
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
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
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h46 h56 h62 h63 h64 h80 h84 h92 h102 h103 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u48 := (R u62 (R u46 (R u45 Z2332 45) 46) 62)
  have u42 := (R u62 (R u46 (R u45 Z2335 45) 46) 62)
  have u14 := (R u62 (R u46 (R u45 Z2339 45) 46) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s28706 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4227 u42 42),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z720 u80 80) u110 110),Z6014,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6616,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 (R u56 Z2796 56) 63),(R (R Z7447 u16 16) u80 80),(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨Z141,(R Z4762 u14 14),Z141,Z141⟩,⟨(R (R u84 Z1041 84) u92 92),(R Z6166 u64 64),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1861,(R Z6833 u92 92),Z1861,Z1861⟩,⟨(R u124 Z3309 124),Z7532,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z332,(R (R Z5037 u42 42) u48 48),Z332,Z332⟩,⟨(R u56 Z1221 56),(R (R Z6324 u16 16) u80 80),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2223,(R (R Z7070 u16 16) u80 80),Z2223,Z2223⟩,⟨Z3582,Z7806,Z3582,Z3582⟩⟩,⟨⟨Z508,(R Z5459 u48 48),Z508,Z508⟩,⟨(R u29 Z1470 29),Z6466,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2517 113),Z7317,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4381,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z6054,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1765,Z6656,Z1765,Z1765⟩,⟨Z2893,(R (R Z7464 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R u84 Z181 84),(R Z4808 u48 48),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1111,Z6202,Z1111,Z1111⟩,⟨(R u103 Z2008 103),(R Z6880 u64 64),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z3357,(R Z7560 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z357,(R (R Z5133 u14 14) u48 48),Z357,Z357⟩,⟨(R u93 Z1292 93),Z6356,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2269,Z7086,Z2269,Z2269⟩,Z3635⟩,⟨⟨Z542,(R Z5572 u48 48),Z542,Z542⟩,⟨(R u93 Z1497 93),(R Z6502 u92 92),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2550 113),(R Z7396 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3999⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4452 u48 48),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z923 84),Z6092,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1824,(R Z6712 u64 64),Z1824,Z1824⟩,⟨(R Z2997 u126 126),(R (R Z7484 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z259,(R Z4863 u48 48),Z259,Z259⟩,⟨Z1149,Z6246,Z1149,Z1149⟩,⟨(R u103 (R u102 Z2060 102) 103),(R (R Z6938 u16 16) u80 80),(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨Z3422,Z7662,Z3422,Z3422⟩⟩,⟨⟨Z392,Z5224,Z392,Z392⟩,⟨(R Z1354 u92 92),Z6394,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2324 109),(R (R Z7190 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3756⟩,⟨⟨Z561,(R Z5693 u48 48),Z561,Z561⟩,⟨Z1553,Z6546,Z1553,Z1553⟩,⟨(R u49 Z2587 49),(R (R Z7413 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z4070⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4564 u42 42),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z980,(R Z6128 u92 92),Z980,Z980⟩,⟨Z1845,(R (R (R Z6782 u16 16) u80 80) u92 92),Z1845,Z1845⟩,⟨(R u124 Z3089 124),(R Z7511 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u102 Z291 102),Z4966,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1195,(R Z6292 u64 64),Z1195,Z1195⟩,⟨Z2178,Z6957,Z2178,Z2178⟩,⟨Z3501,Z7733,Z3501,Z3501⟩⟩,⟨⟨(R Z483 u42 42),(R Z5292 u42 42),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1406,Z6428,Z1406,Z1406⟩,⟨(R u49 Z2490 49),(R (R Z7295 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3848⟩,⟨⟨Z593,Z5976,Z593,Z593⟩,⟨(R u93 Z1593 93),Z6580,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2628,(R (R Z7431 u16 16) u80 80),Z2628,Z2628⟩,(R (R Z4162 u14 14) u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4316,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z745 u13 13) u16 16),Z6024,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1712,Z6624,Z1712,Z1712⟩,⟨(R u56 Z2841 56),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z162 u20 20),Z4773,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u29 Z1051 29),(R (R Z6176 u16 16) u80 80),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1867,Z6842,Z1867,Z1867⟩,⟨Z3319,Z7537,Z3319,Z3319⟩⟩,⟨⟨(R u103 Z336 103),(R Z5067 u14 14),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u84 Z1232 84),(R (R Z6332 u16 16) u80 80),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2230,(R (R Z7074 u16 16) u80 80),Z2230,Z2230⟩,⟨Z3594,(R Z7829 u64 64),Z3594,Z3594⟩⟩,⟨⟨Z512,(R Z5494 u48 48),Z512,Z512⟩,⟨(R u93 Z1485 93),Z6474,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2522,Z7323,Z2522,Z2522⟩,Z3919⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4398,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z6064,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1789,Z6668,Z1789,Z1789⟩,⟨(R u113 Z2933 113),(R (R Z7469 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z185,Z4820,Z185,Z185⟩,⟨Z1119,Z6212,Z1119,Z1119⟩,⟨(R u103 Z2013 103),(R (R Z6902 u16 16) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z3378,(R Z7596 u64 64),Z3378,Z3378⟩⟩,⟨⟨Z365,(R Z5151 u14 14),Z365,Z365⟩,⟨Z1310,Z6364,Z1310,Z1310⟩,⟨(R u124 Z2274 124),Z7092,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3642⟩,⟨⟨Z546,(R Z5593 u48 48),Z546,Z546⟩,⟨(R u29 Z1501 29),(R Z6512 u92 92),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2554 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z4008⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4486 u42 42),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z927,(R Z6100 u64 64),Z927,Z927⟩,⟨Z1828,(R (R Z6733 u16 16) u80 80),Z1828,Z1828⟩,⟨(R Z3023 u60 60),(R (R (R Z7488 u16 16) u64 64) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R Z273 u14 14) u38 38),(R Z4911 u14 14),(R (R Z273 u14 14) u38 38),(R (R Z273 u14 14) u38 38)⟩,⟨Z1158,Z6260,Z1158,Z1158⟩,⟨(R u102 Z2069 102),(R (R Z6943 u16 16) u80 80),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z3462,Z7673,Z3462,Z3462⟩⟩,⟨⟨Z402,(R Z5230 u48 48),Z402,Z402⟩,⟨Z1358,Z6402,Z1358,Z1358⟩,⟨(R u109 Z2412 109),(R (R Z7196 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3773⟩,⟨⟨Z565,(R (R Z5733 u42 42) u48 48),Z565,Z565⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6556,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2591 49),(R (R Z7418 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R Z4095 u42 42)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4651 u42 42),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1019 84),Z6138,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1849,(R (R Z6786 u16 16) u80 80),Z1849,Z1849⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z7516 u92 92),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨Z300,(R Z4974 u48 48),Z300,Z300⟩,⟨Z1199,(R (R Z6300 u16 16) u80 80),Z1199,Z1199⟩,⟨(R Z2185 u110 110),(R Z7008 u64 64),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3524,Z7746,Z3524,Z3524⟩⟩,⟨⟨Z492,Z5420,Z492,Z492⟩,⟨(R Z1410 u92 92),Z6438,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u49 Z2497 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3855⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z5986 u92 92),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6590,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (R (R Z7435 u16 16) u80 80) u92 92),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩,(R (R Z4170 u14 14) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4330,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z768,Z6034,Z768,Z768⟩,⟨(R Z1736 u42 42),Z6632,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u56 Z2847 56),(R (R Z7456 u16 16) u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z166 u20 20),(R Z4779 u48 48),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u93 Z1077 93),Z6186,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u102 Z1963 102),Z6850,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z3326,Z7550,Z3326,Z3326⟩⟩,⟨⟨Z343,(R (R Z5097 u14 14) u48 48),Z343,Z343⟩,⟨Z1241,(R (R Z6340 u16 16) u80 80),Z1241,Z1241⟩,⟨Z2236,(R (R Z7078 u16 16) u80 80),Z2236,Z2236⟩,Z3614⟩,⟨⟨Z524,(R Z5525 u42 42),Z524,Z524⟩,⟨(R u93 Z1489 93),Z6484,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2526 49),Z7354,(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R Z3978 u14 14)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4404 u48 48),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z901,Z6074,Z901,Z901⟩,⟨(R u103 Z1809 103),(R Z6688 u64 64),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u62 Z2953 62),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z194,(R Z4833 u48 48),Z194,Z194⟩,⟨Z1140,Z6224,Z1140,Z1140⟩,⟨(R u103 (R Z2024 u101 101) 103),Z6918,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨Z3390,(R Z7626 u64 64),Z3390,Z3390⟩⟩,⟨⟨(R Z374 u16 16),Z5208,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1322,Z6376,Z1322,Z1322⟩,⟨(R u124 Z2284 124),(R Z7136 u64 64),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3649⟩,⟨⟨Z551,(R Z5612 u48 48),Z551,Z551⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z6528 u92 92),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2558 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R Z4030 u48 48)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4495 u48 48),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z958 u20 20),(R (R Z6112 u16 16) u80 80),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1832,Z6766,Z1832,Z1832⟩,⟨(R u124 Z3035 124),Z7494,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4930 u42 42),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1170,Z6270,Z1170,Z1170⟩,⟨(R u109 Z2116 109),(R Z6948 u92 92),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3488,(R Z7684 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z406,Z5248,Z406,Z406⟩,⟨Z1363,Z6412,Z1363,Z1363⟩,⟨Z2466,Z7202,Z2466,Z2466⟩,Z3797⟩,⟨⟨Z573,Z5958,Z573,Z573⟩,⟨(R u29 Z1567 29),Z6564,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2605 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R Z4123 u14 14)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4737,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1027 84),Z6146,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1853,(R (R Z6791 u16 16) u80 80),Z1853,Z1853⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7520 u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z317,Z4992,Z317,Z317⟩,⟨Z1204,(R (R (R Z6308 u16 16) u80 80) u92 92),Z1204,Z1204⟩,⟨Z2197,(R Z7035 u64 64),Z2197,Z2197⟩,⟨Z3536,(R Z7767 u64 64),Z3536,Z3536⟩⟩,⟨⟨Z498,Z5433,Z498,Z498⟩,⟨Z1416,(R Z6448 u64 64),Z1416,Z1416⟩,⟨(R u113 Z2509 113),Z7307,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3868⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z5994,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1641,(R Z6598 u64 64),Z1641,Z1641⟩,⟨Z2734,(R (R (R Z7439 u16 16) u80 80) u92 92),Z2734,Z2734⟩,Z4198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4352 u48 48),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z774 u80 80),(R (R Z6044 u16 16) u80 80),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u102 Z1751 102),Z6644,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u56 Z2856 56),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u84 Z175 84),Z4802,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1101,Z6194,Z1101,Z1101⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u110 110),(R Z6862 u64 64),(R (R u102 (R Z1972 u101 101) 102) u110 110),(R (R u102 (R Z1972 u101 101) 102) u110 110)⟩,⟨Z3339,Z7555,Z3339,Z3339⟩⟩,⟨⟨Z347,(R Z5117 u14 14),Z347,Z347⟩,⟨(R u29 Z1255 29),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2242,Z7082,Z2242,Z2242⟩,Z3619⟩,⟨⟨Z533,(R Z5537 u48 48),Z533,Z533⟩,⟨(R u93 Z1493 93),(R Z6494 u92 92),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2530 49),Z7371,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3991⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4430,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z907 u20 20),Z6082,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1820,(R Z6700 u64 64),Z1820,Z1820⟩,⟨(R u124 Z2976 124),(R (R Z7479 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u65 Z232 65),Z4849,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1145,Z6238,Z1145,Z1145⟩,⟨Z2030,(R (R Z6934 u16 16) u80 80),Z2030,Z2030⟩,⟨Z3395,(R (R Z7642 u64 64) u92 92),Z3395,Z3395⟩⟩,⟨⟨Z382,(R Z5215 u42 42),Z382,Z382⟩,⟨Z1329,Z6386,Z1329,Z1329⟩,⟨(R u109 Z2318 109),(R Z7171 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3716⟩,⟨⟨Z557,(R Z5658 u48 48),Z557,Z557⟩,⟨(R u93 Z1529 93),Z6538,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2577 49),(R (R Z7409 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,(R Z4051 u14 14)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4534 u48 48),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z968 84),Z6120,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1836,Z6773,Z1836,Z1836⟩,⟨(R u124 Z3081 124),Z7499,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z287,Z4953,Z287,Z287⟩,⟨Z1180,Z6280,Z1180,Z1180⟩,⟨Z2164,Z6953,Z2164,Z2164⟩,⟨Z3495,(R Z7691 u92 92),Z3495,Z3495⟩⟩,⟨⟨(R u65 Z441 65),(R Z5263 u48 48),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1376,Z6420,Z1376,Z1376⟩,⟨(R Z2482 u110 110),(R Z7271 u64 64),(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3829⟩,⟨⟨Z580,Z5968,Z580,Z580⟩,⟨(R u93 Z1581 93),Z6572,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2615 113),(R (R Z7426 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,(R Z4142 u14 14)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4744 u42 42),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u84 Z1036 84) u92 92),Z6156,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1857,(R Z6817 u64 64),Z1857,Z1857⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7525,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z328,(R Z5007 u48 48),Z328,Z328⟩,⟨(R u56 Z1211 56),(R (R Z6316 u16 16) u80 80),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R (R Z2211 u41 41) u47 47),Z7054,(R (R Z2211 u41 41) u47 47),(R (R Z2211 u41 41) u47 47)⟩,⟨Z3574,(R Z7795 u64 64),Z3574,Z3574⟩⟩,⟨⟨Z503,Z5444,Z503,Z503⟩,⟨(R (R Z1437 u20 20) u60 60),Z6458,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u113 Z2513 113),Z7313,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3877⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6004,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1655 u80 80) u92 92),Z6606,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R (R (R Z7443 u16 16) u64 64) u80 80) u92 92),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩,Z4207⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4234 u48 48),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z721 u80 80) u110 110),Z6016,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6618,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u103 Z2829 103),(R (R Z7449 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z146,(R (R Z4763 u14 14) u48 48),Z146,Z146⟩,⟨Z1042,(R Z6168 u64 64),Z1042,Z1042⟩,⟨Z1862,(R (R Z6838 u64 64) u92 92),Z1862,Z1862⟩,⟨(R (R (R Z3314 u120 120) u126 126) u127 127),Z7533,(R (R (R Z3314 u120 120) u126 126) u127 127),(R (R (R Z3314 u120 120) u126 126) u127 127)⟩⟩,⟨⟨(R u103 Z333 103),(R Z5042 u48 48),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u84 Z1228 84),(R (R Z6326 u16 16) u80 80),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2224,(R (R (R Z7071 u16 16) u80 80) u92 92),Z2224,Z2224⟩,⟨Z3585,Z7808,Z3585,Z3585⟩⟩,⟨⟨Z509,Z5467,Z509,Z509⟩,⟨(R u29 Z1477 29),Z6468,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2518 113),Z7318,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4382,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z6058 u92 92),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1786 u39 39),Z6658,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2895 49),(R (R Z7466 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z182,Z4814,Z182,Z182⟩,⟨Z1114,Z6204,Z1114,Z1114⟩,⟨(R u103 Z2009 103),(R Z6882 u64 64),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z3359,(R Z7567 u92 92),Z3359,Z3359⟩⟩,⟨⟨Z359,(R Z5138 u14 14),Z359,Z359⟩,⟨(R u93 Z1299 93),(R Z6358 u92 92),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2270,Z7088,Z2270,Z2270⟩,Z3637⟩,⟨⟨Z543,Z5587,Z543,Z543⟩,⟨(R u93 Z1498 93),(R Z6504 u92 92),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2551 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4470,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z924 84),Z6094,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1825,(R (R Z6716 u16 16) u80 80),Z1825,Z1825⟩,⟨Z2999,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z268 u14 14),(R Z4883 u42 42),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1151,(R Z6252 u92 92),Z1151,Z1151⟩,⟨(R u103 Z2063 103),(R (R Z6939 u16 16) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z3427,Z7663,Z3427,Z3427⟩⟩,⟨⟨Z398,Z5225,Z398,Z398⟩,⟨(R Z1355 u92 92),Z6396,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R (R u109 (R Z2328 u101 101) 109) u110 110),(R (R (R Z7191 u16 16) u80 80) u92 92),(R (R u109 (R Z2328 u101 101) 109) u110 110),(R (R u109 (R Z2328 u101 101) 109) u110 110)⟩,Z3763⟩,⟨⟨Z562,(R Z5710 u42 42),Z562,Z562⟩,⟨(R u29 Z1554 29),Z6548,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2588 49),(R (R Z7414 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z4074⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4567,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z988,Z6130,Z988,Z988⟩,⟨Z1846,(R (R Z6783 u16 16) u80 80),Z1846,Z1846⟩,⟨(R u124 Z3090 124),(R Z7512 u92 92),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u102 Z292 102),Z4967,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1196,(R (R Z6294 u16 16) u80 80),Z1196,Z1196⟩,⟨Z2182,(R Z6958 u64 64),Z2182,Z2182⟩,⟨Z3503,Z7735,Z3503,Z3503⟩⟩,⟨⟨Z486,(R (R Z5293 u42 42) u48 48),Z486,Z486⟩,⟨(R Z1407 u92 92),Z6432,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u49 Z2492 49),(R (R (R Z7296 u16 16) u80 80) u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3849⟩,⟨⟨Z595,Z5978,Z595,Z595⟩,⟨Z1606,Z6584,Z1606,Z1606⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z7432 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,(R (R Z4163 u14 14) u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4318,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R (R Z746 u13 13) u16 16) u47 47),(R Z6026 u64 64),(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z6626 u64 64),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u56 Z2843 56),(R (R Z7453 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z163,Z4774,Z163,Z163⟩,⟨Z1065,Z6178,Z1065,Z1065⟩,⟨Z1869,Z6846,Z1869,Z1869⟩,⟨Z3320,(R Z7538 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z340,(R (R Z5068 u14 14) u48 48),Z340,Z340⟩,⟨(R u84 Z1233 84),(R (R Z6334 u16 16) u80 80),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2231,(R (R Z7075 u16 16) u80 80),Z2231,Z2231⟩,⟨Z3595,(R Z7831 u64 64),Z3595,Z3595⟩⟩,⟨⟨Z518,(R Z5514 u42 42),Z518,Z518⟩,⟨(R u93 Z1486 93),Z6476,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2523 49),(R Z7332 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3973⟩⟩,⟨⟨⟨Z35,(R Z4401 u48 48),Z35,Z35⟩,⟨(R u113 (R u65 Z876 65) 113),Z6066,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 Z1796 103),(R Z6672 u64 64),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2934 113),(R (R Z7470 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4821 u48 48),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1121,Z6216,Z1121,Z1121⟩,⟨(R u103 Z2020 103),Z6903,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z3382,(R Z7604 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z366,(R (R Z5152 u14 14) u48 48),Z366,Z366⟩,⟨Z1311,Z6366,Z1311,Z1311⟩,⟨(R u124 Z2278 124),Z7093,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3644⟩,⟨⟨Z547,(R Z5603 u48 48),Z547,Z547⟩,⟨(R u29 Z1502 29),(R Z6516 u92 92),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2555 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z4010⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4490,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z934,Z6106,Z934,Z934⟩,⟨Z1829,(R Z6747 u64 64),Z1829,Z1829⟩,⟨(R u124 Z3029 124),(R Z7490 u92 92),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z275,(R Z4915 u14 14),Z275,Z275⟩,⟨Z1160,Z6262,Z1160,Z1160⟩,⟨(R u102 Z2071 102),(R (R Z6944 u16 16) u80 80),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3463,Z7674,Z3463,Z3463⟩⟩,⟨⟨(R Z403 u80 80),Z5237,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R Z1359 u92 92),Z6404,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7199 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3774⟩,⟨⟨Z567,(R Z5738 u48 48),Z567,Z567⟩,⟨(R u29 Z1564 29),Z6558,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2602 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R Z4102 u48 48)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4655 u42 42) u48 48),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1021 84),Z6140,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1850,(R (R Z6787 u16 16) u80 80),Z1850,Z1850⟩,⟨(R u124 (R Z3101 u92 92) 124),(R Z7517 u92 92),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨Z302,Z4981,Z302,Z302⟩,⟨Z1200,(R (R Z6302 u16 16) u80 80),Z1200,Z1200⟩,⟨(R Z2187 u110 110),(R Z7015 u64 64),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3527,(R Z7747 u64 64),Z3527,Z3527⟩⟩,⟨⟨Z495,Z5421,Z495,Z495⟩,⟨(R Z1411 u92 92),Z6440,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u49 Z2505 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3857⟩,⟨⟨(R Z613 u80 80),(R Z5988 u92 92),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6592,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2682 49),(R (R (R Z7436 u16 16) u80 80) u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R (R Z4171 u14 14) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4332,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z771 u80 80),Z6036,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6636,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u56 Z2850 56),(R (R Z7457 u16 16) u80 80),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z167 u20 20),Z4799,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u93 Z1082 93),Z6188,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u102 Z1966 102),(R Z6855 u64 64),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z3328,(R Z7551 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R u103 Z344 103),(R Z5105 u14 14),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u84 Z1244 84),(R (R Z6342 u16 16) u80 80),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2237,(R (R Z7079 u16 16) u80 80),Z2237,Z2237⟩,Z3615⟩,⟨⟨Z525,Z5526,Z525,Z525⟩,⟨(R u93 Z1490 93),Z6488,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2527 49),Z7356,(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R Z3979 u14 14)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4422,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z904 u20 20),Z6076,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1815,Z6690,Z1815,Z1815⟩,⟨(R u62 Z2964 62),(R (R Z7475 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u1 Z195 1),Z4839,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1142,Z6228,Z1142,Z1142⟩,⟨(R u103 (R Z2025 u101 101) 103),(R Z6931 u64 64),(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨Z3392,(R Z7629 u64 64),Z3392,Z3392⟩⟩,⟨⟨(R Z378 u16 16),Z5210,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1323,Z6378,Z1323,Z1323⟩,⟨(R u124 Z2285 124),(R Z7151 u64 64),(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3651⟩,⟨⟨Z554,(R (R Z5633 u42 42) u48 48),Z554,Z554⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z6530 u64 64) u92 92),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2574,(R (R Z7406 u16 16) u80 80),Z2574,Z2574⟩,(R Z4031 u48 48)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4514,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z959 u20 20),Z6114,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1833,Z6769,Z1833,Z1833⟩,⟨(R Z3051 u127 127),Z7495,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z284,Z4931,Z284,Z284⟩,⟨Z1172,Z6272,Z1172,Z1172⟩,⟨(R u109 Z2122 109),Z6949,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3489,(R Z7686 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z408 1),(R Z5251 u42 42),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1368,Z6414,Z1368,Z1368⟩,⟨Z2467,Z7206,Z2467,Z2467⟩,Z3799⟩,⟨⟨Z574,Z5960,Z574,Z574⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z6566 u64 64),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2612 113),(R (R (R Z7423 u16 16) u80 80) u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R Z4130 u14 14)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4738,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1028 84),Z6148,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1854,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1854,Z1854⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7521 u64 64) u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z321,(R Z4995 u42 42),Z321,Z321⟩,⟨(R u56 Z1205 56),(R (R Z6310 u16 16) u80 80),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2198,(R (R Z7038 u16 16) u80 80),Z2198,Z2198⟩,⟨Z3538,Z7770,Z3538,Z3538⟩⟩,⟨⟨Z499,(R Z5436 u42 42),Z499,Z499⟩,⟨Z1419,(R Z6452 u92 92),Z1419,Z1419⟩,⟨(R u113 Z2510 113),(R Z7309 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3873⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z5996,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1647,(R Z6600 u64 64),Z1647,Z1647⟩,⟨(R u62 (R u56 Z2749 56) 62),(R (R (R Z7440 u16 16) u80 80) u92 92),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩,Z4202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4370,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z776,Z6046,Z776,Z776⟩,⟨(R u102 Z1755 102),Z6648,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u56 Z2859 56),(R (R Z7461 u16 16) u80 80),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z176,Z4803,Z176,Z176⟩,⟨Z1102,Z6196,Z1102,Z1102⟩,⟨(R u102 (R Z1973 u101 101) 102),(R Z6868 u64 64),(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨Z3351,(R Z7556 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z353,(R (R Z5122 u14 14) u48 48),Z353,Z353⟩,⟨(R u93 Z1281 93),Z6350,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2251,Z7083,Z2251,Z2251⟩,Z3620⟩,⟨⟨Z536,Z5545,Z536,Z536⟩,⟨(R u93 Z1494 93),(R Z6496 u92 92),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2531 49),(R Z7376 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3994⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4432,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z920 84),Z6084,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1821,Z6704,Z1821,Z1821⟩,⟨(R u124 Z2986 124),(R (R Z7480 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z244 u101 101),Z4853,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1146,Z6240,Z1146,Z1146⟩,⟨(R u56 Z2049 56),(R (R (R Z6935 u16 16) u80 80) u92 92),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3399,(R Z7651 u64 64),Z3399,Z3399⟩⟩,⟨⟨Z385,Z5216,Z385,Z385⟩,⟨Z1330,Z6388,Z1330,Z1330⟩,⟨(R u109 Z2320 109),(R (R Z7173 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3719⟩,⟨⟨Z558,Z5666,Z558,Z558⟩,⟨(R u93 Z1531 93),Z6540,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2578 49),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z4055⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4535 u48 48),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z970 84),Z6122,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1837,(R Z6778 u64 64),Z1837,Z1837⟩,⟨(R u124 Z3083 124),(R Z7500 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u102 Z288 102),Z4954,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1181,Z6284,Z1181,Z1181⟩,⟨Z2171,Z6954,Z2171,Z2171⟩,⟨Z3496,(R (R Z7696 u64 64) u92 92),Z3496,Z3496⟩⟩,⟨⟨(R u65 Z447 65),(R Z5270 u42 42),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1380,Z6422,Z1380,Z1380⟩,⟨(R (R Z2483 u80 80) u110 110),(R Z7277 u64 64),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,Z3830⟩,⟨⟨Z581,(R (R Z5970 u16 16) u80 80),Z581,Z581⟩,⟨(R u93 Z1582 93),Z6574,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2616 113),(R (R Z7427 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R Z4143 u14 14)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4745,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u84 Z1037 84) u92 92),Z6158,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1858,(R Z6828 u64 64),Z1858,Z1858⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z7528,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z329,(R Z5014 u42 42),Z329,Z329⟩,⟨Z1215,(R (R Z6318 u16 16) u80 80),Z1215,Z1215⟩,⟨(R (R Z2215 u41 41) u47 47),(R Z7067 u64 64),(R (R Z2215 u41 41) u47 47),(R (R Z2215 u41 41) u47 47)⟩,⟨Z3575,(R Z7802 u64 64),Z3575,Z3575⟩⟩,⟨⟨Z504,Z5448,Z504,Z504⟩,⟨(R (R Z1438 u20 20) u60 60),Z6460,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u113 Z2514 113),Z7314,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3880⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6006,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1657 u80 80) u92 92),Z6608,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨Z2787,(R (R Z7444 u16 16) u80 80),Z2787,Z2787⟩,Z4210⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4235 u48 48),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z722 u110 110),Z6018,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6620,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u103 Z2832 103),(R (R Z7450 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z148,Z4769,Z148,Z148⟩,⟨(R u29 Z1044 29),Z6172,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1863,Z6839,Z1863,Z1863⟩,⟨Z3317,Z7534,Z3317,Z3317⟩⟩,⟨⟨Z334,(R Z5063 u14 14),Z334,Z334⟩,⟨Z1229,(R (R Z6328 u16 16) u80 80),Z1229,Z1229⟩,⟨Z2225,(R (R Z7072 u16 16) u80 80),Z2225,Z2225⟩,⟨Z3589,(R Z7814 u64 64),Z3589,Z3589⟩⟩,⟨⟨Z510,(R Z5468 u48 48),Z510,Z510⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z6470,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u113 Z2519 113),(R Z7319 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4383,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z6060 u92 92),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1787 u39 39),Z6660,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2921 113),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u84 Z183 84),Z4815,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1117,Z6206,Z1117,Z1117⟩,⟨(R u103 Z2010 103),(R (R Z6886 u16 16) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z3373,Z7576,Z3373,Z3373⟩⟩,⟨⟨Z360,(R (R Z5143 u14 14) u48 48),Z360,Z360⟩,⟨Z1307,(R Z6360 u92 92),Z1307,Z1307⟩,⟨(R u124 Z2271 124),Z7089,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3639⟩,⟨⟨Z544,Z5588,Z544,Z544⟩,⟨(R u93 Z1499 93),(R Z6506 u92 92),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2552 113),(R (R Z7399 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z4003⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4474,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z925 84),Z6096,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1826,Z6729,Z1826,Z1826⟩,⟨(R u63 Z3011 63),(R (R Z7486 u16 16) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R (R Z4884 u42 42) u48 48),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1154,Z6254,Z1154,Z1154⟩,⟨(R u103 Z2065 103),(R (R Z6940 u16 16) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z3434,(R Z7666 u64 64),Z3434,Z3434⟩⟩,⟨⟨(R Z400 u80 80),(R Z5228 u42 42),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1356 u92 92),(R Z6398 u64 64),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2409 109),(R (R Z7192 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3765⟩,⟨⟨Z563,(R Z5712 u48 48),Z563,Z563⟩,⟨(R u29 Z1555 29),Z6552,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2589 49),(R (R Z7415 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z4078⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4568,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1016 84),Z6132,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1847,(R (R Z6784 u16 16) u80 80),Z1847,Z1847⟩,⟨(R u124 Z3092 124),(R Z7513 u92 92),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u102 Z293 102),Z4969,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1197,(R (R Z6296 u16 16) u80 80),Z1197,Z1197⟩,⟨(R Z2183 u110 110),(R Z6970 u64 64),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3505,(R Z7740 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z489,(R Z5298 u48 48),Z489,Z489⟩,⟨(R Z1408 u92 92),Z6434,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u49 Z2494 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3850⟩,⟨⟨Z600,Z5980,Z600,Z600⟩,⟨(R Z1627 u16 16),Z6586,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩,(R Z4166 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4322,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R Z6028 u64 64),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z6628 u64 64),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u56 Z2844 56),(R (R Z7454 u16 16) u80 80),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z164 u20 20),(R Z4777 u42 42),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u93 Z1070 93),Z6180,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1870,(R Z6847 u64 64),Z1870,Z1870⟩,⟨Z3324,Z7546,Z3324,Z3324⟩⟩,⟨⟨(R u103 Z341 103),(R Z5092 u14 14),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u84 Z1238 84),(R (R Z6336 u16 16) u80 80),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2232,(R (R Z7076 u16 16) u80 80),Z2232,Z2232⟩,⟨Z3596,Z7833,Z3596,Z3596⟩⟩,⟨⟨Z519,(R Z5516 u48 48),Z519,Z519⟩,⟨(R u93 Z1487 93),Z6478,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2524 49),Z7341,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3975⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4402 u48 48),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z883,Z6068,Z883,Z883⟩,⟨(R u103 Z1798 103),Z6676,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2942,(R (R Z7471 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u84 Z187 84),Z4828,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1133,Z6218,Z1133,Z1133⟩,⟨(R u103 Z2021 103),(R Z6916 u64 64),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z3385,(R Z7611 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z369,(R (R (R Z5173 u14 14) u42 42) u48 48),Z369,Z369⟩,⟨Z1316,Z6368,Z1316,Z1316⟩,⟨(R u124 Z2280 124),(R Z7094 u64 64),(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3645⟩,⟨⟨Z548,(R Z5610 u42 42),Z548,Z548⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z6520 u92 92),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2556 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z4012⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4492,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z936,Z6108,Z936,Z936⟩,⟨Z1830,(R Z6763 u64 64),Z1830,Z1830⟩,⟨(R u124 Z3033 124),Z7491,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z276,(R (R Z4916 u14 14) u48 48),Z276,Z276⟩,⟨Z1167,Z6266,Z1167,Z1167⟩,⟨(R u109 Z2110 109),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3464,Z7678,Z3464,Z3464⟩⟩,⟨⟨(R Z404 u80 80),(R Z5240 u42 42),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1360,(R Z6408 u92 92),Z1360,Z1360⟩,⟨(R u109 Z2421 109),(R (R Z7200 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3793⟩,⟨⟨Z568,(R Z5774 u48 48),Z568,Z568⟩,⟨(R u29 Z1565 29),Z6560,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2603 113),(R (R Z7420 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R Z4103 u48 48)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4675 u48 48),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1022 84),Z6142,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1851,(R (R Z6788 u16 16) u80 80),Z1851,Z1851⟩,⟨(R u124 (R Z3102 u92 92) 124),(R Z7518 u92 92),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨Z308,(R Z4984 u42 42),Z308,Z308⟩,⟨Z1201,(R (R Z6304 u16 16) u80 80),Z1201,Z1201⟩,⟨(R Z2188 u110 110),(R Z7021 u64 64),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3528,(R Z7753 u64 64),Z3528,Z3528⟩⟩,⟨⟨Z496,Z5425,Z496,Z496⟩,⟨Z1412,Z6444,Z1412,Z1412⟩,⟨(R u113 Z2506 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3861⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z5990,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6594,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2708 113),(R (R (R Z7437 u16 16) u80 80) u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R (R Z4172 u14 14) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4350 u48 48),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z772 u80 80),Z6038,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u102 Z1749 102),Z6638,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u56 Z2852 56),(R (R Z7458 u16 16) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u84 Z173 84),Z4800,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u93 Z1083 93),(R Z6190 u92 92),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u102 Z1969 102),Z6857,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z3333,Z7552,Z3333,Z3333⟩⟩,⟨⟨(R u103 Z345 103),(R Z5109 u14 14),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1251 u120 120),(R (R Z6344 u16 16) u80 80),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2238,(R (R Z7080 u16 16) u80 80),Z2238,Z2238⟩,Z3616⟩,⟨⟨Z529,(R Z5527 u48 48),Z529,Z529⟩,⟨(R u93 Z1491 93),(R Z6490 u64 64),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2528 49),(R Z7361 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3983⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4423,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z905 u20 20),Z6078,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1818,Z6692,Z1818,Z1818⟩,⟨(R (R Z2970 u42 42) u60 60),(R (R Z7477 u16 16) u80 80),(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨(R u1 Z206 1),Z4843,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1143,(R Z6230 u64 64),Z1143,Z1143⟩,⟨(R u103 (R Z2027 u101 101) 103),(R (R Z6932 u16 16) u80 80),(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨Z3393,(R Z7631 u64 64),Z3393,Z3393⟩⟩,⟨⟨(R Z379 u16 16),Z5211,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1327,Z6382,Z1327,Z1327⟩,⟨(R u124 Z2287 124),(R Z7157 u64 64),(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3654⟩,⟨⟨Z555,(R Z5638 u48 48),Z555,Z555⟩,⟨(R u93 Z1527 93),Z6534,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2575,(R (R Z7407 u16 16) u80 80),Z2575,Z2575⟩,(R Z4032 u48 48)⟩⟩,⟨⟨⟨Z88,Z4516,Z88,Z88⟩,⟨(R Z960 u20 20),Z6116,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1834,Z6770,Z1834,Z1834⟩,⟨(R u124 Z3079 124),Z7496,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z285,(R Z4932 u48 48),Z285,Z285⟩,⟨Z1173,Z6276,Z1173,Z1173⟩,⟨(R u109 Z2128 109),Z6950,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3491,(R Z7687 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R (R Z429 u13 13) u41 41),(R Z5253 u48 48),(R (R Z429 u13 13) u41 41),(R (R Z429 u13 13) u41 41)⟩,⟨Z1369,Z6416,Z1369,Z1369⟩,⟨Z2469,Z7208,Z2469,Z2469⟩,Z3823⟩,⟨⟨Z575,Z5962,Z575,Z575⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z6568 u64 64),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2613 113),(R (R Z7424 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R Z4134 u14 14)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4739,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1031 84),Z6150,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1855,(R Z6805 u64 64),Z1855,Z1855⟩,⟨(R u62 Z3176 62),Z7522,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R Z322 u39 39),Z4996,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1209,(R (R Z6312 u16 16) u80 80),Z1209,Z1209⟩,⟨Z2199,Z7039,Z2199,Z2199⟩,⟨Z3540,(R Z7775 u64 64),Z3540,Z3540⟩⟩,⟨⟨Z501,Z5437,Z501,Z501⟩,⟨Z1425,Z6454,Z1425,Z1425⟩,⟨(R u113 Z2511 113),Z7310,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3874⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5998,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1653 u80 80) u92 92),Z6602,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u102 Z2770 102),(R (R (R Z7441 u16 16) u80 80) u92 92),(R u102 Z2770 102),(R u102 Z2770 102)⟩,Z4203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4374,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z830,Z6050,Z830,Z830⟩,⟨(R u102 Z1756 102),(R Z6650 u64 64),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z7462 u16 16) u80 80),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u84 Z177 84),(R Z4806 u42 42),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1107,Z6198,Z1107,Z1107⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u110 110),Z6872,(R (R u102 (R Z1974 u101 101) 102) u110 110),(R (R u102 (R Z1974 u101 101) 102) u110 110)⟩,⟨Z3352,Z7558,Z3352,Z3352⟩⟩,⟨⟨Z354,(R Z5128 u14 14),Z354,Z354⟩,⟨(R u93 Z1286 93),Z6352,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2266 u42 42) u60 60),(R Z7084 u92 92),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,Z3632⟩,⟨⟨Z539,(R Z5546 u48 48),Z539,Z539⟩,⟨(R u93 Z1495 93),(R Z6498 u92 92),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2532 49),(R Z7382 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3995⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4450 u48 48),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z921 84),Z6086,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1822,(R Z6706 u64 64),Z1822,Z1822⟩,⟨(R u124 Z2987 124),(R (R Z7481 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z247,(R Z4854 u48 48),Z247,Z247⟩,⟨Z1147,Z6242,Z1147,Z1147⟩,⟨(R u103 (R u102 Z2057 102) 103),(R (R Z6936 u16 16) u80 80),(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨Z3403,(R Z7659 u64 64),Z3403,Z3403⟩⟩,⟨⟨Z386,(R Z5217 u48 48),Z386,Z386⟩,⟨Z1352,Z6390,Z1352,Z1352⟩,⟨(R u109 Z2321 109),(R (R Z7188 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3722⟩,⟨⟨Z559,(R Z5667 u48 48),Z559,Z559⟩,⟨(R u93 Z1532 93),Z6542,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2579 49),(R (R Z7411 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z4062⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4536 u48 48),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z971 84),Z6124,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1838,(R (R Z6779 u16 16) u80 80),Z1838,Z1838⟩,⟨(R u124 Z3084 124),Z7503,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u102 Z289 102),Z4956,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1183,Z6288,Z1183,Z1183⟩,⟨Z2176,Z6955,Z2176,Z2176⟩,⟨Z3498,(R Z7706 u92 92),Z3498,Z3498⟩⟩,⟨⟨Z455,Z5271,Z455,Z455⟩,⟨Z1381,Z6424,Z1381,Z1381⟩,⟨(R (R Z2484 u80 80) u110 110),(R (R Z7293 u16 16) u80 80),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,Z3843⟩,⟨⟨Z585,(R (R Z5972 u16 16) u80 80),Z585,Z585⟩,⟨(R u93 Z1590 93),Z6576,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2617 113),(R (R Z7429 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R Z4146 u14 14)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4746 u48 48),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u84 Z1039 84) u92 92),Z6160,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1859,(R Z6829 u92 92),Z1859,Z1859⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),Z7529,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u103 Z330 103),Z5015,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u56 Z1216 56),(R (R Z6320 u16 16) u80 80),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2217,(R (R Z7068 u16 16) u80 80),Z2217,Z2217⟩,⟨Z3578,Z7803,Z3578,Z3578⟩⟩,⟨⟨Z506,(R Z5449 u48 48),Z506,Z506⟩,⟨(R (R Z1439 u20 20) u60 60),Z6462,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u113 Z2515 113),Z7315,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3881⟩,⟨⟨Z714,Z6008,Z714,Z714⟩,⟨(R (R Z1658 u80 80) u92 92),Z6612,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u63 (R u56 Z2789 56) 63),(R (R Z7445 u16 16) u80 80),(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩,Z4214⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4314,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z724,Z6020,Z724,Z724⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6622,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z7451 u16 16) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z159,Z4770,Z159,Z159⟩,⟨(R u29 Z1050 29),(R (R Z6174 u16 16) u80 80),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1865,Z6840,Z1865,Z1865⟩,⟨Z3318,Z7536,Z3318,Z3318⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z5066 u14 14) u42 42),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1230,(R (R Z6330 u16 16) u80 80),Z1230,Z1230⟩,⟨Z2229,(R (R Z7073 u16 16) u80 80),Z2229,Z2229⟩,⟨Z3591,(R Z7816 u64 64),Z3591,Z3591⟩⟩,⟨⟨Z511,(R (R Z5489 u42 42) u48 48),Z511,Z511⟩,⟨(R u93 Z1484 93),Z6472,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2521 113),Z7320,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4384,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z6062,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1788 u39 39),Z6664,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2927 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u84 Z184 84),Z4816,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1118,Z6208,Z1118,Z1118⟩,⟨(R u103 Z2012 103),(R Z6900 u64 64),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z3375,(R Z7577 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z363,(R (R Z5150 u14 14) u42 42),Z363,Z363⟩,⟨Z1309,Z6362,Z1309,Z1309⟩,⟨Z2272,Z7091,Z2272,Z2272⟩,Z3641⟩,⟨⟨Z545,Z5592,Z545,Z545⟩,⟨Z1500,(R Z6508 u92 92),Z1500,Z1500⟩,⟨(R u113 Z2553 113),(R (R (R Z7400 u16 16) u80 80) u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4476,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z926,(R Z6098 u64 64),Z926,Z926⟩,⟨Z1827,(R Z6730 u64 64),Z1827,Z1827⟩,⟨(R u63 Z3018 63),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4889 u48 48),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1155,Z6256,Z1155,Z1155⟩,⟨(R u102 Z2067 102),(R (R Z6941 u16 16) u80 80),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z3460,(R Z7672 u64 64),Z3460,Z3460⟩⟩,⟨⟨(R Z401 u80 80),Z5229,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1357 u92 92),(R Z6400 u64 64),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7195 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3767⟩,⟨⟨Z564,(R Z5732 u42 42),Z564,Z564⟩,⟨(R u29 Z1556 29),Z6554,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2590 49),(R (R Z7416 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z4084⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4571 u48 48),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1018 84),Z6134,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1848,(R (R Z6785 u16 16) u80 80),Z1848,Z1848⟩,⟨(R u124 Z3095 124),(R Z7515 u92 92),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z294,Z4973,Z294,Z294⟩,⟨Z1198,(R (R Z6298 u16 16) u80 80),Z1198,Z1198⟩,⟨(R Z2184 u110 110),(R Z6981 u64 64),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z3506,Z7742,Z3506,Z3506⟩⟩,⟨⟨Z491,Z5419,Z491,Z491⟩,⟨(R Z1409 u92 92),Z6436,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u49 Z2496 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3854⟩,⟨⟨Z606,Z5984,Z606,Z606⟩,⟨(R Z1628 u64 64),Z6588,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u124 (R u84 Z2669 84) 124),(R (R (R Z7434 u16 16) u80 80) u92 92),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩,(R Z4167 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4326,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z6030,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R Z1735 u38 38),Z6630,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u56 Z2846 56),(R (R Z7455 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z165 u20 20),Z4778,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u93 Z1076 93),Z6184,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u102 Z1962 102),Z6848,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z3325,Z7548,Z3325,Z3325⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z5095 u14 14) u42 42),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u84 Z1239 84),(R (R Z6338 u16 16) u80 80),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2235,(R (R Z7077 u16 16) u80 80),Z2235,Z2235⟩,⟨Z3613,(R Z7845 u64 64),Z3613,Z3613⟩⟩,⟨⟨Z522,Z5522,Z522,Z522⟩,⟨(R u93 Z1488 93),Z6480,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2525 49),(R Z7342 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3976⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4403 u48 48),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z900,Z6070,Z900,Z900⟩,⟨(R u103 Z1808 103),Z6680,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2946,(R (R Z7472 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z189,Z4832,Z189,Z189⟩,⟨Z1134,Z6220,Z1134,Z1134⟩,⟨(R u103 Z2022 103),(R (R Z6917 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z3388,(R Z7617 u64 64),Z3388,Z3388⟩⟩,⟨⟨Z372,(R (R Z5178 u14 14) u48 48),Z372,Z372⟩,⟨Z1321,Z6374,Z1321,Z1321⟩,⟨Z2283,(R Z7106 u64 64),Z2283,Z2283⟩,Z3647⟩,⟨⟨Z550,Z5611,Z550,Z550⟩,⟨(R u29 Z1505 29),(R Z6524 u92 92),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2557 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z4022 u42 42)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4494 u48 48),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z957 u20 20),(R (R Z6110 u16 16) u80 80),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1831,(R (R Z6764 u16 16) u80 80),Z1831,Z1831⟩,⟨(R u124 Z3034 124),Z7492,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u102 Z277 102),Z4927,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1169,Z6268,Z1169,Z1169⟩,⟨(R u109 Z2115 109),Z6946,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3465,(R Z7681 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R Z405 u80 80),(R Z5242 u48 48),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1362,Z6410,Z1362,Z1362⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3794⟩,⟨⟨Z569,Z5954,Z569,Z569⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6562,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2604 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R Z4122 u14 14)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4736,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1025 84),Z6144,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1852,(R (R Z6790 u16 16) u80 80),Z1852,Z1852⟩,⟨(R u124 (R Z3104 u92 92) 124),(R Z7519 u92 92),(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨Z314,(R Z4986 u48 48),Z314,Z314⟩,⟨Z1203,(R (R (R Z6306 u16 16) u80 80) u92 92),Z1203,Z1203⟩,⟨Z2189,(R Z7030 u64 64),Z2189,Z2189⟩,⟨Z3531,Z7757,Z3531,Z3531⟩⟩,⟨⟨Z497,(R Z5426 u48 48),Z497,Z497⟩,⟨Z1414,(R Z6446 u64 64),Z1414,Z1414⟩,⟨(R u113 Z2507 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3866⟩,⟨⟨(R Z615 u92 92),Z5992,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R Z1632 u16 16) u64 64),Z6596,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R Z2731 u101 101),(R (R (R Z7438 u16 16) u80 80) u92 92),(R Z2731 u101 101),(R Z2731 u101 101)⟩,Z4194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4351 u48 48),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z773 u80 80),(R (R Z6042 u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u102 Z1750 102),Z6640,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u56 Z2853 56),(R (R Z7459 u16 16) u80 80),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z174,Z4801,Z174,Z174⟩,⟨Z1095,(R Z6192 u92 92),Z1095,Z1095⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u110 110),Z6861,(R (R u102 (R Z1971 u101 101) 102) u110 110),(R (R u102 (R Z1971 u101 101) 102) u110 110)⟩,⟨Z3335,Z7554,Z3335,Z3335⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z5110 u14 14) u48 48),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1254,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1254,Z1254⟩,⟨Z2241,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2241,Z2241⟩,Z3617⟩,⟨⟨Z531,Z5532,Z531,Z531⟩,⟨(R u93 Z1492 93),(R Z6492 u64 64),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2529 49),(R Z7369 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3990⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4426,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z906 u20 20),Z6080,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1819,Z6696,Z1819,Z1819⟩,⟨(R u124 Z2975 124),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4844 u48 48),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1144,(R (R Z6236 u16 16) u80 80),Z1144,Z1144⟩,⟨(R u103 (R Z2029 u101 101) 103),(R (R Z6933 u16 16) u80 80),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨Z3394,(R Z7641 u92 92),Z3394,Z3394⟩⟩,⟨⟨Z380,Z5212,Z380,Z380⟩,⟨Z1328,Z6384,Z1328,Z1328⟩,⟨(R u124 Z2288 124),(R Z7169 u64 64),(R u124 Z2288 124),(R u124 Z2288 124)⟩,Z3660⟩,⟨⟨Z556,Z5653,Z556,Z556⟩,⟨(R u93 Z1528 93),Z6536,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2576 49),(R (R Z7408 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R Z4050 u14 14)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4527 u42 42),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z967 84),Z6118,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1835,Z6771,Z1835,Z1835⟩,⟨(R u124 Z3080 124),Z7498,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u102 Z286 102),Z4952,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1175,Z6278,Z1175,Z1175⟩,⟨Z2133,Z6952,Z2133,Z2133⟩,⟨Z3493,(R Z7689 u92 92),Z3493,Z3493⟩⟩,⟨⟨(R u65 Z434 65),(R Z5261 u42 42),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1370,Z6418,Z1370,Z1370⟩,⟨Z2478,Z7209,Z2478,Z2478⟩,Z3826⟩,⟨⟨Z579,Z5964,Z579,Z579⟩,⟨(R u93 Z1580 93),Z6570,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2614 113),(R (R Z7425 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R Z4138 u14 14)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4741,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1034 84),Z6154,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1856,Z6809,Z1856,Z1856⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7524,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4997 u48 48),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u56 Z1210 56),(R (R Z6314 u16 16) u80 80),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2209,(R (R Z7053 u16 16) u80 80),Z2209,Z2209⟩,⟨Z3564,(R Z7781 u64 64),Z3564,Z3564⟩⟩,⟨⟨Z502,(R Z5438 u48 48),Z502,Z502⟩,⟨(R (R Z1435 u20 20) u60 60),Z6456,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u113 Z2512 113),Z7311,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3875⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6000,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1654 u92 92),Z6604,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u102 Z2779 102),(R (R (R Z7442 u16 16) u80 80) u92 92),(R u102 Z2779 102),(R u102 Z2779 102)⟩,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4378,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z6052,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1762,(R Z6652 u64 64),Z1762,Z1762⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z7463 u16 16) u80 80),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u84 Z179 84),Z4807,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1108,Z6200,Z1108,Z1108⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),(R Z6877 u64 64),(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,⟨Z3355,Z7559,Z3355,Z3355⟩⟩,⟨⟨Z356,(R Z5132 u14 14),Z356,Z356⟩,⟨(R u93 Z1287 93),Z6354,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R (R Z2268 u42 42) u48 48) u60 60),Z7085,(R (R (R Z2268 u42 42) u48 48) u60 60),(R (R (R Z2268 u42 42) u48 48) u60 60)⟩,Z3633⟩,⟨⟨Z541,(R (R Z5567 u42 42) u48 48),Z541,Z541⟩,⟨(R u93 Z1496 93),(R Z6500 u92 92),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2549 113),(R Z7391 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3996⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4451 u48 48),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z922 84),Z6090,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1823,(R Z6708 u64 64),Z1823,Z1823⟩,⟨(R u124 Z2988 124),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z250,Z4862,Z250,Z250⟩,⟨Z1148,Z6244,Z1148,Z1148⟩,⟨(R u103 (R u102 Z2058 102) 103),(R (R Z6937 u16 16) u80 80),(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨Z3417,Z7661,Z3417,Z3417⟩⟩,⟨⟨Z391,Z5223,Z391,Z391⟩,⟨Z1353,Z6392,Z1353,Z1353⟩,⟨(R u109 Z2323 109),(R (R Z7189 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3729⟩,⟨⟨Z560,(R (R Z5688 u42 42) u48 48),Z560,Z560⟩,⟨(R u93 Z1534 93),Z6544,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2586 49),(R (R (R Z7412 u16 16) u80 80) u92 92),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z4066⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4563 u42 42),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z979,(R Z6126 u92 92),Z979,Z979⟩,⟨Z1840,(R (R Z6780 u16 16) u80 80),Z1840,Z1840⟩,⟨(R u124 Z3086 124),Z7506,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z290,(R Z4961 u48 48),Z290,Z290⟩,⟨Z1193,(R Z6290 u64 64),Z1193,Z1193⟩,⟨Z2177,Z6956,Z2177,Z2177⟩,⟨Z3500,(R (R Z7729 u64 64) u92 92),Z3500,Z3500⟩⟩,⟨⟨Z459,(R Z5272 u48 48),Z459,Z459⟩,⟨Z1383,Z6426,Z1383,Z1383⟩,⟨(R (R Z2485 u80 80) u110 110),(R (R Z7294 u16 16) u80 80),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,Z3847⟩,⟨⟨(R Z588 u16 16),Z5974,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1591 93),Z6578,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2626,(R (R Z7430 u16 16) u80 80),Z2626,Z2626⟩,(R Z4152 u14 14)⟩⟩,⟨⟨⟨Z139,(R Z4758 u14 14),Z139,Z139⟩,⟨(R (R u84 Z1040 84) u92 92),Z6164,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1860,(R Z6831 u92 92),Z1860,Z1860⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R Z7530 u64 64),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨Z331,(R Z5016 u48 48),Z331,Z331⟩,⟨(R u56 Z1217 56),(R (R Z6322 u16 16) u80 80),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2219,(R (R Z7069 u16 16) u80 80),Z2219,Z2219⟩,⟨Z3581,Z7804,Z3581,Z3581⟩⟩,⟨⟨Z507,Z5454,Z507,Z507⟩,⟨(R u29 Z1468 29),Z6464,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2516 113),Z7316,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3882⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z6012,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6614,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 (R u56 Z2792 56) 63),(R (R Z7446 u16 16) u80 80),(R u63 (R u56 Z2792 56) 63),(R u63 (R u56 Z2792 56) 63)⟩,Z4215⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28706 ok28706)
