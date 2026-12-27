import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s25146 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819754099167117364) (lf 57349) (lf 57349)) (node (lf 25841409253391) (lf 7822284270745919422504) (lf 25841409253391) (lf 25841409253391)) (node (lf 14295916691) (lf 1130534364192292972) (lf 14295916691) (lf 14295916691)) (lf 1711436586065690684)) (node (node (lf 40134926016521) (lf 1008922871206674499) (lf 40134926016521) (lf 40134926016521)) (node (lf 4362526761) (lf 9297969756748374245422) (lf 4362526761) (lf 4362526761)) (node (lf 2056395) (lf 1044925283033186318) (lf 2056395) (lf 2056395)) (lf 3473695)) (node (node (lf 14295408787) (lf 864790088797028368) (lf 14295408787) (lf 14295408787)) (node (lf 12819292319) (lf 7822338321638029361206) (lf 12819292319) (lf 12819292319)) (node (lf 7315693637) (lf 1044943976341749798) (lf 7315693637) (lf 7315693637)) (lf 3162467)) (node (node (lf 88255274414891845003001860) (lf 7527055295275178770462) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128107132035209) (lf 127553751842828) (lf 128107132035209) (lf 128107132035209)) (lf 69826438291503) (lf 810737553727979550))) (node (node (node (lf 1335435) (lf 963870386754863158) (lf 1335435) (lf 1335435)) (node (lf 1433769) (lf 7895990184446622285868) (lf 1433769) (lf 1433769)) (node (lf 1098995421161226388) (lf 1044926382142177288) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 9445881521099733975230)) (node (node (lf 11476787339) (lf 1144052854756982908) (lf 11476787339) (lf 11476787339)) (node (lf 1548467) (lf 9371846805035894243374) (lf 1548467) (lf 1548467)) (node (lf 16980386013) (lf 134155989008398) (lf 16980386013) (lf 16980386013)) (lf 3359023)) (node (node (lf 14429905047) (lf 954868679756480528) (lf 14429905047) (lf 14429905047)) (node (lf 1630403) (lf 9298077853035035983936) (lf 1630403) (lf 1630403)) (node (lf 7449927719) (lf 1153030369411907652) (lf 7449927719) (lf 7449927719)) (lf 3408255)) (node (node (lf 88859811120682653817520134) (lf 9371765731446508404766) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928820162573) (lf 127553751924758) (lf 59928820162573) (lf 59928820162573)) (lf 17248919785) (lf 1135014319085289502))) (node (node (node (lf 11074084997) (lf 963875879145463872) (lf 11074084997) (lf 11074084997)) (node (lf 8929043885775664726162) (lf 9297978762848117375020) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108003719927611542) (lf 6051171644292049518604) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3219847)) (node (node (lf 112161729912964) (lf 810740295393411088) (lf 112161729912964) (lf 112161729912964)) (node (lf 4362575925) (lf 7527091336166825705524) (lf 4362575925) (lf 4362575925)) (node (lf 15101321431) (lf 7305658333195195957270) (lf 15101321431) (lf 15101321431)) (lf 3195205)) (node (node (lf 1269899) (lf 963886874261880848) (lf 1269899) (lf 1269899)) (node (lf 8412634141899923931268) (lf 9298113886230101524552) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241449) (lf 134155989467206) (lf 15638241449) (lf 15638241449)) (lf 98960543219728)) (node (node (lf 2751766537) (lf 9371864810638310735902) (lf 2751766537) (lf 2751766537)) (node (lf 8117504253868195217548) (lf 1130517868833275972) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139104664576181) (lf 1008898686447255592))) (node (node (node (lf 4764917767) (lf 1008916278633300040) (lf 4764917767) (lf 4764917767)) (node (lf 1499191) (lf 7896161321232462676012) (lf 1499191) (lf 1499191)) (node (lf 778315) (lf 1153029266142167052) (lf 778315) (lf 778315)) (lf 3375377)) (node (node (lf 44531361898505) (lf 954857684640038928) (lf 44531361898505) (lf 44531361898505)) (node (lf 1564735) (lf 9298077846437966217268) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 140753864146966) (lf 1925349) (lf 1925349)) (lf 3457359)) (node (node (lf 1581215) (lf 7527028273677414498334) (lf 1581215) (lf 1581215)) (node (lf 5436416071) (lf 698134917183275016) (lf 5436416071) (lf 5436416071)) (lf 139104127639757) (lf 116561319460880)) (node (node (lf 15772016811) (lf 9297933724652820332584) (lf 15772016811) (lf 15772016811)) (node (lf 5436448785) (lf 140754334302278) (lf 5436448785) (lf 5436448785)) (lf 140204310323383) (lf 1008900885470511148)))) (node (node (node (node (lf 548871) (lf 954870335466537012) (lf 548871) (lf 548871)) (node (lf 11142328850567594819598) (lf 7527172394363048755240) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1744981) (lf 17181925622) (lf 1744981) (lf 1744981)) (lf 9445872513900345131228)) (node (node (lf 9740205152083120300036) (lf 1144030862041055299) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 532533) (lf 7896026214343152943150) (lf 532533) (lf 532533)) (node (lf 6510321749) (lf 7674593210272011567118) (lf 6510321749) (lf 6510321749)) (lf 3195173)) (node (node (lf 954862087049461892) (lf 963869282075574288) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 17114325151) (lf 9298122883533751631926) (lf 17114325151) (lf 17114325151)) (node (lf 16443580645) (lf 1044949473899970598) (lf 16443580645) (lf 16443580645)) (lf 3482023)) (node (node (lf 125906229469349) (lf 9297942726354516951070) (lf 125906229469349) (lf 125906229469349)) (node (lf 1044949476249747592) (lf 747682759824424974) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 17114718439) (lf 864780749256523806))) (node (node (node (lf 7158066364012550996100) (lf 1135007172595253302) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1581229) (lf 7084360466799689891884) (lf 1581229) (lf 1581229)) (node (lf 5839052823) (lf 1044942874816839688) (lf 5839052823) (lf 5839052823)) (lf 141304359002337)) (node (node (lf 1155085) (lf 774706000279355408) (lf 1155085) (lf 1155085)) (node (lf 1564851) (lf 9371864819434403758126) (lf 1564851) (lf 1564851)) (node (lf 1135030266232471756) (lf 1044926382947483668) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3522863)) (node (node (lf 100615985488007) (lf 1144019866924613648) (lf 100615985488007) (lf 100615985488007)) (node (lf 97926090784102505085681668) (lf 9298113881832055013440) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257863) (lf 1153035866970128452) (lf 15638257863) (lf 15638257863)) (lf 89620801110032)) (node (node (lf 127005875314855) (lf 7896071241543333707806) (lf 127005875314855) (lf 127005875314855)) (node (lf 100344827939109294114947084) (lf 138004279885860) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1941713) (lf 774711505823563816))) (node (node (node (lf 13221601413) (lf 1008913531800387648) (lf 13221601413) (lf 13221601413)) (node (lf 3557072917) (lf 7896071249239915102252) (lf 3557072917) (lf 3557072917)) (node (lf 712789) (lf 1044916486805815308) (lf 712789) (lf 712789)) (lf 3318163)) (node (node (lf 3154255887) (lf 918826688060915728) (lf 3154255887) (lf 3154255887)) (node (lf 4094074925) (lf 7379562419573154644020) (lf 4094074925) (lf 4094074925)) (node (lf 14967038111) (lf 1107976777864888342) (lf 14967038111) (lf 14967038111)) (lf 3342661)) (node (node (lf 156136825651220) (lf 1008923970718318608) (lf 156136825651220) (lf 156136825651220)) (node (lf 5839069255) (lf 9371954905720602493000) (lf 5839069255) (lf 5839069255)) (node (lf 16040960235) (lf 1071984268622544976) (lf 16040960235) (lf 16040960235)) (lf 105564055535632)) (node (node (lf 15637749927) (lf 9298122870339612098590) (lf 15637749927) (lf 15637749927)) (node (lf 8707854109071898083468) (lf 138005219672132) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 139104664330421) (lf 1135014319756378152))) (node (node (node (lf 11208302727) (lf 1144024264971190339) (lf 11208302727) (lf 11208302727)) (node (lf 135801968418983) (lf 8265105209906579554348) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827037) (lf 8707800028486463782924) (lf 1827037) (lf 1827037)) (lf 3195157)) (node (node (lf 1225023080250851340) (lf 1144008871808172048) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 8523358271) (lf 8265105214304626065460) (lf 8523358271) (lf 8523358271)) (node (lf 1925351) (lf 1044943976207532068) (lf 1925351) (lf 1925351)) (lf 3277145)) (node (node (lf 15033958558) (lf 6420241643651337650206) (lf 15033958558) (lf 15033958558)) (node (lf 44535120437257) (lf 936833943771676680) (lf 44535120437257) (lf 44535120437257)) (lf 15906676941) (lf 123151745310736)) (node (node (lf 24741897609229) (lf 9371729708147047514152) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388905489) (lf 1130533262801600592) (lf 44535388905489) (lf 44535388905489)) (lf 1144050111280365750) (lf 1144008874291871788)))) (node (node (node (node (lf 1204357) (lf 1008905279020490804) (lf 1204357) (lf 1204357)) (node (lf 16040452263) (lf 8265105207707556298792) (lf 16040452263) (lf 16040452263)) (node (lf 134704470319301) (lf 6051171642093026263048) (lf 134704470319301) (lf 134704470319301)) (lf 9335178535360133824700)) (node (node (lf 13490004101) (lf 1135024762163740739) (lf 13490004101) (lf 13490004101)) (node (lf 499763) (lf 7822284274044454305838) (lf 499763) (lf 499763)) (node (lf 6241820749) (lf 1153012773601722382) (lf 6241820749) (lf 6241820749)) (lf 3162407)) (node (node (lf 10671546515) (lf 864791188308672528) (lf 10671546515) (lf 10671546515)) (node (lf 1581247) (lf 7822320312737077985344) (lf 1581247) (lf 1581247)) (node (lf 15906676933) (lf 134155989205030) (lf 15906676933) (lf 15906676933)) (lf 3375485)) (node (node (lf 8412526040113757855906) (lf 7527082316872943042590) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15772262603) (lf 127553751859214) (lf 15772262603) (lf 15772262603)) (lf 17248936173) (lf 900827138461597726))) (node (node (node (lf 4630585349) (lf 900825483422752832) (lf 4630585349) (lf 4630585349)) (node (lf 3691405331) (lf 7896017206044386557996) (lf 3691405331) (lf 3691405331)) (node (lf 135804116164759) (lf 1153030365385375752) (lf 135804116164759) (lf 135804116164759)) (lf 141304358772929)) (node (node (lf 5167751181) (lf 900806791724777488) (lf 5167751181) (lf 5167751181)) (node (lf 1466539) (lf 8265105211006091182126) (lf 1466539) (lf 1466539)) (node (lf 8523620447) (lf 1153030366190682132) (lf 8523620447) (lf 8523620447)) (lf 3522875)) (node (node (lf 7896026205551422750854) (lf 1008916274136809488) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 125907840344261) (lf 9371909865326282195008) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911015) (lf 140753059217476) (lf 16040911015) (lf 16040911015)) (lf 107213658325008)) (node (node (lf 8486322024707362447522) (lf 7822320294045380313118) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 112713566560397) (lf 1130512369261789222) (lf 112713566560397) (lf 112713566560397)) (lf 2105553) (lf 810740302842593320))) (node (node (node (lf 1105927) (lf 1144019869408149568) (lf 1105927) (lf 1105927)) (node (lf 134702859460757) (lf 7527172396562072010796) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510256201) (lf 8781388846397831544844) (lf 6510256201) (lf 6510256201)) (lf 3514795)) (node (node (lf 783713206178758790) (lf 1134999473395925008) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8389107757) (lf 8265006135112823734324) (lf 8389107757) (lf 8389107757)) (node (lf 15101321425) (lf 1153029266813255702) (lf 15101321425) (lf 15101321425)) (lf 3293511)) (node (node (lf 1288063580368977934) (lf 1144037459110920208) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1035945575462789314) (lf 9371909871923351961676) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 9224444023324234301610) (lf 1153052360450097232) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 109955995164688)) (node (node (lf 128104447385737) (lf 9372080983420424912926) (lf 128104447385737) (lf 128104447385737)) (node (lf 7449665551) (lf 936857584546742342) (lf 7449665551) (lf 7449665551)) (lf 1135041812513849524) (lf 878297596391964716))) (node (node (node (lf 13355835527) (lf 1008918477656555596) (lf 13355835527) (lf 13355835527)) (node (lf 1107989974220161190) (lf 9371954890327439704108) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810587) (lf 140753058758668) (lf 1810587) (lf 1810587)) (lf 3277079)) (node (node (lf 14161191059) (lf 900815587817930768) (lf 14161191059) (lf 14161191059)) (node (lf 4228243487) (lf 9371954894725486215220) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 134155989188644) (lf 1990891) (lf 1990891)) (lf 3490139)) (node (node (lf 417827) (lf 7527046288075924013086) (lf 417827) (lf 417827)) (node (lf 128106595147973) (lf 138005219180552) (lf 128106595147973) (lf 128106595147973)) (lf 15906480301) (lf 138551552344080)) (node (node (lf 11068532865973856059404) (lf 8264952085320225423400) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14027432137) (lf 129757942603884) (lf 14027432137) (lf 14027432137)) (lf 9372058511608756486326) (lf 864786796906020910)))) (node (node (node (node (lf 1204359) (lf 1144013272338382900) (lf 1204359) (lf 1204359)) (node (lf 11745468585) (lf 7084333445201925619756) (lf 11745468585) (lf 11745468585)) (node (lf 134704470204565) (lf 7305586267904576503816) (lf 134704470204565) (lf 134704470204565)) (lf 14093884496544365527102)) (node (node (lf 1006739467) (lf 1135030259721961539) (lf 1006739467) (lf 1006739467)) (node (lf 1007679) (lf 9371810776238875213870) (lf 1007679) (lf 1007679)) (node (lf 761933) (lf 1044943974731137038) (lf 761933) (lf 761933)) (lf 3375405)) (node (node (lf 12282224791) (lf 1008906378532012048) (lf 12282224791) (lf 12282224791)) (node (lf 581699) (lf 9371846814931498893376) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 7674737355146901635140) (lf 15369543845) (lf 15369543845)) (lf 3506557)) (node (node (lf 1368103) (lf 7084369466302363254814) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 140754333843470) (lf 1679437) (lf 1679437)) (lf 1958121) (lf 963857187447791646))) (node (node (node (lf 2483200005) (lf 954868685058244672) (lf 2483200005) (lf 2483200005)) (node (lf 16308936883) (lf 7379517379178834346028) (lf 16308936883) (lf 16308936883)) (node (lf 135804116066455) (lf 1062977064535949320) (lf 135804116066455) (lf 135804116066455)) (lf 17248821441)) (node (node (lf 112159649513604) (lf 1008893184392282128) (lf 112159649513604) (lf 112159649513604)) (node (lf 2056363) (lf 9371954891426951331886) (lf 2056363) (lf 2056363)) (node (lf 6376054815) (lf 135255500685332) (lf 6376054815) (lf 6376054815)) (lf 3473729)) (node (node (lf 1220745) (lf 963882476215304208) (lf 1220745) (lf 1220745)) (node (lf 125908377247941) (lf 7822338331533634011208) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870068535266164902) (lf 8707800060372300988486) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 95668450738192)) (node (node (lf 1384489) (lf 7822338308443889827870) (lf 1384489) (lf 1384489)) (node (lf 130306960629957) (lf 140754334040102) (lf 130306960629957) (lf 130306960629957)) (lf 16577880275) (lf 900812295390167080))) (node (node (node (lf 4764803079) (lf 918844288233209928) (lf 4764803079) (lf 4764803079)) (node (lf 1098981675319574676) (lf 7896125292435443646508) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1549291054145634376) (lf 7674593209172499939340) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 3211529)) (node (node (lf 95668115988614) (lf 819749693805658128) (lf 95668115988614) (lf 95668115988614)) (node (lf 12685058221) (lf 7896107282434980642868) (lf 12685058221) (lf 12685058221)) (node (lf 17248821457) (lf 1044949472826228758) (lf 17248821457) (lf 17248821457)) (lf 3457357)) (node (node (lf 10671546511) (lf 6641584558137745408030) (lf 10671546511) (lf 10671546511)) (node (lf 1035945575395639430) (lf 9371954912317672259668) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429720636300764741676) (lf 134156392398958) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 112155286855696)) (node (node (lf 11745468587) (lf 7527046293573482151976) (lf 11745468587) (lf 11745468587)) (node (lf 12322920488879407022094) (lf 1130533262130511942) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 140204310421719) (lf 878307491996762156))) (node (node (node (lf 7305658333200028598407) (lf 1135019264605519939) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9076653868811560468630) (lf 7527082325669036064814) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826971) (lf 7305586271203111387150) (lf 1826971) (lf 1826971)) (lf 3490077)) (node (node (lf 5704425477) (lf 1008901980485435408) (lf 5704425477) (lf 5704425477)) (node (lf 12953575599) (lf 8265006136212335362102) (lf 12953575599) (lf 12953575599)) (node (lf 1990819) (lf 7305793449980110340134) (lf 1990819) (lf 1990819)) (lf 3408225)) (node (node (lf 1466531) (lf 9297933719155262193694) (lf 1466531) (lf 1466531)) (node (lf 128106595147913) (lf 1130511268005314572) (lf 128106595147913) (lf 128106595147913)) (lf 9298226494919463764140) (lf 878296495940796446)) (node (node (lf 15906218149) (lf 7822239234749645635624) (lf 15906218149) (lf 15906218149)) (node (lf 1728595) (lf 16846323944) (lf 1728595) (lf 1728595)) (lf 2089211) (lf 1008901984982138926))))) (node (node (node (node (node (lf 155653) (lf 864790095440904244) (lf 155653) (lf 155653)) (node (lf 61026049777679) (lf 8265006128515753967656) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309215443) (lf 140754334613612) (lf 16309215443) (lf 16309215443)) (lf 1711436586065559612)) (node (node (lf 79791760605864921497911300) (lf 1008922877850550356) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 532535) (lf 9371756733043346669614) (lf 532535) (lf 532535)) (node (lf 1663131) (lf 1153011674090078222) (lf 1663131) (lf 1663131)) (lf 3490079)) (node (node (lf 12147925125) (lf 900818886352863248) (lf 12147925125) (lf 12147925125)) (node (lf 17114325175) (lf 8265060179407863906358) (lf 17114325175) (lf 17114325175)) (node (lf 7315693605) (lf 1098987171870195750) (lf 7315693605) (lf 7315693605)) (lf 3309923)) (node (node (lf 88255274414894044026257412) (lf 7822203200455068467230) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1044949476249747652) (lf 138004279689228) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 8523735087) (lf 810734798842003486))) (node (node (node (lf 1597579) (lf 963870381587324982) (lf 1597579) (lf 1597579)) (node (lf 1581231) (lf 8264925065921484406828) (lf 1581231) (lf 1581231)) (node (lf 1098999269653250196) (lf 1153012773199069192) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 9445881521099197104318)) (node (node (lf 13624270987) (lf 1144052852273938499) (lf 13624270987) (lf 13624270987)) (node (lf 1548459) (lf 7822338317239982850094) (lf 1548459) (lf 1548459)) (node (lf 14832804045) (lf 140753058775054) (lf 14832804045) (lf 14832804045)) (lf 3408175)) (node (node (lf 100615985488019) (lf 963875879145439248) (lf 100615985488019) (lf 100615985488019)) (node (lf 1663171) (lf 9371864829330008408128) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 1044949475913236548) (lf 6912794663) (lf 6912794663)) (lf 3473791)) (node (node (lf 100617059377319) (lf 7379562407478526738462) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928551661581) (lf 138004279771158) (lf 59928551661581) (lf 59928551661581)) (lf 15906709713) (lf 1144003926154002462))) (node (node (node (lf 13221568645) (lf 963877535526600768) (lf 13221568645) (lf 13221568645)) (node (lf 1482805) (lf 7379562415175108132908) (lf 1482805) (lf 1482805)) (node (lf 1108007568553853078) (lf 6124958620587021942796) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3260675)) (node (node (lf 1171471) (lf 819747494782369808) (lf 1171471) (lf 1171471)) (node (lf 4362575917) (lf 8264961099116549947444) (lf 4362575917) (lf 4362575917)) (node (lf 17114603743) (lf 7674593214670058078230) (lf 17114603743) (lf 17114603743)) (lf 3227973)) (node (node (lf 6241296397) (lf 1008922871206674448) (lf 6241296397) (lf 6241296397)) (node (lf 8412670170696942895236) (lf 9371900862525073948744) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638012073) (lf 140753059233862) (lf 15638012073) (lf 15638012073)) (lf 107214463729680)) (node (node (lf 11342766245) (lf 8265096195010743402526) (lf 11342766245) (lf 11342766245)) (node (lf 8707800064226900869260) (lf 127556503429188) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 134706483601589) (lf 1008898681950724136))) (node (node (node (lf 4765048839) (lf 1008916280780783688) (lf 4765048839) (lf 4765048839)) (node (lf 3691405351) (lf 8265096202707324796972) (lf 3691405351) (lf 3691405351)) (node (lf 1007711) (lf 1044943974596919308) (lf 1007711) (lf 1007711)) (lf 3408145)) (node (node (lf 44531361882121) (lf 963864884028997648) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362592311) (lf 9371864822732938641460) (lf 4362592311) (lf 4362592311)) (node (lf 1990885) (lf 1044926384021225508) (lf 1990885) (lf 1990885)) (lf 3539279)) (node (node (lf 1843359) (lf 7895963155152276619294) (lf 1843359) (lf 1843359)) (node (lf 44535120453641) (lf 698136016694919176) (lf 44535120453641) (lf 44535120453641)) (lf 139104127639725) (lf 117653516083216)) (node (node (lf 15771984011) (lf 6715398561528040243240) (lf 15771984011) (lf 15771984011)) (node (lf 6510223433) (lf 127557308735568) (lf 6510223433) (lf 6510223433)) (lf 140204310192311) (lf 1008900880973979692)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963869287243235380) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452199) (lf 8265042157312772997160) (lf 11745452199) (lf 11745452199)) (node (lf 5704933445) (lf 5239505895649074839560) (lf 5704933445) (lf 5704933445)) (lf 9445872513900345131196)) (node (node (lf 11342520455) (lf 1008923970718318659) (lf 11342520455) (lf 11342520455)) (node (lf 434217) (lf 8264961095818015064110) (lf 434217) (lf 434217)) (node (lf 6510321741) (lf 1044926382544830478) (lf 6510321741) (lf 6510321741)) (lf 3227941)) (node (node (lf 1237015) (lf 1008905279020367888) (lf 1237015) (lf 1237015)) (node (lf 9371810785588483047582) (lf 9298167919530025418806) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15638241477) (lf 1107999868683157542) (lf 15638241477) (lf 15638241477)) (lf 3252619)) (node (node (lf 99517413499013) (lf 9371729702649489375262) (lf 99517413499013) (lf 99517413499013)) (node (lf 1044949476249731208) (lf 1130494775464869902) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 16040911023) (lf 864777994370547742))) (node (node (node (lf 1089541) (lf 1135014320695902262) (lf 1089541) (lf 1089541)) (node (lf 1581225) (lf 7379508371979579588652) (lf 1581225) (lf 1581225)) (node (lf 12617996332616565440534) (lf 1153029265873731592) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 141304359002305)) (node (node (lf 3020038157) (lf 783713199668314128) (lf 3020038157) (lf 3020038157)) (node (lf 1564843) (lf 7896161322331974303790) (lf 1564843) (lf 1564843)) (node (lf 1826911) (lf 1044942875622146068) (lf 1826911) (lf 1826911)) (lf 3359035)) (node (node (lf 118208171532423) (lf 918844280247222288) (lf 118208171532423) (lf 118208171532423)) (node (lf 97926681079912863791333380) (lf 9371900858127027437632) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257831) (lf 1062977068562481220) (lf 15638257831) (lf 15638257831)) (lf 86865915133968)) (node (node (lf 100617059360903) (lf 9298023791147809767454) (lf 100617059360903) (lf 100617059360903)) (node (lf 100344827939107644646129676) (lf 140748495478820) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 17248886993) (lf 878296496611885096))) (node (node (node (lf 11074183301) (lf 1135012670153392192) (lf 11074183301) (lf 11074183301)) (node (lf 99517816152213) (lf 8265006130714777223212) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510272585) (lf 1098959682334261260) (lf 6510272585) (lf 6510272585)) (lf 3350935)) (node (node (lf 3154370575) (lf 954855485616750608) (lf 3154370575) (lf 3154370575)) (node (lf 499765) (lf 7527136372163099492404) (lf 499765) (lf 499765)) (node (lf 17114587295) (lf 1153012774138593302) (lf 17114587295) (lf 17114587295)) (lf 3162439)) (node (node (lf 156136825651212) (lf 1135024762163740688) (lf 156136825651212) (lf 156136825651212)) (node (lf 98531217821732469624815622) (lf 9372081006510169096264) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726091) (lf 134155989549136) (lf 15906726091) (lf 15906726091)) (lf 105557613084688)) (node (node (lf 128104447402121) (lf 9371909846634584522782) (lf 128104447402121) (lf 128104447402121)) (node (lf 7449747531) (lf 140750642962500) (lf 7449747531) (lf 7449747531)) (lf 134705544077493) (lf 1144006675268616232))) (node (node (node (lf 13355786375) (lf 954875276826345539) (lf 13355786375) (lf 13355786375)) (node (lf 135802505322663) (lf 9298122878036193493036) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810643) (lf 1153035863212032012) (lf 1810643) (lf 1810643)) (lf 3277077)) (node (node (lf 1225023080250851336) (lf 810743593928343568) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 4228309039) (lf 9298122882434240004148) (lf 4228309039) (lf 4228309039)) (node (lf 1990887) (lf 1044949473765752868) (lf 1990887) (lf 1990887)) (lf 3359067)) (node (node (lf 303139) (lf 6641602572536254922782) (lf 303139) (lf 303139)) (node (lf 4899512329) (lf 127553751810056) (lf 4899512329) (lf 4899512329)) (lf 15906676909) (lf 123158389325840)) (node (node (lf 59926403915789) (lf 6715425583125804515368) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750395921) (lf 1130534362313244752) (lf 53331750395921) (lf 53331750395921)) (lf 1144050111280234678) (lf 1144008871808360492)))) (node (node (node (node (lf 1335429) (lf 1008913530995081268) (lf 1335429) (lf 1335429)) (node (lf 12819226767) (lf 9298167911833444024360) (lf 12819226767) (lf 12819226767)) (node (lf 117112149942421) (lf 6124958618387998687240) (lf 117112149942421) (lf 117112149942421)) (lf 2089087)) (node (node (lf 13490266249) (lf 1135024766928781398) (lf 13490266249) (lf 13490266249)) (node (lf 499755) (lf 7896071250339426730030) (lf 499755) (lf 499755)) (node (lf 8389369941) (lf 7305793436785970806798) (lf 8389369941) (lf 8389369941)) (lf 3260711)) (node (node (lf 12282159251) (lf 900819985864507408) (lf 12282159251) (lf 12282159251)) (node (lf 1581245) (lf 7896107289032050409536) (lf 1581245) (lf 1581245)) (node (lf 15906676901) (lf 135255500832806) (lf 15906676901) (lf 15906676901)) (lf 3391869)) (node (node (lf 8412490009117514285188) (lf 7822230222052832739358) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13758980235) (lf 138004279705614) (lf 13758980235) (lf 13758980235)) (lf 1958125) (lf 918821190502998046))) (node (node (node (lf 1409392645) (lf 918839888039215168) (lf 1409392645) (lf 1409392645)) (node (lf 7717969971) (lf 8264952087519248678956) (lf 7717969971) (lf 7717969971)) (node (lf 135804653068487) (lf 1044949471886704648) (lf 135804653068487) (lf 135804653068487)) (lf 17249050849)) (node (node (lf 112711552835723) (lf 918821190502694928) (lf 112711552835723) (lf 112711552835723)) (node (lf 1466523) (lf 9298122879135705120814) (lf 1466523) (lf 1466523)) (node (lf 6510338079) (lf 1044949472692011028) (lf 6510338079) (lf 6510338079)) (lf 3350935)) (node (node (lf 1237141) (lf 1135017065582231568) (lf 1237141) (lf 1237141)) (node (lf 112713432342661) (lf 9298167925027583557696) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577781959) (lf 1099009164116344900) (lf 16577781959) (lf 16577781959)) (lf 94568939094032)) (node (node (lf 8486285992611741450374) (lf 8265042151815214858270) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 121510062301381) (lf 127554490163238) (lf 121510062301381) (lf 121510062301381)) (lf 1153052362330144976) (lf 819747502097350696))) (node (node (node (lf 1006706695) (lf 1144019866924638272) (lf 1006706695) (lf 1006706695)) (node (lf 134702322458773) (lf 8265042159511796252716) (lf 134702322458773) (lf 134702322458773)) (node (lf 794709) (lf 1098968478427414540) (lf 794709) (lf 794709)) (lf 3547567)) (node (node (lf 86871016292486) (lf 1144006672784883728) (lf 86871016292486) (lf 86871016292486)) (node (lf 1024061) (lf 9298023803242437673012) (lf 1024061) (lf 1024061)) (node (lf 17248821471) (lf 7674737329858134196246) (lf 17248821471) (lf 17248821471)) (lf 3342663)) (node (node (lf 1288081172555022350) (lf 1144052852273938448) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 963880284776317062) (lf 9298167931624653324364) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1941613) (lf 140753864622160) (lf 1941613) (lf 1941613)) (lf 109964249595920)) (node (node (lf 15637749897) (lf 6715389554328785485864) (lf 15637749897) (lf 15637749897)) (node (lf 12322920488879407054918) (lf 1130517868967493702) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 1103514964915290292) (lf 810742501865848876))) (node (node (node (lf 11208417415) (lf 1008918473160097859) (lf 11208417415) (lf 11208417415)) (node (lf 1107989974220161174) (lf 9372080991117006307372) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827027) (lf 140753864065036) (lf 1827027) (lf 1827027)) (lf 3375389)) (node (node (lf 7748434236364146507923) (lf 918829986595848208) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8523341871) (lf 7379562420672666271798) (lf 8523341871) (lf 8523341871)) (node (lf 1925315) (lf 140753058955300) (lf 1925315) (lf 1925315)) (lf 3539291)) (node (node (lf 1351843) (lf 7822194193255813709854) (lf 1351843) (lf 1351843)) (node (lf 110514274869385) (lf 140754333794312) (lf 110514274869385) (lf 110514274869385)) (lf 139104127590605) (lf 139648916504592)) (node (node (lf 11611234469) (lf 7084369471799921393704) (lf 11611234469) (lf 11611234469)) (node (lf 15101206733) (lf 138004548878444) (lf 15101206733) (lf 15101206733)) (lf 1024123) (lf 878307492130979886)))) (node (node (node (node (lf 1335431) (lf 1144013269854871604) (lf 1335431) (lf 1335431)) (node (lf 12953444525) (lf 7379481350381815316524) (lf 12953444525) (lf 12953444525)) (node (lf 1098999269653364932) (lf 1044925282630533128) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 141304358953199)) (node (node (lf 9814001136676590682123) (lf 1135030264486920288) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 417835) (lf 7527172397661583638574) (lf 417835) (lf 417835)) (node (lf 1024093) (lf 1107994369514323982) (lf 1024093) (lf 1024093)) (lf 3391789)) (node (node (lf 14429708439) (lf 1135007169977434128) (lf 14429708439) (lf 14429708439)) (node (lf 614467) (lf 7822338327135587500096) (lf 614467) (lf 614467)) (node (lf 9003074085041038983332) (lf 1044943978355015748) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3539325)) (node (node (lf 30239724216359) (lf 7379517371482252951582) (lf 30239724216359) (lf 30239724216359)) (node (lf 42336231399437) (lf 127553751908372) (lf 42336231399437) (lf 42336231399437)) (lf 17248936145) (lf 1008893184392585246))) (node (node (node (lf 4630683653) (lf 954868679756505152) (lf 4630683653) (lf 4630683653)) (node (lf 12282388627) (lf 7527091331768779194412) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568553951430) (lf 134155988959240) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1157564759124213952)) (node (node (lf 918828891447050372) (lf 1134993975837704208) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 2056347) (lf 9372080992216517935150) (lf 2056347) (lf 2056347)) (node (lf 1040479) (lf 140753058824212) (lf 1040479) (lf 1040479)) (lf 3506497)) (node (node (lf 10067542152) (lf 1008918473160097808) (lf 10067542152) (lf 10067542152)) (node (lf 117111747289221) (lf 8265060189303468556360) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257865) (lf 1098992671575900230) (lf 15638257865) (lf 15638257865)) (lf 95662008287248)) (node (node (lf 2751782949) (lf 7896125284738862252062) (lf 2751782949) (lf 2751782949)) (node (lf 121509793800333) (lf 891820488761327684) (lf 121509793800333) (lf 121509793800333)) (lf 16577880243) (lf 918826693899681832))) (node (node (node (lf 1543626759) (lf 954873083104755784) (lf 1543626759) (lf 1543626759)) (node (lf 1098977826827436180) (lf 8265060173910305767468) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 778333) (lf 8781397853597086302220) (lf 778333) (lf 778333)) (lf 3293449)) (node (node (lf 783713206178758790) (lf 864785690750451728) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16980091061) (lf 8265042163909842763828) (lf 16980091061) (lf 16980091061)) (node (lf 1153045214564942032) (lf 1062977065475473430) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3539277)) (node (node (lf 12819095695) (lf 6715371534432717832222) (lf 12819095695) (lf 12819095695)) (node (lf 1646665) (lf 9298167937122211463254) (lf 1646665) (lf 1646665)) (node (lf 16980484331) (lf 16510779624) (lf 16980484331) (lf 16980484331)) (lf 112163272884240)) (node (node (lf 11611234443) (lf 7822194198753371848744) (lf 11611234443) (lf 11611234443)) (node (lf 1712209) (lf 1130534361642156102) (lf 1712209) (lf 1712209)) (lf 140204310421687) (lf 900827139401121836))) (node (node (node (lf 1122313) (lf 1144026463994478659) (lf 1122313) (lf 1122313)) (node (lf 4362526773) (lf 7822230230848925761582) (lf 4362526773) (lf 4362526773)) (node (lf 1728715) (lf 7674521152677973508110) (lf 1728715) (lf 1728715)) (lf 3522845)) (node (node (lf 5704687637) (lf 1135002771930857488) (lf 5704687637) (lf 5704687637)) (node (lf 12953575583) (lf 9298023804341949300790) (lf 12953575583) (lf 12953575583)) (node (lf 1597603) (lf 1044942876830105638) (lf 1597603) (lf 1597603)) (lf 3490145)) (node (node (lf 1351717) (lf 9371720695450234617886) (lf 1351717) (lf 1351717)) (node (lf 128107132035269) (lf 1130512367516958732) (lf 128107132035269) (lf 128107132035269)) (lf 1957999) (lf 783715955963707422)) (node (node (lf 130303739076749) (lf 8264961092519480180776) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167571) (lf 16846340328) (lf 5839167571) (lf 5839167571)) (lf 2056435) (lf 1008913530592428078))))) (node (node (node (node (node (lf 155655) (lf 918833290969448500) (lf 155655) (lf 155655)) (node (lf 11142112669538808283150) (lf 9298023796645367906344) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14430134419) (lf 140754334629998) (lf 14430134419) (lf 14430134419)) (lf 14020088513050138345532)) (node (node (lf 9740205152082650513412) (lf 1135023662652096579) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 450601) (lf 7084369475098456277038) (lf 450601) (lf 450601)) (node (lf 9224371956932425629850) (lf 7231871352502177021966) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3522847)) (node (node (lf 14295408773) (lf 918833285130780688) (lf 14295408773) (lf 14295408773)) (node (lf 12819226783) (lf 9371864823832450269238) (lf 12819226783) (lf 12819226783)) (node (lf 6778560549) (lf 1107994371124936742) (lf 6778560549) (lf 6778560549)) (lf 3244397)) (node (node (lf 99517413531813) (lf 7895990176750040891422) (lf 99517413531813) (lf 99517413531813)) (node (lf 936859236700815496) (lf 140747891376140) (lf 936859236700815496) (lf 936859236700815496)) (lf 17114718443) (lf 819744752982736926))) (node (node (node (lf 1335443) (lf 1008906383028650038) (lf 1335443) (lf 1335443)) (node (lf 12953428137) (lf 9297942734051098345516) (lf 12953428137) (lf 12953428137)) (node (lf 1761367) (lf 7305793433487435923464) (lf 1761367) (lf 1761367)) (lf 9408965512754617893054)) (node (node (lf 13624500363) (lf 1144052856904466556) (lf 13624500363) (lf 13624500363)) (node (lf 1548443) (lf 7896125293534955274286) (lf 1548443) (lf 1548443)) (node (lf 16980353237) (lf 140753864081422) (lf 16980353237) (lf 16980353237)) (lf 3457327)) (node (node (lf 118208171532435) (lf 1008911876090232848) (lf 118208171532435) (lf 118208171532435)) (node (lf 1728707) (lf 7896161332227578953792) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 8707800059272789360708) (lf 16040927463) (lf 16040927463)) (lf 3506559)) (node (node (lf 127005338443943) (lf 7527136360068471586846) (lf 127005338443943) (lf 127005338443943)) (node (lf 100344827939109294114947140) (lf 138005219295254) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1941737) (lf 1144001175226966046))) (node (node (node (lf 10000375941) (lf 1008911880586788928) (lf 10000375941) (lf 10000375941)) (node (lf 3557187621) (lf 7527136367765052981292) (lf 3557187621) (lf 3557187621)) (node (lf 9076798001593970114710) (lf 7674485122781442850828) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3285391)) (node (node (lf 25840603766799) (lf 864783491727163408) (lf 25840603766799) (lf 25840603766799)) (node (lf 532541) (lf 9297978767246163886132) (lf 532541) (lf 532541)) (node (lf 15101321375) (lf 1044926383081701398) (lf 15101321375) (lf 15101321375)) (lf 3260741)) (node (node (lf 156134677839884) (lf 1135023662652096528) (lf 156134677839884) (lf 156134677839884)) (node (lf 8412670172895966150788) (lf 9371909869724328706120) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1049465172316979368) (lf 140753864540230) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 100066497314832)) (node (node (lf 92919941079177) (lf 9298113863140357341214) (lf 92919941079177) (lf 92919941079177)) (node (lf 8707854109071898132620) (lf 138004280148036) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104664461525) (lf 1008913530189774888))) (node (node (node (lf 9597689991) (lf 1135017065582231619) (lf 9597689991) (lf 9597689991)) (node (lf 3691307031) (lf 9298113870836938735660) (lf 3691307031) (lf 3691307031)) (node (lf 680011) (lf 1107994369380106252) (lf 680011) (lf 680011)) (lf 3457297)) (node (node (lf 1224988445433233416) (lf 1008900880973791248) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 4362592303) (lf 8265096207105371308084) (lf 4362592303) (lf 4362592303)) (node (lf 1876163) (lf 1153012775078117412) (lf 1876163) (lf 1876163)) (lf 3359063)) (node (node (lf 15101075615) (lf 8264898036627138740254) (lf 15101075615) (lf 15101075615)) (node (lf 4899528713) (lf 1130511267736879112) (lf 4899528713) (lf 4899528713)) (lf 130307900154029) (lf 117660831105040)) (node (node (lf 8633859947400709554314) (lf 7379481348182792060968) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436416017) (lf 138004280246352) (lf 5436416017) (lf 5436416017)) (lf 135805189939383) (lf 1008913530458210348)))) (node (node (node (node (lf 1106053) (lf 963877534721294388) (lf 1106053) (lf 1106053)) (node (lf 12819226791) (lf 8265060171711282511912) (lf 12819226791) (lf 12819226791)) (node (lf 46734814781461) (lf 7674476113383164837896) (lf 46734814781461) (lf 46734814781461)) (lf 9445872513900345000124)) (node (node (lf 13490004103) (lf 1008923977362178134) (lf 13490004103) (lf 13490004103)) (node (lf 532521) (lf 7379562416274619760686) (lf 532521) (lf 532521)) (node (lf 8389402717) (lf 1098969578073276430) (lf 8389402717) (lf 8389402717)) (lf 3309861)) (node (node (lf 47832447049751) (lf 1135006070465789968) (lf 47832447049751) (lf 47832447049751)) (node (lf 1581121) (lf 9371954895824997842998) (lf 1581121) (lf 1581121)) (node (lf 15638241445) (lf 1153035864956862502) (lf 15638241445) (lf 15638241445)) (lf 3187075)) (node (node (lf 125906229502117) (lf 7084360459103108497438) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663051) (lf 1130512367651176462) (lf 1663051) (lf 1663051)) (lf 17114718383) (lf 878307491057238046))) (node (node (node (lf 872488965) (lf 1144014371850010678) (lf 872488965) (lf 872488965)) (node (lf 105564794618024) (lf 7527082324569524437036) (lf 105564794618024) (lf 105564794618024)) (node (lf 135804116164807) (lf 7674737322161552801800) (lf 135804116164807) (lf 135804116164807)) (lf 17249067233)) (node (node (lf 5167521805) (lf 810734797835190288) (lf 5167521805) (lf 5167521805)) (node (lf 1564827) (lf 8265096203806836424750) (lf 1564827) (lf 1564827)) (node (lf 6510338135) (lf 1153029266679037972) (lf 6510338135) (lf 6510338135)) (lf 3391803)) (node (node (lf 118209782210711) (lf 954873077803057168) (lf 118209782210711) (lf 118209782210711)) (node (lf 97926681115941660810297348) (lf 8265105220901695832128) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577847527) (lf 134155989450820) (lf 16577847527) (lf 16577847527)) (lf 107212987154448)) (node (node (lf 127005875364007) (lf 9371810767442782191646) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724082885) (lf 140754334023716) (lf 114912724082885) (lf 114912724082885)) (lf 2105577) (lf 783718705078321192))) (node (node (node (lf 13221666949) (lf 1135012667535679552) (lf 13221666949) (lf 13221666949)) (node (lf 134702322573477) (lf 9298023798844391161900) (lf 134702322573477) (lf 134702322573477)) (node (lf 794711) (lf 7305649320498383061004) (lf 794711) (lf 794711)) (lf 3416479)) (node (node (lf 96217938911371) (lf 963862685005709328) (lf 96217938911371) (lf 96217938911371)) (node (lf 8389107765) (lf 7822284277342989189172) (lf 8389107765) (lf 8389107765)) (node (lf 1843297) (lf 7305793441184017317910) (lf 1843297) (lf 1843297)) (lf 3211591)) (node (node (lf 1279072875734794252) (lf 1144031961552699408) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 127008023060679) (lf 8265096220299510841420) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943819) (lf 140753059315792) (lf 16040943819) (lf 16040943819)) (lf 107215269134352)) (node (node (lf 11342749833) (lf 9298167906335885885470) (lf 11342749833) (lf 11342749833)) (node (lf 7449747527) (lf 140750642700356) (lf 7449747527) (lf 7449747527)) (lf 1135041812513980628) (lf 1144021519011135528))) (node (node (node (lf 10134610055) (lf 954875284275494988) (lf 10134610055) (lf 10134610055)) (node (lf 135801968320663) (lf 9371909854331165917228) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810635) (lf 1071984264059142156) (lf 1810635) (lf 1810635)) (lf 3293461)) (node (node (lf 1225023080250834952) (lf 819750793317302288) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 4228309023) (lf 9371909858729212428340) (lf 4228309023) (lf 4228309023)) (node (lf 1892547) (lf 1153035864822644772) (lf 1892547) (lf 1892547)) (lf 3391835)) (node (node (lf 319523) (lf 7084324430306089467934) (lf 319523) (lf 319523)) (node (lf 5436416009) (lf 138004279656456) (lf 5436416009) (lf 5436416009)) (lf 16980484301) (lf 138549404860432)) (node (node (lf 11068316684945203691532) (lf 7084360464600666636328) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 53331750363153) (lf 138005219770448) (lf 53331750363153) (lf 53331750363153)) (lf 1112522164304265398) (lf 1144021519279570988)))) (node (node (node (node (lf 1597573) (lf 1135006073083625524) (lf 1597573) (lf 1597573)) (node (lf 96218744414351) (lf 9371954888128416448552) (lf 96218744414351) (lf 96218744414351)) (node (lf 134705007206597) (lf 1044913188002447368) (lf 134705007206597) (lf 134705007206597)) (lf 1720444884832075838)) (node (node (lf 900812293645844612) (lf 1144031961552699459) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1007677) (lf 8265006131814288850990) (lf 1007677) (lf 1007677)) (node (lf 761941) (lf 1044942875219492878) (lf 761941) (lf 761941)) (lf 3309863)) (node (node (lf 14429642899) (lf 918834384642424848) (lf 14429642899) (lf 14429642899)) (node (lf 2105537) (lf 8265042170506912530496) (lf 2105537) (lf 2105537)) (node (lf 16443547845) (lf 140753058971686) (lf 16443547845) (lf 16443547845)) (lf 3416479)) (node (node (lf 8412526037914533249156) (lf 7896017198347805163550) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15772246155) (lf 1062934733740933134) (lf 15772246155) (lf 15772246155)) (lf 17248936169) (lf 918841536971112478))) (node (node (node (lf 2483134469) (lf 918839882200670272) (lf 2483134469) (lf 2483134469)) (node (lf 12282405043) (lf 9297969755648862617644) (lf 12282405043) (lf 12282405043)) (node (lf 122609976533143) (lf 8707800026287440527368) (lf 122609976533143) (lf 122609976533143)) (lf 17249050817)) (node (node (lf 112711552835717) (lf 954849988058529808) (lf 112711552835717) (lf 112711552835717)) (node (lf 2056371) (lf 9371909855430677545006) (lf 2056371) (lf 2056371)) (node (lf 778327) (lf 1062977065341255700) (lf 778327) (lf 778327)) (lf 3375425)) (node (node (lf 10134659209) (lf 1144024264971190288) (lf 10134659209) (lf 10134659209)) (node (lf 125908377215173) (lf 9371954901322555981888) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577781927) (lf 140753864523844) (lf 16577781927) (lf 16577781927)) (lf 94562496643088)) (node (node (lf 8486322021408760414342) (lf 9298059819944828796958) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130306155323589) (lf 138004279902246) (lf 130306155323589) (lf 130306155323589)) (lf 16577896691) (lf 864783491727163427))) (node (node (node (lf 1543577607) (lf 1144021520621748288) (lf 1543577607) (lf 1543577607)) (node (lf 846776247694688404) (lf 9298059827641410191404) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 696393) (lf 1153011673955860492) (lf 696393) (lf 696393)) (lf 3383707)) (node (node (lf 95667109314694) (lf 783720896249823248) (lf 95667109314694) (lf 95667109314694)) (node (lf 12953559221) (lf 9371810779537410097204) (lf 12953559221) (lf 12953559221)) (node (lf 15101305041) (lf 1044943975268007958) (lf 15101305041) (lf 15101305041)) (lf 3375437)) (node (node (lf 1288081174635470870) (lf 6346436652957855711262) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1035937878814244998) (lf 9371954907919625748556) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 68726792429613) (lf 134156258181228) (lf 68726792429613) (lf 68726792429613)) (lf 112155286593552)) (node (node (lf 1044928033423917192) (lf 7084324435803647606824) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12322848423588385046542) (lf 138004280164422) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 9298262528114529304756) (lf 819749701120606252))) (node (node (node (lf 13355901063) (lf 1008918479804039244) (lf 13355901063) (lf 13355901063)) (node (lf 1107986125593821334) (lf 7084360467899201519662) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827019) (lf 1044916486940033038) (lf 1827019) (lf 1827019)) (lf 3391773)) (node (node (lf 1220629) (lf 954858784151683088) (lf 1220629) (lf 1220629)) (node (lf 8523341855) (lf 7527136373262611120182) (lf 8523341855) (lf 8523341855)) (node (lf 1925283) (lf 1099009161968861220) (lf 1925283) (lf 1925283)) (lf 3318163)) (node (node (lf 1368227) (lf 7895981169550786134046) (lf 1368227) (lf 1368227)) (node (lf 128107132035271) (lf 698136016963354636) (lf 128107132035271) (lf 128107132035271)) (lf 139104127590573) (lf 139646432993296)) (node (node (lf 12684992677) (lf 7379517376979811090472) (lf 12684992677) (lf 12684992677)) (node (lf 15101206729) (lf 130857454231662) (lf 15101206729) (lf 15101206729)) (lf 1040507) (lf 918829992434565166)))) (node (node (node (node (lf 1597575) (lf 864791194952532022) (lf 1597575) (lf 1597575)) (node (lf 1433773) (lf 7527055302971760164908) (lf 1433773) (lf 1433773)) (node (lf 990909030104334484) (lf 1153011673687425032) (lf 990909030104334484) (lf 990909030104334484)) (lf 9445881521099734106334)) (node (node (lf 9597722763) (lf 1144037461594194016) (lf 9597722763) (lf 9597722763)) (node (lf 11585104751533025017898) (lf 8265042160611307880494) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 15101305045) (lf 1044949472289357838) (lf 15101305045) (lf 15101305045)) (lf 3457325)) (node (node (lf 12282159239) (lf 900825483422728208) (lf 12282159239) (lf 12282159239)) (node (lf 680003) (lf 7896125303430559924288) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 8707755023276515573828) (lf 1892455) (lf 1892455)) (lf 3359103)) (node (node (lf 30239724199943) (lf 7527091324072197799966) (lf 30239724199943) (lf 30239724199943)) (node (lf 59928820162629) (lf 138004279754772) (lf 59928820162629) (lf 59928820162629)) (lf 2105583) (lf 1134996726899245086))) (node (node (node (lf 4630814725) (lf 954870336271843392) (lf 4630814725) (lf 4630814725)) (node (lf 16308953267) (lf 7822239236948668891180) (lf 16308953267) (lf 16308953267)) (node (lf 999917328870719638) (lf 140753058725896) (lf 999917328870719638) (lf 999917328870719638)) (lf 3187075)) (node (node (lf 112161729912970) (lf 1144001175226662928) (lf 112161729912970) (lf 112161729912970)) (node (lf 9224227824150015983770) (lf 7084369478396991160372) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778271) (lf 140753864130580) (lf 778271) (lf 778271)) (lf 3522881)) (node (node (lf 1302683) (lf 1135019264605519888) (lf 1302683) (lf 1302683)) (node (lf 8412670172896167502018) (lf 9298077857433082495048) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257833) (lf 1153035867104346182) (lf 15638257833) (lf 15638257833)) (lf 107214061027344)) (node (node (lf 22542605918217) (lf 8265060166213724373022) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886822541) (lf 1130512371275055172) (lf 130305886822541) (lf 130305886822541)) (lf 9224480056519836713138) (lf 918841537642201128))) (node (node (node (lf 2617368583) (lf 954873085252239432) (lf 2617368583) (lf 2617368583)) (node (lf 9002857884217955877012) (lf 9298077842039919706156) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 761931) (lf 1044942875085275148) (lf 761931) (lf 761931)) (lf 3326217)) (node (node (lf 9346855575561) (lf 900814488306286608) (lf 9346855575561) (lf 9346855575561)) (node (lf 16980091053) (lf 9371846808334429126708) (lf 16980091053) (lf 16980091053)) (node (lf 106994141370981130044981282) (lf 134155989073942) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359055)) (node (node (lf 14966579343) (lf 7084306415907579953182) (lf 14966579343) (lf 14966579343)) (node (lf 4899528773) (lf 9372081014206750490710) (lf 4899528773) (lf 4899528773)) (node (lf 15906726093) (lf 17181868264) (lf 15906726093) (lf 15906726093)) (lf 116559171977232)) (node (node (lf 15772000427) (lf 7895981175048344272936) (lf 15772000427) (lf 15772000427)) (node (lf 5436448841) (lf 138005219688518) (lf 5436448841) (lf 5436448841)) (lf 135805995245751) (lf 918828892922937388))) (node (node (node (lf 22541129293831) (lf 1144026468625399884) (lf 22541129293831) (lf 22541129293831)) (node (lf 3691421737) (lf 7896017207143898185774) (lf 3691421737) (lf 3691421737)) (node (lf 2056403) (lf 1044917586451677198) (lf 2056403) (lf 2056403)) (lf 3359007)) (node (node (lf 10182981059645083369476) (lf 1144009971319816208) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 17114341567) (lf 9371810780636921724982) (lf 17114341567) (lf 17114341567)) (node (lf 8929278100447367282850) (lf 1153029267886997542) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3514795)) (node (node (lf 29140078370853) (lf 6641611579735509680158) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912455598217) (lf 936833944040112140) (lf 114912455598217) (lf 114912455598217)) (lf 69826438324271) (lf 783713201077731358)) (node (node (lf 8707709974640019669132) (lf 7379562412976084877352) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430150867) (lf 17181925608) (lf 14430150867) (lf 14430150867)) (lf 2056427) (lf 1135002774548742190))))) (node (node (node (node (node (lf 286727) (lf 918833285130903604) (lf 286727) (lf 286727)) (node (lf 11142328850567594852366) (lf 9371810772940340330536) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8929188018558074372242) (lf 17181925620) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 141304224719085)) (node (node (lf 9740205152083120300038) (lf 1135023667417153620) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 4362510377) (lf 7527091332868290822190) (lf 4362510377) (lf 4362510377)) (node (lf 1810525) (lf 7305658328797149446158) (lf 1810525) (lf 1810525)) (lf 3178789)) (node (node (lf 14295670933) (lf 954862082686615568) (lf 14295670933) (lf 14295670933)) (node (lf 17114325167) (lf 8265096208204882935862) (lf 17114325167) (lf 17114325167)) (node (lf 15906709733) (lf 1153030367398641702) (lf 15906709733) (lf 15906709733)) (lf 3285391)) (node (node (lf 99517145063557) (lf 8264925058224903012382) (lf 99517145063557) (lf 99517145063557)) (node (lf 1044945627757707400) (lf 140754333827084) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16040943791) (lf 819741998096760862))) (node (node (node (lf 1597587) (lf 1008906378532118582) (lf 1597587) (lf 1597587)) (node (lf 1417385) (lf 9371729710346070769708) (lf 1417385) (lf 1417385)) (node (lf 5839151127) (lf 7674728314962298044424) (lf 5839151127) (lf 5839151127)) (lf 17249067261)) (node (node (lf 7453250302387237781643) (lf 756691601501437968) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 2056381) (lf 8265060175009817395246) (lf 2056381) (lf 2056381)) (node (lf 16980353229) (lf 1044925283435839508) (lf 16980353229) (lf 16980353229)) (lf 3506479)) (node (node (lf 118209782145171) (lf 1135012667535654928) (lf 118209782145171) (lf 118209782145171)) (node (lf 1613893) (lf 8265096213702441074752) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 1098992671441682500) (lf 16577798375) (lf 16577798375)) (lf 3539327)) (node (node (lf 100616656707719) (lf 7822284265248361283614) (lf 100616656707719) (lf 100616656707719)) (node (lf 100344237589254090412032012) (lf 127554355945508) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 2105581) (lf 1144021518340046878))) (node (node (node (lf 11074117765) (lf 1008911876090257472) (lf 11074117765) (lf 11074117765)) (node (lf 29140480991253) (lf 7822284272944942678060) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510272597) (lf 1152999579327774732) (lf 6510272597) (lf 6510272597)) (lf 3293443)) (node (node (lf 2080514063) (lf 900812289282998288) (lf 2080514063) (lf 2080514063)) (node (lf 8389140541) (lf 9371765743541136310324) (lf 8389140541) (lf 8389140541)) (node (lf 17114587351) (lf 8707610882799672016918) (lf 17114587351) (lf 17114587351)) (lf 3293509)) (node (node (lf 156136825323532) (lf 1144030862041055248) (lf 156136825323532) (lf 156136825323532)) (node (lf 1630279) (lf 9298167929425630068808) (lf 1630279) (lf 1630279)) (node (lf 7449976939) (lf 1062977069367787600) (lf 7449976939) (lf 7449976939)) (lf 107214597963792)) (node (node (lf 11342766217) (lf 9371900839435329765406) (lf 11342766217) (lf 11342766217)) (node (lf 8707854107422429315212) (lf 1130534361507938372) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104664461493) (lf 1134999476013858856))) (node (node (node (lf 10134560903) (lf 1135017070347386952) (lf 10134560903) (lf 10134560903)) (node (lf 30239992635415) (lf 9371900847131911159852) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765696389844770111562) (lf 1044949472155140108) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 3522833)) (node (node (lf 10035389073414974177288) (lf 1135001672419213328) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4362592287) (lf 9371900851529957670964) (lf 4362592287) (lf 4362592287)) (node (lf 1876131) (lf 1044942876695887908) (lf 1876131) (lf 1876131)) (lf 3211609)) (node (node (lf 1843393) (lf 9371702681051725103134) (lf 1843393) (lf 1843393)) (node (lf 5436416069) (lf 1130512367248523272) (lf 5436416069) (lf 5436416069)) (lf 16980484325) (lf 123156241842192)) (node (node (lf 1417261) (lf 8264925063722461151272) (lf 1417261) (lf 1417261)) (node (lf 6510223377) (lf 1062963871671484496) (lf 6510223377) (lf 6510223377)) (lf 1144050111280365782) (lf 1135001675037114412)))) (node (node (node (node (lf 1138821) (lf 1008905283517022260) (lf 1138821) (lf 1138821)) (node (lf 11745419407) (lf 9298077839840896450600) (lf 11745419407) (lf 11745419407)) (node (lf 5704818709) (lf 8707493781512778776584) (lf 5704818709) (lf 5704818709)) (lf 9445872513899808129212)) (node (node (lf 11342520453) (lf 1135024764781297750) (lf 11342520453) (lf 11342520453)) (node (lf 516157) (lf 7527136368864564609070) (lf 516157) (lf 516157)) (node (lf 794717) (lf 1107976777328017422) (lf 794717) (lf 794717)) (lf 3326245)) (node (node (lf 10256777044238822162438) (lf 1144013269854748688) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 175926223028284) (lf 7527172407557188288576) (lf 175926223028284) (lf 175926223028284)) (node (lf 16443613413) (lf 1071984265803972646) (lf 16443613413) (lf 16443613413)) (lf 3219847)) (node (node (lf 6641602578041397330052) (lf 7379508364282998194206) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 630859) (lf 936833944174329870) (lf 630859) (lf 630859)) (lf 1144045712696983726) (lf 900806791725080606))) (node (node (node (lf 2483101701) (lf 900825489529700416) (lf 2483101701) (lf 2483101701)) (node (lf 1466419) (lf 7822230229749414133804) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 1044943974328483848) (lf 118211661586583) (lf 118211661586583)) (lf 17249067201)) (node (node (lf 42334217707533) (lf 864777994168942608) (lf 42334217707533) (lf 42334217707533)) (node (lf 2056383) (lf 9371900848231422787630) (lf 2056383) (lf 2056383)) (node (lf 794719) (lf 1044943975133790228) (lf 794719) (lf 794719)) (lf 3506491)) (node (node (lf 118209782145159) (lf 963880277192015888) (lf 118209782145159) (lf 118209782145159)) (node (lf 117111747322053) (lf 9298122889031309770816) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040911047) (lf 135255501078596) (lf 16040911047) (lf 16040911047)) (lf 92369915805712)) (node (node (lf 6715398561535624495238) (lf 7527172388865490616350) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 130305886871749) (lf 891803996086911014) (lf 130305886871749) (lf 130305886871749)) (lf 1908945) (lf 878297596123529256))) (node (node (node (lf 13221798021) (lf 1135014321366990912) (lf 13221798021) (lf 13221798021)) (node (lf 134702322573461) (lf 9371810775139363586092) (lf 134702322573461) (lf 134702322573461)) (node (lf 712777) (lf 8707601870102859120652) (lf 712777) (lf 712777)) (lf 3482023)) (node (node (lf 96217938911367) (lf 1008898681950502928) (lf 96217938911367) (lf 96217938911367)) (node (lf 499757) (lf 7896071253637961613364) (lf 499757) (lf 499757)) (node (lf 1585320401457348688) (lf 1044942875756363798) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3260743)) (node (node (lf 1302559) (lf 1135030259721961488) (lf 1302559) (lf 1302559)) (node (lf 118210990497927) (lf 9298122895628379537484) (lf 118210990497927) (lf 118210990497927)) (node (lf 15772246187) (lf 1153051260938453072) (lf 15772246187) (lf 15772246187)) (lf 109962102112272)) (node (node (lf 15637749925) (lf 9371954882630858309662) (lf 15637749925) (lf 15637749925)) (node (lf 7449747471) (lf 140754334285892) (lf 7449747471) (lf 7449747471)) (lf 1135041812513980596) (lf 783720904101576748))) (node (node (node (lf 11208351879) (lf 963882483530252364) (lf 11208351879) (lf 11208351879)) (node (lf 855784546461073558) (lf 9298167914032467279916) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2056413) (lf 134155988992012) (lf 2056413) (lf 2056413)) (lf 3211543)) (node (node (lf 1543675923) (lf 864786790262095888) (lf 1543675923) (lf 1543675923)) (node (lf 8523341879) (lf 9298167918430513791028) (lf 8523341879) (lf 8523341879)) (node (lf 1892515) (lf 1062977066414997540) (lf 1892515) (lf 1892515)) (lf 3473755)) (node (node (lf 352291) (lf 7379472335485979164702) (lf 352291) (lf 352291)) (node (lf 114912455614661) (lf 1130534357481406472) (lf 114912455614661) (lf 114912455614661)) (lf 16980484269) (lf 138546787147792)) (node (node (lf 11068532865973856059428) (lf 7527082322370501181480) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 123709085556937) (lf 140754334384208) (lf 123709085556937) (lf 123709085556937)) (lf 1144050110474928310) (lf 819750800632234030)))) (node (node (node (node (lf 1138823) (lf 1135006070465912884) (lf 1138823) (lf 1138823)) (node (lf 8781505959233624260750) (lf 6641611587432091074604) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510330671253) (lf 6124994647185017716744) (lf 121510330671253) (lf 121510330671253)) (lf 1720444884831944766)) (node (node (lf 1138699) (lf 1135030262339436640) (lf 1138699) (lf 1138699)) (node (lf 516139) (lf 9298023799943902789678) (lf 516139) (lf 516139)) (node (lf 8389369933) (lf 7674737325460087685134) (lf 8389369933) (lf 8389369933)) (lf 3326247)) (node (node (lf 10671546503) (lf 954863182198259728) (lf 10671546503) (lf 10671546503)) (node (lf 565315) (lf 9298059838636526469184) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 1108015261846175782) (lf 16443547813) (lf 16443547813)) (lf 3473789)) (node (node (lf 8412526040113556504708) (lf 8264952079822667284510) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1053954476615417994) (lf 140747891392526) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 16040927441) (lf 954849988058832926))) (node (node (node (lf 4630618117) (lf 918841539252813888) (lf 4630618117) (lf 4630618117)) (node (lf 12148170899) (lf 9371756731943835041836) (lf 12148170899) (lf 12148170899)) (node (lf 135804653068439) (lf 1153035862943596552) (lf 135804653068439) (lf 135804653068439)) (lf 141304224555201)) (node (node (lf 94567463469188) (lf 963857187447488528) (lf 94567463469188) (lf 94567463469188)) (node (lf 1400987) (lf 9298167915131978907694) (lf 1400987) (lf 1400987)) (node (lf 8523604055) (lf 134155989057556) (lf 8523604055) (lf 8523604055)) (lf 3408193)) (node (node (lf 1237129) (lf 954875276826345488) (lf 1237129) (lf 1237129)) (node (lf 117111478853765) (lf 9372081002112122585152) (lf 117111478853765) (lf 117111478853765)) (node (lf 15503777959) (lf 1044949476047454278) (lf 15503777959) (lf 15503777959)) (lf 107213926793232)) (node (node (lf 8486322024707295297670) (lf 9371846796239801221150) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724033677) (lf 138005219426342) (lf 114912724033677) (lf 114912724033677)) (lf 16443662547) (lf 864783498371137576))) (node (node (node (lf 2617319431) (lf 918844286085726280) (lf 2617319431) (lf 2617319431)) (node (lf 1098981675319574692) (lf 7822338316140471222316) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 794697) (lf 7305658327697637818380) (lf 794697) (lf 794697)) (lf 3178761)) (node (node (lf 95668115988618) (lf 810742494416699408) (lf 95668115988618) (lf 95668115988618)) (node (lf 16980123837) (lf 7527172400960118521908) (lf 16980123837) (lf 16980123837)) (node (lf 17248821469) (lf 1107994370051194902) (lf 17248821469) (lf 17248821469)) (lf 3391821)) (node (node (lf 1288081174635470862) (lf 6420223629252828135454) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 8486466154191170060422) (lf 9372081008709192351820) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68726792233005) (lf 140753327947884) (lf 68726792233005) (lf 68726792233005)) (lf 112161125400592)) (node (node (lf 3154485291) (lf 7379472340983537303592) (lf 3154485291) (lf 3154485291)) (node (lf 12322920488879407054862) (lf 1062958374113345606) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 1135041811574325428) (lf 864785697394393132))) (node (node (node (lf 13356032135) (lf 1135019267223158860) (lf 13356032135) (lf 13356032135)) (node (lf 1107989974220062870) (lf 7379508373079091216430) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2056415) (lf 7231799294908138962958) (lf 2056415) (lf 2056415)) (lf 3473693)) (node (node (lf 3556941829) (lf 963865983540641808) (lf 3556941829) (lf 3556941829)) (node (lf 12953575607) (lf 7822284278442500816950) (lf 12953575607) (lf 12953575607)) (node (lf 1990851) (lf 140753864261668) (lf 1990851) (lf 1990851)) (lf 3375457)) (node (node (lf 1400995) (lf 8264916051025648255006) (lf 1400995) (lf 1400995)) (node (lf 114912455614601) (lf 882790748511567884) (lf 114912455614601) (lf 114912455614601)) (lf 139104127393965) (lf 774706001822973982)) (node (node (lf 11611185293) (lf 7527091329569755938856) (lf 11611185293) (lf 11611185293)) (node (lf 123159329734856) (lf 138004683096174) (lf 123159329734856) (lf 123159329734856)) (lf 2072827) (lf 918841538044854318)))) (node (node (node (node (lf 1204363) (lf 864791188510081078) (lf 1204363) (lf 1204363)) (node (lf 12953444521) (lf 7822203208151649861676) (lf 12953444521) (lf 12953444521)) (node (lf 1098999269653364884) (lf 7305658325498614562824) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 9445881521099734106302)) (node (node (lf 13624254603) (lf 1144037459110920259) (lf 13624254603) (lf 13624254603)) (node (lf 1564861) (lf 9298059828740921819182) (lf 1564861) (lf 1564861)) (node (lf 15101305037) (lf 1153035863346249742) (lf 15101305037) (lf 15101305037)) (lf 3506477)) (node (node (lf 14429642887) (lf 918839882200645648) (lf 14429642887) (lf 14429642887)) (node (lf 1614019) (lf 8265060184905422045248) (lf 1614019) (lf 1614019)) (node (lf 7449927751) (lf 1098987173883461700) (lf 7449927751) (lf 7449927751)) (lf 3383707)) (node (node (lf 88859811084653856798556166) (lf 8264961087021922041886) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 140747421474836) (lf 44535388872717) (lf 44535388872717)) (lf 1958097) (lf 1134993975838007326))) (node (node (node (lf 9463472261) (lf 963875884313002048) (lf 9463472261) (lf 9463472261)) (node (lf 16308920467) (lf 8264961094718503436332) (lf 16308920467) (lf 16308920467)) (node (lf 1108007568553951382) (lf 140753864032264) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3195139)) (node (node (lf 918828891447050372) (lf 774711497837576208) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1548349) (lf 7379517383576880857140) (lf 1548349) (lf 1548349)) (node (lf 8523603999) (lf 7231871356900223533078) (lf 8523603999) (lf 8523603999)) (lf 3547567)) (node (node (lf 1269907) (lf 1144026463994478608) (lf 1269907) (lf 1269907)) (node (lf 7822338331541218279556) (lf 9371864833728054919240) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241481) (lf 1062977068696698950) (lf 15638241481) (lf 15638241481)) (lf 98966985670672)) (node (node (lf 2751782921) (lf 9298077834343338311710) (lf 2751782921) (lf 2751782921)) (node (lf 8707854109071898132676) (lf 936856485035114564) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139104664576213) (lf 1008898681950502947))) (node (node (node (lf 2617434119) (lf 963880284506996808) (lf 2617434119) (lf 2617434119)) (node (lf 1098981675319459988) (lf 9371864818334892130348) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1007709) (lf 1098986070613721100) (lf 1007709) (lf 1007709)) (lf 3358987)) (node (node (lf 44531361898509) (lf 918828887084204048) (lf 44531361898509) (lf 44531361898509)) (node (lf 1135012671898681516) (lf 8265060178308352278580) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1892581) (lf 140753058840598) (lf 1892581) (lf 1892581)) (lf 3408207)) (node (node (lf 8191210140077751713934) (lf 7379454321087469649950) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 40136939708425) (lf 9372081019704308629600) (lf 40136939708425) (lf 40136939708425)) (lf 15906726061) (lf 116553870237712)) (node (node (lf 11745452171) (lf 8264916056523206393896) (lf 11745452171) (lf 11745452171)) (node (lf 6510223437) (lf 140750777180230) (lf 6510223437) (lf 6510223437)) (lf 140204310323415) (lf 954857684640227372))) (node (node (node (lf 40133315338247) (lf 963886881576763476) (lf 40133315338247) (lf 40133315338247)) (node (lf 450613) (lf 8264952088618760306734) (lf 450613) (lf 450613)) (node (lf 1728667) (lf 6125057700878335901710) (lf 1728667) (lf 1728667)) (lf 3408159)) (node (node (lf 12147925139) (lf 819754091852234768) (lf 12147925139) (lf 12147925139)) (node (lf 12819292335) (lf 8265042165009354391606) (lf 12819292335) (lf 12819292335)) (node (lf 1876069) (lf 7674737338654227218470) (lf 1876069) (lf 1876069)) (lf 3539297)) (node (node (lf 88255274378863047984037892) (lf 7084333437505344225310) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128106595131529) (lf 1130517865075179532) (lf 128106595131529) (lf 128106595131529)) (lf 7449960495) (lf 878297595452440606)) (node (node (lf 1433647) (lf 7527136365566029725736) (lf 1433647) (lf 1433647)) (node (lf 16309199059) (lf 1071986464089030764) (lf 16309199059) (lf 16309199059)) (lf 2072701) (lf 1144009973803499566))))))
set_option maxRecDepth 524288 in
private def p25146 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe2c1c2852906420d6421c895f1a1500160d2826100fa01fc02a805700b2014c02880050d8e086c4aa85a9044214dc66383a31411086e2d8822104351b1e63c820f1981086e193805500ae01ec02886c7199500160d2800500fa01fc0998c7709b2135426889d7064e098402b805900a601ec028821b070e33344af8c86999b015c02c820f1a0d086e1ba805100ae0984666805319160c9c130807d00fe014c03d80510d8e001e056821b000e31d2666cdb9041e034c370801f026210bc5dc848498ef0c9c130807d00ae014c03d805107ee16c42d482210b5e1b1c1c38c9104c2034c00f8131087231dc1d18d1698ef0a0c4ff46e98e0e1ba2370c0a301a50696193826101c6015402b805900a601ec02886e118ee31ec0ac811b034a325c649c32106a531ee63d820f198506960ac811b034a322263bc07d00fe0fc44ebc221043a02ac4eb4b57864e015c02c805300f601440ac811b034a321c1ba8c8a834b1b1c0d281c90ca20e1a370c0ab0dc1255619083548dc3001413080e301522554370495f83921b1a4aac49f064e01f403f805700b2014c03d805112aa0f04191839301a6325c64481750a6e06d41aa81c9071525561f78955043227f44af82c51b21255652182c51b2d1b8600281688d8f05d436346dd86421b7210dc20f03860724640400582c201f407180050156086a003c249000d086e029805502ce086a363c1b50a5614dc1c3467d8936123c53746459b7619f210dc21b0c8a087c4ef8151091e12cc205465587aa193632786808817370433e439b9b0a1b82002c0e300fa01fc02a805700b2014c02880050c9a0bb417582e305de0b84130839b12ba25fc055840a88c3083c63b439b815202ac32a8a99151a1fc43f98a19099602b4547839b0666118436385f9036e14c429a862488c304f40ac81110052076c4aa439b88c232fc1cd8ccc8dbb14dc1aa465581522d5c26580ad02c61b7432a46e58a6a06d236ec31f099604f437281d9043227f450187b713fe0ccc36e865302b204441c680a700511b9618f813d14861f5c5258a4506661b74329815902220e3401481df014d195632a815919260c8423046dd827a057c10786c799860dbc6604655827a057c1078cbe88c3056408d8c9308c23212326c0ab05da0bac0b0864d12d208944ab464d81560584363400585da0bac171807d0dca0014055816312ba25fc205c21912d900163728005064e0bac1718299051e038c02c80531b9a2a54257840b07aa2a4436e86df015a123c32a864d151e19cc37684a31b9d373605586e5000a0b8c071807d00b2014c6e64dcf8292119c07a83f9083937363298a030432292a6ddc71f0ded2d5e5278219140d25561c980a68e17040408280288dcb059c029805900fa038c00286e488170a64257848907aa1b7c32686ed0816119a372c0ab05da0bac0b086c70ca6261a363c2ed0c8919e6251841c8ca712bc24783d51b821b72328c32106b1191610d821f12a9119619084618a6e0d62215c175073714dc0db43298c4e18bc59940098ada36f2002c07f0c8a0024232846108ba0a64147805500b20014000827f0c061c4438c86550ca21b9433c842a801319141cd838d064e0b8c177828f01c601fc054805900a6002419486530d8e18b43138b528d8f36ec6e883c31b7a0fc45a346c58e3e1b72194cdcd16ad002603f839b0c8a11741c6832705c60bbc14780e300fa02a402a805900a6002400280011b9e1b1c13f86550ce60524207832901fa1b14335c7070cd51c1638587049ba716d42e64dd18ada15c45374dcf9b9a2d540b38b229b9b373c5af8dcd1b79373e24f83f3078137362b68b5e9b77136424f83c0885710ac6dd814896af2d545ab8637164536ee20780fd08b236ec33446c788c21b1a6e5c4a105b637262fb860e9b8f1c3c36046758a6e06d2322c39b08c2117414780e300fe0024002800108a60ca436286450cd619d26e2c7050e161b0a363c6dd0dca1b1c2bd83d88ceb09fc07e86749b87367c37c464f8c9e1b8234dc7150d35370632a86f7099d36fe38986f88d8f119423082ed05d60b8c17085f90c46131c265842b1352258c10f8984800f002400380010a0a0cac0c086c70dea1a326dec4a7078d36ee38786e68ceb133c37c864d0cea052230fc5f90c3d36e609e814101a5194e0558d6901d2116c22e86670ca60f526dbc2cd0c0536d626f85e89b6735ac38c4db18e3a1c426d7c2cb1b1536b615882169b5705dc0bc82bc8ca7194c3714da9872612126d3c5f705ba15dc3084da580ca025400780d29b1717cc6c54da38c9e19940744da18d6e367e38a86749b3b0b1c1618a549b370c8c19284849b330b4424d8d68816b02d40c581fc9b2f23744b78d91018e25ba6cac2351b1d364e0638d91897a35fa6c7c1d905b20af26c6c49b0291362e24d86029b1314541a147018d0e1a46386869081af035c00b80d88d7b194c35e46a98ca61aa231ec63d0e0213726c3cd830c31361638487229b071c8c352c7090d491a8638f86a09b030ff420f47138e2a1c4a6bfc2e71afb0c3c6bdc1571af31ad46bbc71f0cf935d60ab8d738e4a1a0e37e86828e3b1c7c38e4d718e3a1c7c35a4d6f85ca35b6162830f01561aec0a58d6b8ca219e26b4c0ab0296359e0748d658cea1c543314d63895e133a6b0c48f058a05226afc391077d) (q (ReplayFast.packedGroup 6 0x33ae6768cea8d97367c33f46c18d961b02676c5ad19d937060b68523034136ee026813a9b2f1bd434a444388ea0efa220c44108e6110a36ec0770db936461fe843e9b1316d428a84fc8cb7196c0874d87863e3622001c055021e000c042465b8ce21b3a13bc6f50cb509d613a82a904ed36162e682390ba10d4619083508e0f05b407782650342043c34986718e0e19c212fc07106a9096e12f82a104b5344e6b981548ceb01dc33a4d0b8236132421f4d059a0a2b4c1688a289a0b0b1c16082c31469255e2378469060618822ebc0c70192255a2e8c5d709c6174267fc2a7053e18a43114cf98be6125c05786410aae07c438b869d8e121a7266fc519032d104e209848499b3027405b4cd78b6a173a669c5b50a2a173a634c0af18d1333617f826e999713e40144cc9840e17d46c3417f82d600d40f5817e998f027405d45ef8bf217dc31d45eb8bd613ac2f741b78a6a06da661c0d503b602740fe4cbf863e127424f834499371c9c358c29d0d7e1ac264bc52d0c3617a2647c09d0171321e1ff85bc98fb05dc0ed802898f7006c27e4c798632018c1a54c77846a0af2387c1750a6213f2386c2a509091b2e38786588caf1b2c3868656800f00640034bb189fa17ec2dc848486570c5c1954baf82d605fa300c5f30c0116de2fd85b709092d5e2e4860c94130e3c24583a693af046c264815e8183132c1848622817b02f400780c092bf128c19783c08d1f17e426385e30c4119b617880cb02ad01fe172807e8c9317142df84fc8c830b442ab86048c63133c18786fb0dfa1aea307c5f905fa130c31886210a5a0b5c250860f0a9210d231fc4c30bf218c4312c2fd0c451186253860e886b17dc306860f0b6a143c27e4415809a0cfa208c00b0c8218fa06cc07501b1102e267861906b31c7437b40d9864210e4299835880a7142c19e40518606187a002c00501c6015402b805300a203646618c7b039233621bac6490cd9036602b80d9000a01542d88cca81b3001402a805101b207242d88cde842709cc21f823507fa042206cc00500aa014c10785af18f90016071805700b2014c02880050426325c06c8cfe8427001402b805900a6084c64381591a0e0c5426c8168843f104420a8484843713340b44213800a01640298213043609b464d421b800a084c0ba895e839305d429581c90365084e02880d982b2083c06c4007803e034a002c00701c6015c0028d090b5a343203ec4a307890016003805700a601440028c8f191610e419083750a520d5a002c00706420014071807d00aa015c029807b00a2056434780d30dc2086c6dc8213001e007c010821f08160d642998d128817048421a895b090e135425e89fb06a7102c0a9421f84360c840ea821f04320d4c21a835908c204c221ac435085e335a230c4df0a66065c11a827086a713540b4407f858e0c3a003c0070a6e01fa003c0070a6e05d4071805300a210ac66981b480ff0c84028807e800f01440038537064201fe0908358800f14dc0288175036a0724003835300a6014466340078a6e0c84028835906a614dc028821b000e0484215400780fa01fc029812102ea014400381b4876717e431240078266001a1a9c20f0d1d001613080e300aa015c02c805300a200141a983b318f233041078a088767098402a805700a601441d98cc318f610aa1d9c26100aa015c02883b3197e0dbc4aa853319910ece02a805300a214dc2158b5708c10d4e13080e300ae0164029805106a60ecc64b8cff041e31da1d9c05700b20d4c4eb8005076633e221bc31f02e6013c01443b380ae01640298c8702b2098402880d3003e04c41d984371a090ece130805100ae01640298c8702b2034c00f8131001e1b845d88baf07663402642c22302d10ece18f837b0a160ecc1a18b8987fa12124ebc35304c20164029805102ea275c0db85350d1e326a4ebc353041e05d4130895f80b2014c02889d712be06d24ebc05900a6072464c4353800a0984071805700a601444eb842b06a61a3c644435384c210ac3478c8517162e241b7832112aa0d4c26f84e9086a10bc1d98485075a0e5c0078340876713541d983f693af333400280e300ae014c6858c8902b2098402889d701a5345e28883b90689342e02b8d0b00ae014c028821b1915342e190826100a2056406986e1043636e4007801f026210d42178cfb06de255426f83410766335e5da8484999b098402881750a6e06d40718053199a334e10781c9193919a63878668999b098402881750a6e06d40028053041e0724663cc9516af0dbc4aa46c78a32013c1a04005800a0984071805500ae016402886c716ae334c2158cc296af038c02b805900a22d5c67f8c7782ea06dc2958d3696af038c02b805300a210ac644815901a2275e00f81310872342a363c00504c2015402b805900a21b1c4eb8cc1141305d40db853519ad275e13080050d8e015402b80510856086c66246c78d8e1a3c4eb46898e1e1a224ebc05700b2014c0288c8702ea06dc4afc52b19311b1e028842b00ae014c028821b19161a3e0ac80d68c9716d42f6421b86ea083629489548417192c34740a78282029a0d2c20d04160af2002c261034a1b1c002816307ee2d5c10d46c781c6015402b805900a631ec363895f192e083c67f495f80a20c841a98955087214dc68546c7864e038c02b807b00a2) (ReplayFast.packedGroup 6 0x3b162e085c709f933260eb80c919913b0e27584df0ba53b061c583850a521942664c2f30b06332275fc48f1d5d3a261778e889d7b0f9c2578ebb891e3ae67578eb79b86133a333c6670dfd3ad629d8eb3869a0e0a758c47b08ea10fa757c2cf0156052a756cd2318660d7c69b4e8785863a1a755c56d077d3aa61fd86ae9d4f068c13a4ea58c5a3a8e2c68ea29d2f178c74b4abf85120a0c55f4ea3860e188a750c7131b153a7e2c182069ae335c430b4637894218da0d8c53503613a7624686be81e710140794e9b85ae372274cc46b087d3a5e09082729d2b0bd425f86189d27131c3124e918a26064a354c2070d520f5a31bc6371b913a3e10386830d4d3a360cd8204829b1a7c6b5814c9d171a8410341918322145c28986109d1312c430b4e8783ae07c2320c4970c813a1635e86da8c8f0e3c1d441ab8356333226ec64709b93a0e2b5855f09f93a061748e7f896e185a73ec2e90c2d392e25c82f51c96362a737c2dd1cdd39ee0c282549cf311d41e24e778a220d0a728c4bf1ca139d623d83c49cdf12847374e738a2a0d02738c5310361100620080f29cdf18cc7334e6d8a260652735c18504ad39a61fe843c9ccf15bc6e4464d8c9a0f5a6bac2f51aea185a732c53306a1398e6e48553075139862c186189cbf1c8472ec7130d7d396e30c839b07ad39661fe841a9caf124c3014e559b62180a729c6ad0e49394617786169c9f39241d34e4d81f60532725cdb10c2d1aa635486e29c931b6433b4e478a66379a722c5170321390e1cb8484989f155c32080b10e2e1b641d44c0f8162155c60781c1189d390632783d4998314340c84c1f8322063c26f800d036530663328680982f330460c806300c2305a60cccc1183e017c60c4cc180aa015c02c8cc08caf015c1b28523010a195c1a54e3f8a1a38f602081929bc7174c2e682351bc5000600080849c7701c46f24e398d6a0c3a718c5191c6138de28c804f1c1938d6025851704a60652719c519009e0d12002c4f109c2174a000c005000138c602783429c5f07dc66c4b57809a2d5a1dbc049076d38b636c86ea9c3f142c70f4e2b80ea0832714c50506551bf628286fc9c4f041c12c4e2587221542711c23504e5388613289f49c3f0dc41a04e1d8a6e06ca70dc51703293866234843e9c2f137c4aa4e15820e3602709c11501e5384628681929c1f10a41b0834a9c1b021c0d981951b2a064a64dc5190329185664d86149c1714640c94e0983ee064a1aac06b06a9381e020818e879301ac1bc809487870f0c23683c89c0b0c540b44e038cf6052a700c23504a937fe29a81b29bfb08f464341e183c213f26fdc4190689192e293864a9bf314441a24df78d5e19ca6fac49d0839376624f83be9b6f149c6ec4d89883a11ec1e04d698d0a119a67cc09908212d5e20c8d86941301ac649471f87c61d9a38ac5ed0bce0c04384c4cb02bd1c0e1c980a68dfb0e7c19546d18da2370237dc2110a6206ca335c66b00151bd61678d688de70b4467c43b7863e0eda378c31f1b1119d603186748c8317cc32046ef8bee2d5a307c60f0c7d1bb61ef8a08865318b4194418382d6060a0c0c16b03010d2e18c834a8c2b17d430a46178bea185a35fc5f31b6d180e2f986028c0b17cc30246198bea1862342c6bf0d0919ee35f867a8ccf1afc33346ad8dfa1ab2359c6fd0df51976359865c8c8f1bd432346d98e121b62332c7090cc9197e38a865e8c871c5432146d78e2a1b5a357c71f0d5d026e38f809a89bb1c0c26e44678de6119a375c6ef08cd1abe37584668d5b1bc4233465f8dda119a14ec6af0539190e356829c8137197c04d400b8c86002a323c647001537060318dc084bf0c8412f4cdf82e6337a643c5fb190d05fe281817e99ff130c67f49d7827a275a230c5f708c119b625e866c882b0c7c20a46258bf2189268bc31f1a2d014e18f805281e704fc07945bd8bf616f20f2c17703c918762fc861c8c4317e431046238bf2188a0d9c175036506c60ba81b0872f0c8c1cb419782e6065a0cac173032906460b98190832705cc0c941af82ea06ba19fc31f067d0d1618f83448aa317f42a8460d8bee1832305c5f70c1518262fb860886af0c841ab424182f20902203c325080d063e0b9818e82bf04f40af46118bee18426c5c2d31b150d0618f8340867b0c7c19e426d80e609b26f0c5331bc11a3e181868e818317e4060442b80ee10aa363c31f0d8d369e2538da6876f0edc1a04df3805213b40d94df187fa10ea6f7c111005137b60e380949bd701a40ba81c7041e06ca6f4c37312a9379e03589549bcb14bc4aa4d9585fe365234bc6b30d2d1b961c983c484db05d413686e4882f053c0b440f181e21212209c4170825067e0b68203033d0cb618b832c834305b40d04de385b60af20dbc07302ea09b40db46078a1e181a232c07708c937362198dcc9bc30c8403a843906ad1c1e02f87069bbf128c20f440b8962102a355c71f0d560a726eec0ef1bb7103c01d80fc9bb316d42f34dd785b6095233ac2651b810d56190852906f20d52211c1750ce91086210846b08450d0e18f83429bab11ec23a843a9ba3138c2f34dcf8a8e15626cbc0ef021d1b466cb86d087770eec1d884849b9b10b424241b5808a02e2044c26904d60af2043c175036900060438001011133b618b80310659181e2da86070b99))) (q (ReplayFast.packedGroup 6 0x1c3c0c485930b3e3d4c1c18407066212a42424f9786623c9a7cac5cd04b137166e285589ec3267c25e899f1ec2055a7c9c283147d27ee14189fa9e1f0b9c7874f919b420c3a7c7c4a31e7535f606384bd1af938e66bb8e389f173dac7c54f8d865e0f0a7c5c21d04420a344ef4f89858e180a7a3c58d1e8d3cc624b85571e613e1e24d8f85818e1bd27c1c2e505ce261a7c0c06f0e113dfe6bb866c9efb0ac415182b703c13dee06680289ef308e42de4f7785c60c3a7bac6051ee73c8438d4f71846e00a2747c4a3065e3c4c20d42678cda0bc47474151840a099c0a84717892e155c05786410e2e3dbe36c86469edb292c7b5c2d109363c2433d871b0c053da66bb81569db70b4424b85570c0a1c646b58eda9ecf028c04e83c09e4f17847934f659e7e0034021865107113d8e1c8839303c92e562388483172a0f120f0cdab03c20af27b0c0c7133d3d7e17382e3133d3d760238e109eb70b941718a8a9eb308e415e4f57863e0c841c14f55818a055a7a9c3350b96146a7a8cddb16993d3e27184df0bd91a2e382868a9e9b279c33689649e970af46d581dd09f93d2606480c7130d3d1e06081689e87076c06a4e1d99863d0c70e4f45871e03241f084b507ad3d0e0328cc28b7316e427e4f4180ca1c2279fc38b070601ac3284f3d80d206ba79dc32f077d3ce605081e49e6f031c25e81569e5b132c18483b295cb2bbc5688ae51e5a28cc79b8a7f1e1b3c3403f4f379e6e2b42796c553058e15c456f84970c0a1c6c35e821d00fe29fa793c5db09f92b965778ad1058e3cdc53f807f0d6e1c4c72b8ae51b3e3cb456882c71e4e3cde1108f35851a27c2799c4b91e453cc6057864787c2191a797c1dd1c493cb656f83f1065e0f0c795c0a91c6d3c9e53f8f2700fd3ca625c81569e4f1adc792cd9f1bb53c8e0638d7e9e373c6c57846f3858e1904379871b052e3c8635e830e9e3f0c0415e4f1d83ba154278dcb5f166a3c5c78d4e09808e382278dc2c700fe0c3c146828315720b9c50a8b0d0346273c78cc2351dd53c5e75086b69e2b043425c81549e2711ec1df4f11865e041c2104f0f861e3c3635b8d9f1e113c2e5388f0989363aba783c3310a353b8619784208b170ac40fe424b849607f22c3c5870b1613f2205c5f508150ed625383b497a307145e84e49859e3922764c3651dc13a5e1818e969cd70f7c7644cc9897633226bac4bf1ae9383e16c8e6a8dfb01847074035806a1bf2782c2cf1db53c0e1778e7e9c6f0b4c71b4e29807a38a271fc4930d7d2fc628a8bf097af0c845eb4e0b809e382a31bc2d70c6d337e0e88e3e8e1b013c66f43b58bee0ed41d6870d1b913c0638e8efd897e3bf276dc4991db53bfe38d86bd00fd3bf617a86169df70b6c08385c904b13be60d18ccc9def127c1f984da9deb12547574ddb8932376a779c62f0c4930660ab8c1901d503f604c803301f90d661ac86169de3132c18486209dd70464180826e9d230b1c72b4e378936052a6f6c30905fa0c1c54689a3123a38dc58a866d0cfe367c7488487093e12846f64e9185fa0c244d18307151a19b434086651c6e2c54261891d0c5a3a4406284db07b603a2748c2fd123a38dc58a862d0986136c17e83f3015a2c3a71bc30905fa086a6fdc57708c137b658b8b0f05a6376e056814a98f712f4310861d05c215ec32681568e130c24384429d85c6075c14e826304092f9e0348dec877301040e68be6875f0ebc1dc848497eb12f432a815297e301346fd4bd180d214d471b4bbb801a25525d9c32f07152ebe3a980c70f212e9e5d38bd106ce2eea5d3c35d06c22efa5d0c137087d2e4601e8505175d2e3e00e8c7a8df711e415686290c4511162f1844483f7011c0fd40db971e169406d4375809e2f9a06dcb8f06ea20241ba81b917ce16a45cd81b9001a1bec06d8b9097372e6c5b54b9197ea2f8c1e78b9084f3178c13c4b9b837e2eca404cb6b03822e9a0fdc51303f6064a1bac13702721694404803f0082010c01583748d1b016c6cb4375854a0acc12a8ba117362e9c5c080ef04922f0c2828b9b08e211fc20e8ddb081e0dd4483868d0156060a404c1b9027e0a9423882b308fe05045cd8bf104aa2e9c0dd8249176605d40348eeb00522f0c20e840f10112ffe1c1809497e301045f3c1f91d212e3e5f88b8f0b5e2f9a5ebc13f028205d403b8028972b120c2388141017a02dc02483be971f2e3c5ca8bf11de201c45eb83cd0b322ffa778cb8f1b722e5270ec0710711036e10780da971f0f3c5ff859917e12dd625f815681b7050409e806f01b52da624d82d30c092d8e03b8e1c8d731a7435c4b6196c62d8406e80df16d12d865b080e116f92d8e5b18b7501c62e3a335c13d02d103f633580fc8e0f148c3834eef81922612776c4e700513bae09f8141063e010c0144ee9919202c445f4ee7824204ea772c0b111a9000601680009dc70c7c1908386999704fc0a084f719953b8602c8edf83820212377c4a505b61bba76ec53700ee38da76dc0b102953b66083813a9daf15742b484fc9dab0c94190843c9c930f7c24580b1029639247644ed38a22143c20d4ed18bfa0cce2a6848482570fc4199838a824b049409580289abf0fc42b684a707fa0cbc75a841b1abe1922767c4b10bea123c32f4ecd87fa1072765c31f06460efa764c48b0c8d3b1e2b3855b09f9) (q (ReplayFast.packedGroup 6 0x2ac0eb869d03d9304e6218c8901c6304a804ca8b15720bbc7fb5007942a25942eb8d749fef2adc55c89871fee3e9a802c4cb1b35400e1f08ffea003154c3234fff819203a26b2cd6501d9396e0de8c58835712ec72d411d823a06aa7f0c5f71de20304265852d1e353f666ed80ad05263f627ddc2d90b8e15d43054ce582163eea0a3c0ad028d0be66728fe105f20c140b44ffd85a6376a7f0cce51fc20bf418481689ff709547fccf931feb03d46c6c2d31b193f861138fe91fea2cd454a8ce505c2280c7fc83011fc22be27fccff502d13fde3398d771ea93fd61888ce49fe711dc0af4d1385ea12fc6898e9499cb087467246178e42185a7a0c23504dd019e0338f409f7302a47f94f8185a6126c7dc426384c6175c4b285e31aea2852508c5cd04ad098e2038a108403098c1004ce584523392781c5270bd1185671b8d6501c9043625c82f51e060434689420185d6080430a4d83826e09ca672c1691fd22a541138ff5046a04647758273033214d47c08b3505e6360a611cc23038233927fac2271fe13f860cd8d839fc2360c7304ff39ad638da7f8cfe914060a1457c4e718af6188a0d8ce710362187a7f7c0691bfd3fb603480869fd7031c6ba4fe9861a06227f0c5831fc13f9e09682729fcb0c3c35a871d1cc13f8e24b83a10c0901ce0d8842b035e01cc2204fe1819208227efcdef13993f4e07a8fd29fbb178c1d94fdb92ee37bc5114fd981ca06fc1024fd79bb63abc52d4fd5810202ac5294fd381520512712c6cb1bdd15762ae8e248b170b642c58254831306247e8c2c51f693f3e0eb80ab058a0c3c6b786b7090e1a6c308855303e13e8e79b80c71b45118e6bb80c502a2118c0ab4fa19f223bd210ac2ff027a046477582bd042a1c227cdc2c505ca3d6e7c88dda9e8f1b2c6ed4d7f897235fa508ca1113cd3c6e6cd84349df71b2c79b4b0781ea041c0a48145092a02ac5314a3f947e3bd45834b598b923b820c4c1891e363d6c11a8b591df63d1c5af82db02d204f40d28eea9ec302040724f5f855607f279ccf7f0d693c6e2fc85f716bd3bee5ac8f5b046a3c6c7af85f705b63bec7d08169060604f408c80c1057a1c242c28f389ebf3c6c0c48f5b046a0b147cd4f1b96b23d6c11a82d91e3617dc2b7860b044e17042e38f609e370b640c48f5b046a3e8c5af4b599eb608d40c485ef058a3d7c78d8fcf1df6189c5388b591dea367c35b830f05ce0a344e78a150347068c7754fcf858a2d7c7e78d9313993f3e08c8eeb041e1c227afc189058a08d47af8f9b1df6189c7d0cab914e22d6424a8d6e9f372d7c55b8a6f1d2e0b940eb8b5b061e1ad46bb86a11e52273408c8eeb0e12066406182049ebf0624162823505b23d7c77d862715722d641728495061e1adc6cf8ddb02922d5407a8da704aa17042e381851ec305a409e81191dd60c0415e82730a6a07745c781b29ebf0b6411a8b5f156e3a5c1728b5b061e1ad46bb8f291f4227327adc1891eb60a0c5858b0d05b60b142c6862701823f2c7af8f9b0d963d827e6c10304a93f2e2b684609eb73d6c0c4828316162c3416d8627058a1bbc1878b070d6e12546cf8eaf1f3637ec51f4fc9858a376a730c4bb1cc13f1e1738f369f8b047c1a784409ef7277c52989770102031c7bd4fc39aee3cda0c4c2c703123ed61748fb5061d3eee6898efc9f6b1ad438e8fba95cb11ac23d83c683132b9411081889e1f07b44fdc17b04b506262ff824303123ed44fd8f0f169228547858a71010219dc055866507ca03b2787cfc3051a0b1c4ef8f0f12c93f0e08c870901860a347d9c9df1f66282a7e0c1370e1205a27dfc1791ee13ef62c680c09f7712ec30b4fb98c0a36cc71b4fb788d239e27dac21d15c93c6e3358d9495cb3c6c1638faf15720ba45724fab8bfa077415e41519aee1a840a886aa9eab3d245ba4def897e3d5208bc1171bdd3e9603280949f0716747784f1b8bfe090c30981891e363e9411a8e971f6a3e0c163830f0d6e3eac6cf8fa69f571ad435b8d771b3e3eaa7dac1190e12030c7d78a23153a3ece24d8fb187ca1bd27d7cf1700fd3e967d28f1a9f5b055c1f28da39b461a027d5cfa91e523c245344fa99e1225da7d3cf0914453e2e7848a3e822304442004f7b87ca3062508c9651e52284278dcf5b1b1f0b1c572cf17061d15fe17881568aab04fc11b8d8e89bb126c1698f9302910f2e0678f7a8463062c081825a833b06245728f6c8137032417581d705a217cc24d80ab0dea3c2433986770d421aac332869d040a081c118823301ca07c40f68521033a15fc1e58555005e026c26e4ae595ca3c6c7c5821d1f493ca606282f11e513e0677581191f0206ca7d2c23505b23e8e0b48fa1860617e409e8eeb02320af438481db00de03527c5c1891f153e7e6ed8f939b66362a7c5caf9044e0a14501418995ca3c6c7c581891f253a1e7438f9d8d3a19da7c9cf9d1eb60b1c18786b71b3e3c247c94f9d844e27ee14689fa9f37376c5814f9981260e227cbc32f1d993d4e2d381fc8de70f840744189831205a2203cea10cfd062611a8eeb0606046413985e10e1201bc0d982270bb605d4265813d1d2e0354328801f00460284051809d0312101c3798f5307e23b5c1e18e251f2d3d4e24d8d6f154d101e1638a2300fe1adc3898f251d22296c53183f112bd06262a185f90b0a) (ReplayFast.packedGroup 6 0x142412d418993f6062459982f91ed927ee111809a939f13c427485ec8f7f0ff434ec32f0cf104a61fe84a3065e106a091c129024600a2348c23503451a1e1768f368cfb17ec7ac463d808a011c12d446189462e2214ec4a708c215847f04263880a1212126c2c3061d08ce4388875005108be12a851704b1081e11a8f1e83631c9430c40e99ec60af204dc0e9013618f4119826305b6189c14e82cf0156075c0d88207045e08d41268fcf0d5617d459a464b894e192a131c2330c7a03a416d809b0dde182c3068553094e098c14e42338c7a08ca325c56d0c2118f607482db013618d4377860b0c1a3f2c2a984690c7a098c32585931de5098e16780ab03ae098c0f8cf9d03e1192e31e809b01d20b6c31a860d090e182c2a98fcb05f229c4179864b0cfe05847ed464b85f2296c05686d70c8d18f604d80e905b618d430684870c16154c7e586ef05f2288c55380ab04c63dbc33b461f825a3d02074cfe901d11606174830e83630b3c3398699028a06c40f64207859e095c12c817b01ea081a2bec2f31cc1118e05582d583ae07b2103c151028906c607a89fa833b13240af40e985f203a47b68b3281d30b5404d82f901d20bf4317822b02c2035c7a4819d0362075c2318207046a35dc54587be83633d2417c8a6f0cfa25dc4ef84bd05a60bc43368f7b0cfe367c5838fd704b23c4411a8a3f0362066c646419d81360be455b8a231f4e187c4c38673046a35dc23182971e6d03a616a819d02c203a2103c0ab059e0be43398699160e3c3a074c09b05f22c2c07482cf03ae118c1178235040e075c16785f50d56190c339867f1e123f7a231c0ab059e0be412b825902f60544583420796be3c2c4e784630ce5067617c81610c95026e0ce85c905b6026c10386271f9608cc14e82cf0156075c13186770d3a07c42a981890c4e0b6c6e484871f962c7c06486f28467062454a4207833a172404d82f904660a7405582cf0b92090c0c48b35164e3bd40648206853b0be40c48a4a84672a545118ab9155a0b141748fa0833b026c0ce420785e617d40eb86730cee35ac35086ab0cca1a74103820502e203940f881ed0b0215f402b81bd0a0600bc0c086870d220684119829d108e18f20cec2f9048606245998a951496126c78486730d42303c0ce8b1501923ec2607ca4b152a075c5cdc2f301923a7a5c5c2351fcd2c361ce8e288d4f128c1df4615899204b40af42538a6617a204dc1610135093617582f31619026e04d85c905aa093412986150c561a9a404c2f11aee1a840ab8207095639c2353cfcb1e921a9c4e189bd092a1bce1f086f48d4f098c352cf7f0ce5185612682530b920b5431a822b1f962c2c0eb82cf0156098c33986771aee1a84332869d03da18544b28f49040a06f40724615818a37bc10280e5037a2852231cd7708c637bc5864263859e3bd47a84253849a172416a8aad01563bd433b866504a618ac7e58f490de62a9a129cef50ce635dc4c38ab905ea3d52126c2f9144625dc16a86351f96296c115866d0cfe367c34086a50cca0be4511897705e203147ec89de841308d474b409b8456026a0a8cf9d03d903a617c8a6f14e2101c7ed409b82c203a404d82d502a208d412a810705ee0be42fc813902663d247a0827316c617842ed81b30b9a005c27085150a1207941c382bd10123ecc50940e985f209340a882f70d4e2e2c58582531e92026c16a823504aa041c09c81331e8209cc0cc8b630b6a0c540748b9b16ae098c10486150b992e6e1c485090b9903a61ed85af01d20e1c1f88bf097172c2c50989df142a25947128f0896170bc417989ce8d4f0be4325415185f23d2430f81510f7d08262bd859304120f0c5c586a716161a0c6f74b8b92ee303c4de40e981d23f540754b0b96aa303c53846158a1e14242d94263968e3d840558a6e82a30bac1428a1313be25942f982d103ae0544784424d82c20be404d82d50622093411a8255020602dc00b81331e8237fc139424d862202a404d82f91e92093431781b101ae187c3df8b0b1e9a098c336861513992c2e33f86811b3e199407282631c6e284a545c2851e9915762c2855c8c3f2adc54589871f4e14c61768efa849b026c7a482f90152093480682eb04a6039430f800f001a0344298461f81520be4126900d05d6094c0728cd9016e005c298c1af200e098e0cd81c118fd094e3308d7704a63f7c5af42538cc6367c3308d771f5237bc785424d95162ae41778ab71572261c7d386cb16e9026e0b082f90a2e094c0c9800d062200541268e0b02e6026c131862f161606cc29885e10c3d2c2e31782710bb63c9c2e685850c4a11cc4cfc4690839098e04d851705f2064c007800d01a2094c0208311049a382c0bd82d50c96402c13181b309d613a42e681e50f860af423f847108391f0e23e846f0839098e17c8f4104e204842da85e71b6e13a40f287c304c6284a3e1cb9b0f862e2c15e47c3837e3052325cab9130e0bd47fb409b8a2e0be40c9800f001a03440208047062205ec0d78c131e924024325809b0f7f2c2c7c5899f0ce60bc425e8f688137322c50987bf0f86026c4ef464b8c5e1664312861f098e192a804c9e7050a2a2a609d0072012402c806819b182616bc645500d96163e2c586899f0ce60bcc6bb8dee82a305443394c8b8336322a805c0c5139a3ea44bb82d30cee)))) (q (q (ReplayFast.packedGroup 6 0x2740148123000d00ae212865707a200ac0168b931c5e2e0a63cc1cf17f52afe55f8af304fe2b22368c6d118f13c460e681cf16d9331e2fe85fb06423c4260bc04703ee331a5e4c1071c612ede01680e301052e961d1832a96e316c45fe4003839e000c5b8853317f52dc619085fd0bf605cc349c4fd0be3145c5fc4003839e0ad4157826f039a06e4846908b16ca305c2fd85f9000617a45b840038be2000c5db45f18bf617e42f48ba480070994001867517a9000e2fd85f90d261a5433882770006021421280310be22f225dbc5fb0bf217a45db508d839e42342968bfaa11b073c15a82af04de14e423b847d087a17e42f54b65a11a2d941b28bbca11b0d741b58b66a11717f42fd8173063e146427e508997aa2f141af8b6c972338c41f78e328e031c045c8508780d201040e28094a10b14546c045598a8e07ac2ac41b1897e0bcc33685830d0606c2841c2e7096618c2840c0c707ce402a83fd07f210230c2159c2b3055a09ba611cc2306ca0db469e4c23986e0d846184c1d984606fc0dd8c1ca0f741ec69e83671a4132f61248cbca1030dac690507f86ba0d94615507b868e0d8483d47b38f661edc13d87b09aa3327c1e88d50a0fb07dc7054c798a4631e283dcd2906ba34f283ccf911ac135c617484b71ae21602683c4b1202639f267ecd0706ba33f283bc4c11cd141d624e841b20e711cc26d50538962414a838c4a30835110e24f844309b5360624e8d809c4f08d4713506f85ae18d47e5506d85ea39fa326c0cb0c9941ae315868ea0d30b2c0a441478932051a5acc10716b13b260178ec88223040408842ef85de2a12833ceff0c813bb612b8b5704a93b8e167814a88973b8c776838a888f112c42f844710b9112e225845110fd37ce0ba8df2846f03fc11b50658a2a0d122bfc0c50afd418e11a822ea0c31be4267505f802e003405b505d8a6e13f2136c26d0875416e0f18550a0b312c43185057858a18c21abc4df06ad415616d8610a027404c392505386b2133a828c4b11cf9413e154829f04ad413625882e90c61412e174840aa09319f42f44207827a081a823c56f160d411624786f4a0870b140a54581858e160211bc405046d41060908f40a07f0fb41f58453167140f6284850d04ad40ee28583429af335e41265039964602b4494503785d23dca81ac2db1d8a1842819c4a7077d40c62b3856d068940be0b9817503a9384e4548f0511650d4e2598352846f08dc709502d85ce0c3a815c0430681321e1548c86a0530fac5874f4b85b23d2a813c28515e9216e22b845310b53bb67768344a04b367c782499993320a34141895aa04701ac020809499c702ac05888b2984301047d24c1b983606ec0e08c209837338c0df8c1aa043056409d501f8a2a173280ec11b087901be036806f1e81406e246848b137d406616182c70fcd405e246848b164140561f68b3c9ee336ac7b882bca0271acc267492d88a6115c496501189d6137c2e64a1182e605e4508500f80da019409d500d88a627127b9c2c71ee63e22508c4f909ce2842805c4b305ce4026267864502ad26664ae82851331401e172807f049a25e27fbc3ed07d62a6a7f9c45708a62c42466c44d11993fc622989b89f2b09642da822f845e3e527f4c2c3058e239a2f6c4f709da17b27f3c6cb1935006600c800d02113d267828da104990a76184829c81b711c47a480da9fc31294324860c9fbf145c2e740d19f86034427e4f0f801e3c3a7eec00f001a034a5c7c4c70c4516e66cd85b9090903465c7802301a10a7609e85f91b560a72120c5bb04813f5e25d80c91fad393616584951c9937be252841a8c030ba47ad424585e637ba0f4c2c903d209143004bb18a662ec27edc1d70592190a7ecc4970d7d3f5e2c18f6c99cb0bd425f8ce51df13f561628d929bf70b746fd4f479e8e3cda7e7c5150ba5378e28a8de29f9b1b2c7944fc38042006c0684fb381460e5a2b1c3090bf204f46d585631b913ec600f801901a914c62988dda8ac7158c7f04fa98a1e0f1a57cc5e31b212b0e57c8ad105062b0a57cc28904fe2be27d3c01f002202e27d0c2c5061d3e367e187108c0b154c3024f8b8232129c09e84c907fa36442f28485072219227adc2c51eb53dee1628fe49edf367c7124db39c4a36cc71f46b19b3e1ac27b6c38f07c20f5a7b4c0d502bd3d8e01f80b89ec315b43044f59899236427aac0930275002618f8323171200227a8c1190e113d362da85e88c8f12643234f498aa63a6a78fc2d70c193c561818fdc9e2314a427e4bb38a862eca787c00d01a918561808614848f16d476185e883db091c0f64f0b9aee3a7a77dc6a317351ac635b858085370a6c12281ec8c031ac438d86009d3f0bd479b4e718a1a0652730c139071538a61f88f8c88c705f42314e258596125407d814899370bb478a4c8d89be173a645c49b1cbe394263fc04f1935305628485ce982702b47c04c0f81523e025f3c021002602e24fdc047008a09520f7c6271f79069678086b483130b0c0f7409b813608844fd816903120b6c04d8ff1046a06920aec15d1b360f2a5c4c023002a02da0c3c1871f992dd625f82f502a92c1e16d85c9094a184255cc6cb1de92ade01f8be6955b0bd45ba4aa780860f0a107c35b1c51069609e82ff02323bac1078ff303492a2e3398f08947f0d341c442f98a1a) (q (ReplayFast.packedGroup 6 0x41ec26b84d300da2e9c242408381060c8418f8451184a0d84613445186ce0d74616408386d6020a1e0c2430a8d0aee11a82d91cf508ce15d845111060b4c013801d002a008c3b583c11f3e08ca228c45704a50dee0b781710c850aee12984510be1094e289837b01c217c44414123881a1aba070c2bb01c20dec2928123002a008c05c865d04a621b43b080ad07ea135c635465d8cba005401182bb01c202e41bd812310da1d8405683f516fa31ac5bf84d31b351976129852486f70dec28983c687830c7c19283c08a27048c24d8d630cba144c15d831f0df2367c3898e3716d202a42a983f107851976292865d0df2367c3898e3707462da232ec1230936358a289c1230936111c2894657815a393a289c4cf0956144a292c12303f60f1c24d84af088e133a289c321064a133c22684b310de40743ca41fb8a26136426a81fa8a270c7c6948bc1177e14e21e3c49b0bfe139427b831f0ed6151c04d8db30d7e173c4418719084235ac7fa40e187de0382091c2bb07b60c8418f838302460dec1e384f70bfe13942e6831f04a616b469a43c7802a008c1ed80e101720c7c3b0886d015a0f1c6308b7709a61492091c3db063e144c2ff84e5004e007400a84f7004617c4441812304660f1c3b580b9015a026c2e78c5e8be336cc2a340e1893e03822a3c76b0136204a292c31f18c22de4292453989a6149626b8d9a8a27144c1ed84530a3a048c226886f07d61d9228ec44d10fd144e1ed831f06420e1428680e108d204dc76a450d87ce0f7c3ad43758992407215dc37510c61d4c1f3837510c6126c1908447099e0aec25584b3095a21743c8885f023639a2223cea10df10f1e1cf839d1f010dee18f8325093a3fe420e4375863e0c941ba8859093e038426c837b10ba0f067fc867886f7127c070825303f50dd63a982d31f3d0cae2fc84c31b350aee204848d1d42111c37c84cf095612cc76a811b0f210386191831f01c23b2a129c40f09b907ee18f8bcb179e13446cd412386460c7c25186a701c30f042a98c0e81070c8418f836d06ca346202ac055005e3b7a02bc3fd133e39a2023c5c91c4d00de20e8e73083d00c629986f08003000401b803121162fb42938be4806f00c428c80370d8e0edc2d883c717f900de018837b16e100b604d88ce800300b401b80310002015c1bf804680af0f6c32b8030808f0dd45f9402d808e00dc018800106ea2f640168bf2808f00dc1ed8031211600041a3865706ea011c1e68c00808f14941c44037806e0f6c018908b0cae011c1bf802d0a4a2d9c1e68b6e808f00040188e0b043a011c1ed865721160abc15a838900ae14d46c18f3c80af0f6c0188657008e0e2402b8477055e17e415a847d026e09bc032c43d0bd5015e018804721162e9429c404780620f6c32b803706e62db201bc3db0062422c0008519063e17f424082bb08ee0abc23782b502e601ec32b907d024614ec1c4802b176209c45c183a101c6245414288c880630194018802d006e01ec28e83db07161b72018c25300ca00b401b851d008e2f145da80310a020e7402b832b0d92197407081bf01050386032802d006e14741ed81fb01c2038c5c98c171705094e032802d0be101961298bd5006e094c5de803100f614741ed81fb008e17f42fd81730a1a01945ec8501073a0cac36187050a26079c6e78bdb0a4a13f41c288588a27094c28680010bfa17ec0b98e11002a13f42938bdc80cb094c01685a117c100de0328253005a2d9c66f81e7177a143428e83db03f6011c00085131c122f645bd8501073a00dc36187051b9e16645ed40658a3a0f6c12980010a8e2d9c0208bff04a601945c6851d04a60f3c5ed859d17c1151e2a385f18a3a0f6c0fd851317e5151e19085fd0bf605cc2a38bf70a5e1a4a2a3cb6d008214742a3804700022f14280839d0be2064c70481e7180a2e0a28ec6d104a614740168b710da3094c5e9802d17c9094e1298b6517ca094c5b286d10a1a2d9412985fd0bf605cc3e184fd0a4e2fb23e1cb6504a62fa45e38beb0a8e1f0c280850d008e000400a8e1103ce38245bf83a3180b371401b4bc796ca094c2ca8bee96cb2d942cc8b65174b16745fe4b65879a2fdc2d68c048a2717f42fb851303f215e23e1c25317822f3c2ce83cd178d00de01b8ba48da316845f742538da2145c12946d18b5e2fe2129c0010bf617dc71a87c30b99011e1ad804704a61b443638b6483f70004240846f078207ec1df46d18da200041e381f71eb90f1e000848108de31e470583c10b460f1a63cc48108de15c42d783c48da3094c0238b6d06ca2f52129c04706b6094c036865782461b1a129c04704a614762d78bd484a7094c03285af0b3e2e4c1e88bf684a70004020835b012906861b08bd480db01b41b3835d17a501b65de83611781011e023802d06b62f14363806d02470004240846f06ea41f41e2406d805a2dc2023c001005a0dac5b6835b204500b60b9850d198d00ae2fe85fb06424172000c1c30001001e2fd85f904a5000e03880d48003073c2fe85fb02e6000400183210d25000e0e7800121162ed40e681b917aa422463c85fb0bf2179c2f4842504c21b42000cf11039e2ed402b8003037217e428e84ed18f214cc2968bd517ee00ac2f5826103421a5413b800717060d94000400797ee2f5400383d11725001e023817300da) (ReplayFast.packedGroup 6 0x2404140bf82ba0532013c0270df60caa05dc4c30c3901b61818622801308a4004401d896213da00ac62b0c4900260b3814d091e058400a83db02ce053400e872d03f612cc3b8873700121f943ad401d803a059c0a681611d7a1de200ec161002a0f6c0b3814d003a0574036401d802a0f6c0b3814d0966133c37c8d9f0dee35dc1228223003901b63f687a709663ae2011c4530a39007639e8eaf0fa100560b3814d002a2e24191801d12be41bc22986c2803b01b400a906f0e0900560b3814d03921dfc0e484ed09ca00742a2801d03a60c7c27980151a4a0c8469c81c9186a0d7c2864015803a07242d0806d002a008c05f876518d500760e4801d002a008c11580bb012a07943b28c668a1b21643ed8015004602ec634875289e7009c2a984f30a1a18d42d9450d89e6072400e80150ec208ac04a81e489e7072427684e5045615120e4c223039218d42868023003a035401383211aa234f20e4c50d09e6139400e85790ed63d5c2a18cdf19d6088c2d681c91a9e34340dd85ec8ed70c8418f83848a1b059c286814c83570bcc2c180c903551d8642c87db0aae219a2f6c7bd0f92155c3d54027804e166e070814c804f15ec013876b091e412c2bd859b004e1dac2f68761091e20dc258840b099e0a3c3e247618eb61d843a645ed8ed6009c2cd857b0bd91dfe1ef83e310b11dae2cd850c804f16740ae859b10fa0f7c257815d0b3621f424584cf0df2367c2cf8321004e007400a831f0046164c2cc8d4f0ed61f0c10e822703ee1f346f98bff18391dae43e8f050fd917b60b085ec8ec3122c825459b8ec2099c2cd877e8ec305743b0857b0f42123c0fd840b0f2a0bd40b0876a8ec30f6c13387608657128419547f78c5637ea3f2ceb71e091f1679286f88f4307ec4524795909e412c45247439b46055a2f6c48f0962102c267828f05ea1be43968f250f2913ee1738fa0864b123c162908283cb0c8418f8eac82bb1d0c27d815d0c4e1dfc19284691d461fdc33681e50f290c96313877f064a17b46e44325854a0c922f6c627064a0ab423c85930c450c962fc8d9b098e1134437415d82ba07ec2268283064913ee0ae82c503f6123c22684fb064a3ddc35d86b30bd91e36172830e8eff37ec00447439aee1ad40ae81fb058a11347bb832509f7189c27d45ed895e11161ef84ce864b0c8419288931056131c090844489f7057418684cd02d207967788743023604642f641939cba1be20aec7a103ca13ec0ae878d032608a411187790efe1ebe0649044832712bc011801d01a613b427280150452088c0c981b30fca1ebc3e287aa8fcb088c11480c70fca03ac60c866305e2367c75f87d08fcb01ec3f28c890b5e306a3f2c1bd19d616bc640478d843605760b0815c89f707941158221044e1fcc3ec87c50f1a057609e815d09f51f1633687478cfe367c75f4743803a008c398c4cb061207bc7b441e58f421d3411581fb0ee2008c00a906f01721d6c16b862f05fa17e439880db0e6213cc27684e50642007400a80230452088c0c9873701aa1cf40d981e501620af43e2819b0e8e08d43a1817d19d63134620859f07a231423e2cc57188631641e8859f18b51e8628687a120de1d860fd87608f430f9c3a6476b83f61e822a3c0011c1913ee2fc900488c70c841928374878f0b742b7860a87830b74733414d829a2124144854684cf129c27d425383ae032c133414d878e226c11187fb0782204c1658253045608a483787c50ed61f9443a8463015612640a648438c6a1bba129c06d1086094c44d484381ea210c44180fb0a8d210e18f8325107b129420e47c39a520e8c6354791846a096217bc2f704dd1d9642c80b10fb51d861f387708d8707ec44346a78b3e0302349cf6d0d8a19ca289c0c505e2306227bc3eb099d0576070884900da144c42784a508a620f2070c0e102ba059c190831f07ea0e1409c86c3107a04dc349844910850576070815d0a8613dc25081fb0d4d13de070815d0a8607ec27b86a7851a1f2227bc63301c20c8418f83f5070a057427284f70b4a3724304813905b61b0c2e944fb86460c7c75542338942130c31484da82bb1a9c070c06d01c2057427d82330bee1d9227dc13d175d057603680e102ba13645cb815d09b22e64119415d89aa13ec013801d002a008c06a8db901a605742fb870481c301b43b080e110ce39bc31984db098a1e443ed801d00461d4c0698b89018e02ac623476581c2219a3b0c4a10e0b07ec43346d19b623a42353c321063e0fd41c1469386420c940e5c4c10879020e0fd884e80db01b404181cb0b5a1a4a0e5c5b100d9020e1b3835d00da0c842d685b11a6d01b6041835b003a005404a844f01060c8418f806d0396348409b81391962103c22b86a6839706e4190831f06ba34c409b813903963344656870719f91b0e18f83251be91a9e190831f1106015c446469386420c7c68d83611a4517c625085ab8982136a041c31f064217c432e80830b5641fa32ec36506d6346a2f8c0830cba16ac2f8465d863e0c8483f4643898e12122f8c321063e14e6617852586ba30a2269c31f064a37ba119c323064a134a0fdc253046601b60fd8321063e01b42928ba709b20d745ef406d83f60c8418f806d09b20d745f0452586420c8c18f83250a7241ec269c4d509a212120fdc32106460c7c19281fb07b6))) (q (q (ReplayFast.packedGroup 6 0x20b627784f90242179c261882b8c4620a62cf82328f730ba417287fe8ec3130c311445185121d82225c4a11b9216a42d28fcb00261bbc81884ef02ea004c00d802502f205cc01082550272112c60d902f12aa11443dc482188f216a426d479d8f3a3cda3fdc2e71eb50bee09e85f705f51e56162849902911e163b288968c3f0c0430f47819d32136a3b2c7950f0205e40b187fb1b1e1d9474b8784902b0a2414188008f2b1e040ba8795053e410440a8283105120560ba87810f2a0a7c82081630f0a363a409c5a903f920364058d650295202e05580ad0fb91e761628e388f031e043ce87ed1b1e0b9c17281630ef51e763ce87fb851220523cec88f0f021fec16c87ab0f3a0b9c25c880b101a19cc6bb8c9b02aa20a408587d0901b21dc7e4876c90171f243c047fb8f021f9c3fd88770d2a1fb43fe47fb8f021f9c31684c3058a1fec0b1845b0f3a3c8c3b647fb893e058c26d879d07b63e143b647cd8b1e16ca3c0c7fb0f9a0ba427c84ef0bce05d40bc828904ea09c4085829f06021e543c0880b1cfe35cc5ba479582f205cc3ca47cd89f213bc2f3817502f205cc14482710f9a20623fdc7f3050620a46b888208fe70a0c41647c989861f223f6c4c31d491f6e35b8f768fb30d2463247d182ea05e40b98f410f9b0a7c3ca47c98c5a3bda3e2c6bd0b011f0e2468f888f5704f43d54279860205d40bc812d04f11e1617382e30f091ef62468f728f5717e41848daa8f4f1aec35981c88f471ad412647a187e23cea17bc10b05ed1e5612a810714211dfe0bc81731ff51de61be842085f70bec3bc476182ea05cc81787608ef30b5c6d5477188d211d42688f371e8e19fc4198d9f1c6e3c2405487d70ae20f1217bc17502f20bda3b5c4ef00360fd44aa476585ce0ba43d1476198361ec23adc013004202dc6fd8be68ea7128477b83f30ada39e23a6c85104f620b239ec27d050e207239bc4ef02ea13e40bc826f04ea0c0c2f3472d82ea05cc2a181d48e1f0a7c137470b8ab61c2c311846908ea372415185508e170a7c1558dc908da1542028c43500a11c162ef85d4876716341d946678b923852075c0eb0cce133a292c09b1261114632e84510a4a309237dc017001a02e2361c1071b011b062f984930cbd1a561728f488d270b9c71c857e8d131a4c6ed4659896a0f941a483d88c9b14246e946499d3e19140e446258a3a188230ec5df0bb2070a307c4b30afd17b61638f748bab131c30e45bb8e26180a2cdc2db0c19161e26184a10c42147431143698c9a19b201ac369006915e629385bb03851526048808d005114762968dc90a920792286c5490a5e070a27ec2c7205903f66c680fd1c6d13de15a85f7054e000412a85d489e7031c1c783e117e900260048f4a89db002481a44e580123efa269c0091ee111de0048fe088df00247c541178012045a1e5c0090795078600481e088c700247be443580123c9a214c0091d0510260048586824b002409243cd80121c2a1e4c0091d8d0d8e0048d5e8657002476b432180123b1218fc00918f909ce004864884cf002430741e5801210d20e1c00909f900a60048028835f25542748396834301ac6f4418183863b72022c04519b1050e021833e80cb37fc13981ae800f11dc2fc847d000e0192042c5fb08de17dc23e85cf0ba2145420e40598ba2334c20e402f83ca16b4017405596962b746d98b42805f07940a18b6d00b207940a1802f176a00040ea8ba916da070415782b517f601546f08ba304de388202ac1e50b621674190402f801200045d48b6d0bfa17ec0ba802f1746021402a86591b8e16c45f28bf9030200ac387831e830300045d485150a1e2f145868bf2810b2db402cc5b106da2f92017c02f1bc22fea017c00117522db401781c10bee2f5402c81a1010a19646e3868917f2099c5e2850519da060420482430ba1099e00085fb054e17dc15a8b570a2a09542e741a18b62099a01ac0350d822eda0a1c0011752079415382b50b622f9418a8139026e09545ce824906562e0c0d086dd02860d8a0d0cba308ee11f40d08bd5087a10a456c436397460abc2fb85f9056a09bc5da8265158e2b1481b8abc865700045d4824917460abc2fb85f9056a02a455b826f176a09945638ac5157a38dc6d0858086471c742be432197ca0c7e5fb83cd17a9099e5f28b6d06c62f520f2c1e504cd09de110842a84cf2ff418f8c0883cb00240f281750bfa17ec5fe852b04cd07961308001175a07945b981c1055e0ad45dc827104de37845f08dc10d2a09dc764431f8bf617e478141fb93d60a0c4f641e583ca16bc5fe41e597fa00240fd8001175a17f42fd81d303ca2ee40dd87b91812149c133c4fd0a12301a0f2cab70b4a07920fdcbef03f60d9c5e741fb97de2ff40e9804306c20f245f041e598062fbc0008bad05721204153846f078a2e1c0fe83a103d629420e4c3e71ac5057617382c5091e03867c8814a804f17dc31a80db0579008e15882a304a900260708023001205a2011c59b004604f401381fb089a05742fb84a509a6366c2e484c9051220320aec46311250536162848f07ce18c2011c163029a118c01140bf85d23e82041c3010232388a013c009004e21543a6808301c2053424784b1017e133c37b86f90e3a367c75f87d90afa08743f940bf80120f6c1f58267106d009e05f80270107) (ReplayFast.packedGroup 6 0x1e14189c2e505ef123c168c7a7061d080e3e0849b0eca1d843fc820185ca3dca0a6c013045200940a688510ffe1dcc450807f0d761acc3b2860f113905360098229029a1fc41148025109615f40b9cea10e41053601287b902e607a43b28897096205320f4cf170b0105ce012876d0e7201fc0b2c3230d69036e24e83f509b5004e01284f509de139c0ba84f902ca034438f831506220c4c3a780db0eda1ccc39487390be60b4417880130e4636ac3b98bb90402080c3a282f71a25004e2f98733002605cc0108bab016e2e143bf81e90e7d036e0b284f909ce13d427780d10e3e0c54188831301b61d3e5cb8b991b551c7e0b2802509f2139c27a84ef01a2004c0108169016e1d943c4874910961f5c3f880c51e1202ac62386730c5a35dc122885082cb004c00d80210e3e1d3c0b287490fae1fc442280b7015603540648cc9188e18b44284165827a004c010831506220c4c0b28dab016e1d9c3f080ab170d1d3e38f874f02c21cb23a7c1610e911c7e0128013004240643ab875d05ca02dc24787cb0bda154c38f80250eba1d5c247874f0f971db46b787e68ebb1d5c01287390e9e1ff23abc0250eca1fe43f0876701360c34664889d05be1eaa3a7c48d004a406425783e70c620b9475e87ce8e3f123426687330e720b9425785ed004e18c42ab875d0e3e1d3c3ab47618c1e1be438987c28c1f12340e444d39aee183a225ce5520d906961838760804f0b1c18786b70e263a42012c025004e0c443a481a506020a0c3a241a5804a009c188874905c21ca4162844b0e8a0c0c3b981a5061d112e012802706220a0c3a44027804e08ac01285f7002605dc00d80210f960b6c269866b0c66112a3e5c7490f830a2439f40278f820094397817702f21f2c18880268f970094397828d0e911f06012872f06260b6c3a482870e7d1d3e714874e8f77382c025842084db108c13647b3894e1842272c18b09c9151e03480410a2e151a3d8c23b01e51a2e23a847312be3f4c34e4559892e0e3c23345078a12141c30445038c5a136a0bfc3a10a0605fc34585588f5b131c3d647af87ce1eba3d0c4a30f4113de2fd84f68ea718cc3a9418180020602268c4d10f651eb60908af88f5300045e845ab893a16aa385c6270e1515e60bc857887670c1c1d9477b893a3962023c2db008d1dae2848cd688c70aac231402b82ea00aa2b2c5651e5d07a60f581e88403080c100446f8bee3c6a14dc5f708dd08562fc821485230a4414d456385ba158a231c2b908c51d6e263861d0c411cde263862585ae0bf43124731847a16f2312c62b0c4a0052354c6271f950f5e172845b08ba0f5c35486e305263c82089c23b022633322c3c6290b0d1c8e0bb81790bf20bf415e46f5858a0b9c2598325061e037c6bd42fb891e341a076c2c501f641e206dc0c9018e1dea012c0250bee03b416e80db1b5608a433540db86221bd4182830101b509c6162907881b70bec06d80ed05ba05dc0b9856f03fa089c054872304e21fbc14287ac84e309c42be47238fe62142138c7230cca09c217dc025104a026c407827b1089036e07682dd0bee0bec17e87f70c5608946d58be701b62e1405687ba85f703b416e87ab0de903b60098021016e03b2138c3e71ffd03b6076802504e2026c17d427187ce03b475e8271058a123c00d8021209a1fa43d582db0fa61cc408c827b0fa903b607687368e9b12c4174814c8e6f0094422872d9d7a1f5a228cebd0fd10bee144880e84e31bd4076d06f0bee03b4138831505ae0bec1888dab08e23a6c2d482231f862d82138c6f508a2132c184827101da40bc31385990c451bd6012816888a309c422880ed02f205cc37a82db04ae1724396885a8deb08843a686f5059e1cda3a6c7dd10661fd42478d6e8e6f0fac37a87370f5e1fc239bc48b02ea05e43dc905910323bac3a646f58fae1ee47ad427188a203b401285f7045a05a409e830503de36ac16d82710fa61ea414387d684e3202c13887bb10660a1c4024271845a0c140ba817709160fac13887370b3e085c06186f48e6f05d40b98c0d1cb633aa138c7b704e20ba43e54451804a026c4078451108a05d40bc816904f63bac4124451804a05dc0bc82d7062208ac01387c081db04e439b807b004a1144405875b01da1dac43883ed0126215a3b5c3eb07d2024c430475b901600943318d9f0ed61d6c4078ebf0fa51dae43887dd091e3b8a3adc6631b3e1cf61658dda8e6f01ec012813908a21cdc3e087bb0f62123c16583eb10191cde09c8451026e17dc39b831505ae0c4406d8daa8e6f05d40bc822d199a134639e880305022002228c17902e6375a138c7c10f6e1ea43dd87cb0586122c82c402582ce39bc319875b08a21d4c405827109ce004c01284f9100613442e98109107203ec62544d18e6e0a9413886330eb611443a988331cde1f5c78286770cca200c40584a10bee13d427784f900420e5c40a876b07ea13442cf882f090a33fc1fe85e70fb220fa40ac3e102e633ac0be87b7200608843f8473784e218cc3ad8753106639bc3eb8f050cee1b6424c880b094240046e444519cde09c431984a10bee0b6c6e48fcb02ce058c3eb882110661e241678dab05c23d1a138c63304e220dc40a42718c6605d40bc8451053e09c4416826e88a320dc2508dc90b4a16a42d58737026e114241bc2db0895)) (q (ReplayFast.packedGroup 6 0xe440bc474585da1dda371cd8d093637da30bc1610f4911ce0d284730ea2069423981631faa1e3a239c1630dc611cc3c983f308aa113c3e487970f321e942d585f505d212ec319879f09361c7c30b46e38dc612f43a28455089e0fcc3af87630b5618cc3ad876e8e9313046c8474588e61b8c3ac433b864200a419d841c8e7701246c346e387ca1e221a8c3511926137c006834088e7058c239465586821dea239c655098618b475181a50dc61d243a7872b0e760f7423946e38dc61d4232ac6550ee11cd631984da8cab058c2fa8745034a39bc25d86550e6a0c7418d876c8cab1d2432a474582c606943be8765092e17cc18e831b0ee612fc3a2465590d21e3c17480c707c219523d3c7770f3d1e2617387768eff14cc12f477d90ca1d243b747738ee61e3a3bbc0c70ca91dce3a4872a8ee306943b2c8690e921dd23a7c2e505ce1df23a4c3e90cad140e270839686af0cfc19e800d06ad11ce065865487a70ab41528434860f0c1c21a41a587ea140c0d2831d0636058c395879f094208cc3d285f507a61e4c31984db1bf611cc23a84ab09821ddc3bf87710f2d0f4e37183d28e830cdc7664739825a178c7ac46e387c2195a281c6e3034a1ce40b185030f491ce61e987390dc606940b187a50f2e36cc3c1828304121e1a39cc6e3034a058c3cc87a50e72140e261849d0a051bc619786f08dc7126c25d86e28e7311243cb46e38e920f4a249c6d907550f4e0b381a502c61e2a0d2c3f509261b8c0d282330ee50696249831906361d04119862907b60fbc3a780c70eb212f439c873b060e069421a857b05ba0f4c39a90250dbd1d3e17386548caf0c5c18d8fc90932195a32ac319063612f432a81568e830b9c3718775097a1d043718493018e3cdc33f86811b3e193c3a7887b0c663bdc7e5856d0ea611d416d8f8f0152206c72688888e831b8c18c831b07b612f43ba80c70caa3cda371c4930c661d9425f831906361d041ed83ef0dc61d623b8c4951bee3bd23a0c7410ee212fc17a85f51e6e19fc24a871e8ee3124c3b88dfb0e82128426d84c108ea11cc17a81670efe1f7c41d87859af23cda3bfc32f0d3a257c09c905f1d811dc6249876510d6059c37788350512201a3a0c4930942136c23a8765097e17d418e831b0eb23f2c2b682db1f1e1d043af8e25092a37da3b2c4930eca12fc2fa831d063639bc39a876d893237dc7824765818e12fc2fa8aad0cfe126438f474f86320c6c1f083d48dc7031c1ea86e30d0a2ab239fce2d074d124e39f87650e9e124c2f9831d0636362c38884bd0d5d1d3e3a7849d0eda1dc41fa84db09861dce0b388528ee3059c31688528edb0bd425f85f3063a0c6c0b3874b093635a479b47678bc6110239fc4bd0e7d1d9624d831d063617cc25e84670d7a13f23aec39306411d6e17382c70be60c7418d849b1e42119a3abc5f3063a0c6c420874b0936119c3428e9f0d0e214c3d6881e8dd73904375474f82ce20ea3a4c5f3063a0c6c3a2c7c508cd1cfe0b3876f109a0b147914739897a032c18c831b07b60f5437186850cd90f5e2648e68834314cc0d0429381920b941f384af07ae18c40e482931d161bda38ac6150e291cde1e5815e8e67026c492472f87be24f2396c09b129d149661e81bf1a29117680a8b528357149422e81aa8e530074391cdc30e790bae1758e8c8e3f0c6c18e865e8de3128c26e8d8b01ea1c647dc8d888ac315840bc4625a09e3d0230ec48d1cbe3a222dcc2c7091a39548284587899e12c4259854988a6271a292c2f307ce160c205451d85ca18c200ec48b00391436161904c89f3149456d44f5809639c2277c2a91b59004e009862489db004c39b44e780261d6a028c01300a11346009854888ef004c286446f80261872228c0130a3910d600985868063004c0184429802613b2204c0130b710f3600984768537004c14d41178026045a1e5c01307950f26009843486c7004c237432b802610a2191c0130811049600981248643004c1e6427980260f22139c01306c5099e009832a842f004c19041e580261bc20f0c01304e5070e00982668337004c0f241798026070a014c013005105de3d0847b0d3905d62c1825282b3129c7b0414d85ce17b2069c2db0ba5034679c807e804b0ab423c8622804302c47438f04803706ec68a401380360344010801303d21dca009c02100360344009821d004a1d9424d80d30b020ba435d8d6d0d66183c3f040d388a22272010c01304460084422801b10a208743eb874901a23c243398d771d3e058c3c440218026088c10e80208037004c10e82230fda006c42280218e5a1d2200dc0130fda088c0bb81750b1a0c1c10b80210036034c0ac8025043a19ac0bc84ef0bf2139c27c81e105be1f4415f80d1029a12340cd87d50e66080e17182d0833700940098223044208743f6866b02f213bc2fc84e709f20c1c0f0814d051a3af4397414d8ece026c16f40d180260884111802510960a343e34013829a17e40098227045213bc27384f902f2034409e8309001213440098229040605340688279107e058c226884481a3004c113822904061edc3f8802510961d240a684f509de139c27c80d10f120bc4062832303362074181816905a61dc431686230b32328a191c22902ea32443168168840705340098229004a1d940b482c50f560b64101876d0ffa) (ReplayFast.packedGroup 6 0x3dca249c94b08ee088c47b4477880e19b218cc94d063206c447b44679d420a62228c18f1c8a1eea18dc23519c90c6618d8909129a12fc17a82cb06321d9449143198632059c4a4431986362424165894d097e0bd41118923061e1ad46bb871d155a0c6430c431b929a0c6c4a4846712960b6c10e88e305ea088c3198fcb08a1119e23382231245119e24d82f51ee5114649c8f4912450f760a78c848637053c2668c8486330f3c192410f82c622da07bc01300b636bc26e871901de03dc6b5810f1c6e33e433742998e423bf2101c49b0962069622984cf1282115c1ed86f1125d057e31b8b071292114c4a040258c4e0f02009c013089a057c01280c307ba1d8a012c15f002611340d28841058a0a64012848f0e1204643b182031045057e14c802500260c2418c831b02be194c06189d682bf004c257846708a2115c1ef87510eb2057c139876e88cf0a64012873f01860f76009831906360f72228c01308a6009414c830906320c6c4eb84510ebd036629980d888a3030c1ee42998efa124c012813d00260a642fb84a508a221ec3a5889509920ff4242839108ae21a4685812906ea14cc0f0445189260694429801307be195c3ba429989260a6445143dd87ce194a18ec6730dee1c4471b8fe3099d0a6600984af02bf17cc009848f063a0c6c0af4025804a004c14c844d0f310a6601281a50f16124c3d280130eee0a0c3d68786834b0a6401281610f3e06940098777089a12942768798853317cc0128013091e0a640b0877707fa115c3c784af0ab61c7c07a86f90d3a1dc214cc74b004a1eda0d2c0250926185a012c0130966123c18e831b034a0a64012801308a6221214cc0250026053c22885f305320f743b74451804a004c259848f063a0c6c35687191b161144212877288a3009418d831d0026123c25986ad0e32119c6c5889107fa1c7c37c845710ca1a742284467802612cc247831b063a119c33d802501ea156c8348107102d11462228878834b17cc0afc6ad0e32362a012c72b0dd60ff425281a502be131c18b8ed3066618342df84510baa1c14012445188a211dc21d4333898e0a7c15286231da2139a18bc4c707fa12942fb86091b92171414f82a509ce0ccc311415f8dd6069437784a50e56004c25984931036115c434831701ea3e5c43d815f1d360a24429415f8926057a18bc4930dde206c16584a50026123c18b831d0636052433986af179a2e7c14484191e3e214a0d2c783029e06940b44783892618ac3c147938a2a0cf23bec4930f36004a375c6eb0ef91e0e37587748e97113400946eb8026123c375472b8026123c39586eb87ce1baa395c013089a1d8a249c013091e0c7418d84b11d9e1c8433f86f9099e1d6c3d387ab094a1d2c009848f063a0c6c249867b1d9e1be43dc81610cce1e0c22b90690f1e03d47cb8793003a1caa3dcc74b002611343dbc1610f311eae3a587ab02c2004c258848f063a0c6c2fa86ad0e32362c3cf47ab802612c4247831d06363b3c37c84cf0cfe1c843ad47a78e96004c258848f063a0c6c76786f9099e19fc39081610eb61dda3a5c013091e0c7418d8ecf0df21e9c0e4874a8f4f004c18e831b1d9e1adc05f415f8026123c18b831b0aa615bc0af479b88a622223bec01308a61d7a25dc4a503c21822249c013091e0c7418d85f50962119a06cc65101b201c4384415f8fd602c478284930ced004e0d28013113e12ec0d2815f108e004c44f82c50ed30ba43b2c30f0d6a1b8e38e8e7c8ab70c7418d86e282bf06943b481a502be126c44c849920de21ca0afc1a506360c74009889f0bea057c233868502c23a7c3cd415f834a004c25d889e802706940af888100261124445415f834a057c44c84a50eca211c16b862b0c1a1bbc2df8811034a057c44c862b05ae183474d850f0ab609e42c4805104fe209a3b2c1a502be22640d282890506204402388268027004c0d2815f0c4e2262009c1a50026131c31082fd0ec900962fc8623004a0a7c1b184850757152c6e440159f7616142374013834a178c41385d90bbe057c44c83170636004c4408495002a325c2c2846f04fe204416d8fbb042e1df43f1860b094e0b3c2a9887301620eac70186da802b0694263815f113200543b2470b8b0a1c2a009c1a502be226426380130ecb1d94423479787fa132c21f476d8bc60eca0afc1a50ed206940af884701360a24408415f834a057c445849b0be60c7418d81610f3612e435787110ed2026c35f881082bf06940af88810f5a209c0b0879b05da1da404d88111f1a36ba0afc1a51b661db44084125899204940af478983ba076c721477d8c3611423bbc4530f2d1dce226889087971c241eb807101460f2c06a4771888a1e4a3b6c09b0ed11d960d282830512209c10488108eaf162438247458612178c5c5473f8612275a239c4af07a90f761f387a68027129400941a582ce0f7423981a51062113c42043dd82ce11cc39f885307ba058c3a5878b0e8a20ec24a86eb863a0c6418d8777018e12f414c86ea8e8b1eb43a2881e87bb059c239873f10a60f743e4883487bb059c23981a507ba20c239fc16708e61d5c41a85f508e6069441881630e961e2c1f484bf09321cfa3adce95079e2ab23abc47302ce12ec2608ef70c6621340d28831084a115441d81630eae1e2a39fc317063a0c6c056873e8e9f))))) (q (q (q (ReplayFast.packedGroup 6 0xa4c17b87530f92110c054832f064a0e6c31b831905f60c1a1cdc58d1462298433f8d9f1c990c9652489a9164a2cc455c8e9e85ef05d40d28633058615b41f984430ea60124737905f19263bdc25580a90f920a4c7e582db01da0bdc31b83250736308c1448ad8873702a4076807b012a03941108746864b19846bb8f37060f0a244ca42f793522cc458980c705ea3eb2161c293060e03b40ba81a51cde1c14192863705860bdc7ad878513750c9658e89a90dd62cc218cc28915d90c1e0ba81a5046618cc250859f0b5233fc6e442f794b21bac4ba42c396a2272c53680af07c23e8a149c163034b06943a58b2c834b05a4161832501da069414941779c521e840bb905f0eb9069624783e703490a4e161832502ea03b4322862703de03042bd8ebd05262882161c17505860c94076821d05ed038616280e085ef0b743548307058a0bda0d2c6130a1a069217dc6e304990b0e19282c30e9a03b2161c32502ea03b416182fb0c8a07bc0b442fb81da1c1405e817505f60c6431380c107ce167c635431996a20c1c7a48a6c85870874076817505f60f9c2478319058a0e6c3138563094a0b0a18cc48f154a0b1418c42c388a60b0a17dc2fb07d626ec2968aa4864b05d40768325163a1d442068b3103860874549440d8c4e37ec3a841ed8d360b0417281d703da3f6a192c0ed02ea123c0e486f70df2367c36b84af091e02b46ed873d028e39ac376838f052a2b3c2a986af160e103459242fb8b8a0c947ad89ba85873e6c55542078586364a005c6710015069617d8a6c82eb16040b38581034a081c53580ed165e18644e4861716ba05d437a8ab28c2f069430c85810c2e1f245a7461982c616060d2820701da2d6c75e8a6a840f081c0b385808c2f06944e48b2f058a1fb455982e51e8e03b22c0c1a5165e069407685811faa27222c0c163040f08a410342d18596052a103c1a516b603b459782d1040e05744e4420787ce081a168c1a505a22cba296c4b3078f0b1434942d1834a0b145ad848f15660b9416880ec840f04f424782c5209a2d742fc84af0c620b8c5848d9505122baa0d2c1a502ce069407682070fda0f1c163849b02c618dc6b6830f0d6a35dc10e858c878f069410387ed01da2cc40b189a91d3e19fc6cf8f09043a2922103c1a501da081c2968307078e1ad46bb871d02c61d1c2c086ad0afa2612296c0ed058e058c2e287c90a5a3e6c30b452d8c322a92103c20716622a4c0d28163036226a2103c1a50f9203b4549852d16390696103830d0349081e10381a50e9703b404d828915d1191675e8a6c840f1d2c10380ed043a08841468ebd13b9081e10381a51f5e2ac2183c2e9060d081e0d280ed058e081c2e28644840f03b4103875f05ca3af4510420781da1d7c17082e905ca0b8c55a8a890ec6046438485f905b2081c0378f428ec70a2453e475f858e191618786450d7506960d282230e951d663178ea28ea33af452441938326072238fc71f08891916359860e8c830724322868689a712342678dbf0c81007638f801c834b1d2c0b081a501da08a47b58a68834b03b411481a51ed628820d2c48d034a0f9c26941a589660692269c4cf1d761bdc26989748e9703b4596848d088e07223a3c0c71ddd1cae3a3857e8e3f1be46cf8ffc8e0b02b40558a588deb1fb45ae82e90f391bae1f080c70a391b8e78586b48a5b03241f080ad0a590fbe1f78e8e8b1b16344ba46ad9e6e272a31bc2e905ce272a07ec3c91de1004e00980fc8017004c00544118026104230ccf471309185e06889ba8b8b0b9c17289848b1b3a7c5364581955a19b455a452d9ace38da28ecda315590f1e03f858115690e6e8268ab5063312bc28e430785ca2ad2101cfd7073615f20e1c3e70355057637a815c834b26143d7897481db070c45b816301d9043e16c8185046a3fea076c0ed095e2522076c0ed1292070c087415f85d20b0c7f240ed81da057c313894d02be03b4247863512460694229894108ae24bc222893916b20a2448441a58dc61bda0afc15f0406238c4a580ed0c5e248c0d2893907be0c1c30c41a5834a252a0afc94d0406238c247815f1272111437b871d0afa18620afc94d02be252a101c94b1db624e40d2c48f088e06920afc447040503b618c894b038622dc076815f129a158c252894101823bc42968dfb1272123c1e38585042e11144848f6f0df1057e07686190632252c0768dfb12720f7c1798319129603b41e084a5128215bc24784cf0df2367c712890902be415c491430785ca0b4c2478630853b0f7c2c1904a81db070c45b88e3060e248c2c6894d01da24e434a8fbd11ed03b60e188b70b1a253418389230632252c14e82db12120304778852d03de15b42c288f709760b9407689408b1b0c1c49188e305d216347a489388b1b0c1c49182e90632252c7e5856d05b6242413880f501f625040bb85c48633070c45b8319129a03042c688f7060e248c249c2e50f790c6618385b912450c1e0e18161116d070e30b8923058a0b9c0e1849305ba0c6431b830711ee195e79c830e8c6f185c20b4619843a23da30bc229038513f635b84fc8b8b115c497455b8e221f0a0e1c1c31246238c18c814f0ab623dc3f681688ab70b9c6bc866c8387124c471831903862524259848f0386252483789391e0a370c22244939296124c491849b05ce) (q (ReplayFast.packedGroup 6 0x1630d800480eb0ff421d80751b2106ae25183fd035605a211cc4cd02d2087402a82198006411c1fe84cd020e046c68583d702a62d8c0ec863b04323c640fcc53305b217a47a684f104720974210858f0316387c1b781f90b6508666858533099a0fdc1f3850d12aa391c37d80dc83b30ff4685811b07ae14cc11b82d90e7e157c2ec8f0f00e2330c18f83cb031a1d8c0bc41ab827a13242ba83fd020e046c68586791bbe00c41eb41539db2024c7234055899a01540b441478412267207dc2e905c6268202ac21d058a123c0e486ff0d7a1e3437c8d9f1ac203d482180a91f921bdc38e800301f6051c2b881530bee369c2e385c1027a0c3c02a82e1025a18647114153858a123c0e486ff0d7a1e3437c871307ce41342e24147a0a22aa207dc55f041201563c6830f05c6162c146818513c5005626483090c4e188400a80c0800b1594237400380aa001424780fb12020b2c229892107fa051c37b86f91aee1b146cf86d70e2641a40a580f501521efc48f838f07be36bc49382dd094a107c7668327066e0e942a98003115e1dcc0ec81fd0432386a001c4a5027a046c1778002828f12bc222891f0c6e09cc49340fb851213340b4800501f6123c02a8147121a054c4878273120a0a74308415381f612943138562828f0a0c2dc88ff0e72243a07dc00508a61e12002c0550356051c00280fb091e072437b86f91aee367c39e906901ea1efc4d286490d0e2c8c3d68af481f7015400283fd028e06ac09e84c907ce123c0e486f91b3e1c4c39e906901ea1efc1ba8d0b068e14cc6d78b210bee1294242841f071a16fc32980c30eed00160a381ab000a12bc1f3848f03921bdc37c8d770d8a367c712839b050e031c3438b2b06a62bdc263810b075500160a381ab00aa123c16581c90df2367c3898e2501f6052c0548daf023600145944147835601541f384af091e133c37b86f91aee1c743628d9f07820a5456985f7094a0f644c680c70d0e054c74f8abd0216051c56a43d987fa04f42648485071a0bbc56a8e89157a185409680c30dea0f5a177c3fd0e7e030c17743c18356114c56642ef88e60d1c1ba42958c6e3ff45654147898e0eaa091c48f095e376c056838f028e0a5409186ec83570f9c2668169091e072437b871d0df2367c7e481ab00aa358407a87bf05120a0c560873907b106ae14482ef08a606aa002c577094e369c761800507e20f141e181e51d6106ae57381ab043a29ea177c48f03921be46cf8fc90dee1b1425784c90e7e030c17782dd0506046c1d586a915810bbe39f80c3091e072437c87130dee1b1425784c902360bbc1d5c5e307823c52177cf8905dd0d8e1d583628ea3178c13a46f5868e11ca31bcff90f7d0f668288ae2878311042bd834707b101562668055091e18dc48e890107c612bc26786f91b3e1c4c71289211d3a249c1e081688c6f015437a83e30c6d1c9e1f189028deb133420b80550dea115c45846f58e4e015437a83c112591bd624784af099e1be437a83fd04f6143430a87508e4f015422b89028c23087447545d3898e1db21cdc9a71c4a263202ac4cd00aa05a2143c649134d01561f3805507fa132409e802f099a0f0408d850d1a160f5c39f861513ae14cc723863b060a3d341cd8227050d0f0609e856f094a0b741e086110c4e046c001c21d00050e6e2519071090a0eec1d680dc86b306ac2e940559fe60874266805506b20fdc2d88dfa86b301541cd811b05ba15bc39386150a1a3c3c235847b0c22361c81983588e4f0d646d384a7048e3ac4819873b07890e6e39f86270736143202ac0551fe51a9e2d886a680ab115c08d8055157e178c384439b85ba11ac201860d07363722286c11b0992342c3bf843c88bb115c48e405588ae0154174848f08a63dcc5a040fb8e7a41a407d8b1a86b3123c81f84571a0e1dd2177c28315890a1e24782870a1a0d6425882ee86b32b5457e827d140d0a1e2478287096239f439287270d661af422e84ce850f0d643c38f9b050e27a23c3c27b16090d665718f9b15050bbe26782ef06b11df63be894688bb13341f5845d00fe3fda37acd9f0e261bd47c489451c4a24323c2c9210512241a3c1c9210506245a3bec90f1b66254a3bbc73f0c2a17a2131c13f04c506d60da813a8eeb2c645508f9b167d14b629680b300511dce33688ee8ee30cac0bc818d0b150bee3b882fb11811dc6143828111fd1dbe7c18f2c8ecb12cc804470988823cb471d87088b2315347d9456b88a62a42097c12f024e00a22afc3090abe15ac23784e70b223cb23b1c5850aa11d7e22989168ebb114c49b4751851223fa3a5c37302751cde1ef89368deb24844938e3f12011bae22989468dc711ac70c46ad88a622d2322c4531241092e158824a8a5b14b40144637923a0a244814619846a17940044617868a38cc28585111c39174e7448a8485df0bcc17745c5955e3a4455d45bd860a1cda2c6cc7f1c36106a001c5f709920ff47ac83d70b7e121429985e903c218541ca80028b0306bc24243ed957e0fb406ecc37193e037463545759da21592296c31f0e0514361f69028888708ec137440d880616f2183c11f060d0e6e2ba85d2864b0e5c27884e90bd10c6622989a6860f045401442fb84f6230a17bc22903490b0e1658f46852705840d2c175034a03b47378633058615b41f98fcb05b6) (ReplayFast.packedGroup 6 0x3409846b985be0af2355c5930b4e030230fcd11037a30ea0e0ccef038230e22f5c61f06ce0db461445e1809a0d0222fc45f12ed16fe7b290648acf25dc22f8996880317ac7a6853307ad08ee150870e82e308ec080840080a3189c385805102e1117e0be896483db367c771814508be07b22aec2891e6906260eb84a90d7206222acc02906421562273c38f0dd9002638586270bde0024273846f0b7e321a0b8c70b0c4e12ec0f0856702e209e2272c6270eae15721ecc70b0c4e13944ab85e107b1195e16282e70cad038624c80e087533a141d440ff81fe040c01445ef87fa17ba0b8c3c91bf905be0b781710d551bfe166844a8deb062c01446d185d21b4473f46c187f61b02376c4b51d51199e2488666886b0b6c21a46eb8d9615fa354c49d083d16ee16985ba8d4f15ec03646a58d0a151a2e0c5c104f119e613c8dc88ccf17d41fd8e531cfd054605881511e0919163528f048c871264821461f9a460dac619401381de004a2edc915150e1ebc51d44e58c4e1c2c272805189be01421ecc5db079209e41ec40518b12014230cc915015628ea147c28f1bb5185e78288e084630f7c11842a383be171212cc2b105460962148c2911fb5184678288da8c1b183449f40f79b5e1c446bb8b7501ee2ab2306cebd14bd17be2528ed3062d0c9e19383848b8f0fac26945c585fe31da2c8c0b111510c76169848b063915de26387588aeb18bc347454f8a9e0e5a0d5c1ab087515be0568ee48ac702b405888e88a9f153c15e4559894a1d021e0c4af08890e961f383c08247048c1d2429d89160a722a3c5f30ab11116245844486eb18bc1ba40098c4e00220e2c1c50a8d03ee17380fa85ef000c17b455f85ca0ba4173898a8abb189c38582db09ca085c235860b0ace09e42378f78852b0f9c14a44e585b6085c306423185e208c2254c2e5049911ce3d78a4687b30b6c2e3860a87830f7c48f43bf872a416a1d5c2cb1a090e9647e80cb11790e6e11b84d086eb16141a9436f89460ce420e40f3826e04e4079852c83bb077422043598a8205e21a9c2fd09cd01ce5b1807302421d9a18fc5f90c850bbe1fe883c849f0d3429384408473138c6da42198bca09d20eec4030bd1076e2998f4c814f076c05341b78bba05e2092c403024906ae0db843c80f30d3c03c418d8c9a1102096c6dd1c8e09d2093c1270f6104962ee87308247031c064898a803f007c0088fb10249000e114800280df010c832406599d606ec684401b803633ca02ace2b08750056198838280131c2c23781790b121752002c38f019631ea001c4cd000600240d5821b002a015448f848f000a12bc22289290dee1c742be821d11dd00560048003099a06ac2668169043a08640044005899200240028ea3049d002600480550c8900262668169002a15c402a8003043a048c03283e7091e0024258901306b1019616c8235025a0c0430a904100de01940c28cc28247000c00a800500aa077439f830909ce08742b8818d1fe5005610e80550246001402a84cd047200547f9423181961d92002c21d00090766264811b0b7900160018005208e133431d8003000a13340ec8168800b015432284cd000a18ec2b785ef00060d4c2538da70b82171c18f816907e208dc09e823105de3d34299828706ea134423d80b307890d4e00280550247123c0e486f70df2367c36b8123038600262298b2a800b000c2668009063e05a42b8873f046206340024009863e13342f780030472002218fc0551fe5048e5488123151d0b8e252866685bb0e0c021838884e711ac78941f9820e1efa0adc457126902d633688f480ab08740fc857104e6133400181ab02d2046c264866b00aa0b8c49683f1044e02d421e846b08f611f420183bf05ba0cc417740b5846e0b642998b63069e02d40ad8f0f20820c7c82442ef86021862171c1f9099a000c0d5816900aa24b4118c11b0dc63ac42b883f11f8a0f1411880b5846e0b644eb852d055602d216ec2830ebd09ce266800303f206ac0b480550e7e07742af8273125a063423741dd83ba15720c6c3f105b20634198853f1986019c1c542738abe046c38486e31d623f141f883c5046302cc06a41f9899a05a408d8003046e132411883fd020e364421e853303f20c142de89d7001e097c268813a83f313340b4811b099208c41fe843d1b22000c083824f208e18ec0a98b6304e6187c0fc4273823613246c883fd087a391c09d424f899a05a40ec800284630874118424b8ede05a2118c4cd00aa123c11883db1a0e1bac11cc6a702d108c602a848f046208e400a824b1a0e1baa00ac4cd0cd605a400182d90bf21cfc00a80c11de23c3c30b84a90b0a16442378dcd0a7e0e0a118c4cd02d2046c33580030bde08e411380090c7615bc139824f04610a561ef893e849f089c08d85c10b8e093c048808d068a37fc75a861f0bd1093e2e082d902760a1c12785e9042e0c047d54231823608dc26482d904624154235846d087a0d3c5b1834d063e00a430f85e90cfa056c82781f7014d0a1e2998527071109ce2b786e31d62110482a834d042e07742ce855084970f7c3ae400982d219ac16c873f0612157c7878c8f0c2e3ad43b785d90012138429f8e610ee100262ec861b05b211bc00481dd04963d4c2a8900f0146139211cc92d00ab000c2668055035608e212ec46f0ba9))) (q (q (ReplayFast.packedGroup 6 0x374c2878ae51f7a068c14e84728347115c0d141ad93c23af446841a393ea0a0c4fe411989960eca041c231088e08d40d18139023233340d680830902096c0208e3d03b23742240c235023233340d680830b6a37ac38a444782c21aac08d848103b108c60b082310a72040c12d80410276046c35542318462076429a42318462058418281030d56132408d89d7085614341fe9011088d14e635581d9846e076229ac1610d551496081813b0856308412d44478856097c03e442b812204ea1efc617126d0b8e37785a7160d08c60b086ab04620c144eb80cf019a03fc11b82e30236058409d84d108550a761ef829c885724b414e870f0c023fca203c611123d0bde4ea828313a508c62b6830513ae033c06680ff046e076408d8231027600fc55342318b6209c20fcc0ad0c3107c616781f11dc507762118fed038714d422041578cba14e20a3c46b1ce9048e2928e1118390386167848f029101f60ee843c803b18ac377400385ee000c070815302ea18d483780ed017a1c1406b8747188d000e070807d02a605740a381230006055c11884b1038622a400e897883873b6c2c488ba82af131c779862f0b3e16641ef8d4c8247210c272800302461be46cf8f050c15048e245858707d61ab203ec15d00fa03840a981c30246000c0d8860c824741bc00182f1036212cc09181570cfe367c203861e8387131c779862f01ae16640658ca28027004c0aa407d81c205740a98003085601f422b84530bb607e44db81c3116101f600182fd0c5e131c3108b8f0b26177c2c2859f172a01f435687af0c1510ae45987af12e10c7645d8ebd12f1038607081a48463274476d897a828f122c11840e181c2051c32b815c862710ac0d5429d88a6115c59c41478626051c171901701c2057414e823102b90c6600189271db6236a14ec4b30006247c3958a44828f0c4c0ae80e1028e12cc18e84531635051e2ec84e50c610386189815302ba0c6414e814705ca12bc07041478b7227041418146853b0a744df901b05ca172214ec4e505c63fc414e85488633054c18989a5063226ac22383c086330b8c18c4313834a05742e3860506260bdc247855b03f2032c336900b0cfe35dc1f187130d6a3e242548a548ab719b46bb86b50952156c2298a6486270c4c17b84e5036219b46bb86b50952114c53346058b8e0574302863d0c1e18c231ec3130c63114c0d88b2a8c0b171c0ae84e50c0a183e24781f90c1e19b42dd867e8c1f115c58b460589ca19b433f87131b1617662298b288b8f05740a981a50c0a17642e381f9091e0b9416284af0f7a18c41f189b48c0b171c30285d88c17114c4b946058006401c35d86b30d5a183c80645d98b8e26ac18c863708ae268a2e3c5d9091e15b458384e50006171c0e186ac8bb722d40e189c68bb315b458383188b930f7c2579056863b3dfc18e45c7917a35bc4bd456b850623620aec15d11d617240ae815312fa12cc2b58a810b8e114c53c8a7b1d76115c1ed86f114ed15ae0ae856b14ea054c4be848f089a29f42ec84ed0c922a0a2ecc15d094a114c53d456b82a60574103897c8903040c09d415d8bb208a40a9815d0bb215ac259848d0bfe12042ed88d505a6113422b8175143607e450e83eb1d6e376a2edc4810bfe3b6c226845702ea3dac47981f911e112062408453143d120622984808ad715ac7b588aa89fb367c27e401380b6004c0a4415d82a6057430285db11f608a451280c707ce41122edc4b3108641bc226845305ee23d45518589143d15ae114896882bb054c302856b152e057447d456b8ad6176c22684531556011c1418a888ad70b8c2b5848f08a60b8c84088f48c0b26242268453130a0b8c4c145db889a2a4a2ecc1530435172e09085e504ea14dc22045838c0a38a2138c2db1f95054e0a9827102c223bc75e87311431120675e88f4881713ac64641538e62054c138840b02c22402205c15304e2058420544738b6216b4032440b8f5e28a21ebcc1d198214920a9c16104e2102c35581610e7e030c3a2811b046e000c26585f9027a3c3c239815307ae0f2c1a38461074a194c1c789ff050a176a239c45308e6248203ec5f908c21764237839300fa172c31e80b6881709c40b084811252123c35582f30b06115c48e840b08a60e940fc892089031cc40e187af149d03a624080e88b130fac75d449387e21bc2189c2db0b110386162848f01c217b41d0863084e309c418984930b931cc450b449384e20c4c75e88ea862709c41898493061a1aac171845311e916262e4864a8927124c001858889270c4c13888fb0b7223f446a8edb08a623cc47a84930b1311340ba44938e7e0ff431b850c862709c418987310b120f9c384431384e21cc43b086ec84e3124c189848f04e21cc446b4271858a12bc172830d0d2a09c4318890501ea11342298727034a1efc48344938626124c305830d00061aae22681a48c17182c2c4c2db0e16189c2c480c08c170c342268453034a0b8c470815f128d16262c482170d56182a387c45708a62d0a249c3130925054e1fe811b07ae054c685449389261c3c4738731889a0bda387c2e5061a3d24138893d089a115c22980f5034a24cc3df89448e13123c162904d1d7a289a376cebd1449187e5398ebf12a50c4e16283128677128c19d407d878601f419c874e8263187c67840118022) (ReplayFast.packedGroup 6 0x19c00d800301421eb406e8637146a09fc52040dd8c8228e2050c0cd0146006c067848f03921bdc37c8d770b760282067c0a308ae019c00d88e709262372066c0a308ae019c00f801b12f2124c4b740a3a0de0352050c8e71d3e29ca038cc8b01ed006e75e80d500ce033c05180dd00e2000c226817507fa028417e862f0aee15d42638b8f06260dd4115853f08a2006c0e140a1891e12cc14e80a11db6033478240a1920a1d54050893c81bb3af403380cf0146035425286351d36154c22680ed09da037472481b1044623ca06ece49127d028e06782cf091e000c033807101aa41bc0bb856901ba03d40a48101020a0fc4378844d02ea0ff40948cd70b9e3f142fd8ccb0146131c75e80cd896603344a940dd9dc21a741ff85ce80e3033c03380d50006115c75e848f0966240c07480dd1db636bc226892b0e221c6426e81750d6603d41fe84cf1bbe0dbc2e7807109e224d4317835281d318d483784a51d3624ac2a98e4881bb3af449940cf81aa08ac00f80dd019e05f475e88a6819f007c06a806701d2033c08d831d000611443178493017a338c62a411b81aa033c06e862f00ce007c001906f001202f4671822b08a231540be844d12c5033e06a822b01ba007c24780cf0d7e1c646b58ebf0516229a067c0cf003e0c72067c0d504560354033801f20de338c05e8635019e129416b8003032231540be88a712ce1ca44b040e9803e115c75e88b081bb007c067406780ce114c47080dd03b229940018193145d0376033801f08a625cc47084b3000628bc06a906f14ae122c06e40b58a4a134a033cebd0006007c06a845301d2241c247811b20de251435f844d0e2205d46bb80670efa15dc05a411b891e12cc1ef8d9f0df21cdc267406789661c4438c8d770e3a1acc033411786aa1102067c003019e22b2088c2f505e22a62078cd471a460e8c63340eb896603761f5848c81ab007c10d40cf80063af44b540cd8ce6367c03890608143187407b40719aee1c743ad40678eb6133a032c14101450116084813f01e1007e0b08065008a0c2426585f9088e04f400185350e7e046c3d683fd087a007c787879700e20f2c12080d5063e028425286b880cb037402284470006056c06680cf064201941d285350f5a0ff4286902101260f9c17d4065808a132c0ad80cf088e054c2478003075603ac08d87ad07fa10f428681e101260d541bb80e11c0e019467581ad0c061c640fd8d6b0492019a075c04509960ecc0ad80cf088e03341908153000603ac0ce809109a2045c0888171047e273c7a785cf0af21de46a5419d819e0672075c045052612b47de84cb0766056c0678447019a0c8406180dd02a6123c00182df03c201ec0f78f4f04420854703826908e603ac46641ef99ae40ac21041e182b6033c223819d819a0c84810415b808a1cfc29a415383de011206ec447008a14d414a873e8147128c2428393067501160b080dd008a028c0a983e7091e12c42678d070df2367c75d82a282a70374051804502a61cbc2dc83a482a7037422681a5014601142478d070632247a051c447089a069406e8003014503760b08447089a04f400184cd034a132408d83fd087a364406e863b02a60a540ce8615055e1004230812920e2391c1dd83ad07d9054e223844d034a056c0a984c902363644022848f052a18540f084010252117413d83e2852b056c1fe84c9023610f4251850d00e2035419783f11ecd078608d819d05c2414a0adc3fd0992046c21e830513ae143403880cd08c503761fe84c9023610f46c88533027a17dc230839103c204a4838850d075e067414f87b2808b011414a815b1d7a0372051c4c9023636441fe843d027a17dc2528dcd053618540b8850d00e2028c2ac429b8992046c6c883fd087a1294200841f08360414080870d034216f470f831303aa08b206ec4af09a501160b08447089a128c00181a50992046c1fe843d1b22037430a81710a1a01c4197869d02520cec022829b19ae0e4c7d440dd888e11340d284c9023636441fe843d0946056c09e84cd0802001c09490711b9a14341f38e4707760eb40ce80dd053e192c31d415b91d2056c14a84af0911056e223844d01da0ff4264811b087a3644299815b0c2a1774286826702ed056e264811b1b221004094815a8a4b23a41f58a5e89a7123c00188e914be28dc246c723099d122675d848f0fca24fa1f1c3e3122512062b1893e88c70c8434e444788a6111c244845308c6111e223828902a5111e2298447090212260b08a468903114c22384639d7a118a223c453088e000c244811b091a3af4517827b051a28f424089da891b000c48385d304f6245a244c30d0d5512062f18ea6888f05842298489088e1d34240448982c2114c001878489033af4523446382c22482223cebd14cd0bde231855081d33af445a403f890603a2001c243007e113400142a3949a236c7fe8a44853b254c49f829509a508c6748891683b312342448a64807f088c01f4119891e04620e1c8d1117e3b6c46441a3815a02ac4b8411987ce031c3b240878846021c295838881c3108c0e18086810708d408e804101fd019e07082f680af40f42a2404182820a8a01fc4cd02d2020c2238161099a3f040f78161010604642238067019a03fc29a811b0e8a076421585df011e00fc02180411c8e14347f6852500ae)) (q (ReplayFast.packedGroup 6 0xc062359072856f13043c042a3834616444594021923a2374495802111e1071e14f82a1038e04dc137429b8b7e3cfa145ce311dd902861c780a084a7094c5798167083d094e48982531faa266a129c163083d08fe1a09085067d08966c3851503ca087c1c8834083ff19cc39e411d8136007615a83cb023a116415b8313000607fc22b801d063e3a4c2bd82b50796047411f822504a60d8a11fc29b08b107fe1118002823b0074001831f056a0f2c347823f0362007a00ec003056a007400f81ff02390076076828b003a0e9214dc28505450076001801f003a0c62145c2b50796090c180829b1b5e1c446bb866d0516088422b401d803a1124206430184fe11641808002863f0c7c001407187a601c218fc2b5079618bc31a823f08ce0a6a18cc2b5079611dc14d4313847e05cc728430180a241ac20682f3889203b2145c3a505160a8a172c31905860b5a11ec6330be1064e09085dd047a36440c942cb818e0324228411182220dba15ec3f101262eca149c16105250ade14d800304520d8c11181610796115c8378645088d029605282bc851f02b4147832682cb05943c642b582c2000a14ac38f07c20e9a147c0ab0162111a125c1e70156120210bc2270e1908060f68654833f14840cf40f7815603da0f6c77b009a36020c5c9fb0316162a0dac53d06b106a62fa85f3048106167b181b482bf15cc2b04151808636ea09ec415067e010c09d412982520db41b08c2e825330cc1b28d36820b0a7c7af40fd856e1e2206cce77067e361c3d940d58942166a009c4b90025030e2188325090903060b188a8803f088c22b822b062608a404d8315003e307c70383d6803f08a4229845704560c4c0b08451018e026c00f817d01ae0c546414083940a27b46d98a00802b0ad400082548007057c04180d90006026c1ec829b051a126c01682210402115a001c08301b204f40018221030a0b143c686b50d6e005431380c101fa089c00140c19b3e0b140558f0903da0dba00ac08302be1a3c0d280d9027a000c11081851f3605446bb86c51e5204147a88ef101820354061857b0b0a0f2400a86590251054614483aa820b0a241ef40fd85120eba06cc08302be04140a881a907d611241f6844d0496085c06c86df00a2367c1e08f0901f9085e041810502d2054422680c106523dac07ec227063d0366041815f020a05a47a881a907d6085c0618375059611342bd861b0b0a036407e86590d1204a400a83bc8497092c041421782be020c08284b5034a06a61ba87ad0d1e0fb46d9832882bf118c0d481048107020c0af81a988c60a0c04d845882bf020c0af81a9000608840c282e51ef506a61448368830b0a2400f415f8136020c14682a3047e08d4335816906023bac34881a908ae057c1b182d9030a383c7d58e01042e03d426e829a81071134041809b02a1020e110844d051e026c1ba8227052a0bcc2fa844d063e02ac0eb80831df50f4e24d86fe879b13f46c6437f86fe010c1a143178a6e37aa05dc3fd094217dc26083d3062e17bc242854b066611bc1e680bb0a5e37c2001c0030ab9117e001845e88e7000c27c402d800600b2231c003158511760018b0a8653000c19444598006246222bc00311f1114e0018a2288a3000c4c3444d80062492223c0031275111600184588843000c581441f80062bfa206c003128510060018b4c87ff000c4e143ed80062c9a1f5c00316590f9e00189b287c7000c4de43df8006265a1e5c00311710f060018b32877b000c58f43b380062c521d7c00314650eae0018ade874b000c485437580062b421b7c00315dd0da60018af086c7000c4724353800629ba19dc00312ed0c9e0018a5a863f000c525431d8006298a18cc00313e10c4e00189e68613000c4ef43058006259217ec00314250b860018a1485af000c50642a38006233a14ec00314150a6e001894e852b000c54a429380062732148c003168d0a3e0018b348493000c5aa424180062d7a11fc00312a1086e0018a70842b000c5a441ef80062cea0f0c003126107660018a9c8393000c52941c3815a2c820d6cd11037633c20cec4d90715064e2e8840c813b02747b14191851e3cda0c4c62d0d1d05c62fd85fd02f105767f38ffc82b702ac05689d8823304644d541538006159a0a8c0030aba2b441458a02827b000c4858289124904a60018b1505122b6a08ec00311f225440d888b882373c740bc4119934a1c5c4b6411180061cb204dc00301350416001873281071a6c148404185b2010404182351c02047437a4101917603244c440e9818e03a2012c4a70049000e398800281ef02b452240eb8d0e3f1c57e40e9819623ea06ec3bd0e05005629f83f10029028e0eb80a281ab036477840cf8aa60622066c347064d02d63d68b1280cb019419d40a3859e0542050c4bd06d1006e23a801a80cf0b9c088401f82ba29fa00dc46d06c5000e001801b003e123c03380a1014602d4259871f11ae36bc38c86b3088902d6001896b016a22a2051c00312f2239c0758a348143006c03380a1091e000c46f8a5d032628b2033c067094a028406a801b0006028c276844d14b228c407680b58e460f02051c0a30966035400d80a1016a03340d8822311a9033617a81188147028400f801b000625ac4b882cb07821be46cf8ddb1c250286051844d02ea033c0668457091e) (ReplayFast.packedGroup 6 0x3960eb8205204a1a8a064c01f045208ac04d8153018a014405680e51efe1982028c2d1019208a40b3832701360eac164822b05ae05f40eb828f05aa1a6434f8d770d4235ac1758b9b1c9a1084124840102c201442ba83e31e5205d2168c167003d09c613882f3134d09c645a827113720b4430089c685a322d41ff827113723f2433b866505a2271473782a306b109c61ff82d1138a18cc138828913250b461ff85ff05a20c3c4dc42d1916a3f2433b8665015a17fc1ff82d1138e0d663f6900313050c3e16887c9138d0bce0b383fe85a3271424d82c705d222d46b6830f12e61ad438e857d043a260a10acd3903b234920aac01d098203b42618929098a22bc16882151242007426080ed02aa0fcc23a856d1f1e0a6210ac01d09820bca0aac91f003a130407684c312520e3c26288af05ea055410a892082ab007426080ed098624a426288af02aa0b46725892682ab007424c838f05c639bc46d80b1003a240426080ed098624a426288af05ea17d425582d10ce635dc357842702a90d2e4ac88c101ce27ba1a4c0ad13490cb60a0813f09a10ca6021823e864b11ac3718e470395039e05680c707c2039c33086631aee367c0c8431f863e094c0ec8d26863f347c0f78d3a806f127401b410189820404734431986b61112189c35b06590bbe1ad834a80430dac010408181020082160c3e900410aee1f2802085731154010429d86da008214cc44f00410a461b2802084a70d84010424f86be00820ecc35d004103ae74f80ea8387158c0ec418b85b2062a07ec2b901f9067e0e18926817718a405d401b8906006a02ec05d033d09360ab8428816b02d408e4015854e0052125c50b06fd035606a811c848b10d408e4215896e199a091c1b90245081e0b8840883ff142c2f04101893a13043a483fd1b0214cc20e8955001a0892074c0e9020107be1b3802080ab36441fe805481a73724069860880cb0ff403a8d91022a01920f4c54f090906062f9849b063e38da097c04f17ae060206eccbf0ca204bc0bc839104c600a40f180dd077d04be09285dd0b6e3ac41c9812e83c322bc14488ac836f051c7db83c5087e0e440db41d98496297a0e4c3fd1baa12120b7c24f1d6505762f5838b0041055e250811c814f11ec20280a7005105161a480208253150c7cc410d91a6232c46886d1118902d616d86331f9502be1c48129004101060ab8021815e00840e480af004204345898145162e010458c815d04a602d45888db304122b2205ac021015e057412980411632043405a415d815e00841d9816313461a1c33f80af004205147508b16821b02bc01083b300822c64261815d03b218b4353810d015e00840a28b1705a6376c33986c500822c641d987ed1e8a2a320aec253021a0e640578021028a2c5c0f4815d1239043601080af021a2c3a0a2c021015e0ecc0208b190c52130c1198ded02dd04361d980410f922c62020c1e9004202bc0f78b17076618cc01080af03c207bc58b89a300822c3c17a891d076637ec52182cf0156043433f86831b3e1c940a280f503fe39fc58941ff89820ff42d583b505dd07be0578021123a362c3888d7703d204320f0c0af00420ecc0f08163134507a601080af02c60eca0f0c0af004224740a781e10cfe04320f0c0af00422c4448e84951b3e3abc5218d75018a087454641d9804202bc0e4c313076506c68088d5c82cb02b432340af82ce078405780ab059e059433f8d9f1c6e376c148906f03dd05960b38165053a05841f3866d044207620b2c167015e11cc0be81e101560b3c0b083e7003e0c4470282d503ae031434c8d771012091410a410d80423a7c4d140af84520722010c1ff015e1f2401040af804202bc0ff831907e608f4057810d15423ebc5a5402182ca0084499810d1f5e23c2010c10d02ca02bc49a81ff0c5a0c342508e6f0042154c1448dc905b6240a0b2c28304a604340b28fc90cee19ec36c871b03623e6c54f8daf051a29dc4f2810f1e62286a0d8cfc90cee1994056810d015e06c48018aa0836307fc26183030c5220aa0b7c59f0c4505961418253015e07fc59f84c3060618b4311816510522cf20b2c10d1f5e2a6a009c30f0d6a17cc0b7849b05121adc6cf8d77002635fa086c1ff0fda02bc14c89b71faa02bc49a87ed03fd02be057810d1b3a3ed2086c0af03d208741628165153d02be16281ff0c6639bc08682990942081c16d86ef1b92154c05788b1050606c412988f106360a3446340af85d20aec4d7896f13620e3c1f080af049a12441d442bb85d235f2103c10d05320ba4144898f15ae3d1c481410d853207fc737863304e20c340868289131e081c481429982c607fe1448472821b290c1448a2a80830b041cc86130082094c0868efd034a1c9426083fd0d062dd40858749087a08e42998f4d0401010616082991e021c4402081ff0512290c7378fd9162d07fe780867303fe2374481891d051a231c15d80f50f2907fe0628d748083010454687fb11e1010614c802f05fe07fc19287fb15920104521432584c22374192890283ff07fc144891c83ff3c040ff42c1853212fc0e4847303c208a41d982c10d2608740ec4299a04a0a62192c25305fe00bc020c55500810c7e2738672863308540b1831916322d144db84b9058a3c8c49a431982ce0852189c16712390576587815d1345)))) (q (q (ReplayFast.packedGroup 6 0x4e402040478c66020200ec01d00a2247a00ec14b1166030416280d5120a0074068893d05b60a0c48a828d1192011c18d893711e61254358814901ea18cc7378e011b96237c0bd80ce81a303040a588b301aa24141418915051a232418d810f11e6088c46f40c181aa24140a588b3003a24fc0608303048a24f43f680d111e50306060891481ab0144144891e81830144141891e80630f140a383c31d620e4401881ca817700740a780ed00a2236c06a82c50176238406088e90c52239c6d988d7041215aa060c01d05060a2446c88d70182235431988e71dfe395a060c14b11520c6c14688be8177035400e8633029e03b402888db003a0b1405d88e911ce119c06040bb803a02ec3d688e711b23a843ed40d5803a053c076805111b603544738fe902c622a42338ea111d21adc3478f7711b10356028814f01da236c00e82890506235c46c8dcb01aa172c2e0414f829e014446d414f829e239c7f4814b11520b9c009c4490025053e14488d705062364023844911c1052e0b1801c800b00140b182a280e301c4058814480e3031c038891f04420a34464414582fa167c05e81750b5216bc11085b1028a318c0358095001a28247238de7098213ac26f84d5026e364406981b0828b0f44636407182ce01c208ec93d0162239a065c8c31182234c64588d080e300141ed801d02fa41bc11480cb00e23e1c10d407185ea0f6c002801d02fa41bc08e80cb045206a40638e9f0cfe0b4c6cc837b00e20eba065c22904820d4c06380ab0a39001600287ed07b900160ba82d7000a028614c81a4800b0b540c4806d07e612f400280a1078e0a0c54340a180da1fec0024081894219e2002c2d503120b5c1f98081000a2a3c5428a9705da13941618a74800b031c25e82d705aa0fcc1ed82f1000a2c8473780f70e85001633686810c9e19fc36b80c7097a0b5c16a84c307e618b40ba83db071e028400283d50af6177c311829f019612840cd40cb871e067c24c80e7049e0e9a040c5ff05aa062416b83f305a6126c0408a8f0a622a12040c4bd05aa062416b83f302ea0bc40de8f47148a12f40a7822701020392036c2d705aa130c1f9862d02ea0f6c172857b0c4601b414f82ab05e6075c73782eb04621dcc493867f0d021a1425e80cb071e12641698d9f0c9e151c0a5814507aa0fe405480ed068e204c363843d026e16bc020423185aa130c31682e50af601b4311829f07e60b5c17981d71cde08c448d8281044e2342118c2eb05aa130c31682e50af601b4311829f07e60b5c15582f303ae05d42f9849705c212f41c7866d0cfe367c389865f0f2a190c1fc80f50152204c3638df504610b8616382e0828b12e4065838f02890bae16a84c30c5a0b942bd806d05ae0baa0ebc2d705aa0fcc31683db060a0bf42b788d509320e3c82181d70cee23ec36c84a11cc50c163b986cb080d0bf6162864511b20b86170866c85e7247c141891485cb0b54261862d05ca167c03642e585ae0b920cdc70b03350b9617282eb91de0a0c47642e585aa0f6c1f980a1123e23cc48a866d058a0b866bb86b51eed0b5e0b382d5803e105a10bc21703a90a4625b876883572d8c0d541e9814a07a210ac21503de094c68e40a383d6028a088c1110522008469042d185a2309c1488d1885a300840ec8c2c8147028c52242cd8bc2104c26f8249002e2552165c4d902b90b262248b2a8577050401442938982108c13681ca851f38cc1b881d4814b02942424205840a34aa124c4e106720e5a115c22b08d6127409e81688457014c0abc1571a520a74615415783de008461b413d8a1a185202bc46b024211a408e843f093e127409e843d0b96055c26a822b02ba193409082350dba4104312829f039e015a115c11d02420c920d8c20d03622552111cf17095105160a283d4840b076469f41d78932313a0dfc0af09b230f41488d42837b1bac757417d87ee05d61fa8161803e000a08dc32b0235054e10f901e81e7024404680f2822330ac0ec8c3081cb257450289f313fe0b4c29840e3993a094c64c40c98982118205fc3010395028e19380bf0d6e1c4c0518a5f061a0b141418289147628b40b18303041225c412281a505ce297472b8012817f0c9c0b182c5205a25c2051c0bf11be0c9c35a80a302c625c2051cd7705d23cda04dc3f50479007e00f805182ce007200fc167003d00b606f80e31821007e028809b003e039416680a304520584064802d067503260b0822b04520c2402880c906090396115805101ca08a4184809b02c2117c064c01f018a075c18a831101922a2a072c161045608a404d845f02fa00b604d8051003e00b411484bd0afe19fc6cf871301023cac166849b1c4a160c18e408181020aec28940c99aee202455682e0814702ac16a8f9d1e11026e028801f045204741d78f090ce635dc336816107bd0146016906f022208a4016906f06a60b2411582fd02fa007c05582d50d3e35ac34c8d771dc6116c2bf8292805b05840b3822b04520144016801f013602b405e822301ae0b2c62082cb01ae02f408e8c1f1c0e310c0df8c0a8137028c184402d845202f402882230456026c06480d701ca18fc00f802d060a0bc417240e58bae02b42cf83e11889032604d822b02ce007c016830508ba0b9204dc16704520144115801f0136054c17880c5019206f407282c3075d) (q (ReplayFast.packedGroup 6 0x9c47e68e36808b10140e5403f81763c1400e401b8442006a015c121000618cc02580810ea2059c00d81630056035c11680450172023409d8079014e00fc08481050885029e11b90410a5a38cc082408d811a0dcc05381ca8173011431981210ea2000c0b3801b02ea012c015822d09ae09d42ee823b09820e0c0ce83c3085a04e407e81fd20c600fa022c63302421d4400181670036012c015822d02c6035c13a85e50bba07dc022856502f20cc4783819d0ba208d407940458c6604843a8800302ce006c025802b045a07dc04082750bca177415980b91f4e0efc04f817901924194312804502121d2a064c4d702ea18cc1c1819d0a36373409c80150ba100ae0908003010209d42f285dd04ce0cac05e802a810302440a882ca8057048413a86070bba17941338df90055012e09082750bca177411d82b30312000c0ba8081009608d4820822f055e163c2a684d702723734057408189820ff424e8ed10b1d012e09082750566174402580458312000c0b3817505ba0112025c5e503121304216858f09ae3b42022c0030c761304090801b009609d415985e5039611ac23d840520ee11f4022813b09a20144046807b007e058c0d6808301ae1014116852d05120d2a028c53f0b4216541df8206809713045b181ab20ee1104235847b08fa3fbc022813a807f18ec26081930036000c0908fdf007e011e025842a807f31fc090800302ea05bc736818f1ce20654270858f03ee0f0c015c163000605d406b8ca11a9631bc06f801d073e0f3c699401b8c76000c0ba81210a86024c51f82cb02a2006c040821680370484001863b0a86024c165815109ae05d40578f55025e2f5c00d802b19a60944028402b8242000c31d81751eaa150c04982cb09ae0544057812f17ae006c134826b0b4e167411381b9098200fc0158331017a011a01fc54302ea024c057842d044e373406482df007e07a2064c54302ea024c057834f1eaa06e407f809f008d01c60e182a31aea0f3c6a5404782ea35546ac8d4b19e205fc637401b89823ac43a4843f08fa100c202804502a6413c10940038036000c15a8e048007006c26c8002803701c41fe801b027a011a00dc003003604843a490770ef6179436e89550566005c04483ad005e0322044c77b1b0207b4260802f011101c600d812102c213040388139025a3bdc1948d4503b234d2038c12100e2033c0df811102a240ea067c6dd04322552038c0030036048477380190b5e015c0df8b910dba189202bcc3d004234c2001c1210006007c0b084c10b560adc05f84db0bca391c24f805712aa08ac0068019047e0572001c071000616b405740c1853a094c0f78c2480070484038801b024a000c047808b02c2072c20280290182352c1298d40818316542d083bf0369011e00f81688007007c001812100e2006c0b19077039603040238069012a054418f404784760c7c6d2824b0286010c0238c7f01c6025473b814720be06b410e85d701d223046d988ca80e3048409686dd024209d436e85e5086610b412f89550b5a01c2044c415068209242094071814a0574017807107761bea038c13d1c0a059c0ae81210b3a169c038808903aa04ec5e4870c8113048411682ff09de09ba038c15d0242089c11d812100e208d4044828a80e331fc08281fd056209ba00dc121003600bc0b084c109b201c43a480891cd217742f28e4712aa003406786331829033e0ae8225014b2f8c14e8b6a80e3006c0b086330036058426c84c102c600bc09085d1202201c409c8de7014a072c22082a505b211ec20186070c9a054c10a8273038e369407180cf0572031c13840cf803a02ec2ab82b9128901c600d816109b2048409d8b5702ba033c0c640478086036200dc16102421304038801b093a16ac6c88e690bba179436e8955002e04ec083823b008e173c27082b3005e37341f98396803701c4260812102762d5c068804102ba1b7426a82750bca255400b801904a23d0415682af1b9a006c6e984e11dee0e5a068c0d1019e168c05f40cf8dba0834294827500321774067864c81a3130406886dd041a09d400c8dcb0c9903462848441087a1774326846b01a501c62608121064a136c096844120ee177406a80710a0e168c069407181aa0484260812d087a11ec22085e50bba41dc192807102be372406982a1053e14541378ab71b7901c606a8121025a11042f285dd09820c9426d8163008e39bc150829f017a09bc0688ef91b4a31c415180ed194601c405d40d582421304096843d08fe11f423d84410bba41dc0b3832509b604e40b18dd30c9a054c2e8850f046a08bc10283f3053e0b6482080d11df2369406e80d481db068c0638ca281bb02f4638815b051a03da06ac01d0176155c651811d028903460e38fee819f0b6c02340c182721e4412d829f210e4102052c235011204847738e0109b2421c13a823d1f2902262608121020e39a40968ee680a317942ee82350242061c0288f41055a0abc0408089020e0402044c0471f2a0a2c09c85ad059502060908f41055e0ab4260816302ea3d542a18093020e06740ea80af01ae38cc28c834f0b3a0372028c5dd0bca011c11a812100a205d47aa85430126041c0ce80af025e407c12b4051846e08d40c381a70052050413585dd0bca011c260802f00ae022405281e307fa10b40da8f950516) (ReplayFast.packedGroup 6 0x384130812709a2025c18b8c950d1a016c3378d2d038a339c0b58039082100ee0288139034200ea01ec0b7017a027c0cd403b884a04dc002837901220ddc08e803b065a04e45ce8cb3196a0e742808cb700ba329c107803d0d92082c65d8cb901a6373403e81050ba101f61218237030613440f5809f1891017609c8425026e00141bc809106ee047401d8cb7065a145c70d839b173a0d3465d8cb71972034c6e98dcd072a093201dc40f00760c643738dc70cd20c4c27f85050a02336c03e8cee80a301740288175070501f66ee82430329014609b804500ba13440cf847f08f611ac22081110a4e0e0402880d880cb07ec144808280bb04dc0cf846b0222000c02e80650b5e0362032c4410a4e0444032405d80ba035403e825303de346a03ec0a51a45017669881d91a85001600280930006022c04781370222058c06e809d00ba0d0c26f895500f9017608e8005012604dc088827302de10f2002c05d01aa024c001808b011e04dc08880050a8214f42d1859712aa011403e8029077e0972002c0a700ba034406a81390126023c0bf81a10006022c09b80cb0bee049405e8c71000a03c405c89551d86356a078c441048e16a430440cb8272024c047817f0342029c2e8805d01aa357205cc0d10126022c04780b901960aec6e640cb88f605ba05cc40502dd029e02e80d50272024c047817f034204dc05c80f1034e029c69880d51aae0e8c0658c7081e316a402e40b9811e04e40498003003e05fc0d080b8814f074412d864d022d017609c8093011e05fc0d08003003e029c02e80b981720ae41418b00814f04e4049808f02fe029a065c2270179029e09c81a10126000c00f82b90f05027600f800080bb074c049839902860b0402e808b1a4607646f28d3680bb024c1608399023a017404e80ad18cd017604982c10732050c0dc81cd19d6348c02e86dd014b076469b405d873203c46a48d09193a02f402e81e70e010226072828313ed021600a8529000202145dd903a810b02142d68156810b0d5400ac08505f20214000811d022205f400a80f301b20634236843b0c9a11bc12c8762802b05f404280150002022405285270c9a15140e7825a814b044421d85ad031902260be8237023a044429d807d02e204dc08f8385011210ec6ea847f031a100c0a9859502f209642a84089822210c4326825b1c66064421b4085802a044409980bf0882149c032c0f300f9005609085ad017d000600085ad02bd000600081a102720572000c001026e05a2000c0890a2a10641fe814d021e044409d811f022a048421c8015000210dc0278065028200dc242834d072a05e42e18197032900561fe814d0112106409d8439023e1454087811d0222021400a85c300ca029419b834d060e05e40a08ed1077d02960878037014a003c2c0408587fa022420c813b022204840a681d504da306c21c808500ca106409d812101be057c079817d0196039407d81fb1b1e078a044c3fd029a057c079817d01be04740a4813d029e061c07a8139011206ac19c80030dba065c0538c1b133207ec0f183cd08ce281a044c13d02720ff40a681a906420d3c05280888353057c09e813307fa05340888d910a6604e407a8187029e0524079817d021e037c00b814112aa0cd40b88dcd072a05e40c981a903c2065c05380e10379065e0cb81d4835305f41fe81a9014e065e1138196835307544cc80e1183603940fd83cd03c5064606481411b5105962a981650daa1b6c6bb867b032105be0888e47174105360cf8137015d047608885a701b2121c0d4813702de04b41dc85a5027204740d0817d01be007c2a981c704b6072c0f48d4b03ae0534609899083af0f84570414d829a075a0f4c907115a243448082e7004d072e0d48139077205f408e81a1026e169c0b781c70395078e13f828915f5075e6098aca839732f467b41c78a1e374a0d0c3fd033904760d481110086144408e85a701b105a60d181a102d1032e06588a6835316942d381a8837b306c06541a9838e037c00f811102be036409681bd1c6604ec0858121031a02bc0ea81a91836044406c8487025a0d1c0be85531332072c07282e70bda13cc50741d584ee07520e5c1a9183606fa0e3c5a502b9070e09085dd02dd06fe4618283118900b6675802d18a506f60268d16836b044410f41b18a6640446ad416194022c94142800315ed01e603c8160808b01140b0402b80560582044c08902c100c6018816083570fbc0b04005800a05820d4c29302c1069e6e58160831306240b041a3a0ee058205fc0bf02c1026e04d8160833f072c0b04037806e05820cecdf502c104060808160833737640b0418f8d5205820c6c30102c1061e0f6816082ff08fc0b0417d847a05820bdc20102c105be15b816082d31d240b040db81b605820b3c7ed02c1058e3e4816082bf16ac0b0414f8d8605820a5c75302c105263bd8160828b08cc0b0413d9b020582097d07502c104b677b8160824b39bc0b0411d997e0582088c4c102c1043e24e8160820b18cc0b040f38c5a0582076c4c302c1038e31c816081bf058c0b040dd87e6058206cc4db02c1035626c816081a7135c0b040d189aa0582067c4a102c1032624f816081730ae458d405782c2136402b40a782c212742c64041870e0102046c1bf02c1020663f84f502b901e625087348097))) (q (q (ReplayFast.packedGroup 6 0x5c00a86c7000604440c7817b03fe04cc27184df087a36440ea85e902ce08b200cc33d09be0cfc0068955002a005c02981430119005e00a8019000a015c00b40198b5e005e00b80150042001401c820d1c56007c042801902750086002815c802f0684083810f07fa106c00a80030222005c02a876b0b6a149c00485e8802f043c1fe841b0342005400181110056005c00285f700120084242813303b63ac2015c1a1034604d402040178342041c08783fd0836102c00a80030222379c4aa802102ba005c08f807501ba001c66b85031b99009e17d8911118a09f4480401b9356039c59040158222006c00a85ad025900960df8025140e3fac4ae4025933213ec01e86b4802b05d400f801b0a86037c0be811d004e00540158025037e017407240258a8614fc0ba80248057022400e401582ea006c2a1853f023a007c00a802581e60164236816701e616641168f1d04b900560ba801b0a86001400a8385069e009c0438025005616b410e8122805705d400d8543000a00541c2834f004e021c01280df003e0c2c2d685430a7614fc0ba805908da11c42cc822d0236307473881f303ea19f2013c175003e006c2a1853b0a7e04742d68059038611b40058599008900960ba8005002a0e141a7801f003600042a1853b0a7e037c0be811d0222003c7ee80250856011c0c281030ba2009c0c985ad00b211b400581b30056329467b8ce118e6354c61f8d3500b600d2013c54302ea021c01581bf01ca26640fd803305ce009c0f1402581be05d40028015070a0d1c00f801b0a86042c0908025005a0a341428910805b266414684f3204d00960be81bf011213cc4cc4015803614fc0ba801f0002150c00280df06e20d147198015001a012402681510242021c0be8fdd004a00ae2d68c1c804b17442d680251186231413d88c0804b00b465e81fa803700140ba817d023a0444057815d003604ec090842f087200940318051066e013c0ea826d1836013c024800f1ab617446c285cd03160954278802b054a0e5c2db80d318e1018e0ba80af0872057428a8d5a80a305d400f8001068900960ba8005015e10bc51f815d022204ac198830702e2064200dc175000a02bc0ae817d0222006c23d847d08fe100c21681531ab5006e002817502ba013409980af069e28fc0be811d0222007c000801b01920cc40b88191005203fc09f83bb036e065c04080871836019200dc133022210fc002817502ba007c0008061009a03d451f834509c2018c0c48025003608442c7401b831200140ba815d003e000471980af069e28fc06f817d023a16cc00d81b3043a02f403481c11a9631bc028807119e901a605e8c6f0057056c774402583120474012802b0f99018e002817502ba007c0008e3300c202bc06f817d047207540b3807301ae306c65085d701d2229c1e688c480c314540ba828703ca16d46e9870b02fa179a02fc449128d008e0fc828301ed0046057846502ba0d5c00f8e331ab60a3c832851517e20a6c0a884f703623b0c06f812500f20b6c011801108f21714116405d81f63d6a010cb6b00422f0a02cc11101b101461d080a2808b046c11640438a2a1e4c1a0800f001a0d440d781b4807714cc732803b12aa00340bf403b859a105201cc0c105a100c600f81a4804b0bfc08990410211002e0bc832305ed00160028025026e01440d18039008a13440058031033e100c23f847d0496110468081dd1fde09ac0ef8de31a8100e60058031004a04dc00280510346010c0018d8703ba340a005c031004a04dc00280510346092c021803b0016361c688400b884a04e409b8025000a01440d1824b006200ec654800b033e100c0228441003e0df426880bf012e342466280390a3e325c687403981de018401c86fd0d9a1b3c374831905060a143da80f90821002e01d8031026e00140128051033e100c23581a3049601142208139084a000c2f2837d09a2047404b8059001632a202cc5191c1638cc05981b6801708ec1308e011f9e002a01dc137000a0094028819f080611fc23e84410346092c022804302721ea403481dd1fde09ac014826103be025c6f18425196e002e6788cdd00c203bc005403980c200ea005cd9702d600e4005403180ba148c0318137000a0094028819f08d6068c1258139084a017c1be82ef023a1b3c36986710d2e016413286751b2e06ec65b8ca700de41f4018405980a2068c125844100b2337202fc05d004a04dc00280510346092c021813901be10940018fa51c62361c66e8199035a099438388c312b6031c63a405d804a04dc00280510346092c021805d1b0e350202ec025026e001402881a30496011409c837d09a2047466a809706fa05b40cf846b0346092c212805f04ca32bc0778d970cde10446a0803900de00c467480b31c15016628a809b1ba50146021806b06e6025201dc0ef0cb60bba012c01f027200140d080250006109415c803a807b35dc075403b82c200ce146828313f100960288377065a02441bc834d00d6001409b813901be109401d8cab178a333c077805d19f605b4132805f1b2e19bc6988d2d1a5e034c2168dcd0dc232540128411006600e462e8ce7013e0e6c70d402581a604740488139012e02642688c5d024e08dc7d3803d1e9a009402c405d884a04e409b805106f200ec6558005065a333c077834d00d6) (ReplayFast.packedGroup 5 0xa42003c001000a037c162822704420a444e8898b1e1a25ea000c0010061001600180070126150c005801d000a03b407980db044e02f4004800302ea0574000801100c231ba004c0b101750016002800b003a001c0048edb044e23a2005c0070012000c0b182bd00bd00260028007003e002c06f800f05ea41b438e844912421e8c004400f915e1b4445a400b8006001c2a1817501260574197801d000a001c76d8009844e02ea002c0070006150c0ba809302ba001400f89270012254c1748e7f08921c844a28d9f065e089c01f4009800a000c07980ed01b611244a24007800e0024005800d85ce0b1c009400b81be0a34453400980120074001801f02aa002c49480f301be036c457892109720fec35288af02ce1dca005c01f003a002c06f88ae80170b4c24b844a8013007c0b180df000e00244948e4b115d0026003800302c600140ba801f0de20a340864007800a007c493828d11a10016000800302ea007c082812500f20554002814b0ada056405a905f02ee3b0c3288007051a0a244604007800605d40944005820a049405d801d017a00140588c70800b000c0928005003e05d408280070a8614ec19a807908ea08b400484f10b4a12ea004c2790015001e171800302ea04140c68145003e0004097819d027204cc760815d070a150c6db807704ea009a002c003003e05d403c8155024a02ec0a2801d1e0a19cc38e8e8100bd000e00f80a10003044400a8003002e001c06480dd02c604b406f80e3000a00bc0008e310012003439d8049076202cc81d8263011a00a403b822702620092006c017002a001c06e8111025a038c000800502fa04740b180c90dca051c00785ad001a00840464009802e005400380dd022204b40718001000a03240be811d02c600243728147001e003400c820d004306c44aa4019802a001c06e811d002e0444002812d01c6000400481470b5a0532007c00302220d0c1838239087d0026024905f20760d0c70b808c800f005c00a8019002a000c0078007003e00b4004802f004600aa004c00f000e057c00b80150d8e0444004859f0c4600842ea82a9053e3bb4669402d801e007c003815f01be007405d802d02ce002403688ab1176419c457402d801e0054017800701760074058802b802a003c00380bd07fa005c0018111004200ac02a8c70801f038c06a8000800f043c0af83fd002e00543638003022203f4007818f02f604cc26f843d1b22001c4aa803b0df60a94409400f82220ff408780fd02be1b1c5ab8515006e0edc0078813054a0a9c19980430392030c080402b96ae00dc0078f4d09d2149c1cb8b81043d0086002801f07fa)) (q (ReplayFast.packedGroup 4 0x460018175002d002e0078007003e000400880010016004a00bc105024a02f463540158cfe1a046cf86d70c9e12640008005015a12e406f8003003e05d400a801b07c20e3c14a807b019a0f5200ac001000a376c15f80cf02ca3722009c001000a007c5918b370932049452780c70de5004672590391f2638da007c0070006007c000800f00220bd400a8b37024a15b400940158006007c007800700220bd40338001000a0a5c24d821d149e02ac0f88553002705dc164401181be000c00f800102ea00444d586f100250046001801f0002037c00a400f800e037c00f8001001e19cc38e80111cfe26b200ac1250ada05dc009c449134d004600786731aee000479b8004801f001c007800700220004002801f1e120b3c77a80131fd62cda009c0070006007c000800502ea01e43458feb1655004606f8003003e000400281751e120b3c77a89ab134e1a2c03c400f81be007c000800f135a25b409289ab02e639fa007c0c90006007c000800502ea12e40078a4f1e6e04942b8867f166e38dc0548e29078a2cac1c686c0801f0004005cfeb0009001e00380030002001409280df00123f444bd800b0442157c6b68f49092a270415e82708013000400282c51e65001e162800700023ccc002400781be0004003800900170a344b34009858a) (ReplayFast.packedGroup 3 0x1be000c00f8001000a05d4003816302ce05140058009131226fc7cd89aa8013002400084b90016000c00380f302ea05140b38163003e001454b8b21018a00542bf400b800e002c000800301da03cc06d816701be001400f800d015a11240258a90801b000c07680f301b6058c000801f08922c6a005c001001a000c00380ed01e6036c0b3816301be0004002827100163a4438c871b1ad61af403f8fc91301002e00080df000e03b400180f301b609c40b1801f000a0d240c089a4800f000400f80df000e002c4d6800f134a00141a483e100220464101821d12fd))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25146 : (runProg 6 (evenMask 217) (s25146,get4 s25146 0) p25146).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H4 := by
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h14 h24 h28 h39 h44 h60 h64 h72 h76 h80 h88 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have u59 := (R u60 (R u44 (R u28 Z3062 28) 44) 60)
  have u58 := (R u60 (R u44 (R u28 Z3068 28) 44) 60)
  have u52 := (R u60 (R u44 (R u28 Z3072 28) 44) 60)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s25146 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4422,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1160,Z5366,Z1160,Z1160⟩,⟨(R u109 Z2116 109),Z6676,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z160,Z4655,Z160,Z160⟩,⟨(R u28 Z1418 28),Z5519,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u109 Z2325 109),(R Z7089 u52 52),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3464⟩,⟨⟨(R u76 Z489 76),(R Z4827 u72 72),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1591 93),Z5673,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2528 49),(R Z7599 u52 52),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3765⟩,⟨⟨Z907,Z5226,Z907,Z907⟩,⟨Z1863,(R Z6078 u52 52),Z1863,Z1863⟩,Z2805,Z4202⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4490,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u120 (R u88 Z1234 88) 120),Z5425,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨(R Z2186 u108 108),(R Z6812 u52 52),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3260⟩,⟨⟨(R u65 Z232 65),Z4730,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1485 93),Z5550,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2358 109),(R (R Z7160 u52 52) u58 58),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3536⟩,⟨⟨(R u76 Z548 76),(R Z4852 u72 72),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5723,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2588 49),(R Z7740 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3882⟩,⟨⟨Z960,Z5257,Z960,Z960⟩,⟨Z1940,(R Z6270 u52 52),Z1940,Z1940⟩,(R u120 Z2877 120),Z4248⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4531,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1304,Z5452,Z1304,Z1304⟩,⟨(R Z2239 u108 108),Z6887,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3320⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z4786 u72 72),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u29 Z1501 29),Z5589,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2409 109),Z7323,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3633⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4883 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1761,Z5772,Z1761,Z1761⟩,⟨(R u120 Z2667 120),(R (R Z7784 u52 52) u58 58),(R u120 Z2667 120),(R u120 Z2667 120)⟩,(R Z3999 u72 72)⟩,⟨⟨(R u28 Z1003 28),Z5284,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1972,Z6540,Z1972,Z1972⟩,Z2979,Z4294⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4570,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1360,Z5488,Z1360,Z1360⟩,⟨(R u45 Z2303 45),(R Z7000 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3392⟩,⟨⟨Z360,(R Z4806 u72 72),Z360,Z360⟩,⟨Z1553,Z5623,Z1553,Z1553⟩,⟨(R u113 Z2507 113),(R (R Z7396 u58 58) u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3684⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z5199,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u44 Z1823 44),Z5954,(R u44 Z1823 44),(R u44 Z1823 44)⟩,Z2768,(R Z4024 u72 72)⟩,⟨⟨(R u93 Z1083 93),Z5325,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z2034 39),(R Z6600 u64 64),(R u39 Z2034 39),(R u39 Z2034 39)⟩,Z3043,Z4350⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4444,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1173 u24 24),Z5373,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2136,(R (R Z6712 u59 59) u64 64),Z2136,Z2136⟩,Z3205⟩,⟨⟨(R Z167 u12 12),Z4671,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u60 (R u28 Z1426 28) 60),Z5526,(R u60 (R u28 Z1426 28) 60),(R u60 (R u28 Z1426 28) 60)⟩,⟨(R u45 Z2330 45),Z7099,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3489⟩,⟨⟨(R Z510 u78 78),(R Z4832 u72 72),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1595 93),Z5696,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2550 113),(R Z7606 u52 52),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3830⟩,⟨⟨Z924,Z5233,Z924,Z924⟩,⟨(R Z1869 u108 108),Z6118,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u120 Z2818 120),Z4210⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4506,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u120 (R u88 Z1242 88) 120),Z5432,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨(R u44 Z2198 44),(R Z6842 u52 52),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3293⟩,⟨⟨Z247,(R Z4769 u72 72),Z247,Z247⟩,⟨(R u93 Z1489 93),Z5558,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2381 u78 78),(R Z7221 u52 52),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3543⟩,⟨⟨Z555,(R Z4858 u72 72),Z555,Z555⟩,⟨Z1734,Z5736,Z1734,Z1734⟩,⟨(R u113 Z2604 113),(R Z7747 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R Z3982 u72 72)⟩,⟨⟨Z971,Z5262,Z971,Z971⟩,⟨Z1948,(R Z6380 u52 52),Z1948,Z1948⟩,(R u120 (R u88 Z2882 88) 120),Z4254⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4536,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z1321 28),Z5458,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u60 (R u44 Z2245 44) 60),(R Z6911 u52 52),(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,Z3326⟩,⟨⟨(R u39 Z310 39),(R Z4790 u72 72),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u29 Z1505 29),Z5598,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2421 109),(R Z7330 u59 59),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3641⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z4889 u72 72),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u39 Z1770 39),Z5782,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2708 113),(R Z7804 u52 52),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4006 u72 72)⟩,⟨⟨(R u88 Z1022 88),Z5301,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1976,(R Z6564 u59 59),Z1976,Z1976⟩,Z2991,Z4308⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4587,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1401,Z5494,Z1401,Z1401⟩,⟨(R u109 Z2313 109),Z7011,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3413⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4812 u72 72),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1557 29),Z5638,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2511 113),(R Z7533 u52 52),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3729⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z5208,(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨Z1831,Z5998,Z1831,Z1831⟩,(R u120 Z2772 120),(R Z4031 u72 72)⟩,⟨⟨Z1101,Z5339,Z1101,Z1101⟩,⟨Z2043,Z6612,Z2043,Z2043⟩,(R Z3047 u124 124),Z4366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4451,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1181 88),Z5403,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2170,Z6734,Z2170,Z2170⟩,Z3209⟩,⟨⟨(R u76 Z182 76),Z4687,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u29 Z1469 29),Z5535,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2334 45),(R Z7106 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3498⟩,⟨⟨(R u76 Z539 76),(R Z4838 u72 72),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5710,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u113 Z2554 113),(R (R Z7620 u52 52) u58 58),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3873⟩,⟨⟨Z931,Z5238,Z931,Z931⟩,⟨(R u109 Z1905 109),(R Z6146 u52 52),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u120 Z2868 120),Z4216⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4515,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1266 29),Z5437,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2231,(R Z6855 u64 64),Z2231,Z2231⟩,Z3300⟩,⟨⟨(R u14 Z267 14),(R Z4774 u72 72),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1493 93),Z5572,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2385 45),(R Z7264 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3596⟩,⟨⟨Z564,(R Z4863 u72 72),Z564,Z564⟩,⟨Z1750,Z5742,Z1750,Z1750⟩,⟨(R u113 Z2614 113),(R (R Z7758 u52 52) u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R Z3988 u72 72)⟩,⟨⟨Z984,Z5270,Z984,Z984⟩,⟨Z1957,Z6416,Z1957,Z1957⟩,(R u120 (R u88 Z2886 88) 120),Z4262⟩⟩,⟨⟨⟨Z88,Z4550,Z88,Z88⟩,⟨Z1352,Z5464,Z1352,Z1352⟩,⟨(R u44 Z2253 44),Z6955,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3337⟩,⟨⟨(R Z347 u72 72),(R Z4797 u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u29 Z1509 29),Z5603,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2470 80),(R Z7361 u64 64),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3649⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z4897 u72 72),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R Z1812 u103 103),Z5806,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2731,(R Z7814 u64 64),Z2731,Z2731⟩,(R Z4011 u72 72)⟩,⟨⟨Z1031,Z5312,Z1031,Z1031⟩,⟨(R u39 Z1996 39),Z6570,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R Z2995 u124 124),Z4316⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4602,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1408 u92 92),Z5502,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2317 109),(R (R Z7026 u52 52) u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3427⟩,⟨⟨(R u65 Z441 65),(R Z4816 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1567 29),Z5646,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2515 113),(R (R Z7554 u52 52) u58 58),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3739⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5213,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1847,(R Z6024 u59 59),Z1847,Z1847⟩,(R u120 Z2776 120),(R Z4044 u72 72)⟩,⟨⟨(R Z1119 u24 24),Z5347,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u120 Z2068 120),(R Z6654 u52 52),(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3051,Z4378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4466,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1228 88),Z5420,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2182,Z6770,Z2182,Z2182⟩,(R Z3235 u64 64)⟩,⟨⟨(R u1 Z195 1),Z4703,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1476 29),Z5541,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z7139 u52 52),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3527⟩,⟨⟨(R u76 Z544 76),(R Z4844 u72 72),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5716,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2558 113),Z7733,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3878⟩,⟨⟨Z936,Z5247,Z936,Z936⟩,⟨Z1924,(R Z6168 u64 64),Z1924,Z1924⟩,(R u120 (R u88 Z2873 88) 120),Z4231⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4526,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1287 93),Z5444,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2235,(R Z6869 u52 52),Z2235,Z2235⟩,(R u120 Z3310 120)⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4779 u72 72),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u93 Z1497 93),Z5580,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2395 45),(R (R Z7281 u52 52) u59 59),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3617⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4870 u72 72),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1755,Z5754,Z1755,Z1755⟩,⟨Z2626,Z7771,Z2626,Z2626⟩,(R Z3994 u72 72)⟩,⟨⟨Z989,Z5278,Z989,Z989⟩,⟨Z1967,(R Z6448 u64 64),Z1967,Z1967⟩,(R u113 Z2933 113),Z4274⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4556,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1356 u92 92),Z5475,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6963,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,Z3352⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4801 u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1531 93),Z5611,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2481 80),(R Z7371 u52 52),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3675⟩,⟨⟨(R u80 Z755 80),Z5195,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1817 u103 103),Z5846,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2757 u56 56),(R (R Z7837 u52 52) u58 58),(R Z2757 u56 56),(R Z2757 u56 56)⟩,(R Z4015 u72 72)⟩,⟨⟨(R u93 Z1070 93),Z5318,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u39 Z2002 39),Z6584,(R u39 Z2002 39),(R u39 Z2002 39)⟩,Z3037,Z4328⟩⟩,⟨⟨⟨Z139,Z4615,Z139,Z139⟩,⟨Z1412,Z5512,Z1412,Z1412⟩,⟨(R u109 Z2321 109),Z7059,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3456⟩,⟨⟨(R u14 Z477 14),(R Z4821 u72 72),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u93 Z1581 93),Z5658,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2519 113),Z7588,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3759⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5220,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1854,Z6064,Z1854,Z1854⟩,Z2785,Z4196⟩,⟨⟨(R u88 Z1134 88),Z5356,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2083,(R (R Z6664 u52 52) u58 58),Z2083,Z2083⟩,(R u109 (R u93 Z3147 93) 109),Z4402⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4426,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1167,Z5368,Z1167,Z1167⟩,⟨(R u109 Z2121 109),(R Z6688 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z164,Z4656,Z164,Z164⟩,⟨(R u60 (R u28 Z1420 28) 60),Z5520,(R u60 (R u28 Z1420 28) 60),(R u60 (R u28 Z1420 28) 60)⟩,⟨(R u109 Z2326 109),(R Z7094 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3465⟩,⟨⟨(R u76 Z499 76),(R Z4828 u72 72),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1592 93),Z5675,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2529 49),(R Z7602 u58 58),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3773⟩,⟨⟨Z908,Z5228,Z908,Z908⟩,⟨(R Z1865 u108 108),(R Z6080 u52 52),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u39 Z2807 39),Z4203⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4491,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u120 (R u88 Z1236 88) 120),Z5426,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨(R Z2188 u108 108),(R Z6817 u64 64),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3261⟩,⟨⟨(R u65 Z233 65),Z4731,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1486 93),Z5552,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2360 109),(R (R Z7162 u52 52) u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3538⟩,⟨⟨Z550,(R Z4853 u72 72),Z550,Z550⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5724,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2591 49),(R Z7742 u52 52),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3884⟩,⟨⟨Z967,Z5258,Z967,Z967⟩,⟨Z1943,(R Z6272 u52 52),Z1943,Z1943⟩,(R u120 Z2878 120),Z4250⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4532,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1307,Z5454,Z1307,Z1307⟩,⟨(R Z2240 u108 108),Z6888,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3323⟩,⟨⟨Z300,(R Z4787 u72 72),Z300,Z300⟩,⟨(R u29 Z1502 29),Z5593,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2411 109),Z7324,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3635⟩,⟨⟨(R u14 Z689 14),(R Z4884 u72 72),(R u14 Z689 14),(R u14 Z689 14)⟩,⟨Z1762,Z5773,Z1762,Z1762⟩,⟨(R u120 Z2673 120),(R (R Z7786 u52 52) u64 64),(R u120 Z2673 120),(R u120 Z2673 120)⟩,(R Z4000 u72 72)⟩,⟨⟨(R u88 Z1016 88),Z5293,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1973,(R Z6546 u52 52),Z1973,Z1973⟩,Z2982,Z4295⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4572,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u28 Z1362 28),Z5489,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u45 Z2304 45),(R Z7003 u52 52),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3393⟩,⟨⟨Z366,(R Z4807 u72 72),Z366,Z366⟩,⟨(R u29 Z1554 29),Z5624,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2508 113),(R Z7495 u52 52),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3688⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5202,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1825,Z5958,Z1825,Z1825⟩,Z2769,(R Z4027 u72 72)⟩,⟨⟨(R u93 Z1088 93),Z5328,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u39 Z2035 39),(R Z6606 u52 52),(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z3044,Z4351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4446,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1175 88),Z5377,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u44 Z2138 44),Z6713,(R u44 Z2138 44),(R u44 Z2138 44)⟩,Z3206⟩,⟨⟨(R u76 Z175 76),Z4675,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u60 (R u28 Z1428 28) 60),Z5527,(R u60 (R u28 Z1428 28) 60),(R u60 (R u28 Z1428 28) 60)⟩,⟨(R u45 Z2331 45),(R Z7101 u52 52),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3491⟩,⟨⟨Z512,(R Z4833 u72 72),Z512,Z512⟩,⟨Z1604,Z5700,Z1604,Z1604⟩,⟨(R u113 Z2551 113),(R Z7610 u59 59),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3854⟩,⟨⟨Z926,Z5234,Z926,Z926⟩,⟨(R Z1870 u108 108),Z6120,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u120 Z2820 120),Z4211⟩⟩,⟨⟨⟨Z35,Z4508,Z35,Z35⟩,⟨(R u120 (R u88 Z1245 88) 120),Z5433,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨(R Z2215 u59 59),(R Z6847 u64 64),(R Z2215 u59 59),(R Z2215 u59 59)⟩,Z3294⟩,⟨⟨(R u14 Z261 14),(R Z4770 u72 72),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u93 Z1490 93),Z5566,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2382,(R Z7251 u52 52),Z2382,Z2382⟩,Z3589⟩,⟨⟨Z556,(R Z4859 u72 72),Z556,Z556⟩,⟨Z1735,Z5737,Z1735,Z1735⟩,⟨(R u113 Z2605 113),(R Z7754 u52 52),(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R Z3983 u72 72)⟩,⟨⟨Z979,Z5266,Z979,Z979⟩,⟨Z1949,(R Z6398 u64 64),Z1949,Z1949⟩,(R u120 Z2883 120),Z4256⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4546,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1341,Z5459,Z1341,Z1341⟩,⟨(R u44 Z2247 44),(R Z6914 u58 58),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3328⟩,⟨⟨(R u39 Z320 39),(R Z4792 u72 72),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5599,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2424 109),(R Z7331 u64 64),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3642⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z4892 u72 72),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1789,Z5788,Z1789,Z1789⟩,⟨(R u113 Z2713 113),(R (R Z7805 u52 52) u58 58),(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R Z4007 u72 72)⟩,⟨⟨Z1025,Z5302,Z1025,Z1025⟩,⟨(R u39 Z1980 39),(R Z6566 u64 64),(R u39 Z1980 39),(R u39 Z1980 39)⟩,Z2992,Z4310⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4595,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1404,Z5497,Z1404,Z1404⟩,⟨(R u109 Z2314 109),(R Z7015 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3417⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4813 u72 72),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1564 29),Z5641,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2512 113),(R Z7540 u52 52),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3733⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5209,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u44 Z1833 44),(R Z6006 u52 52),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u120 Z2773 120),(R Z4032 u72 72)⟩,⟨⟨Z1114,Z5340,Z1114,Z1114⟩,⟨Z2045,Z6616,Z2045,Z2045⟩,(R Z3048 u124 124),Z4367⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4452,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1182 88),Z5410,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z2171,Z6735,Z2171,Z2171⟩,Z3211⟩,⟨⟨(R u76 Z187 76),Z4688,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u29 Z1470 29),Z5536,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2335 45),Z7128,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3503⟩,⟨⟨(R u76 Z541 76),(R Z4839 u72 72),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5711,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u113 Z2555 113),(R (R Z7621 u52 52) u59 59),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3874⟩,⟨⟨Z932,Z5240,Z932,Z932⟩,⟨(R u109 Z1906 109),(R Z6148 u52 52),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u120 (R u88 Z2870 88) 120),Z4219⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4518,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1267 29),Z5438,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2232,(R Z6857 u52 52),Z2232,Z2232⟩,(R u120 Z3304 120)⟩,⟨⟨Z283,(R Z4775 u72 72),Z283,Z283⟩,⟨(R u93 Z1494 93),Z5575,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2386 45),(R Z7266 u52 52),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3613⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4866 u72 72),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1751,Z5745,Z1751,Z1751⟩,⟨(R u113 Z2615 113),(R Z7763 u58 58),(R u113 Z2615 113),(R u113 Z2615 113)⟩,(R Z3990 u72 72)⟩,⟨⟨Z985,Z5272,Z985,Z985⟩,⟨Z1961,(R Z6426 u52 52),Z1961,Z1961⟩,(R u120 Z2887 120),Z4266⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4551,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1353,Z5468,Z1353,Z1353⟩,⟨(R u60 (R u44 Z2254 44) 60),(R Z6956 u58 58),(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,Z3339⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4798 u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5606,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u80 Z2471 80),Z7362,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3651⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z4903 u72 72),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R Z1813 u103 103),Z5809,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2734,(R (R Z7816 u58 58) u64 64),Z2734,Z2734⟩,(R Z4012 u72 72)⟩,⟨⟨(R u88 Z1034 88),Z5315,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u39 Z1998 39),Z6572,(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R Z2996 u124 124),Z4318⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4603,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1409 u92 92),Z5508,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2318 109),(R (R Z7035 u58 58) u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3451⟩,⟨⟨Z455,(R Z4817 u72 72),Z455,Z455⟩,⟨(R u29 Z1568 29),Z5653,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2516 113),(R (R Z7556 u52 52) u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3741⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5215,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1848,(R Z6028 u64 64),Z1848,Z1848⟩,Z2777,(R Z4046 u72 72)⟩,⟨⟨(R u88 Z1122 88),Z5352,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u120 Z2070 120),(R Z6656 u52 52),(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u45 (R u29 Z3115 29) 45),Z4380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4467,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1229 88),Z5421,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R Z2183 u108 108),(R Z6800 u52 52),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3242⟩,⟨⟨(R Z218 u13 13),Z4704,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨(R u29 Z1477 29),Z5542,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z7143 u59 59),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3528⟩,⟨⟨(R u76 Z545 76),(R Z4847 u72 72),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5718,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2574,(R Z7735 u52 52),Z2574,Z2574⟩,Z3879⟩,⟨⟨Z941,Z5248,Z941,Z941⟩,⟨Z1931,(R Z6210 u52 52),Z1931,Z1931⟩,(R u120 Z2874 120),Z4235⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4527,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1292 93),Z5445,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2236 u108 108),(R (R Z6871 u52 52) u58 58),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R Z3313 u124 124)⟩,⟨⟨(R Z296 u72 72),(R Z4782 u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1498 93),Z5586,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z7282 u52 52) u64 64),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3618⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z4871 u72 72),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1756,Z5756,Z1756,Z1756⟩,⟨(R u120 Z2660 120),(R Z7773 u58 58),(R u120 Z2660 120),(R u120 Z2660 120)⟩,(R Z3995 u72 72)⟩,⟨⟨(R u28 Z991 28),Z5279,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1968,Z6534,Z1968,Z1968⟩,(R u113 Z2934 113),Z4278⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4562,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1357 u92 92),Z5476,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2297 45),Z6967,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3357⟩,⟨⟨(R Z352 u103 103),(R Z4802 u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1533 93),Z5612,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2482 u108 108),(R Z7383 u52 52),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3679⟩,⟨⟨(R u80 Z758 80),Z5196,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1818,Z5855,Z1818,Z1818⟩,⟨(R u120 Z2762 120),(R (R (R Z7840 u52 52) u58 58) u59 59),(R u120 Z2762 120),(R u120 Z2762 120)⟩,(R Z4016 u72 72)⟩,⟨⟨(R u93 Z1076 93),Z5320,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2030,Z6588,Z2030,Z2030⟩,Z3038,Z4332⟩⟩,⟨⟨⟨Z141,Z4619,Z141,Z141⟩,⟨(R u28 Z1414 28),Z5514,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u109 Z2322 109),Z7060,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3458⟩,⟨⟨(R u14 Z478 14),(R Z4824 u72 72),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1582 93),Z5661,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2520 113),(R Z7591 u52 52),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3762⟩,⟨⟨Z883,Z5221,Z883,Z883⟩,⟨Z1856,Z6068,Z1856,Z1856⟩,Z2787,Z4198⟩,⟨⟨Z1140,Z5358,Z1140,Z1140⟩,⟨(R u45 Z2084 45),(R (R Z6668 u52 52) u59 59),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u109 (R u93 Z3150 93) 109),Z4404⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4434,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1169 u24 24),Z5371,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z2122 109),(R Z6700 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z165 u12 12),Z4667,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u60 (R u28 Z1422 28) 60),Z5521,(R u60 (R u28 Z1422 28) 60),(R u60 (R u28 Z1422 28) 60)⟩,⟨(R u109 Z2328 109),Z7097,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3467⟩,⟨⟨(R u76 Z500 76),(R Z4829 u72 72),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1593 93),Z5679,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2532 49),(R Z7603 u59 59),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3813⟩,⟨⟨Z920,Z5229,Z920,Z920⟩,⟨(R Z1866 u108 108),(R Z6098 u64 64),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u120 Z2815 120),Z4206⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4494,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1238 88),Z5429,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2189,Z6839,Z2189,Z2189⟩,Z3263⟩,⟨⟨(R u65 Z239 65),Z4732,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1487 93),Z5553,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2361 109),(R (R Z7171 u58 58) u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3540⟩,⟨⟨Z551,(R Z4854 u72 72),Z551,Z551⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5732,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2602 113),Z7743,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3885⟩,⟨⟨Z969,Z5259,Z969,Z969⟩,⟨Z1945,(R Z6288 u59 59),Z1945,Z1945⟩,(R u120 (R u88 Z2879 88) 120),Z4251⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4534,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z1309 28),Z5455,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z2241,Z6893,Z2241,Z2241⟩,Z3324⟩,⟨⟨Z308,(R Z4788 u72 72),Z308,Z308⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5596,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2412 109),(R Z7326 u52 52),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3637⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4887 u72 72),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1763,Z5778,Z1763,Z1763⟩,⟨(R Z2678 u124 124),(R (R Z7795 u58 58) u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩,(R Z4002 u72 72)⟩,⟨⟨Z1018,Z5296,Z1018,Z1018⟩,⟨Z1974,(R Z6548 u52 52),Z1974,Z1974⟩,Z2989,Z4296⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4583,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u28 Z1368 28),Z5492,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u45 Z2306 45),(R Z7007 u59 59),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3395⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4808 u72 72),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1555 29),Z5633,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2509 113),(R Z7500 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3716⟩,⟨⟨(R u80 Z813 80),Z5203,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u44 Z1827 44),Z5992,(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z2770,(R Z4028 u72 72)⟩,⟨⟨Z1091,Z5330,Z1091,Z1091⟩,⟨(R u39 Z2037 39),(R Z6608 u52 52),(R u39 Z2037 39),(R u39 Z2037 39)⟩,Z3045,Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4448,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1179 88),Z5385,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z2145,Z6723,Z2145,Z2145⟩,Z3207⟩,⟨⟨(R u76 Z176 76),Z4676,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u60 (R u28 Z1431 28) 60),Z5532,(R u60 (R u28 Z1431 28) 60),(R u60 (R u28 Z1431 28) 60)⟩,⟨(R u45 Z2332 45),(R Z7104 u58 58),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3495⟩,⟨⟨Z531,(R Z4836 u72 72),Z531,Z531⟩,⟨Z1606,Z5701,Z1606,Z1606⟩,⟨(R u113 Z2552 113),(R Z7611 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3866⟩,⟨⟨Z927,Z5236,Z927,Z927⟩,⟨Z1871,Z6136,Z1871,Z1871⟩,(R u120 Z2822 120),Z4212⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4510,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R Z1248 u72 72) 88),Z5434,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z2229,Z6848,Z2229,Z2229⟩,(R u120 Z3298 120)⟩,⟨⟨(R u14 Z262 14),(R Z4771 u72 72),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u93 Z1491 93),Z5567,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2383 45),(R Z7256 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3591⟩,⟨⟨Z557,(R Z4861 u72 72),Z557,Z557⟩,⟨Z1736,Z5738,Z1736,Z1736⟩,⟨(R u113 Z2612 113),(R (R Z7756 u52 52) u58 58),(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R Z3984 u72 72)⟩,⟨⟨Z980,Z5267,Z980,Z980⟩,⟨Z1951,(R Z6400 u64 64),Z1951,Z1951⟩,(R u120 (R u88 Z2884 88) 120),Z4258⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4547,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1342,Z5462,Z1342,Z1342⟩,⟨(R u60 (R u44 Z2248 44) 60),Z6950,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,Z3331⟩,⟨⟨Z340,(R Z4793 u72 72),Z340,Z340⟩,⟨(R u29 Z1507 29),Z5601,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2435,Z7353,Z2435,Z2435⟩,Z3644⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4893 u72 72),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1799,Z5797,Z1799,Z1799⟩,⟨(R u113 Z2719 113),(R (R Z7807 u52 52) u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z4008 u72 72)⟩,⟨⟨(R u88 Z1027 88),Z5305,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u39 Z1983 39),(R Z6567 u64 64),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R Z2993 u124 124),Z4312⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4596,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1406,Z5498,Z1406,Z1406⟩,⟨(R u109 Z2315 109),(R Z7023 u52 52),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3418⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4814 u72 72),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1565 29),Z5642,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2513 113),(R Z7545 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3735⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5211,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u44 Z1836 44),(R Z6008 u52 52),(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u120 Z2774 120),(R Z4042 u72 72)⟩,⟨⟨(R Z1116 u24 24),Z5341,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2048,(R Z6624 u59 59),Z2048,Z2048⟩,(R Z3049 u124 124),Z4368⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4462,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1186,Z5411,Z1186,Z1186⟩,⟨Z2179,(R Z6742 u52 52),Z2179,Z2179⟩,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R Z190 u72 72),Z4691,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u29 Z1472 29),Z5537,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z7131 u52 52),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3505⟩,⟨⟨(R u76 Z542 76),(R Z4840 u72 72),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u88 (R u80 Z1652 80) 88),Z5712,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u113 Z2556 113),(R (R Z7622 u52 52) u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3875⟩,⟨⟨Z933,Z5241,Z933,Z933⟩,⟨(R u109 Z1917 109),Z6150,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u120 Z2871 120),Z4220⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4519,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1281 93),Z5441,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2233,Z6858,Z2233,Z2233⟩,(R u120 Z3305 120)⟩,⟨⟨Z292,(R Z4777 u72 72),Z292,Z292⟩,⟨(R u93 Z1495 93),Z5576,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z7278 u52 52),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3614⟩,⟨⟨(R u76 Z593 76),(R Z4867 u72 72),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1752,Z5746,Z1752,Z1752⟩,⟨(R u113 Z2616 113),(R (R Z7767 u58 58) u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R Z3991 u72 72)⟩,⟨⟨Z986,Z5275,Z986,Z986⟩,⟨Z1962,(R Z6428 u52 52),Z1962,Z1962⟩,(R u113 Z2921 113),Z4269⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4552,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1354 u92 92),Z5471,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u60 (R u44 Z2256 44) 60),(R Z6958 u64 64),(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,Z3341⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4799 u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1527 93),Z5607,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u80 Z2476 80),(R Z7364 u52 52),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3671⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5193,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R Z1814 u103 103),Z5810,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2752,(R (R Z7834 u52 52) u58 58),Z2752,Z2752⟩,(R Z4013 u72 72)⟩,⟨⟨(R Z1039 u92 92),Z5316,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u39 Z1999 39),(R Z6580 u52 52),(R u39 Z1999 39),(R u39 Z1999 39)⟩,Z2997,Z4322⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4604,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1410 u92 92),Z5510,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2319 109),(R Z7047 u52 52),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3452⟩,⟨⟨Z459,(R Z4819 u72 72),Z459,Z459⟩,⟨(R u29 Z1569 29),Z5654,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2517 113),(R Z7561 u58 58),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3756⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5216,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1850,Z6030,Z1850,Z1850⟩,Z2778,(R Z4047 u72 72)⟩,⟨⟨(R u88 Z1132 88),Z5353,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u120 Z2073 120),(R Z6658 u52 52),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u45 (R u29 Z3121 29) 45),Z4386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4470,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u120 (R u88 Z1231 88) 120),Z5422,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨(R Z2184 u108 108),(R Z6805 u64 64),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3258⟩,⟨⟨(R u65 Z221 65),Z4706,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5546,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2356 109),(R Z7146 u52 52),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3531⟩,⟨⟨(R u76 Z546 76),(R Z4849 u72 72),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5719,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2575,Z7736,Z2575,Z2575⟩,Z3880⟩,⟨⟨Z953,Z5249,Z953,Z953⟩,⟨Z1936,(R Z6212 u52 52),Z1936,Z1936⟩,(R u120 (R u88 Z2875 88) 120),Z4246⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4528,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1293 93),Z5447,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2237 u108 108),(R (R Z6873 u52 52) u64 64),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3318⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4783 u72 72),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u93 Z1499 93),Z5587,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z7291 u58 58) u64 64),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3619⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4874 u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1759,Z5759,Z1759,Z1759⟩,⟨(R u120 Z2661 120),(R Z7775 u64 64),(R u120 Z2661 120),(R u120 Z2661 120)⟩,(R Z3996 u72 72)⟩,⟨⟨Z992,Z5280,Z992,Z992⟩,⟨Z1969,Z6536,Z1969,Z1969⟩,Z2942,Z4280⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4564,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1358,Z5479,Z1358,Z1358⟩,⟨(R u45 Z2299 45),(R Z6995 u52 52),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3359⟩,⟨⟨Z354,(R Z4803 u72 72),Z354,Z354⟩,⟨(R u93 Z1535 93),Z5616,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2505 49),(R (R Z7385 u52 52) u58 58),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3680⟩,⟨⟨(R u80 Z759 80),Z5197,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u44 Z1820 44),Z5862,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u120 Z2763 120),(R (R (R Z7841 u52 52) u58 58) u64 64),(R u120 Z2763 120),(R u120 Z2763 120)⟩,(R Z4022 u72 72)⟩,⟨⟨(R u93 Z1077 93),Z5321,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z2031 39),(R Z6596 u59 59),(R u39 Z2031 39),(R u39 Z2031 39)⟩,Z3041,Z4334⟩⟩,⟨⟨⟨Z147,Z4620,Z147,Z147⟩,⟨(R u28 Z1415 28),Z5515,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u109 Z2323 109),(R Z7062 u52 52),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3460⟩,⟨⟨(R Z483 u12 12),(R Z4825 u72 72),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1583 93),Z5662,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2521 113),(R Z7596 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3763⟩,⟨⟨Z894,Z5222,Z894,Z894⟩,⟨Z1857,Z6070,Z1857,Z1857⟩,Z2802,Z4199⟩,⟨⟨Z1146,Z5363,Z1146,Z1146⟩,⟨(R u109 Z2110 109),(R (R Z6672 u52 52) u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u109 (R u93 Z3151 93) 109),Z4414⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4435,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1172 u24 24),Z5372,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2133,(R (R Z6708 u58 58) u64 64),Z2133,Z2133⟩,Z3195⟩,⟨⟨(R Z166 u12 12),Z4668,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u28 Z1424 28),Z5523,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨Z2329,Z7098,Z2329,Z2329⟩,Z3488⟩,⟨⟨(R u76 Z501 76),(R Z4831 u72 72),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1594 93),Z5688,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2549 113),(R Z7604 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3823⟩,⟨⟨Z923,Z5230,Z923,Z923⟩,⟨(R Z1868 u108 108),(R Z6100 u64 64),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u120 Z2817 120),Z4207⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4495,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u120 (R u88 Z1240 88) 120),Z5430,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨(R u44 Z2193 44),Z6840,(R u44 Z2193 44),(R u44 Z2193 44)⟩,(R u120 Z3292 120)⟩,⟨⟨Z244,(R Z4768 u72 72),Z244,Z244⟩,⟨(R u93 Z1488 93),Z5554,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2363 109),(R Z7209 u52 52),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3542⟩,⟨⟨Z554,(R Z4857 u72 72),Z554,Z554⟩,⟨Z1712,Z5733,Z1712,Z1712⟩,⟨(R u113 Z2603 113),(R Z7745 u58 58),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3886⟩,⟨⟨Z970,Z5261,Z970,Z970⟩,⟨Z1946,(R Z6378 u52 52),Z1946,Z1946⟩,(R u120 (R u88 Z2881 88) 120),Z4252⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4535,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1315,Z5457,Z1315,Z1315⟩,⟨(R u44 Z2243 44),(R Z6900 u64 64),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3325⟩,⟨⟨(R u39 Z309 39),(R Z4789 u72 72),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u29 Z1504 29),Z5597,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2420 109),Z7327,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3639⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z4888 u72 72),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1765,Z5781,Z1765,Z1765⟩,⟨(R u49 Z2682 49),(R Z7803 u52 52),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R Z4004 u72 72)⟩,⟨⟨(R u88 Z1021 88),Z5297,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1975,Z6556,Z1975,Z1975⟩,Z2990,Z4306⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4584,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1374,Z5493,Z1374,Z1374⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z7010 u52 52),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3399⟩,⟨⟨(R Z375 u16 16),(R Z4811 u72 72),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u29 Z1556 29),Z5637,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2510 113),(R Z7525 u52 52),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3726⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5207,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u44 Z1829 44),Z5996,(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R u120 Z2771 120),(R Z4030 u72 72)⟩,⟨⟨Z1095,Z5335,Z1095,Z1095⟩,⟨(R u39 Z2039 39),Z6610,(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R Z3046 u124 124),Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4450,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1180 88),Z5388,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u44 Z2151 44),Z6726,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3208⟩,⟨⟨(R u76 Z181 76),Z4686,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u29 Z1468 29),Z5533,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z7105 u59 59),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3496⟩,⟨⟨(R Z536 u12 12),(R Z4837 u72 72),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5708,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2553 113),(R Z7619 u52 52),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3868⟩,⟨⟨Z930,Z5237,Z930,Z930⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6138,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R Z2839 u103 103),Z4215⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4514,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1254,Z5436,Z1254,Z1254⟩,⟨Z2230,(R Z6850 u52 52),Z2230,Z2230⟩,(R u120 Z3299 120)⟩,⟨⟨Z263,(R Z4773 u72 72),Z263,Z263⟩,⟨(R u93 Z1492 93),Z5571,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z7259 u52 52),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3595⟩,⟨⟨Z558,(R Z4862 u72 72),Z558,Z558⟩,⟨Z1749,Z5741,Z1749,Z1749⟩,⟨(R u113 Z2613 113),(R (R Z7757 u52 52) u59 59),(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R Z3986 u72 72)⟩,⟨⟨Z983,Z5268,Z983,Z983⟩,⟨Z1956,Z6414,Z1956,Z1956⟩,(R u120 (R u88 Z2885 88) 120),Z4260⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4548,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1343,Z5463,Z1343,Z1343⟩,⟨(R u60 (R u44 Z2250 44) 60),Z6954,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,Z3335⟩,⟨⟨Z343,(R Z4794 u72 72),Z343,Z343⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5602,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7356 u52 52),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3647⟩,⟨⟨Z724,(R Z4896 u72 72),Z724,Z724⟩,⟨Z1800,Z5805,Z1800,Z1800⟩,⟨(R u113 Z2726 113),(R Z7811 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R Z4010 u72 72)⟩,⟨⟨(R u88 Z1028 88),Z5306,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u39 Z1987 39),(R Z6568 u64 64),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R Z2994 u124 124),Z4314⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4600,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1407 u92 92),Z5501,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2316 109),(R (R Z7024 u52 52) u58 58),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3424⟩,⟨⟨(R u1 Z408 1),(R Z4815 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1566 29),Z5645,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2514 113),(R Z7552 u52 52),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3738⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5212,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1845,Z6016,Z1845,Z1845⟩,(R u120 Z2775 120),(R Z4043 u72 72)⟩,⟨⟨(R Z1117 u24 24),Z5343,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2067,(R Z6628 u64 64),Z2067,Z2067⟩,(R Z3050 u124 124),Z4374⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4463,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1200,Z5418,Z1200,Z1200⟩,⟨Z2180,Z6766,Z2180,Z2180⟩,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z194,Z4702,Z194,Z194⟩,⟨(R u29 Z1474 29),Z5540,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2337 45),Z7137,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3506⟩,⟨⟨(R u76 Z543 76),(R Z4842 u72 72),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5715,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2557 113),(R Z7625 u59 59),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3877⟩,⟨⟨Z934,Z5242,Z934,Z934⟩,⟨(R Z1920 u103 103),(R Z6166 u64 64),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u120 Z2872 120),Z4227⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4520,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1286 93),Z5442,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2234,(R Z6862 u64 64),Z2234,Z2234⟩,Z3306⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4778 u72 72),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u93 Z1496 93),Z5579,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2394 45),(R (R Z7280 u52 52) u58 58),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3615⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4869 u72 72),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1753,Z5752,Z1753,Z1753⟩,⟨(R u113 Z2617 113),(R Z7770 u52 52),(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R Z3992 u72 72)⟩,⟨⟨Z988,Z5276,Z988,Z988⟩,⟨Z1963,(R Z6444 u59 59),Z1963,Z1963⟩,(R u113 Z2927 113),Z4270⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4554,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1355 u92 92),Z5474,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u60 (R u44 Z2259 44) 60),Z6962,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,Z3351⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4800 u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1530 93),Z5608,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u80 Z2477 80),(R Z7368 u59 59),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3672⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5194,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1815,Z5816,Z1815,Z1815⟩,⟨Z2754,(R (R Z7836 u52 52) u64 64),Z2754,Z2754⟩,(R Z4014 u72 72)⟩,⟨⟨(R u29 Z1044 29),Z5317,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z2001 39),Z6582,(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R Z2998 u124 124),Z4326⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4614,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1411 u92 92),Z5511,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2320 109),Z7058,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3455⟩,⟨⟨(R u14 Z476 14),(R Z4820 u72 72),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1580 93),Z5656,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2518 113),(R (R Z7565 u58 58) u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3758⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5217,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1851,Z6062,Z1851,Z1851⟩,Z2780,Z4195⟩,⟨⟨(R u88 Z1133 88),Z5354,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6660 u52 52),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R u109 (R u93 Z3141 93) 109),Z4388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4471,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1232 88),Z5424,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R Z2185 u108 108),Z6809,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3259⟩,⟨⟨(R u65 Z227 65),Z4707,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1484 93),Z5549,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2357 109),(R Z7151 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3533⟩,⟨⟨(R u76 Z547 76),(R Z4850 u72 72),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5720,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2587 49),(R Z7738 u58 58),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3881⟩,⟨⟨Z959,Z5253,Z959,Z959⟩,⟨Z1937,(R Z6231 u64 64),Z1937,Z1937⟩,(R u120 (R u88 Z2876 88) 120),Z4247⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4530,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1299 93),Z5449,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2238 u108 108),(R (R Z6882 u58 58) u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3319⟩,⟨⟨(R Z298 u78 78),(R Z4784 u72 72),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1500,Z5588,Z1500,Z1500⟩,⟨(R u45 Z2398 45),Z7322,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3620⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4875 u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1760,Z5760,Z1760,Z1760⟩,⟨(R u120 Z2666 120),(R Z7782 u52 52),(R u120 Z2666 120),(R u120 Z2666 120)⟩,(R Z3998 u72 72)⟩,⟨⟨(R u28 Z997 28),Z5283,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1971,Z6538,Z1971,Z1971⟩,Z2978,Z4293⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4568,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1359 u92 92),Z5480,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2300 45),(R Z6998 u58 58),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3361⟩,⟨⟨Z357,(R Z4804 u72 72),Z357,Z357⟩,⟨(R Z1552 u78 78),Z5620,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2506 113),(R (R Z7387 u52 52) u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3682⟩,⟨⟨Z776,Z5198,Z776,Z776⟩,⟨Z1822,Z5868,Z1822,Z1822⟩,(R u120 Z2764 120),(R Z4023 u72 72)⟩,⟨⟨(R u93 Z1082 93),Z5322,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z2032 39),(R Z6598 u64 64),(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z3042,Z4343⟩⟩,⟨⟨⟨Z148,Z4652,Z148,Z148⟩,⟨(R u60 (R u28 Z1417 28) 60),Z5516,(R u60 (R u28 Z1417 28) 60),(R u60 (R u28 Z1417 28) 60)⟩,⟨(R u109 Z2324 109),Z7082,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3462⟩,⟨⟨(R u76 Z488 76),(R Z4826 u72 72),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1590 93),Z5667,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2522,Z7597,Z2522,Z2522⟩,Z3764⟩,⟨⟨Z906,Z5224,Z906,Z906⟩,⟨Z1860,Z6072,Z1860,Z1860⟩,(R u39 Z2803 39),Z4200⟩,⟨⟨Z1148,Z5364,Z1148,Z1148⟩,⟨(R u109 Z2115 109),Z6674,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3158,Z4418⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25146 ok25146)
