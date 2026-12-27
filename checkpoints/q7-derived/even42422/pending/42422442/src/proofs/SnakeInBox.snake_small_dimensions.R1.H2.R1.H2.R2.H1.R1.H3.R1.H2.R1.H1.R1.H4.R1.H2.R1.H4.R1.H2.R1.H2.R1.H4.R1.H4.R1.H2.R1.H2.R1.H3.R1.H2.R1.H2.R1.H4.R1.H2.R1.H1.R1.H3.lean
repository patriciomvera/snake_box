import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s38964 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 891820483057057814) (lf 57349)) (node (lf 11142328842320922066958) (lf 1080973869248479267) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14430150867) (lf 9372062976718496792620) (lf 14430150867) (lf 14430150867)) (node (lf 1657386792662171752) (lf 91269867290646) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1140957195) (lf 3375485) (lf 17181769832) (lf 1140957195)) (node (lf 1007679) (lf 7379454313390888255504) (lf 1007679) (lf 1007679)) (node (lf 2056395) (lf 7896125297933001785398) (lf 2056395) (lf 2056395)) (node (lf 65428660084791) (lf 108859906113592) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 5704425477) (lf 864783498371137576) (lf 5704425477) (lf 5704425477)) (node (lf 117111747322053) (lf 8265096187314162008080) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547813) (lf 9371864833728054919240) (lf 16443547813) (lf 16443547813)) (node (lf 9445872513899808129212) (lf 140753864188020) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 127005875364007) (lf 1144009971319988270) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724082885) (lf 8265105207707556298792) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727060930667) (lf 9372081032898448162936) (lf 68727060930667) (lf 68727060930667)) (node (lf 3375377) (lf 9395404812) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1597579) (lf 3539279) (lf 134151425392676) (lf 1597579)) (node (lf 16308920467) (lf 1117004870861127756) (lf 16308920467) (lf 16308920467)) (node (lf 1098999269653364932) (lf 9371810776238875213870) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1085498367919587536) (lf 747687708499165220) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 112711552868493) (lf 123158389325859) (lf 140750776483896) (lf 112711552868493)) (node (lf 2056363) (lf 9150359758868735950864) (lf 2056363) (lf 2056363)) (node (lf 23623114832) (lf 9298167919530025418806) (lf 23623114832) (lf 23623114832)) (node (lf 140204310323383) (lf 1130512371275055172) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 157234323701774) (lf 1135014319756378152) (lf 157234323701774) (lf 157234323701774)) (node (lf 1035945575462789314) (lf 9372026932528314974224) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257863) (lf 7896161338824648720460) (lf 15638257863) (lf 15638257863)) (node (lf 9408965512754617893054) (lf 114354578178056) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 57728185999369) (lf 1080963977066709046) (lf 57728185999369) (lf 57728185999369)) (node (lf 5436399631) (lf 9297942734051098345516) (lf 5436399631) (lf 5436399631)) (node (lf 130307900154029) (lf 127553751547912) (lf 130307900154029) (lf 130307900154029)) (node (lf 3473695) (lf 882782497342423052) (lf 3473695) (lf 3473695)))) (node (node (node (lf 107763146522757) (lf 3539291) (lf 17181229094) (lf 107763146522757)) (node (lf 1387172460662915092) (lf 1144030862041055299) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 14430150857) (lf 9150539919346505515054) (lf 14430150857) (lf 14430150857)) (node (lf 66528306159701) (lf 1130531060959739942) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 122891) (lf 900827137522073616) (lf 9002947964452679057476) (lf 122891)) (node (lf 1040447) (lf 7527091316375616405520) (lf 1040447) (lf 1040447)) (node (lf 1990885) (lf 7822338327135587500096) (lf 1990885) (lf 1990885)) (node (lf 1693419988264484920) (lf 1130517868967493702) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 1400995) (lf 963864884028997667) (lf 1400995) (lf 1400995)) (node (lf 12101532530700077023300) (lf 8264961092519480180776) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 108807751488355205487820872) (lf 9298276018015710412876) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 141304224555201) (lf 114354578456584) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 11745468587) (lf 954868685058244672) (lf 11745468587) (lf 11745468587)) (node (lf 5436416017) (lf 7527172396562072010796) (lf 5436416017) (lf 5436416017)) (node (lf 9298240007367613317292) (lf 882790748511567884) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3309867) (lf 114358739402766) (lf 3309867) (lf 3309867)))) (node (node (node (lf 40134926016521) (lf 3342697) (lf 127556503011396) (lf 40134926016521)) (node (lf 135252682399922) (lf 1135030264486920288) (lf 135252682399922) (lf 135252682399922)) (node (lf 1117015867253227720) (lf 9372062977818008420398) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 9298276040563618513108) (lf 16846028880) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 44531361882121) (lf 1116971880478695440) (lf 9076870049835984470086) (lf 44531361882121)) (node (lf 1597507) (lf 9371810759746200797200) (lf 1597507) (lf 1597507)) (node (lf 7852597349) (lf 9298122889031309770816) (lf 7852597349) (lf 7852597349)) (node (lf 1007731) (lf 140751448006736) (lf 1007731) (lf 1007731))) (node (node (lf 1368103) (lf 878307492130979886) (lf 1368103) (lf 1368103)) (node (lf 614411) (lf 8265042157312772997160) (lf 614411) (lf 614411)) (node (lf 136905372803273) (lf 9298167937122211463254) (lf 136905372803273) (lf 136905372803273)) (node (lf 3293443) (lf 140750776483848) (lf 3293443) (lf 3293443))) (node (node (lf 95119232770189) (lf 1116998268757762112) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353741) (lf 9150539918246993887276) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192058031) (lf 10403037198) (lf 132507192058031) (lf 132507192058031)) (node (lf 3424567) (lf 458772) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 1044949469739221014) (lf 77978150488493595035746308)) (node (lf 131403384938639) (lf 1117002671837872200) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 7896026214343152943150) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107241) (lf 16844783638) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3020038157) (lf 3473789) (lf 134156391448686) (lf 3020038157)) (node (lf 1548467) (lf 8855193839290336739344) (lf 1548467) (lf 1548467)) (node (lf 15101305037) (lf 9298077847537477845046) (lf 15101305037) (lf 15101305037)) (node (lf 113039213253971785714155574) (lf 138004279394360) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 47832446984211) (lf 918826688060915747) (lf 47832446984211) (lf 47832446984211)) (node (lf 8412670172896167502018) (lf 9371900831738748370960) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449944167) (lf 9150548940839411433544) (lf 7449944167) (lf 7449944167)) (node (lf 1720444884832141374) (lf 140754334695542) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 8486322021408760414342) (lf 864791188510081078) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 121510062301381) (lf 9371954888128416448552) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129722662957) (lf 16844488712) (lf 62129722662957) (lf 62129722662957)) (node (lf 3522833) (lf 7305649320498383061004) (lf 3522833) (lf 3522833)))) (node (node (node (lf 872488965) (lf 3391829) (lf 1098968476816965668) (lf 872488965)) (node (lf 7852204083) (lf 963886874261880899) (lf 7852204083) (lf 7852204083)) (node (lf 65426780905495) (lf 8265042160611307880494) (lf 65426780905495) (lf 65426780905495)) (node (lf 1990771) (lf 137999715598372) (lf 1990771) (lf 1990771))) (node (node (lf 7527046280383705464964) (lf 774698305241579536) (lf 1107999865461932088) (lf 7527046280383705464964)) (node (lf 16980123837) (lf 7084333429808762830864) (lf 16980123837) (lf 16980123837)) (node (lf 15101305041) (lf 9372026953419035902006) (lf 15101305041) (lf 15101305041)) (node (lf 9372063017957968363702) (lf 1130531062973005892) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 157234323701774) (lf 878297596391964716) (lf 157234323701774) (lf 157234323701774)) (node (lf 1035945575395639430) (lf 7084324435803647606824) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911015) (lf 8265105227498765598796) (lf 16040911015) (lf 16040911015)) (node (lf 141304359002305) (lf 140748494503944) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 128104447402149) (lf 1135014320695902262) (lf 128104447402149) (lf 128104447402149)) (node (lf 7449665551) (lf 7896026213243641315372) (lf 7449665551) (lf 7449665551)) (node (lf 139104396091597) (lf 138005219033096) (lf 139104396091597) (lf 139104396091597)) (node (lf 3195173) (lf 1153029266142167052) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617319431) (lf 3440993) (lf 1153049059096592422) (lf 2617319431)) (node (lf 65424767508519) (lf 1008923977362178134) (lf 65424767508519) (lf 65424767508519)) (node (lf 1843415) (lf 8855401021365870575662) (lf 1843415) (lf 1843415)) (node (lf 8389599349) (lf 1107976778201088038) (lf 8389599349) (lf 8389599349))) (node (node (lf 96216999387275) (lf 954852740864573456) (lf 1153049061109858372) (lf 96216999387275)) (node (lf 12819292335) (lf 8855256889685120040976) (lf 12819292335) (lf 12819292335)) (node (lf 1990887) (lf 9150503900445091135552) (lf 1990887) (lf 1990887)) (node (lf 16712130805) (lf 1130538759688732742) (lf 16712130805) (lf 16712130805))) (node (node (lf 2751766533) (lf 1080958479508570156) (lf 2751766533) (lf 2751766533)) (node (lf 13490512069) (lf 7379562412976084877352) (lf 13490512069) (lf 13490512069)) (node (lf 108807751488355205487591464) (lf 9298122900026426048596) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 9482770506747171700960) (lf 17180327944) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 15772016811) (lf 963875884313002048) (lf 15772016811) (lf 15772016811)) (node (lf 53331750395977) (lf 9150485875051465343020) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856929839) (lf 1130517865075179532) (lf 62129856929839) (lf 62129856929839)) (node (lf 3506477) (lf 135249460641806) (lf 3506477) (lf 3506477)))) (node (node (node (lf 9740205152082650513412) (lf 3408241) (lf 127556637229126) (lf 9740205152082650513412)) (node (lf 4362543159) (lf 1144037463741677664) (lf 4362543159) (lf 4362543159)) (node (lf 1827037) (lf 7822284278442500816950) (lf 1827037) (lf 1827037)) (node (lf 1135041812513980628) (lf 15838961772) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 9731956877) (lf 1134986279256612880) (lf 9076843033735778336848) (lf 9731956877)) (node (lf 680003) (lf 8855337954478412857360) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 9298167925027583557696) (lf 7315693637) (lf 7315693637)) (node (lf 2056435) (lf 1130537662458789992) (lf 2056435) (lf 2056435))) (node (node (lf 56628540203047) (lf 954870335063883822) (lf 56628540203047) (lf 56628540203047)) (node (lf 1679437) (lf 9371846801737359360040) (lf 1679437) (lf 1679437)) (node (lf 9150666052579048063176) (lf 9372026971011221946454) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3449251) (lf 140751447654408) (lf 3449251) (lf 3449251))) (node (node (lf 130303739076749) (lf 1135012667535679552) (lf 130303739076749) (lf 130303739076749)) (node (lf 132505178546321) (lf 8855401020266358947884) (lf 132505178546321) (lf 132505178546321)) (node (lf 1144046262788374758) (lf 137999715434516) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3473723) (lf 1044943972181000212) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335429) (lf 3457353) (lf 91270471270436) (lf 1335429)) (node (lf 1071961176664260750) (lf 1144024269602144328) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1531287650685304900) (lf 7379562416274619760686) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 132507192074449) (lf 127553751547926) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5167489029) (lf 3383707) (lf 936856480001851448) (lf 5167489029)) (node (lf 1564851) (lf 6420241635954756255760) (lf 1564851) (lf 1564851)) (node (lf 16980353229) (lf 9150539923744552026166) (lf 16980353229) (lf 16980353229)) (node (lf 140204444672215) (lf 138005084799032) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10256777044238822162438) (lf 1008898681950502947) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8412670172895966150788) (lf 9298122862643030704144) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986864231) (lf 9298167929425630068808) (lf 7986864231) (lf 7986864231)) (node (lf 141304358953183) (lf 1044912086343319560) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 22542605918217) (lf 954863187500105782) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886822541) (lf 9298275998224501112872) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792233005) (lf 1269768) (lf 68726792233005) (lf 68726792233005)) (node (lf 3391773) (lf 107761535320076) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409392645) (lf 3359063) (lf 8707755005684329529380) (lf 1409392645)) (node (lf 3825508373) (lf 1008922877850550356) (lf 3825508373) (lf 3825508373)) (node (lf 1540295949585793046) (lf 9371846805035894243374) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 111830139851395719213236274) (lf 140754334023716) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1171471) (lf 878297594512916496) (lf 140753863868472) (lf 1171471)) (node (lf 4362592303) (lf 7895990169053459496976) (lf 4362592303) (lf 4362592303)) (node (lf 1843409) (lf 7527172407557188288576) (lf 1843409) (lf 1843409)) (node (lf 9372058511608756486326) (lf 1130537660042870852) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 15101075601) (lf 864785697394393132) (lf 15101075601) (lf 15101075601)) (node (lf 40136939708425) (lf 7379481348182792060968) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 9371909871923351961676) (lf 1908841) (lf 1908841)) (node (lf 141304358904033) (lf 13153894408) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 127554691580068) (lf 900825483422728227) (lf 127554691580068) (lf 127554691580068)) (node (lf 1504262754050555918) (lf 7527136367765052981292) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 139104127590573) (lf 698136016963354636) (lf 139104127590573) (lf 139104127590573)) (node (lf 3162407) (lf 1153035863212032012) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764917767) (lf 3539297) (lf 15570108472) (lf 4764917767)) (node (lf 93694038668630720082395158) (lf 1080987066810892384) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16711950549) (lf 8855446057362144362542) (lf 16711950549) (lf 16711950549)) (node (lf 8389566549) (lf 1269816) (lf 8389566549) (lf 8389566549))) (node (node (lf 783705509597364358) (lf 963849490866397200) (lf 8560226107782356140102) (lf 783705509597364358)) (node (lf 175926223028280) (lf 7379562399781945344016) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925315) (lf 8265096213702441074752) (lf 1925315) (lf 1925315)) (node (lf 141303956283625) (lf 1044949473161969744) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 125905692598437) (lf 1135001675037114412) (lf 125905692598437) (lf 125905692598437)) (node (lf 15638012103) (lf 8265006128515753967656) (lf 15638012103) (lf 15638012103)) (node (lf 132506789404841) (lf 9371954912317672259668) (lf 132506789404841) (lf 132506789404841)) (node (lf 9482770504547611443392) (lf 1071964470836232200) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 59926403964965) (lf 1008911876090257472) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750395921) (lf 7896125292435443646508) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826572574767) (lf 1098963530625744908) (lf 69826572574767) (lf 69826572574767)) (node (lf 3506479) (lf 140747018272782) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2885787659) (lf 3506547) (lf 127557308317776) (lf 2885787659)) (node (lf 66524816023607) (lf 1135039060579942512) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810587) (lf 9150449851752004452406) (lf 1810587) (lf 1810587)) (node (lf 66528440377431) (lf 16375832692) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 114358941237388) (lf 1143993478645571600) (lf 1153052362060709992) (lf 114358941237388)) (node (lf 1728707) (lf 7822338300747308433424) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 9372026958916594040896) (lf 15906709733) (lf 15906709733)) (node (lf 208915598884980) (lf 1130537662727225452) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 88859811120682653817520134) (lf 1008901980485607470) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388872717) (lf 8855355982071061905448) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052579047833768) (lf 9150666047623862812768) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3383707) (lf 1099008059235991560) (lf 3383707) (lf 3383707))) (node (node (lf 1062952877763674252) (lf 1144019866924638272) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1080978823225868432) (lf 8855446056262632734764) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1144046262788341934) (lf 138001863180308) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3375425) (lf 11006148630) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335431) (lf 3490125) (lf 114360215797796) (lf 1335431)) (node (lf 450611) (lf 1008918473160097859) (lf 450611) (lf 450611)) (node (lf 1531287650685190164) (lf 8265006131814288850990) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 141303419347153) (lf 138004682096662) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 112709673787531) (lf 3506559) (lf 936857579513495608) (lf 112709673787531)) (node (lf 1466539) (lf 7822194185559232315408) (lf 1466539) (lf 1466539)) (node (lf 1843297) (lf 8855401025763917086774) (lf 1843297) (lf 1843297)) (node (lf 140204310421719) (lf 17180876856) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 19059081228) (lf 1080956280485314600) (lf 19059081228) (lf 19059081228)) (node (lf 5839052807) (lf 9298167898639304491024) (lf 5839052807) (lf 5839052807)) (node (lf 7986798631) (lf 9372026963314640552008) (lf 7986798631) (lf 7986798631)) (node (lf 9445881521099734106334) (lf 108856348934152) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 57727112241161) (lf 1008906378532012067) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707854109071898132620) (lf 7379481350381815316524) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057873101) (lf 16844783624) (lf 132507057873101) (lf 132507057873101)) (node (lf 3522845) (lf 129751768203276) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630814725) (lf 3359067) (lf 114360350015526) (lf 4630814725)) (node (lf 1387139474911428628) (lf 1117009268907638868) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 135804116164807) (lf 9150503890549486485550) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880243) (lf 1130511269750145062) (lf 16577880243) (lf 16577880243))) (node (node (lf 3154255887) (lf 864770297789153296) (lf 9002902928456405270596) (lf 3154255887)) (node (lf 516151) (lf 9297942718657935556624) (lf 516151) (lf 516151)) (node (lf 942183) (lf 8855337980866691924032) (lf 942183) (lf 942183)) (node (lf 66528440295481) (lf 140750642700356) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 352291) (lf 918841537910636588) (lf 352291) (lf 352291)) (node (lf 57729796874309) (lf 7379517376979811090472) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642313) (lf 9371954907919625748556) (lf 66528037642313) (lf 66528037642313)) (node (lf 141304224751841) (lf 16375513096) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 3154485291) (lf 918839882200645667) (lf 3154485291) (lf 3154485291)) (node (lf 7583965261) (lf 8855301941074556616748) (lf 7583965261) (lf 7583965261)) (node (lf 9298240007368016167084) (lf 747682759690207244) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3326247) (lf 91268994875406) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13356032135) (lf 3342691) (lf 16509747256) (lf 13356032135)) (node (lf 135801968418983) (lf 1117015860944044099) (lf 135801968418983) (lf 135801968418983)) (node (lf 2040021) (lf 9150666020136072118318) (lf 2040021) (lf 2040021)) (node (lf 139104933028069) (lf 16845930564) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1187857) (lf 1080943082922598416) (lf 9003056051943247773766) (lf 1187857)) (node (lf 21475369016) (lf 8265006115321614434320) (lf 21475369016) (lf 21475369016)) (node (lf 1597603) (lf 9371900858127027437632) (lf 1597603) (lf 1597603)) (node (lf 1153058410315284712) (lf 1098992668690514000) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1026915284316102818) (lf 1144021519279570988) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 15638077641) (lf 9371810772940340330536) (lf 15638077641) (lf 15638077641)) (node (lf 136905372803301) (lf 9372062998708729348180) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195139) (lf 936857579513495560) (lf 3195139) (lf 3195139))) (node (node (lf 1351139264859291684) (lf 1080969471201927232) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 62127843385361) (lf 9298077842039919706156) (lf 62127843385361) (lf 62127843385361)) (node (lf 8523735087) (lf 140746884603916) (lf 8523735087) (lf 8523735087)) (node (lf 3424565) (lf 1153035863346249742) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11476787339) (lf 3424633) (lf 135253889826896) (lf 11476787339)) (node (lf 8120639529) (lf 1144050653250650179) (lf 8120639529) (lf 8120639529)) (node (lf 1826971) (lf 8265042165009354391606) (lf 1826971) (lf 1826971)) (node (lf 66528440279127) (lf 2097307) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 115460667555987) (lf 783718705078321192) (lf 1153056760912593012) (lf 115460667555987)) (node (lf 97926090784102505085681668) (lf 9150503874056812068880) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443613413) (lf 7822338331533634011208) (lf 16443613413) (lf 16443613413)) (node (lf 141304224653533) (lf 1130538762373087342) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 100616656707719) (lf 1116999921649516590) (lf 100616656707719) (lf 100616656707719)) (node (lf 12248998395249496195084) (lf 8265096200508301541416) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 15906726059) (lf 9372063005305799114848) (lf 15906726059) (lf 15906726059)) (node (lf 3293449) (lf 78074720927756) (lf 3293449) (lf 3293449))) (node (node (lf 61026049810447) (lf 954873085252239432) (lf 61026049810447) (lf 61026049810447)) (node (lf 5839167571) (lf 9150666019036560490540) (lf 5839167571) (lf 5839167571)) (node (lf 62129856946257) (lf 138005084798996) (lf 62129856946257) (lf 62129856946257)) (node (lf 3506497) (lf 13288128534) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 548869) (lf 3293509) (lf 936856480001851414) (lf 548869)) (node (lf 11142328850567594852366) (lf 1080973869248479299) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16309199059) (lf 9372080991117006307372) (lf 16309199059) (lf 16309199059)) (node (lf 1657386792662171728) (lf 137999849668630) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 3020005387) (lf 3391869) (lf 130857722298476) (lf 3020005387)) (node (lf 417835) (lf 7527028265980833103888) (lf 417835) (lf 417835)) (node (lf 1663131) (lf 8265060179407863906358) (lf 1663131) (lf 1663131)) (node (lf 69826975031351) (lf 138001997414456) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 696341) (lf 864783491928686632) (lf 696341) (lf 696341)) (node (lf 125907840344261) (lf 8855391997673941401616) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369543845) (lf 8265096218100487585864) (lf 15369543845) (lf 15369543845)) (node (lf 9335178535360133824700) (lf 140754334679156) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6715398561535624495238) (lf 1144021519413788718) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 114912724082829) (lf 8855446054063609479208) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129722712141) (lf 85221547401228) (lf 62129722712141) (lf 62129722712141)) (node (lf 3408145) (lf 1098955282677137420) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1597587) (lf 3277139) (lf 135250937036836) (lf 1597587)) (node (lf 1089971177395601554) (lf 1135019269370642508) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1761367) (lf 7527172397661583638574) (lf 1761367) (lf 1761367)) (node (lf 1153054011731837136) (lf 1130494776941264932) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 112711552835717) (lf 756694357259911184) (lf 1044949469739221048) (lf 112711552835717)) (node (lf 2056347) (lf 9297933711458680799248) (lf 2056347) (lf 2056347)) (node (lf 23623114832) (lf 9371954895824997842998) (lf 23623114832) (lf 23623114832)) (node (lf 140204310192311) (lf 936856485035114564) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 19193315342) (lf 1144006675268616232) (lf 19193315342) (lf 19193315342)) (node (lf 963880284776317062) (lf 9298275985030361579536) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257831) (lf 8265096220299510841420) (lf 15638257831) (lf 15638257831)) (node (lf 141304359002361) (lf 127550328324104) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 10920724715757726105608) (lf 1116992774085738550) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 7449747471) (lf 7084369473998944649260) (lf 7449747471) (lf 7449747471)) (node (lf 139104396091621) (lf 138004279394312) (lf 139104396091621) (lf 139104396091621)) (node (lf 3490079) (lf 891789696731381772) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1105927) (lf 3318163) (lf 140748628885542) (lf 1105927)) (node (lf 1499191) (lf 1144030866671910996) (lf 1499191) (lf 1499191)) (node (lf 16711868629) (lf 9298113871936450363438) (lf 16711868629) (lf 16711868629)) (node (lf 8121131123) (lf 1071947981182058534) (lf 8121131123) (lf 8121131123))) (node (node (lf 3154239495) (lf 918813493921341456) (lf 9076734940747651481668) (lf 3154239495)) (node (lf 12953575607) (lf 7822239221555506102288) (lf 12953575607) (lf 12953575607)) (node (lf 1876163) (lf 7896125303430559924288) (lf 1876163) (lf 1876163)) (node (lf 1693419988130267192) (lf 1044943975603830854) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 1466531) (lf 1008900880973791267) (lf 1466531) (lf 1466531)) (node (lf 12101532530700077023240) (lf 9150404808059149271080) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 108807751488355205487820840) (lf 9372062994310682837068) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 141303956250817) (lf 127550328602632) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 11611234443) (lf 954868679756505152) (lf 11611234443) (lf 11611234443)) (node (lf 7584096337) (lf 7896107278036934131756) (lf 7584096337) (lf 7584096337)) (node (lf 1957999) (lf 1130511268005314572) (lf 1957999) (lf 1957999)) (node (lf 3375405) (lf 127552879132686) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9740061023700435124228) (lf 3244397) (lf 134153572876356) (lf 9740061023700435124228)) (node (lf 135252212596902) (lf 1144037459110920227) (lf 135252212596902) (lf 135252212596902)) (node (lf 680011) (lf 9372080992216517935150) (lf 680011) (lf 680011)) (node (lf 1135043461982863588) (lf 15570526312) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1224988445433233416) (lf 1116999919636250640) (lf 1153055658313941062) (lf 1224988445433233416)) (node (lf 565315) (lf 7527172381168909221904) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 9371909865326282195008) (lf 7047258181) (lf 7047258181)) (node (lf 1007723) (lf 140754334384208) (lf 1007723) (lf 1007723))) (node (node (lf 30239724216359) (lf 900815587818102830) (lf 30239724216359) (lf 30239724216359)) (node (lf 15772262603) (lf 8855337967672552390696) (lf 15772262603) (lf 15772262603)) (node (lf 136905372803241) (lf 9371954913417183887446) (lf 136905372803241) (lf 136905372803241)) (node (lf 3326211) (lf 1044949469739221000) (lf 3326211) (lf 3326211))) (node (node (lf 130303739125925) (lf 1116999922857476160) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085556881) (lf 9298113870836938735660) (lf 123709085556881) (lf 123709085556881)) (node (lf 140203907735727) (lf 9530466318) (lf 140203907735727) (lf 140203907735727)) (node (lf 3359035) (lf 891820483057057812) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1106053) (lf 3293511) (lf 140751447654422) (lf 1106053)) (node (lf 855780147877691534) (lf 1135017065582231619) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1744981) (lf 8264961095818015064110) (lf 1744981) (lf 1744981)) (node (lf 141303419363565) (lf 138001863180310) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 5167521805) (lf 3506557) (lf 17181818990) (lf 5167521805)) (node (lf 1548459) (lf 9150341744470226436112) (lf 1548459) (lf 1548459)) (node (lf 16980386013) (lf 9371864823832450269238) (lf 16980386013) (lf 16980386013)) (node (lf 140204444672243) (lf 138004547862584) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 3691175943) (lf 918826693899681832) (lf 3691175943) (lf 3691175943)) (node (lf 7822338331541218279556) (lf 8265105194513416765456) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986815079) (lf 9298122893429356281928) (lf 7986815079) (lf 7986815079)) (node (lf 1720444884832075838) (lf 738667307118723080) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 8486322024707295297670) (lf 878307492667850806) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130306155323589) (lf 9150666016837537234984) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727060930637) (lf 16844505096) (lf 68727060930637) (lf 68727060930637)) (node (lf 3211543) (lf 1153011673955860492) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1409359877) (lf 3424597) (lf 140748494667812) (lf 1409359877)) (node (lf 3422855189) (lf 963886881576763476) (lf 3422855189) (lf 3422855189)) (node (lf 1540295949585891398) (lf 8855337970971087274030) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 7986913395) (lf 1130533259848810532) (lf 7986913395) (lf 7986913395))) (node (node (lf 918828891648401546) (lf 878296495001272336) (lf 140751447654456) (lf 918828891648401546)) (node (lf 16980091053) (lf 7379481334988652527632) (lf 16980091053) (lf 16980091053)) (node (lf 17248821469) (lf 9298276005921082507318) (lf 17248821469) (lf 17248821469)) (node (lf 9372063017957968232630) (lf 1130533261996294212) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1581201) (lf 819749701120606252) (lf 1581201) (lf 1581201)) (node (lf 1646665) (lf 7379472340983537303592) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 8855401037858544992332) (lf 16577781959) (lf 16577781959)) (node (lf 141304358969585) (lf 11140382728) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 11342758052) (lf 1144014371850010678) (lf 11342758052) (lf 11342758052)) (node (lf 1504262754050588742) (lf 8264961094718503436332) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 139104396091565) (lf 17181138952) (lf 139104396091565) (lf 139104396091565)) (node (lf 3227941) (lf 9002902897670079692812) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764803079) (lf 3473761) (lf 13153894456) (lf 4764803079)) (node (lf 65424767508503) (lf 1135024764781297750) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761481) (lf 9150548926545760272430) (lf 1761481) (lf 1761481)) (node (lf 8121131109) (lf 1130538757541249062) (lf 8121131109) (lf 8121131109))) (node (node (lf 96216999387271) (lf 954842291477438480) (lf 9003074065242245660740) (lf 96216999387271)) (node (lf 17114325175) (lf 9150404794865009737744) (lf 17114325175) (lf 17114325175)) (node (lf 1892547) (lf 9298077853035035983936) (lf 1892547) (lf 1892547)) (node (lf 141303956300009) (lf 140750777180230) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 6778331173) (lf 1080971124496269356) (lf 6778331173) (lf 6778331173)) (node (lf 128106595147973) (lf 7527136365566029725736) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751488355205353373736) (lf 8855446078252865290324) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 9482770506747171700928) (lf 891820483057057800) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 8633859947400709554314) (lf 963875879145463872) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62127843418185) (lf 9298059827641410191404) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584211047) (lf 1044920335097200652) (lf 7584211047) (lf 7584211047)) (node (lf 3359023) (lf 17181032462) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9740205152083120300038) (lf 3457393) (lf 129755660517446) (lf 9740205152083120300038)) (node (lf 3825655849) (lf 1117024657037197347) (lf 3825655849) (lf 3825655849)) (node (lf 1810643) (lf 7896071254737473241142) (lf 1810643) (lf 1810643)) (node (lf 1135043461982748884) (lf 16846258284) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 114908697059469) (lf 1135014318145765392) (lf 1153049061915164752) (lf 114908697059469)) (node (lf 1614019) (lf 9150485859658302554128) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 9371954901322555981888) (lf 7315693605) (lf 7315693605)) (node (lf 2056427) (lf 1108013062084804712) (lf 2056427) (lf 2056427))) (node (node (lf 56628003266567) (lf 963865983540641827) (lf 56628003266567) (lf 56628003266567)) (node (lf 42336231399437) (lf 7822338313941447966760) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150666052579048063144) (lf 9298276023513268551766) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3482023) (lf 1099005860212703240) (lf 3482023) (lf 3482023))) (node (node (lf 846771849111306380) (lf 1135014321366990912) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 132506252353681) (lf 9150548925446248644652) (lf 132506252353681) (lf 132506252353681)) (node (lf 9372026984762366017710) (lf 1269780) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3506491) (lf 140750776483860) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597573) (lf 3375437) (lf 11006312484) (lf 1597573)) (node (lf 1071961176664227982) (lf 954875282128011340) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1531270608053633044) (lf 7527136368864564609070) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 141303419363537) (lf 138004279394326) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 5167751181) (lf 3408255) (lf 1044942872669356088) (lf 5167751181)) (node (lf 1564843) (lf 7084324422609508073488) (lf 1564843) (lf 1564843)) (node (lf 1135030266232471756) (lf 9298113876334496874550) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 140204444672183) (lf 135250333057080) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1269907) (lf 1008898686447255592) (lf 1269907) (lf 1269907)) (node (lf 1630279) (lf 9371909838938003128336) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 9371954905720602493000) (lf 7449927751) (lf 7449927751)) (node (lf 141304358887647) (lf 9529573384) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 57727112241189) (lf 954863182198366262) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707854109071898132676) (lf 9372062974519473537064) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110016382146554406048989228) (lf 2056200) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3440925) (lf 108861046964236) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483134469) (lf 3424599) (lf 1153030367264423972) (lf 2483134469)) (node (lf 7852204069) (lf 1080980471888609364) (lf 7852204069) (lf 7852204069)) (node (lf 14430134471) (lf 7896125293534955274286) (lf 14430134471) (lf 14430134471)) (node (lf 16577896691) (lf 11141341222) (lf 16577896691) (lf 16577896691))) (node (node (lf 1140973579) (lf 819744752043212816) (lf 140753998102584) (lf 1140973579)) (node (lf 532543) (lf 8264925050528321617936) (lf 532543) (lf 532543)) (node (lf 2105569) (lf 7822320312737077985344) (lf 2105569) (lf 2105569)) (node (lf 2039929) (lf 1107993270875504708) (lf 2039929) (lf 2039929))) (node (node (lf 15033958544) (lf 878307491996762156) (lf 15033958544) (lf 15033958544)) (node (lf 57729796874311) (lf 8264925063722461151272) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642343) (lf 8855446073854818779212) (lf 66528037642343) (lf 66528037642343)) (node (lf 141304358904001) (lf 13288128520) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 15570641062) (lf 900825489529700416) (lf 15570641062) (lf 15570641062)) (node (lf 1712209) (lf 7822284272944942678060) (lf 1712209) (lf 1712209)) (node (lf 130307497500845) (lf 76974068498444) (lf 130307497500845) (lf 130307497500845)) (node (lf 3211559) (lf 1153051256375050252) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4765048839) (lf 3162467) (lf 15838576696) (lf 4765048839)) (node (lf 93696104730989123407855654) (lf 1080987063388209219) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1843413) (lf 9150593962542034059310) (lf 1843413) (lf 1843413)) (node (lf 139104933028083) (lf 1007672) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 95667176464522) (lf 1008885487810928656) (lf 9002947965552190685254) (lf 95667176464522)) (node (lf 175926223028280) (lf 7527136352371890192400) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925283) (lf 8855392024062220468288) (lf 1925283) (lf 1925283)) (node (lf 17249018101) (lf 1130531063778312272) (lf 17249018101) (lf 17249018101))) (node (node (lf 125905424130181) (lf 1135014320024813612) (lf 125905424130181) (lf 125905424130181)) (node (lf 14027399365) (lf 8855301938875533361192) (lf 14027399365) (lf 14027399365)) (node (lf 136904835915977) (lf 9150666041026793046100) (lf 136904835915977) (lf 136904835915977)) (node (lf 9482761497348356702400) (lf 1098986069003108360) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 59926403964941) (lf 1008913531800387648) (lf 59926403964941) (lf 59926403964941)) (node (lf 62127843418129) (lf 8265060173910305767468) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584210991) (lf 1130537656284774412) (lf 7584210991) (lf 7584210991)) (node (lf 3522863) (lf 8781532962685419290638) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2885804043) (lf 3162487) (lf 129756331606096) (lf 2885804043)) (node (lf 66524279136297) (lf 1135043456478969976) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827027) (lf 9298023804341949300790) (lf 1827027) (lf 1827027)) (node (lf 66528440377399) (lf 16846323828) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1543675923) (lf 1144021517400522768) (lf 1153055660595642472) (lf 1543675923)) (node (lf 1613893) (lf 7896125277042280857616) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 9298276011418640646208) (lf 16443580645) (lf 16443580645)) (node (lf 208915598884972) (lf 140754334613612) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 100617059377319) (lf 1008913530592428078) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928820162573) (lf 9150503887250951602216) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150666052578913616040) (lf 9298240000213807661152) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3178761) (lf 140753461166088) (lf 3178761) (lf 3178761))) (node (node (lf 8707709974640019669132) (lf 1144021520621748288) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1080987069898653840) (lf 9150593961442522431532) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1144045712696983726) (lf 138004279394324) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3408193) (lf 11140382742) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597575) (lf 3359055) (lf 127554355527716) (lf 1597575)) (node (lf 942131) (lf 1008918479804039244) (lf 942131) (lf 942131)) (node (lf 16443416787) (lf 8855301942174068244526) (lf 16443416787) (lf 16443416787)) (node (lf 141303419314385) (lf 138005084798998) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 112711552835723) (lf 3539327) (lf 1044943972181000248) (lf 112711552835723)) (node (lf 1466523) (lf 7895981161854204739600) (lf 1466523) (lf 1466523)) (node (lf 23623114832) (lf 9371909859828724056118) (lf 23623114832) (lf 23623114832)) (node (lf 140204310421687) (lf 17181925432) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 2326548) (lf 1080971124227833896) (lf 2326548) (lf 2326548)) (node (lf 6912794631) (lf 9371954874934276915216) (lf 6912794631) (lf 6912794631)) (node (lf 6912794663) (lf 9298276015816687157320) (lf 6912794663) (lf 6912794663)) (node (lf 9445881521099734106302) (lf 114354578161672) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 31338833158153) (lf 1008906378532118582) (lf 31338833158153) (lf 31338833158153)) (node (lf 8707854107422429315212) (lf 7822203208151649861676) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057873069) (lf 138001863180296) (lf 132507057873069) (lf 132507057873069)) (node (lf 3359007) (lf 130851279847436) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074117765) (lf 3391835) (lf 127554489745446) (lf 11074117765)) (node (lf 1387172460663029796) (lf 1135023665269669972) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 135804653068487) (lf 9371864819434403758126) (lf 135804653068487) (lf 135804653068487)) (node (lf 16309182643) (lf 891803996086911014) (lf 16309182643) (lf 16309182643))) (node (node (lf 139279) (lf 878307490117713936) (lf 9076689904751377694788) (lf 139279)) (node (lf 8523341879) (lf 9371729694952907980816) (lf 8523341879) (lf 8523341879)) (node (lf 106994141370981130044981282) (lf 9150485886046581620800) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 66528306077753) (lf 140754334285892) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 417827) (lf 954857684640038947) (lf 417827) (lf 417827)) (node (lf 44535120437257) (lf 7527091329569755938856) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642281) (lf 9150666036628746534988) (lf 66528037642281) (lf 66528037642281)) (node (lf 141304224751809) (lf 2097160) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 3154468875) (lf 918839888039215168) (lf 3154468875) (lf 3154468875)) (node (lf 5436448785) (lf 9150449846254446313516) (lf 5436448785) (lf 5436448785)) (node (lf 8855504637150434525356) (lf 10403020812) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3457321) (lf 9529917454) (lf 3457321) (lf 3457321)))) (node (node (node (lf 108862792384647) (lf 3178857) (lf 2097208) (lf 108862792384647)) (node (lf 135802505322663) (lf 1117015865977405536) (lf 135802505322663) (lf 135802505322663)) (node (lf 1843401) (lf 9298239972726016966702) (lf 1843401) (lf 1843401)) (node (lf 139104933028053) (lf 13288824902) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 9346855575561) (lf 1080943082922860560) (lf 9076843028238220197958) (lf 9346855575561)) (node (lf 17248559295) (lf 8855301925681393827856) (lf 17248559295) (lf 17248559295)) (node (lf 8929278100447367282850) (lf 8265105220901695832128) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056315) (lf 1130537660848177232) (lf 2056315) (lf 2056315))) (node (node (lf 8412490009117514285188) (lf 819750800632234030) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1044949476249747652) (lf 7527172394363048755240) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 132506789388457) (lf 9372081013107238862932) (lf 132506789388457) (lf 132506789388457)) (node (lf 3219847) (lf 1044943972181000200) (lf 3219847) (lf 3219847))) (node (node (lf 1351139264859291660) (lf 1080971125838446656) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 62128917192721) (lf 9371864818334892130348) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203907735787) (lf 140754333827084) (lf 140203907735787) (lf 140203907735787)) (node (lf 3506485) (lf 1153049057485979662) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13624270987) (lf 3449251) (lf 17181573200) (lf 13624270987)) (node (lf 66524816023593) (lf 1144052854756982908) (lf 66524816023593) (lf 66524816023593)) (node (lf 1728715) (lf 9150485880549023481910) (lf 1728715) (lf 1728715)) (node (lf 66528440279095) (lf 2097403) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 172051) (lf 819747494782369827) (lf 172051) (lf 172051)) (node (lf 97926681079912863791333380) (lf 9298077826646756917264) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 8855355999663247949896) (lf 15906676933) (lf 15906676933)) (node (lf 9445872513900345131228) (lf 140753461534830) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 127005875314855) (lf 1135002774548742190) (lf 127005875314855) (lf 127005875314855)) (node (lf 12249124497688531386380) (lf 8855392010868080934952) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16040943819) (lf 9372081019704308629600) (lf 16040943819) (lf 16040943819)) (node (lf 3326217) (lf 639588116658765836) (lf 3326217) (lf 3326217))) (node (node (lf 61026049777679) (lf 963880284506996808) (lf 61026049777679) (lf 61026049777679)) (node (lf 7718215763) (lf 9298239971626505338924) (lf 7718215763) (lf 7718215763)) (node (lf 62129856913489) (lf 17181138964) (lf 62129856913489) (lf 62129856913489)) (node (lf 3522881) (lf 16509747222) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 90119) (lf 3342661) (lf 1044942872669356054) (lf 90119)) (node (lf 11142328850567594819598) (lf 1080973874818842696) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14295916691) (lf 7084369475098456277038) (lf 14295916691) (lf 14295916691)) (node (lf 1657386792662138960) (lf 1269782) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 5167489035) (lf 3416479) (lf 135255768875116) (lf 5167489035)) (node (lf 1414197357364789290) (lf 7822176171160722800656) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 9224371956932425629850) (lf 8855355989767643299894) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 113039213253971786519461942) (lf 114359611818040) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 3691175955) (lf 878307491728326696) (lf 3691175955) (lf 3691175955)) (node (lf 125908377247941) (lf 9150539902853831098384) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074085041038983332) (lf 8855392028460266979400) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 2089087) (lf 140753998405750) (lf 2089087) (lf 2089087))) (node (node (lf 8486322024707362447522) (lf 864791188308672547) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 112713566560397) (lf 9150593959243499175976) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722712109) (lf 1269883) (lf 62129722712109) (lf 62129722712109)) (node (lf 3457297) (lf 90169349013516) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7158066364012550996100) (lf 3342675) (lf 17181212708) (lf 7158066364012550996100)) (node (lf 3825623077) (lf 1144026466477916236) (lf 3825623077) (lf 3825623077)) (node (lf 47834326425623) (lf 7822320302841473335342) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153054011731804368) (lf 11007123492) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 774698310208405636) (lf 878294295977984016) (lf 1062963868517138488) (lf 774698310208405636)) (node (lf 9224227824150015983770) (lf 9371720687753653223440) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843423) (lf 9150666024534118629430) (lf 1843423) (lf 1843423)) (node (lf 135805189939383) (lf 1130517868833275972) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 19193643030) (lf 1144021519011135528) (lf 19193643030) (lf 19193643030)) (node (lf 1035937878814244998) (lf 9372062961325334003728) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577847527) (lf 8855392030659290234956) (lf 16577847527) (lf 16577847527)) (node (lf 141304359002353) (lf 11006148616) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 10920940896786378440740) (lf 1116999922186387510) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 5033746447) (lf 7379517379178834346028) (lf 5033746447) (lf 5033746447)) (node (lf 132507057823949) (lf 138004682096648) (lf 132507057823949) (lf 132507057823949)) (node (lf 3522847) (lf 936825693676175372) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1006706695) (lf 3375457) (lf 7674728331454972461094) (lf 1006706695)) (node (lf 31339772796967) (lf 1008923970718318627) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761493) (lf 9371900848231422787630) (lf 1761493) (lf 1761493)) (node (lf 8389566579) (lf 1130534359494672422) (lf 8389566579) (lf 8389566579))) (node (node (lf 122887) (lf 918813493921603600) (lf 1153035866970128452) (lf 122887)) (node (lf 12953575599) (lf 7896026197850478526480) (lf 12953575599) (lf 12953575599)) (node (lf 1876131) (lf 8265060184905422045248) (lf 1876131) (lf 1876131)) (node (lf 141303956300021) (lf 1130531063107223622) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1351717) (lf 1008900880973979692) (lf 1351717) (lf 1351717)) (node (lf 12101532530700077006856) (lf 9297978760649094119464) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 108807456308923179341512744) (lf 9372081008709192351820) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 141303956119745) (lf 129749620293640) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 15772000427) (lf 954870336271843392) (lf 15772000427) (lf 15772000427)) (node (lf 6510223377) (lf 8265042159511796252716) (lf 6510223377) (lf 6510223377)) (node (lf 69826572574827) (lf 891797947766325260) (lf 69826572574827) (lf 69826572574827)) (node (lf 3391789) (lf 130851414065166) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9740205138888510980100) (lf 3342701) (lf 17181474884) (lf 9740205138888510980100)) (node (lf 135252682399910) (lf 1144037461594194016) (lf 135252682399910) (lf 135252682399910)) (node (lf 1007699) (lf 7379562420672666271798) (lf 1007699) (lf 1007699)) (node (lf 1135043461982863572) (lf 15570264168) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1225023080250851340) (lf 1134986279256350736) (lf 1153056757825585222) (lf 1225023080250851340)) (node (lf 581699) (lf 7822320286348798918672) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 8855446067257749012544) (lf 7047258149) (lf 7047258149)) (node (lf 2072827) (lf 1130533264412213352) (lf 2072827) (lf 2072827))) (node (node (lf 56628540153895) (lf 918829992434565166) (lf 56628540153895) (lf 56628540153895)) (node (lf 13758980235) (lf 9150485872852442087464) (lf 13758980235) (lf 13758980235)) (node (lf 132506789159081) (lf 9150666042126304673878) (lf 132506789159081) (lf 132506789159081)) (node (lf 3350935) (lf 1098992666072973320) (lf 3350935) (lf 3350935))) (node (node (lf 103915460010125) (lf 1135012667535654947) (lf 103915460010125) (lf 103915460010125)) (node (lf 132505178579089) (lf 9371900847131911159852) (lf 132505178579089) (lf 132505178579089)) (node (lf 140203773485231) (lf 16845488142) (lf 140203773485231) (lf 140203773485231)) (node (lf 3391803) (lf 936856480001851412) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3375433) (lf 140753058463766) (lf 1138821)) (node (lf 1071961176664260774) (lf 1135017070347386952) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135158293) (lf 9150404811357684154414) (lf 64327135158293) (lf 64327135158293)) (node (lf 132507192107217) (lf 108862053597206) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 42334217707533) (lf 3539325) (lf 17181868148) (lf 42334217707533)) (node (lf 1548443) (lf 9297915697060171284496) (lf 1548443) (lf 1548443)) (node (lf 14832804045) (lf 8265096208204882935862) (lf 14832804045) (lf 14832804045)) (node (lf 136905775538359) (lf 130852286480440) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 5838659591) (lf 918841537642201128) (lf 5838659591) (lf 5838659591)) (node (lf 8412634141899923931268) (lf 8855401004873196158992) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274567) (lf 8855446071655795523656) (lf 7047274567) (lf 7047274567)) (node (lf 14093884496544902529086) (lf 9395339272) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1384489) (lf 900827140072210486) (lf 1384489) (lf 1384489)) (node (lf 114912724033677) (lf 9298239969427482083368) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727060930605) (lf 91269867290632) (lf 68727060930605) (lf 68727060930605)) (node (lf 3277079) (lf 91268860657676) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483101701) (lf 3490133) (lf 8707745998485074772004) (lf 2483101701)) (node (lf 7852154917) (lf 1008922871206674467) (lf 7852154917) (lf 7852154917)) (node (lf 1540278906820018198) (lf 9150485876150976970798) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 7986896979) (lf 1130537657895387172) (lf 7986896979) (lf 7986896979))) (node (node (lf 918828891447050372) (lf 783715955024183312) (lf 140753058463800) (lf 918828891447050372)) (node (lf 1564735) (lf 7527055287578597376016) (lf 1564735) (lf 1564735)) (node (lf 1843421) (lf 9372062982216054931510) (lf 1843421) (lf 1843421)) (node (lf 9150697582724241866934) (lf 1071964473856475204) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1843345) (lf 878301994438541356) (lf 1843345) (lf 1843345)) (node (lf 44535120453701) (lf 8264916056523206393896) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 9150548943038434689100) (lf 16577781927) (lf 16577781927)) (node (lf 141304358969569) (lf 140748628738056) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 127554691580068) (lf 1144014369366499382) (lf 127554691580068) (lf 127554691580068)) (node (lf 1504246260973486094) (lf 9150404810258172526636) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 132507057627309) (lf 17180876808) (lf 132507057627309) (lf 132507057627309)) (node (lf 3309861) (lf 9076689873965052117004) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1543626759) (lf 3490145) (lf 13288128568) (lf 1543626759)) (node (lf 65424633258007) (lf 1144031961552699459) (lf 65424633258007) (lf 65424633258007)) (node (lf 2040023) (lf 9298122879135705120814) (lf 2040023) (lf 2040023)) (node (lf 8121131093) (lf 140748629696550) (lf 8121131093) (lf 8121131093))) (node (node (lf 783705509597364358) (lf 954870333050617872) (lf 1153051260133146692) (lf 783705509597364358)) (node (lf 17114325167) (lf 9297978747454954586128) (lf 17114325167) (lf 17114325167)) (node (lf 1892515) (lf 9371864829330008408128) (lf 1892515) (lf 1892515)) (node (lf 17249018103) (lf 140750776918086) (lf 17249018103) (lf 17249018103))) (node (node (lf 88255274378863047984037892) (lf 1116987276527599660) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027399367) (lf 7822284270745919422504) (lf 14027399367) (lf 14027399367)) (node (lf 136905372803303) (lf 9150593983432754987092) (lf 136905372803303) (lf 136905372803303)) (node (lf 9482770506747171569856) (lf 936856480001851400) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 1417261) (lf 963877535526600768) (lf 1417261) (lf 1417261)) (node (lf 44535388905489) (lf 9371846803936382615596) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856897071) (lf 1130531059214909452) (lf 62129856897071) (lf 62129856897071)) (node (lf 3408175) (lf 936826793187803150) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9740205152083120300036) (lf 3482023) (lf 134153707094086) (lf 9740205152083120300036)) (node (lf 8120639543) (lf 1117024659922944112) (lf 8120639543) (lf 8120639543)) (node (lf 1810635) (lf 8265006136212335362102) (lf 1810635) (lf 1810635)) (node (lf 2023543) (lf 15973179502) (lf 2023543) (lf 2023543))) (node (node (lf 14026940559) (lf 1143993478645309456) (lf 1153052360450097232) (lf 14026940559)) (node (lf 1630403) (lf 9298059812248247402512) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 9150666030031676768320) (lf 7852564549) (lf 7852564549)) (node (lf 2072701) (lf 1130538761970434152) (lf 2072701) (lf 2072701))) (node (node (lf 88858040197222780681601030) (lf 1008901980485435427) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59928551710733) (lf 7896125290236420390952) (lf 59928551710733) (lf 59928551710733)) (node (lf 8855486620552901755048) (lf 9372062999808240975958) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3514795) (lf 1108013059601661960) (lf 3514795) (lf 3514795))) (node (node (lf 1062952877763674276) (lf 1144019866924613667) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1080987069898653896) (lf 9298122878036193493036) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1080995317913796782) (lf 2056212) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3522875) (lf 140751447654420) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 107763145932836) (lf 1138823)) (node (lf 8781505959233624260750) (lf 954875284275494988) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1531287650685304852) (lf 7822284274044454305838) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 141303419347177) (lf 138004547862550) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 81000834017446539126980612) (lf 3441023) (lf 1062957271447273528) (lf 81000834017446539126980612)) (node (lf 1564827) (lf 7379472327789397770256) (lf 1564827) (lf 1564827)) (node (lf 17114603743) (lf 9371900852629469298742) (lf 17114603743) (lf 17114603743)) (node (lf 136905775440055) (lf 138005219033144) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1269899) (lf 1008898681950724136) (lf 1269899) (lf 1269899)) (node (lf 5839069255) (lf 8855446040869469945872) (lf 5839069255) (lf 5839069255)) (node (lf 7449927719) (lf 9150666034429723279432) (lf 7449927719) (lf 7449927719)) (node (lf 141304358887615) (lf 78069083783176) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 31338833174537) (lf 954870335600754742) (lf 31338833174537) (lf 31338833174537)) (node (lf 8117504253868195217548) (lf 9372080988917983051816) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 110016824868412175078228012) (lf 10402332680) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3473693) (lf 114358605185036) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630618117) (lf 3490135) (lf 9076897052742051069988) (lf 4630618117)) (node (lf 7852204053) (lf 1117009266760155220) (lf 7852204053) (lf 7852204053)) (node (lf 14967038151) (lf 8265060175009817395246) (lf 14967038151) (lf 14967038151)) (node (lf 16443662515) (lf 16845684774) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140973575) (lf 878301992559493136) (lf 7674737355146901635140) (lf 1140973575)) (node (lf 8523358271) (lf 8855220860888101011472) (lf 8523358271) (lf 8523358271)) (node (lf 17248821457) (lf 7896107289032050409536) (lf 17248821457) (lf 17248821457)) (node (lf 66528440393833) (lf 1130538759554515012) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 303139) (lf 900814488306475052) (lf 303139) (lf 303139)) (node (lf 44535120453641) (lf 9150368779262130241576) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528037642341) (lf 9150593979034708475980) (lf 66528037642341) (lf 66528037642341)) (node (lf 141304358772929) (lf 13959299080) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 15570641060) (lf 900825483422752832) (lf 15570641060) (lf 15570641060)) (node (lf 5436448841) (lf 7896071249239915102252) (lf 5436448841) (lf 5436448841)) (node (lf 139104127393965) (lf 85221546573836) (lf 139104127393965) (lf 139104127393965)) (node (lf 3260711) (lf 9529622542) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11208351879) (lf 3228003) (lf 15972810808) (lf 11208351879)) (node (lf 93696104730989123407855638) (lf 1080987068958376032) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711852233) (lf 9298167915131978907694) (lf 16711852233) (lf 16711852233)) (node (lf 136905641320661) (lf 2056248) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 95667176464518) (lf 1008885487811190800) (lf 9076734941847163109446) (lf 95667176464518)) (node (lf 175926223028280) (lf 7822284257551779889168) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990851) (lf 9150539929242110165056) (lf 1990851) (lf 1990851)) (node (lf 16712114409) (lf 1130533262801600592) (lf 16712114409) (lf 16712114409))) (node (node (lf 125905692565637) (lf 1144008874291871788) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107132035269) (lf 9150449844055423057960) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835915945) (lf 9298239993616737894484) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162371) (lf 1107993268392067080) (lf 3162371) (lf 3162371))) (node (node (lf 59926403915789) (lf 1080969471201902627) (lf 59926403915789) (lf 59926403915789)) (node (lf 62128917192777) (lf 8855355984270085161004) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826438324271) (lf 1107970729880502284) (lf 69826438324271) (lf 69826438324271)) (node (lf 3375413) (lf 8781587005880947834894) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9597722763) (lf 3252619) (lf 130855843250256) (lf 9597722763)) (node (lf 4362543145) (lf 1135043458626453624) (lf 4362543145) (lf 4362543145)) (node (lf 1827019) (lf 9371810780636921724982) (lf 1827019) (lf 1827019)) (node (lf 69827109511255) (lf 16510050422) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 5570224147) (lf 774711505823563816) (lf 1153056760107286632) (lf 5570224147)) (node (lf 46734412161093) (lf 8265060158517142978576) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241477) (lf 9372062987713613070400) (lf 15638241477) (lf 15638241477)) (node (lf 141304224719085) (lf 1099009161364930670) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 96218610196615) (lf 1080971124630487086) (lf 96218610196615) (lf 96218610196615)) (node (lf 59928551661581) (lf 9298077839840896450600) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 9372026976508780085344) (lf 7449976939) (lf 7449976939)) (node (lf 3211529) (lf 140753863868424) (lf 3211529) (lf 3211529))) (node (node (lf 1062952877763625100) (lf 918844288233209928) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1080987069898621072) (lf 9298167914032467279916) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1974385) (lf 138004547862548) (lf 1974385) (lf 1974385)) (node (lf 3440961) (lf 936839987327189014) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204363) (lf 3408207) (lf 129753378816036) (lf 1204363)) (node (lf 12282388627) (lf 1080976073842098252) (lf 12282388627) (lf 12282388627)) (node (lf 16443482325) (lf 9150449847353957941294) (lf 16443482325) (lf 16443482325)) (node (lf 9445818464107210014928) (lf 135250333057046) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 95117487743109) (lf 107215269134371) (lf 1062958370958917688) (lf 95117487743109)) (node (lf 2056371) (lf 8264916043329066860560) (lf 2056371) (lf 2056371)) (node (lf 23623114832) (lf 8855446061760190873654) (lf 23623114832) (lf 23623114832)) (node (lf 135805995245751) (lf 891820488761327684) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 2326540) (lf 1116985077504344104) (lf 2326540) (lf 2326540)) (node (lf 56630687883271) (lf 9150666003643397701648) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040927463) (lf 9372062992111659581512) (lf 16040927463) (lf 16040927463)) (node (lf 9445881521099733975230) (lf 107756703105032) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 57728185999397) (lf 1008913531129298998) (lf 57728185999397) (lf 57728185999397)) (node (lf 8707854109071898083468) (lf 7895990184446622285868) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127639757) (lf 138001997414408) (lf 139104127639757) (lf 139104127639757)) (node (lf 3408159) (lf 134149814779916) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221601413) (lf 3440987) (lf 134151559610406) (lf 13221601413)) (node (lf 1387172460663029780) (lf 1135023667417153620) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 1108007568553951430) (lf 8265096203806836424750) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9224480056519836713138) (lf 1130512369261789222) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3154255887) (lf 900799095143424016) (lf 1153030369411907652) (lf 3154255887)) (node (lf 516143) (lf 7084369458605781860368) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 9298059838636526469184) (lf 1892581) (lf 1892581)) (node (lf 1693419988264583272) (lf 936857584546742342) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1351843) (lf 954857689941966892) (lf 1351843) (lf 1351843)) (node (lf 57729259970569) (lf 7822239234749645635624) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 9298239989218691383372) (lf 62129453998121) (lf 62129453998121)) (node (lf 141304224686305) (lf 107756703383560) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 7181033515) (lf 918841539252813888) (lf 7181033515) (lf 7181033515)) (node (lf 6510223433) (lf 9298023798844391161900) (lf 6510223433) (lf 6510223433)) (node (lf 9298240007368015970476) (lf 16845471756) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3162411) (lf 107761669537806) (lf 3162411) (lf 3162411)))) (node (node (node (lf 40134925950983) (lf 3211625) (lf 108864805060676) (lf 40134925950983)) (node (lf 104465887019174) (lf 1135030262339436640) (lf 104465887019174) (lf 104465887019174)) (node (lf 2040033) (lf 9372026949020989390894) (lf 2040033) (lf 2040033)) (node (lf 136905641205973) (lf 16845946950) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 44531361898509) (lf 1080971122617221136) (lf 1153049061244076102) (lf 44531361898509)) (node (lf 17248559293) (lf 9150449830861283524624) (lf 17248559293) (lf 17248559293)) (node (lf 1876069) (lf 8855401031261475225664) (lf 1876069) (lf 1876069)) (node (lf 1024123) (lf 1107999867945271376) (lf 1024123) (lf 1024123))) (node (node (lf 1026913085091496068) (lf 878301994572759086) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1663051) (lf 7822320299542938452008) (lf 1663051) (lf 1663051)) (node (lf 136904835899561) (lf 8855446079352376918102) (lf 136904835899561) (lf 136904835899561)) (node (lf 3227907) (lf 1098987168514752520) (lf 3227907) (lf 3227907))) (node (node (lf 11068532857727317475340) (lf 1116998268757737507) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 132505178579145) (lf 8265096202707324796972) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192090799) (lf 738675560569667598) (lf 132507192090799) (lf 132507192090799)) (node (lf 3522869) (lf 11006148628) (lf 3522869) (lf 3522869)))) (node (node (node (lf 7453250302387237781643) (lf 3187075) (lf 129757942218856) (lf 7453250302387237781643)) (node (lf 516147) (lf 1144052856904466556) (lf 516147) (lf 516147)) (node (lf 2056403) (lf 9298059833138968330294) (lf 2056403) (lf 2056403)) (node (lf 66528440148023) (lf 107760394469432) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 5704425491) (lf 819747502097350696) (lf 5704425491) (lf 5704425491)) (node (lf 97926681115941660810297348) (lf 9371864802941729341456) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 9150503904843137646664) (lf 15906676901) (lf 15906676901)) (node (lf 9445872513900345131196) (lf 1108019659154571380) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 127004935774343) (lf 1135014320159031342) (lf 127004935774343) (lf 127004935774343)) (node (lf 12249124496039062568972) (lf 9298113868637915480104) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9224444023324234301610) (lf 9298276037806919712880) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178765) (lf 1152999579327774732) (lf 3178765) (lf 3178765))) (node (node (lf 11142112669538808283150) (lf 1008916274136809539) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7718232147) (lf 9372026947921477763116) (lf 7718232147) (lf 7718232147)) (node (lf 62129722695761) (lf 17181925396) (lf 62129722695761) (lf 62129722695761)) (node (lf 3547567) (lf 2097174) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 548871) (lf 3162439) (lf 936857579513495574) (lf 548871)) (node (lf 96218744414351) (lf 1117002666804314179) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309215443) (lf 7822239238048180518958) (lf 16309215443) (lf 16309215443)) (node (lf 1657386792527921232) (lf 2056214) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1140957189) (lf 3441021) (lf 17181802604) (lf 1140957189)) (node (lf 1564861) (lf 8264898028930557345808) (lf 1564861) (lf 1564861)) (node (lf 15101305045) (lf 9150503894947532996662) (lf 15101305045) (lf 15101305045)) (node (lf 113038991888536552793096246) (lf 127553751547960) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 5838659603) (lf 900812295390167080) (lf 5838659603) (lf 5838659603)) (node (lf 117111747289221) (lf 9298113855443775946768) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 8265105225299742343240) (lf 1892455) (lf 1892455)) (node (lf 1720444884832141422) (lf 140753998143606) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 8486285992611741450374) (lf 864791194952532022) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 130305886871693) (lf 9298167911833444024360) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727060930661) (lf 135250333098102) (lf 68727060930661) (lf 68727060930661)) (node (lf 3490065) (lf 7231862344203410636812) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1089541) (lf 3375445) (lf 1044925280483213348) (lf 1089541)) (node (lf 3825623061) (lf 1144026468625399884) (lf 3825623061) (lf 3825623061)) (node (lf 65426781003799) (lf 7896107279136445759534) (lf 65426781003799) (lf 65426781003799)) (node (lf 1153054011597586640) (lf 16845668388) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 918813498284261508) (lf 774708755769425936) (lf 1071971067906097208) (lf 918813498284261508)) (node (lf 12953559213) (lf 6715398548333900709904) (lf 12953559213) (lf 12953559213)) (node (lf 15101321425) (lf 9298239977124063477814) (lf 15101321425) (lf 15101321425)) (node (lf 9372063017957968363734) (lf 1044942876092203076) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 19193643022) (lf 783720904101576748) (lf 19193643022) (lf 19193643022)) (node (lf 8486466154191170060422) (lf 9372080975723843518480) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911047) (lf 9371900864724097204300) (lf 16040911047) (lf 16040911047)) (node (lf 141304359002337) (lf 1062939679260966920) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 10920940896786378424328) (lf 1135007172595253302) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 7449698319) (lf 7822239236948668891180) (lf 7449698319) (lf 7449698319)) (node (lf 132507057823917) (lf 138005084798984) (lf 132507057823917) (lf 132507057823917)) (node (lf 3178789) (lf 140746884055052) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1543577607) (lf 3408225) (lf 1153035864956862502) (lf 1543577607)) (node (lf 31339772698647) (lf 1008923970718318659) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101255881) (lf 8265105211006091182126) (lf 15101255881) (lf 15101255881)) (node (lf 68727597867093) (lf 1130537658029604902) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 385039) (lf 918841536031588368) (lf 9076843027138708570180) (lf 385039)) (node (lf 17114341567) (lf 8264961079325340647440) (lf 17114341567) (lf 17114341567)) (node (lf 1925351) (lf 8855355995265201438784) (lf 1925351) (lf 1925351)) (node (lf 136905775554793) (lf 1107994370387132486) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3020234789) (lf 1008913530458210348) (lf 3020234789) (lf 3020234789)) (node (lf 114912455614661) (lf 9371765736944066543656) (lf 114912455614661) (lf 114912455614661)) (node (lf 108807751456828358694338600) (lf 8265105231896812109908) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 141303419248833) (lf 135247849521160) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 11745452171) (lf 963875879145439267) (lf 11745452171) (lf 11745452171)) (node (lf 7583965201) (lf 8855337969871575646252) (lf 7583965201) (lf 7583965201)) (node (lf 7584211051) (lf 936833944040112140) (lf 7584211051) (lf 7584211051)) (node (lf 3457325) (lf 134149948997646) (lf 3457325) (lf 3457325)))) (node (node (node (lf 79791760605864921497911300) (lf 3285391) (lf 114362497499206) (lf 79791760605864921497911300)) (node (lf 1107989974220161190) (lf 1144037459110920259) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 190223699558474) (lf 7527136373262611120182) (lf 190223699558474) (lf 190223699558474)) (node (lf 1117027414004498644) (lf 16846225512) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1225023080250851336) (lf 1134996725959720976) (lf 9003056057440805912656) (lf 1225023080250851336)) (node (lf 614467) (lf 8265042144118633463824) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 9150593972437638709312) (lf 7852630117) (lf 7852630117)) (node (lf 2089211) (lf 1130534363923857512) (lf 2089211) (lf 2089211))) (node (node (lf 30239724199943) (lf 954858789453594670) (lf 30239724199943) (lf 30239724199943)) (node (lf 1053954476615417994) (lf 9298059825442386935848) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 136904835670185) (lf 9298239994716249522262) (lf 136904835670185) (lf 136904835670185)) (node (lf 3416479) (lf 1107999865461932040) (lf 3416479) (lf 3416479))) (node (node (lf 130304812884133) (lf 1135012670153392192) (lf 130304812884133) (lf 130304812884133)) (node (lf 132506252353737) (lf 8265105209906579554348) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203773452463) (lf 140747891392526) (lf 140203773452463) (lf 140203773452463)) (node (lf 3440955) (lf 936857579513495572) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204357) (lf 3424585) (lf 140753863868438) (lf 1204357)) (node (lf 1071952929991475342) (lf 1144024264971190339) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327135043605) (lf 9371765740242601426990) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363561) (lf 114359611818006) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3020005381) (lf 3359103) (lf 891820483057057848) (lf 3020005381)) (node (lf 2056381) (lf 9371702673355143708688) (lf 2056381) (lf 2056381)) (node (lf 16980353237) (lf 8855392018564662329398) (lf 16980353237) (lf 16980353237)) (node (lf 140204444672231) (lf 138004682096696) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 5838921751) (lf 954870334661230632) (lf 5838921751) (lf 5838921751)) (node (lf 8412670170696942895236) (lf 9150548910053085855760) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274535) (lf 9150593976835685220424) (lf 7047274535) (lf 7047274535)) (node (lf 141304358953199) (lf 76969572139016) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 31338833174565) (lf 918834390481076278) (lf 31338833174565) (lf 31338833174565)) (node (lf 130306155323533) (lf 9372026945722454507560) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129722466349) (lf 137999849668616) (lf 62129722466349) (lf 62129722466349)) (node (lf 3375389) (lf 9395699724) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630585349) (lf 3539285) (lf 8560181053094384680996) (lf 4630585349)) (node (lf 7852154901) (lf 1008922871206674499) (lf 7852154901) (lf 7852154901)) (node (lf 1540295949585891350) (lf 9298059828740921819182) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 7986896947) (lf 140748495216676) (lf 7986896947) (lf 7986896947))) (node (node (lf 918828891648401540) (lf 783705504496336912) (lf 1099008059235991608) (lf 918828891648401540)) (node (lf 4362592311) (lf 7822203192758487072784) (lf 4362592311) (lf 4362592311)) (node (lf 17248821457) (lf 9372080996614564446262) (lf 17248821457) (lf 17248821457)) (node (lf 9372063017957162926262) (lf 1130534361507938372) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1843393) (lf 864785690750451747) (lf 1843393) (lf 1843393)) (node (lf 57729259987013) (lf 9371720700947792756776) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 9298122895628379537484) (lf 15503777959) (lf 15503777959)) (node (lf 141304358969537) (lf 458760) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 127554691580068) (lf 1144021519950659638) (lf 127554691580068) (lf 127554691580068)) (node (lf 1504262754050588686) (lf 7379562415175108132908) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 139104127590605) (lf 17181925384) (lf 139104127590605) (lf 139104127590605)) (node (lf 3326245) (lf 9076734909961325903884) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617434119) (lf 3514795) (lf 13959299128) (lf 2617434119)) (node (lf 65424633159703) (lf 1080987063388209187) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101239497) (lf 9371909855430677545006) (lf 15101239497) (lf 15101239497)) (node (lf 8389566565) (lf 140754334040102) (lf 8389566565) (lf 8389566565))) (node (node (lf 79174434898054) (lf 963849490866135056) (lf 1153055658179723332) (lf 79174434898054)) (node (lf 1581121) (lf 9371765723749927010320) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 7896161332227578953792) (lf 1990891) (lf 1990891)) (node (lf 16712130793) (lf 140754334302278) (lf 16712130793) (lf 16712130793))) (node (node (lf 95119098552453) (lf 1116999921515298860) (lf 95119098552453) (lf 95119098552453)) (node (lf 128107132035271) (lf 7896071247040891846696) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789404873) (lf 9298167936022699835476) (lf 132506789404873) (lf 132506789404873)) (node (lf 9482770506746634698944) (lf 1044942872669356040) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 24741897609229) (lf 1008911876090232867) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192781) (lf 7822338316140471222316) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523751535) (lf 1130533258238197772) (lf 8523751535) (lf 8523751535)) (node (lf 3457327) (lf 1107963581578018830) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1006739467) (lf 3391859) (lf 17181491270) (lf 1006739467)) (node (lf 35737953558569) (lf 1117024662070427760) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056413) (lf 8855301946572114755638) (lf 2056413) (lf 2056413)) (node (lf 69827109511283) (lf 16846274670) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 14026940557) (lf 1144003925214478352) (lf 1153056758496673872) (lf 14026940557)) (node (lf 1663171) (lf 9371846788543219826704) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 9298239982621621616704) (lf 6778560549) (lf 6778560549)) (node (lf 1711436586065756268) (lf 140754334580840) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 88859811084653856798556166) (lf 1008901984982138926) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928820162629) (lf 8265060171711282511912) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150634525732254580904) (lf 9372081014206750490710) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3547567) (lf 140753058463752) (lf 3547567) (lf 3547567))) (node (node (lf 1062944631225090188) (lf 1144019869408149568) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1008921229187940496) (lf 9371909854331165917228) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1144046262788374702) (lf 16844783636) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3350935) (lf 140753863868436) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3457357) (lf 108862657576996) (lf 1204359)) (node (lf 1466419) (lf 1008918473160097827) (lf 1466419) (lf 1466419)) (node (lf 12544308434414017740820) (lf 7896071250339426730030) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 132507057856721) (lf 130852286480406) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 95117487743115) (lf 3473791) (lf 140750642249784) (lf 95117487743115)) (node (lf 2056383) (lf 7527046280379342618640) (lf 2056383) (lf 2056383)) (node (lf 17114587351) (lf 8265105215404137693238) (lf 17114587351) (lf 17114587351)) (node (lf 136905775308983) (lf 17181139000) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 19059081228) (lf 1008913530189774888) (lf 19059081228) (lf 19059081228)) (node (lf 6912925767) (lf 9150593946049359642640) (lf 6912925767) (lf 6912925767)) (node (lf 7986798663) (lf 9298239987019668127816) (lf 7986798663) (lf 7986798663)) (node (lf 140204310388959) (lf 107756703088648) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 57728185999399) (lf 963877534855512118) (lf 57728185999399) (lf 57728185999399)) (node (lf 8707800064226900869260) (lf 7084333445201925619756) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091627) (lf 8254849032) (lf 139104396091627) (lf 139104396091627)) (node (lf 3490077) (lf 127552744914956) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630683653) (lf 3539287) (lf 11140530214) (lf 4630683653)) (node (lf 7852040213) (lf 1117009263874179139) (lf 7852040213) (lf 7852040213)) (node (lf 16577650887) (lf 8855355985369596788782) (lf 16577650887) (lf 16577650887)) (node (lf 16577880275) (lf 137999849816102) (lf 16577880275) (lf 16577880275))) (node (node (lf 1140973575) (lf 864780748316999696) (lf 8560181070686570725444) (lf 1140973575)) (node (lf 4228309039) (lf 9150368766067990708240) (lf 4228309039) (lf 4228309039)) (node (lf 843877) (lf 8265042170506912530496) (lf 843877) (lf 843877)) (node (lf 66528440393785) (lf 140750642962500) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 319523) (lf 918828892922937388) (lf 319523) (lf 319523)) (node (lf 57729259986953) (lf 9371729708147047514152) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731139051561) (lf 9298167931624653324364) (lf 57731139051561) (lf 57731139051561)) (node (lf 141304224751857) (lf 15570108424) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 1400875) (lf 900827140743299136) (lf 1400875) (lf 1400875)) (node (lf 6510223437) (lf 8265006130714777223212) (lf 6510223437) (lf 6510223437)) (node (lf 9298240007368016167116) (lf 738675560435449868) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3309863) (lf 90169483231246) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355835527) (lf 3309923) (lf 16375513144) (lf 13355835527)) (node (lf 93696104730988573316399126) (lf 1117015860944044067) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1745097) (lf 9371954891426951331886) (lf 1745097) (lf 1745097)) (node (lf 139104664576213) (lf 13154607172) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 95667109314694) (lf 1008913528579162128) (lf 1153035867104346182) (lf 95667109314694)) (node (lf 21475369022) (lf 7896071233846752313360) (lf 21475369022) (lf 21475369022)) (node (lf 1990819) (lf 9298113881832055013440) (lf 1990819) (lf 1990819)) (node (lf 17249018089) (lf 1071971070926241872) (lf 17249018089) (lf 17249018089))) (node (node (lf 774711505958748292) (lf 1144008871808360492) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15638012101) (lf 9298023796645367906344) (lf 15638012101) (lf 15638012101)) (node (lf 128108608430249) (lf 9298276022413756923988) (lf 128108608430249) (lf 128108608430249)) (node (lf 3187075) (lf 140750642249736) (lf 3187075) (lf 3187075))) (node (node (lf 1351104630041640972) (lf 1080969474624847936) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 53331750363153) (lf 9150503889449974857772) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826438291503) (lf 140747891376140) (lf 69826438291503) (lf 69826438291503)) (node (lf 3391797) (lf 9076734911060837531662) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13624254603) (lf 3342711) (lf 134154378182736) (lf 13624254603)) (node (lf 8120705081) (lf 1144050655733727352) (lf 8120705081) (lf 8120705081)) (node (lf 2056415) (lf 7896107283534492270646) (lf 2056415) (lf 2056415)) (node (lf 69827109511223) (lf 16846340214) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14161436819) (lf 878296496611885096) (lf 1153055660864077932) (lf 14161436819)) (node (lf 42336097181701) (lf 8855355968876922372112) (lf 42336097181701) (lf 42336097181701)) (node (lf 15638241445) (lf 9372081002112122585152) (lf 15638241445) (lf 15638241445)) (node (lf 141304224719069) (lf 1108016360619688046) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 127005338443943) (lf 1116988376039227438) (lf 127005338443943) (lf 127005338443943)) (node (lf 12249124497688531386436) (lf 9371864816135868874792) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040960235) (lf 9298276029010826690656) (lf 16040960235) (lf 16040960235)) (node (lf 3260681) (lf 140753998102536) (lf 3260681) (lf 3260681))) (node (node (lf 1433647) (lf 954873077803057219) (lf 1433647) (lf 1433647)) (node (lf 8855446076609772716176) (lf 9371954890327439704108) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129856946281) (lf 138004682096660) (lf 62129856946281) (lf 62129856946281)) (node (lf 3473729) (lf 458774) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335435) (lf 3457359) (lf 130852890460196) (lf 1335435)) (node (lf 16308953267) (lf 1117004868713644108) (lf 16308953267) (lf 16308953267)) (node (lf 16443416773) (lf 9298023799943902789678) (lf 16443416773) (lf 16443416773)) (node (lf 1153054011731837160) (lf 138005219033110) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 112709673787525) (lf 116561319460899) (lf 1107994367903711288) (lf 112709673787525)) (node (lf 1400987) (lf 8855211853688846254096) (lf 1400987) (lf 1400987)) (node (lf 2883681) (lf 9150593966940080570422) (lf 2883681) (lf 2883681)) (node (lf 140204310323415) (lf 891820486613844036) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 19059081228) (lf 1134999476013858856) (lf 19059081228) (lf 19059081228)) (node (lf 98531217821732469624815622) (lf 9298239956233342550032) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577798375) (lf 9372081006510169096264) (lf 16577798375) (lf 16577798375)) (node (lf 9445881521099197104318) (lf 108856348950536) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 57727112224777) (lf 1080963973643681827) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449747527) (lf 8264925065921484406828) (lf 7449747527) (lf 7449747527)) (node (lf 139104127639725) (lf 138002668584968) (lf 139104127639725) (lf 139104127639725)) (node (lf 3440927) (lf 17181016076) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221798021) (lf 3473755) (lf 135251071254566) (lf 13221798021)) (node (lf 1387172460260261908) (lf 1144030864524427348) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 15101255893) (lf 8855392014166615818286) (lf 15101255893) (lf 15101255893)) (node (lf 2007157) (lf 1044926383417786406) (lf 2007157) (lf 2007157))) (node (node (lf 3154239499) (lf 900799095143686160) (lf 8560226106682844512324) (lf 3154239499)) (node (lf 8523341871) (lf 7379517363785671557136) (lf 8523341871) (lf 8523341871)) (node (lf 1925349) (lf 9371846814931498893376) (lf 1925349) (lf 1925349)) (node (lf 1693419988264583224) (lf 936857582399258694) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1368227) (lf 954870334929666092) (lf 1368227) (lf 1368227)) (node (lf 57729796874249) (lf 7896026211044618059816) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500509225) (lf 9372026965513663807564) (lf 66527500509225) (lf 66527500509225)) (node (lf 141304224686273) (lf 108856349229064) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 90068884478223274941366282) (lf 954868679756480547) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7583965257) (lf 9371810775139363586092) (lf 7583965257) (lf 7583965257)) (node (lf 9298226494919463764140) (lf 85221546852364) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3244331) (lf 108861181181966) (lf 3244331) (lf 3244331)))) (node (node (node (lf 22541129293829) (lf 3309929) (lf 114362363281476) (lf 22541129293829)) (node (lf 1107989974220161190) (lf 1135030259721961539) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2040009) (lf 9298276001523035996206) (lf 2040009) (lf 2040009)) (node (lf 139104664461525) (lf 13959913552) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 44531361898505) (lf 1116982327450206224) (lf 9003074066341757288518) (lf 44531361898505)) (node (lf 140750441922748) (lf 9298023783451228373008) (lf 140750441922748) (lf 140750441922748)) (node (lf 7315726437) (lf 9150548936441364922432) (lf 7315726437) (lf 7315726437)) (node (lf 1040507) (lf 140751448268880) (lf 1040507) (lf 1040507))) (node (node (lf 1026915284114751620) (lf 864786790262095907) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 630859) (lf 7896107275837910876200) (lf 630859) (lf 630859)) (node (lf 128108474212521) (lf 9150593984532266614870) (lf 128108474212521) (lf 128108474212521)) (node (lf 3260675) (lf 1107994367903711240) (lf 3260675) (lf 3260675))) (node (node (lf 1351139264859242508) (lf 1116998271643877440) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 114912724066449) (lf 8855392013067104190508) (lf 114912724066449) (lf 114912724066449)) (node (lf 140203907735783) (lf 747682759824424974) (lf 140203907735783) (lf 140203907735783)) (node (lf 3359031) (lf 140748494503956) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1155085) (lf 3219847) (lf 130857453863016) (lf 1155085)) (node (lf 516139) (lf 6420223621556246741008) (lf 516139) (lf 516139)) (node (lf 1728667) (lf 9371846809433940754486) (lf 1728667) (lf 1728667)) (node (lf 69826975260727) (lf 138001863180344) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 172037) (lf 864783491727163427) (lf 172037) (lf 172037)) (node (lf 97926681115943859833552900) (lf 7896161305839299887120) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 9298077857433082495048) (lf 16443547845) (lf 16443547845)) (node (lf 9445872513900345000124) (lf 1130538762775740532) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 100617059360903) (lf 1144009973803499566) (lf 100617059360903) (lf 100617059360903)) (node (lf 12249124497688531337228) (lf 9371900844932887904296) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1941613) (lf 9372063014101892137072) (lf 1941613) (lf 1941613)) (node (lf 3244301) (lf 738667307118788620) (lf 3244301) (lf 3244301))) (node (node (lf 11142328850567594852390) (lf 1008916280780783688) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 102158438002440724053245970) (lf 9298276000423524368428) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13577312605488510992464) (lf 90170355646486) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3178821) (lf 17180327958) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p38964 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x151a940c4cf0be549fe2dc84cf0cc146e602c91b8a4fb18cc27f84daa2730bac89c5271849e49c293dc51708520c7a93cd25d00961de642f806904cb210c3bc426384c60a44132527789e61b542b75271826e49c293ac5ed0be61cac38e5273826e06540b7922d00d149c6287804f02e10c861768320a4df04dc079824702e21ed608887b524db219c3c6432580ae0c92935d11d0249466602c9198a4d310dc190526786aa13d42b4526588de11a4165871ca4c71a4c7fa466b827a00ec0ab4665856647f22e0c66b098219922dec5c1097e16f2930c28f050e1c9c38f47c790da1f1a92fc6490c9a335a92ec50d0a8d496e0dc8202a4b3140c0af525780ea029292ac6330cc5494e164825ca4a3135c01250a5a146429c2fb90a490c31fbc430524f89f645d20a6c135006607540a6524d80ea0332357c6330ccd1aae35584c90d5d41d683990750bee41c2925c2c52361492644d87ed850a1ff43f6524784aa491644a87e190f61f82921c5250e1e1aa2920c1ed03ea070c05347158e2a0b142f5523f80ea029a91ec115014d48ee201863ca47301d40675079a0f241c291bc1410386009291ac24902e148ce00c84daa4630a3414f81eaa45f04fc29484daa45b17c43b95221866a4882915c6490c9a2c1a914c5f110b54886910922900cd201e403922990fa1dca8e9c01723a5489e0e0820a9bf33a441188df8a44b1044911c887105721ec415512f8dba44ba83cd0770d6a41e231bc4db0dd218dc242522185ca04dc3d8880702e219f418f521f86ae15a290ec51d0ad5486e18a90d091070ac4169476791061d9c43cc847093d1da63b48878a4330b8c17d521790fa201a90ac47109060e52909c2491671484609a814c8ddf1b74377520f85c6138c19c82fa815f17b40e082a480f3070403c80cc815702ac00680aea3fb47f424f520d891a0c041ca520b8dce125c351871ca4130af40638126a40f15841ee8626a40b0ac416b52038cbe195c26d52018b221bca8ffc4a123fb0b5c8fdc84d109e1fe2380c6e7058e125439a871d0a4a0aa424587010aee47ba8fbc49523ed47e6372848f0cb61c0a8fbc6e70e6a47d6163871ea3e746343cf51f189221c028f7c6e50dfe1c0431984f909b547b606091eb8eea1d6e004875b0eb147a62bd8366a3cf1b9c345871d08e618f28f2c4a10e16478e4478844a3c30b3439051df89ea0c228edc4f7035215b27fcc4e502990ca6023804b06523fe27fac2cb0e350ca607080470092010c17691db1fea14bc194844b2385476629391d8a3bb1bd48c451db8092476c0238ff2a3b7010c29791d9869a470a8ebc437064d475624c8132a3a7007406751d1843e0a928e7c48d073147363b88122a3970aac0af47218dce1c828e4c2cf0265471e175813d007e00928c7c503007e0c32401c84310051ea643f87a88f5f14848e147658eca1eba03ec11500f91e6e8c7879aa38b0bb419151c385da0c928dcc2ed237147060a78024903f46f4090476b8ed6207c1d651b3a3661e6a8dfc5c3042146f61d691bba32a1e823b8c7710f3544c6898881e83171b9c0c585290a5a1c828dcc52f064946de09f818aa36b0364099481b903646ce4488844a363070410851af875a1dc440d51ad85da0ca28d5d191094146a6176852f0651469e09f852f0315469615382dea347170c30151a18e5a1cbc3918ce8a33f1004210477f90ea1dfa8c0c4e323014676448881a90c721d443147dd8fba35cc2d68bf48fbb16a42da8bf08edf1dbc3ee519b8dca1c02400c87f1001466629781889063224441851978f7a211a8cac76b103d1f1644287c48ee31dc48c9c845094146468968846a31f22444404835909e20d28c6c7691065462e40188430f594626248839aa30f0a9c8ac51858afe181a8c1c7d910f61e4a8c0c4e90c0d45fe42387918ece1e4408d471b8dce1c6a8bec80110fe21728bdc115019d45e615a82bf182145de0a3901aa2eb15dc2dc51738fb221ec4435171838208328b7c51f0ad115ce0e085b302a207b22b8c571097a15ca8b6c4c9099e17a28b5c4bd097e17a28b4c1eb054a051410b823aa2cf443c445516580fe458e2bf915890d71dac4355161911e22028afc26722bb0a6410a515b8282050c1525159838207c288cc6df0b9e44628abc28b0419455637282ab0b6a1c0a8a9c53b0c091bc636e86f0a2a31b7432486f0a29f0abc89d514d8ed61e14072514b8fe61ef644287908f0f44f4169476d8eda1e1a3abc7570f7a06fa8a4c7f30faf22143eb514785de0bc4242514587f210528a1c58d03b545062c686f2a27f02ec895513da25a1fca89dc21904a944e627f830e8be321f43d845ef8bde131c2f840d581764482069c0d3002a035289bc7f105a544d644d913385a61fee3b787fa8fa71dbc3e948538eae214c25d513190da225a3e7c86d0f9d1f2e44887caa25f180c3798869225b221444151218dbe4482895c2b322530b5c893c127224b1fc4891c8910f3544862e782c10e16447e093911d91321e8e42787a2911f2244447511b8512097a88cc2b50e16445e16b9115911e22443f851138562444616b80890ff20474887c76d0f2d4436044910b823a442607291078f2222143c15105a20a2f5c0458aa0a20b02240498af8a2070f0c25051018566049287fc363072543f61e183b71a7543ee2be829f0909) (ReplayFast.packedGroup 6 0x6a40ae483d87f220f28f4c03d06150c46281803f062101de03b91e8a6431fcc16a44358a1a0cdc01684e508694c7e26784bf0ccd4aee014804525754c761948000887700fc18744358876019a219c4350866121298cc4e326314c6e014806290b300f442c531985fa48641fc837b262f205c411531589e61b442b4531389de48621a7c521069d4c2628a802901b64c22988c3550ad94c3e1b1857ca61b12c41fa530b8a2a012406f930983f64c1e033922d02dd0d3e1a78324900f201c03253058eaa4c0e3be8094a60348648be8544a5ff184c1fa404f809e091c95f52fd8a02057297dc4bd23854be60508396a5ef13dc0ad52938a3a4a4a97ac50302b94bce14981f0a5e3140c0ad439d8a1e06640b74397872e11b41ce526f89c649bc8a752ef841214a48db4ff984123fe2939d273229d4bb642e88010776483a975c65309b54ba6422849ea5cf0b0c16f47c18f8e1f02972c49f0fd2211a971c5fb203d4b8610f923aa5bf072426d52dda2d6487296dc51d09e218242b552d989e215aa96bc36f241d4b56279851f0d8e15aa362c6330d8a4af2969c48907254b4627086bb0a8d453e01a914ea59f0b7c964c28904b94b1627682fca527183c2b4528d8a3e1b1c959454b853209722a4c13f0a520624012821d01f112de2a584b70a914a2e037875a9a1334240878c7aa4fb0d9403e527ba4da00228afc2c922bd49e636a8420a4e745f490f5221a43e138c01b885d10020bf290fc4e30a8948062938326a237446c16f51f7896640928a7c371241d45062ae90fb8d9e1b5431e84da9ff314a40c348918a5e0c9a442c521064d21f6029928c90f714649104875809249ca438c33724f121be0ca928a90db143c962418b827e062a433c6eb21f5216617592c88d0f0924343485785d649f2405c05310152156172927a909f04d47fc484d8dba4802380c70123ed210e27a921e85f30b8c17c42ff85c60bfa420c269229d05b609b816c863f0b9418f416f826e05ba386c6df0e191c2636f87088e0f1b7c383483f8dba4502379c6dd0de51c2e36f870a8ffb1b1494947a58ffa1e923ccc7fd0f311e263fe8788905b213c4264819909e20b23f7c84f10311d8e3f787628ef71fbc3bd476190861d8240bc86d102d204643688108f7721b43dd478590da1e12407c87b101d1f6643d87d89077221441d47e9910a1fa23dfc8850f7d205644288148fd722443f547df91221f7a3f3c8670fcd1d7e43a875e8eab21f43aa463190e218c241dc86f0c6112ee42c84ba9073215c25d482590aa12ea233c84108cd208e41f84668fd720e423347e99076119a1ffc82507fd1f9e41183fe850b1fac14247e58fce0a123e0c7e905091efe3f28284837f1f040df475f8f7e06fa004c75f00111d763ae80088eab1d5400447618ec200223b1c763001149fe37a84f924fd4b3626785b8a597149c190529180a64a42192c2ed0649496609e9258a4771ba491d414d89d60532930c49524c147a617791e8a3e31b948f851f58dce47d28e5c13d2395477e17591dea3b7148c8ed40f9822603e231ec6e90c79072e0a081ca8e331b9c38c471d8dce1c7238fc6e70e3d061e09f8186830b04fc0c2436785de0d9a0afc13d02bd057609e815c82b304f40ac415b827a056a0c1c13f03050c2e175830a86230bac188457d8dd615f237fc6e50dfd1bf637286fc8df71b9437d432785da0c9a111c1430445055e09e81568e071b94381430d85d60c32184c2eb0611482e165920aa34f01648d3518f85d6463a8aac49122a94b261c6830ca4530a64149825e83eb1d4432d874e82e3143c09b922902e107be0f7828b03e90c8e176842306454b1e29391c2a54713ec95147978f2e0a1442787ea8f731fbc3dc52bd8a4a4af2419c49723c110be2338833085d4b160cb86b900da48a69148546a4d314ac9344829910a20a2961c02f00d14b068a582d085fb0b8c17e52bf826e05c295ec70f0d4d4aee06d8066a52713e494952b9805601a295bd1b904c520f62158467106720cc43d883c85f70b8c27182faa56b15dc38785e8a35301648d4526fa2fa4972430c5770dea16da21dc77b10c2151221cc43b08711f8e027926e8d0f065402485190d6e1a1a3dac04b01e6093c21487b525211e3644887e305091dde3c688670eed4a662909298a56718cc35352b189e215dc30485baa333133c2f64877827e4662343c06d0c561a1c43b87b8a55f1a5c13152ad854e07aa187c2eb061d4aae25f85eca5470bac01e92a280db04dc036487f8aea164a3acc87f0eb2020400452a981e60442943c4cb099a0092405c2e5049e49ec948928710154a9e0258068a54b0bb4278803d06964a8e1c8830ca53313d494c4439887212128ebc2ed0a3e0d448eb47b18f6221f43b98000a54317a494fc68b09b5096e31a82a484b3096412d82a4a53b182494a48778fde21da0c4c13f031121ce43e8872a53714841a584f50add48d60968b8880db146491a406b8aee16ea000c06b000201b294cc34b0ad14a5e171802f05f94a562bb85eca52718cc37a86608d131ef43ce468583920a9225cc68909721a12948c1370a3605c2947c84709394a2e09b824702e24a2c3d8528d85ca04dc28d8171063e090c21186aca51721f43b9806aa513002c00d84ff083e0c3a943c8430f6d4a1623a839285f700bc17d528389be)) (q (ReplayFast.packedGroup 6 0x148c28f8e330f6b39d43da8e04a8ff0d5c7128deb090611c41cc91df24cf107c11b8e708c5313d47128e69029a1eb413287a709d604d4a3e8e5b0c52184493388678dae39e2314c2e51cd2120c23c847108fe219c73684db0aea144c314547d869e51c67028de101b651e299bd33702991ebe6dd8e69069613a41ba94711b22009ca3e832b067a0cc43d78e62a8fb4864402877b011201940238e04a8e311c424182f3073636ec7348375051a0a7c0f88d911bd651c40818bc1179e0cf419884451cc6221472d47af8f5e396aa3dca9501162f02a3cc04700c551de1958000a8eb13cc36a8568a8e70cac19f932d1d8551c60818457179d18a63148852a8d7033c108546381b2033aa30c0472551471e21b82608697471c1a5828d053e07c42418113052a11c408a8e691b7639b4712946303aa0e6c1758025027e0834719946103f64c4606b8de086970a3414f81f10906044c23881151cd236ec8e38e2503aa518c1cc839b05d6009409f84cd1c664c440c6834b029a396c3d3851b00a617c40b781f701ae519e0638de0a62304fc71984cd098a23d40c98e630c224c42a31ce2503aa044c08a946706e60dd472f8e5705d6009409f84c51c660c341aa8d91035e064447a51c79b7639a4146829f03e2120c0898471022a04f48e3946b004a0e6c72b818d05da0dd427480351cb624e4044946f243220146c8877b28c551be1988d90a8d7044c08a946aa8db15941ad522da45a019aa35c15b027a130c012546985660b52a33c113022a24dc49c8024a8cb51941b9836f1b8151966e383751d450d2e8e1834b035d518e0258066a8c3044c08a8929124e0092a2fc17502ee46b2a2ec0930239516e0b981b28b4b16642d284daa8b30edc9a4c09326920472a2bc7e10fe951560a0813f0415514e36f87e8a8a30bac1778392a89f168c2cb84daa89b4d5c8f1849ea897132425e8666a89316a41cd544782e6494c0d982990c1e0832a22d197093d510e1e29441a86a50fe8cb84a0a87b02ec1e2943b8ee2049a3c4c4a301ca1e244285439824e50de8d9849ea86b022408e50bf87ea0e5a7b1d0bf1ec60cc4868406b8c1a01aaa19c32d06763cfaa18c33b06723dbaa17d0c51eae0cfc864542d82e6083a9a1d34327b550ae280815ea85305e40d55427859a084e34884970e39083e1098293041d4d261af9348a84b16a41c9542387f21faaa10c17304c5507e398941d8bc65032a0dc6a304c1506613b826918f5505e2e0908ca82b19b438e541382e65046914820ca81f13dc0af538984ee4e22a06c2cd0e3d502e06385d904054fa6324858d0dde221c44487d90f8e4fa288ac2d3222a1c22a04c52d030903e620480f8a80f051c13c853b204d5016154919aa80701540c153d5a7aa221aa00c5d127ff0b0438553fd8a7642029fdc7d904754fe624b91f4a7ef051c13c8240a7eb4d443288799111a4f6a9f9c6df0cee08649248708a37f02c48df53f18fa2080a9f7c4fd02b14fb6349871c8fa31e8c3e85173a2e608ea9f5d167023d4fa60a381d9050608ea9f3c66d0d814f960b9820ca7c70a2c143828902e60834387825ea7c30864136823aa7bf056428084fd0e054f760dc81daa7b71644377536d8ca24db29ecc72b0bc6498a9ebc56303690dee1af837aa7ab20ac20a53d382fe494a9e8c76110714f3e2d3859b09b54f3632886f0a747122c15584950e4e0b2c8cd871d0e3e167c9d1539785564e5a9e1c09d27854f2e0e082cd04214f261609394a78f09d416953c58a4615a29e1c09700494f0623a8398a77f0bcc1ca53bd8a7641429ddc4fb061d4ee63c386f0905f08f43b7c76f105d4ede3368262a76b0b4c89e86f2a7670d7c37993b18fde0dda9d7c35f06ed4eb60b08252a6db4db437853ab8572043c33e812904aa4ea63f0879ea72f122c9cb53a78a5206129d2c0d31f8d4e8e29291eea743223c385539f828a4d829cec21d080a03e29cdc19120754e663cc882ea72f1cf49c153958b9e1c2a9c9c6750e114e460f5938f89fa05729c6c53b0c0d4e2e2bf86f2a48b19dc10c81630e12491412953898c9a1afa9c3c35f075d4e1602a8024a70716ac8cd5381905a126a9bfc5ad26fb02840f8537ba3760eba9bcc2c1223e1c229bbc52b0641208606386df0bb20ebc40e8821232a1fa43d288970252109c3865131a2620eaa9bac07f028a07aa9b9c57f03e14dc62ec870a903f043c18a881ea6df19dc3418d64a6db45cc11e536b91264da68969150a6cf1c2c89883aea6cb0a640f65363852607b29b0c07f03dd4d7e32386f0a6bb4584378535b858a084220dc41b09094d663418708a6af0aec33b8708a6ab08b43c641dd845a07729a9d34706f14d46049934f8206047a9a6c16104194d2e2918184a6930dec9a3c8170f2920d641a88988fdf1fbc44553458a0205629a1c889102e0dea9a0c4cf0b6d4cfe3368260a67b05cc105533b89ee056299cc7850f41432e27984f521954bbe02a92eea66b082499a53378f5a099498ed31d00d14cc62878049073a4afc10c82b726614cd607480d0a667036406953318f7e1f34101532f892a1c72996c057258d4cae308856ca653112c8d652c5881e4b123e9c7d308cd0d860248137005e1d6c1b083af232a208a7fcc0551ff14c3606c930ca33313248cc53278fe20b5a21dc50308754c96005815ca647) (q (ReplayFast.packedGroup 6 0x3652a58c45f07e951fea3f8ed0a95f13f40f4815aa95b0e3c91e547fa8fe3b0aa55c28d08e216f42dd84f90dfd52a6089811509a2134c01254a78a4a17b2a52c1f70be205ba782c4ff1e09528e14f828d022a029c055803b03d9528620f8666a93f044c08a813f00b20092a4ec48308e2045405580a5007a0e4a000c1a10001526e22d8449064151ce19a9472a93314ac193549789be06642a2549580aa035aa49c3e901a5524673183371cb5523e71981991cc552363cc888d0de5522e1599489a41244de8919136a8cf519c53f4efd9dfa372a597c4f10032006c14d847f0a3a2cbaa43c0ed01a51d66278856c809f00146dd804f1bc2036c6c8404f8086015c02a8d911cb638cc702851b026e0b940148deb1ca203cc0ca804f0eb21ecaa42c4d109860fa41ef85ba9d3b0ccc19c8e9ca9071a5c130548187423772a3fc32d1d4d51f6571809315291ed63da8568a8e3194c31e546f835215aaa31c3950b753c161a98f04a77747ec881531d89e20a34238856d0ae2131c36a86d70dfe16da943c029005e37023dac28d08e21ed2939c02d005236da8ebc51d0bd145063ba80629def13ec77b4f05883e0c2277ecdb71b8a10d602584349df7182c29292b49def0e2c0354e439c8614a42928e489c873bdc2968e429deb012c18f4e979d1a3a4c95a8e9690c3218477a8efd256a3c02430c4f91df63bdc4308f049df713e431987fd1df6393487dc577245d201e72b8e5f05f313ec87d400585f2398c00293311b2100ce4038854800b0be47318033228200148eb832b1b220cf419f8e571cbe00fc1c58e2524e60c228ebc2f91cc600cc0138dbb000a364498e91d71ca1139627184e51cae00fc71251d784ca217c3ba8801004e475c72b84e305fa453c2058e5f2776151c94386b91ce94eee284850d1cda476472d5287a5a239c43fe8e78a3af00fc71282311bd54506019800509f613f40204033822604549438025098604540899287004a0bb472d803305f2398c00292671cae0cbc6c8804b09c636ec01a914108160bf4402877b2662045495d806728c637828a0c03305f2398c00292671cae04540899287004a36449288dbb228239c48eb9331834239428ebc2ed1cb60cbc6c880351bd6475c9625287800a00cc9338e5705f2398c6dd829f051a04f40f59287067a3642943ce63027a389409f8e33032606bc48388f50112024c45183df1215450673192671cae138c6dd803505da396c8a086b31ca236440d08870a283450433052518226045426a9250a4cf13ec1a990fb87160c32019c2f91cc636146dd8005053e044c14681151cbe43ec012813d027e131426981eb1c4a38cc01984e50a1e064c933928728de151442e885b10be1ea42f882652422073c93993bb0692364472d839f25764cc2939c41f24e551be19f8d90a50f001408a811321f6009426284d3051a0a7c09e81eb1c4a17d42dc8e790dea49ce73882371bd5499e72f8dbb090611c472b8395067249cc2fa85baa1f7397c17c8e631b76120c23882eb05da395c1ca833906e20d6c4fa42f9800a120c0898471022a0be4933802505d60bb472d92871cbe0e54a37860921f551be6dd82eb1cae0dc473c8a1d09660f0c50d5287822a044c17c9267004a18a4002861705da396c1758e5709a213c414f828d052a11c414d835928e251d436b86cf0dfe39d472885b903d6476ca378e3304be09244c6526785f218a400284f1053e0a34238813d09a607ac933861706b251c42dc87b5a8ea1ed2933c28d053e04f40f584d3027e0be400284f11b76120c23c829508e2397c9338e57072a0dc42dd86150c1239b4106871f12ca17645125267827a38941ab8deb24ce0c3a90ac18f1ca118a60898115250d0be66c882f9031a0044009800528fa397c31483511cb61dfc28e90fb873e39b23bfc4f1053611fc1cf8e6d0aee43ec96d46299b221dfc72b800505f251f472f833b1b760dc40709215031a13c457180f10c520a7c14a81150a3a148c10680d6a8fb0634278861706b215b4988ce510a46065471951d7900a1dec98e51418dea39e217cc77f1cae36ec14f829505f2147429185211cda38cc1068e5b1b22014c08a833126124c42433c35106b21ebe72d839f1cbd0be63bf8e57004e00146dd8deb0f5e4504195835106b2396c72f8d91009603841b880670eea200408182f88f5f37ac013800509e236ec73691d71b22219ca388e5f01c20e7c72d83510ade1ebc0d48e32a8e313c430b933786b215a28ebc0410eff0014278803f1c4a36442a183570efe0d2c4338568a283004400984f1053611fc597c6090aee15a48a0856c8f6b1b5c37f47af809222148eb8e05084639d40799479049e1ddc088477f9bd6364429185210a3e38cc3da8e5a8c5315b41a5c6151cf100161a587af1cae00fc7128d91000a150e0cd8e50800b0a3414f81f1069639a46dd87af1cae00fc71281d51b22009c0a687ab0f5a1dfc13286291cc6150c72f837301c20cfc04a800500cd150e7318e25029a1eb41328d9106a6150c5978e5b066e4cda597c32528e1150e7318e25029a1ea442e87a70be207542758d9108f20a54283947d066e396c8ec852f0a5639b471981af1cea1c842fb8049257e2cbc33b8542a8fb389499b8d908c5300fc7128e691b7605343d682651bd636440138011002651fca3e86291cb6) (ReplayFast.packedGroup 6 0x3892014c00100d639a2013c0011cd200a42bb834b1cd2045472d804b0a1a009c03580670eea099440087a910be0e9428d80ad007a139472b8deb0a8a497417e92c50bea1acc2058e7124fe52aa28dc369071e0e4472f920f1cad0e961a58e69039a07a44278e2480d704540354027809639a408a80d9074a009c01780a70722395a1d2c0d9069639a408a83a5014e52b405283690722397c0e681e91cae483c71288050eca213a1d2c0d90a1a361403f834b007a00ec2728e571c4a0e9405581cd109e1e9c3d6921710060c7c90c835f07764c621d2c03d1cae14341a58e69071e397c97683c7243d0e76005917a86c3073405640298052000473681091cf101ae013806a821301543d780eb22f500a6000829f052a083472d8e6d075200a46f0406b805e00b472b8e25072207a405640298f5e03ac0694001800a000402a8e330052150ca488e631b6e143c00280430016013c1a58e6900ce1dcc13285f110be0e7403587af0ba6499c90f8e5680d70014021850f009e385c4378e8c8053150ca48800100d639a42bb800500aa150c021804f0696146c0848dc51c76383401480670ee617c41ce927103ee529c76341098696013c00280430a86000402a8e690aee01ac3d8851b001614340848db5074a36e2084c0b1069600a403387750ee617c490b81091c020e740fb94868213143418f82e5076639a42bb85c3069621542128861073a4a440fb8109294e361c1b092671d6521862e18e691c86392495a8e4c8a373b0c6e58e3f1c2200a428d880b00ce3bac3b994a5294d1ec60358e690aee001400080550a860d2c43d88fb0f623b0c71f8e111016529c77547b18a86000443d804f06961ec41a58543000201ac43d88fb1cd215dc0028055294e218471d8e0d24e23b1a430c00500020154021804f069621840148d8380ce1dcc90b8e0510aa39d247dc00500aa010c0fb8d831d8638ec47d839c9b070014021804f1b06372c71f80290a364c1a6c1c0050086360c47dc04f0f6121eea398ed1066e3af2035ce690aee001400080550a86010c005804f0c1a182c43d88fb1d9601ac0fb8ef7069600140218543000201542fa8ecb1b62372c6dc88610a1a0e7431985f11ba2216c27085449b63001400080550086013c1a5802900ce1dcc2f88e631b070e7471948fb8bea001400080550a86006400d804f069639a42d284db09f613f42d3835b292206bc77e8b2b01262d6a43dce690c1a17d41a5852510f63b0c6e28e3b1c1a3af47638029067e48b4938487b869639a4430802910f63a9c71f8e1110163baa43dc33700ce1dcc132921710be12dc47d8e011c1e21ec70e48fb8a0e2154724886f1d2521866e58db51b72375419b880a80d739a43058005000201542a18043009e3b2c03580291b9636d46dc83370a1a0e964378dbe80d7013c00280430a86000402a8e690c163b2c005806b1d4e38fc708851b10de3a1a035c4c91cd2182c2fa8577000a010c027834b08f20a5419b850d00ce099442f85f30a8a1c7427086331e0100062a18e5b00d6150c00280430016013c1a58e63066e23ec000802900ce1dd43b982651002485c42f8de1000a39a427e800b07420ea41d28e0f1c2e15dc294860d0bda05d40ae43a58086006442a83a510c20584721850d069639a47518ed71dba15dc42b8ed925a23a12430c1611c86002c73492671d5a3acc30692b51d6d0e960b08e430a1a39a400d834b09c6487c90c82fd0bea0da420583a51c860d2c73492d110c10e962fa8e968003143419b8e691b0636c400087750ee6200490b831f074a0e846e39267250e4c646e04001800236fa6dbc0291b7523ee02d8004886b138c90c406b8a86001414f82952922396c035820b02fe05d473182e5009e0014021834b24e6019c3b992170a1a0c7c21a8ddd1b6e37fc0378107021e23ec3aa4435809e0014021834b00ce1dcc90b850d063e0b943ba81351bc236ec702806f020e1d6a035c00500d606bc0be804f0a86398c73c834b1cd215dc2f685f50c1a10d4a4090189def0cdc753cea7066a3b42035c54300d639e2753c3370662499c7534e799cb637841d48e6c80d7150c73c927324620014021804f069639a42bb860d1dee52447318e5700ce138c3ba8801243217b41b484bd00d539e6027834b01e2519a2a1ce79000a01642a1829500ae0a7c105800b069639a48a79311261638ca988c34705f14c2e7369273000a010c027816f0f6e099403392bb9cc60cf472b416f8a2a05bc0fd8de08a870a540028057053e01641058043069639a473c914f0a8639b472b8e331bc2398c6dd833d2611150e1a38542a29f15dc293860d0bd939e614a800500ae0a7c02c820b00320d2c7348e331bc2398c6dd8e051cbe143c014833f26164aec73687750ee609942bb8527100217c442f914f24e2395c73a88571ce213842a285f50bd61c3c73c52a1a3561bca2a1c38b231d0d2e734834b1b224cc4731434b831a13c42a1813d1b42001400d834b0a3e4c442bb860925424b6a988ce6d031a150c6d08d91000a1d6402c8e5b00aa0ea46f052158d9e15ba1a5cd9126220d2a3acce33032a39421a5c543031a3684002800b25ee13c400d8759069615aa3acc13d09e20a6c23f86d50c7a136c2cd845f0eb1368601d94ae8a8736442a18e249b2b38cc90a8e249b1b523c6d08d8d032e)))) (q (q (ReplayFast.packedGroup 6 0x492978cbb71c3a3392976d2b502354b7e42687ef1cd94b167dd9403206d295605c82bd14aa049a95dc0b9057a049a95ad1670de14ac63e38794a557448c7425287a5564a1c5c252ab84f609bc64f52a58a86320a94fc54318694a762bf8392a50f09c45a0527f85320832939d14b05ad49c62b2945aa4df448c993526986020e5a736c5911cd9499e05d910ca4b315dc0f65251a2464822919c4bd255548c670e8b9ea45b395c0f852159ae238745f94eeb975638ec5f34e2185320a2c14f8eea94ab38843ce4a5194a2295426d51e58b1a2f4a8c5c6f322af38fc44648338d2220ca8a7d209057a4fc2865d48d28693bf62c886f31116443ca2e4e758d4239d2768c20d1da2084277bc471090652741cc4eeba2b64b7c1524edd80764bda76cc0d31daf02ec7e54ec385623b0a768c05503113b1e2228cda9d870abc6054ebd804e136c01080d09d6702e40934121821e0482756c5431a453a9e05c8c528f57130425e86ac8b27164c43187aa9d4748245994e9da412314a74bc54316dd3a4e3de811c9d1b0fcc83d4e87a86a2fc2742c0bb024d39e62f384da9ceb1a6c26d4e718b861812736c08d1cc70eec1bd4e5f88e61c8272dc1c5261d395e03f811c9c9b0acc0934e498bca4c3a721c5e30c3d38fe3fd82d69c77043c0924e338b161bca710c7bd28691416a1a8bf686070c0c2824e1d907e459ca1a4e1789b638440c0825e9c231a3434a84da9c1f07040f645dd8bba178426d481f8572207a706c6df23c921be162886e83d31b4c0f4450f8a1e525a702c33324dd01ae035947e9c030b2ca0d4dff876e0dea6f5c02b28f1377e24894488fcf09e49f446e185d21f9a1ffc2e907fd18c6370863090771b8441d41bf827206fa3abc1390ead1d7e09c875e9bbb0aec9ac4dd589e2432a6e8c0372589372e27b93229b8b0bb4934485580a221526e0c03f25e1224602c88909b7f00fc92c4dbba792478c8814db9859a179c0bb91709b6f0f3c2504db585aa452ca2e4db1a31e4a8c0f54d8785821c226c2c17324a5360e23d8420965f1254165871c91f7448c447812504961c2243ec1770bc245c243dc73323e9039e093933901cd21be8ab82de90cf1b7c25091e5108a170c891924b10c302c4093484f893e201e8f187088f6f0b2499e47b586be119a3d8c20d042201d49c247af85260a1c3d6c5ad03e11e9e1e980e48eff022c3b2c0e50f021b8e89181268c5316d48f845438116047228dc2cd0bc61c6a272c68f253d091612281fc874b13e487d438f8dc21b8c42943618a3e485217cc113022a0e9214ac4370d5507a637a8171895e1d220b7c24702e1042632d86fe80db0e2c2db400180023642035ce9d1d7a0cbc7514045807213bc90840298b5a029a013c01b24650006734800109e200a4736851d004e18242b4857708f20a542f486cf0dae1c72014c16f008a1eba013c16f1cbe39a401380451cb601ac000834b06ae395c01780290a3e0be4314402980da00041ab8e57005e05bc7348027008a396c035836100520e3c00c801b1cd213c41a5828d08e215dc30492b509b647bc31985b70b7239c41b481cd03d213b4712921923164842014c00106c21b3c03683571cae00bc0b78e5f1cd2009c0228e5b00d6012c1a592510052019c3b985f1242e21f4719810907423782084c04509ca042473644e5822a4cd2014c0291cbd0d860b7804506c20e3e3d78e6c86c30d2c0228e5b1cd2009c035816f1cbe00041b085770c120e842f682091bc10d861b08e7485f339d417c80df1bc201541b0ce331016381217cc04b1b0501b600083571cae00bc0b78e5f1cd2009c0228e5b00d6012c278834b09060a7c1468471000a013c6dd839500360064033886706e21dd43b98e6d100217c42bb851d2562486426d877f03d613b40d48e711ca238cc319806d1ce905be00083591cd20004013816f1cae00bc30b80451cb601ac025834b053e0a5417c8369071e001402780670eea200459793131cda38941d491db1bc20834a4342f99cd2000430b84b107d905be1aa82f880d70cac1988335100d0116035832b008a015c1768027293e38cc0248001069639a45978e6d02de1edc1328361009e4c6c6dd436186560bb4a4f8115254a395c19d8e5f0c2e0e3c98e80ad03d206aa035c04500ae378414a82ed004e527c14f820b1c6601240008521069639a40358dbb26120d82035c045052a0bb4013949f053e015c1058e33009200042908e69069601ac03487730be205bc1b0d29d1cd901161768027293e38cc02480010a420d2c7348113022a001401294a900d64a9409e8e571c4a13bc02280690eea20043d4931324220da41b0404589e20cac19d8e5f0c2e0e3c3da85b6804f002c0228004800339a4000802706564a8c95d4027804e398a1d2c13d00760092013c001004e011601d8e251bd608c4728402981b2037c91c8de0804f00a401382ed00020d2c734949f09ca0e94022851b0eca019a28dc113022a010c0248025027a3882022c001005213941d2802705da527c1a58145035e1e9c03380450a850e96734811501b202941d2918b0a35150e2a180668f4f39a43b2c7751002146a2a1c113022a010c02480251bbe03a445144e5804e0bb4a4f802900020d2c08a80ad247a073406c84e5109e1eb41328067009201140748dde89cb39a408a80ad03d2) (q (ReplayFast.packedGroup 6 0x581616282deac07448cb00c2c1024d57fe0ef87c9221e50d26c1c48d1b060e6a978d13f25e11fbea4787f086ff0dfc3f7884cabfb38745c155fb9c3a2f9aafcc1971e5957de2c88d32abeb0abc168549dab965272aabcbab2aae2fc2af9d5cb2b75527ea4f8bf6aaaf02ec1e39556abe3170c058820eabdf133c26386acabdb503438d84972bd714b435655e9a26a1c2aaf3c141027e0832af2c72f2bc703546bd55e1a23a1c22aefc4970e415776829901303aa3e3a88fd3ff0582447aaedc211041a015491c55d9833e3cbaaebc0cf28a9549e89195272b86328aa93c88f2a4e54b2aeac4fd0b711a163758684840f081c92955d38b8655cc6bd95038582540aae8c0bb078e4534ae155cf8d6a094aae6c4c70b71572eab39434ab9303546b9553b911e54ec36f82b92246223c09395c101621e340db8210ab8f2204ae2d1232b870ae474255c18576361c1268124ab7f4e843c755bd8176560465055bb97ee03545f855b9a56a2e1aadbc211041614a40c455238112022c5e9551faa3e548c06d80df1f2920d641a842aab6b1f2cad9c1fd02c20972a80c2bd2a01523e447948ea7db0b2c9f655b1902a20a41bc8463082156be0dc958cab5b162c3775583ab062e7aad5c7a3050956a644c870cab4f12442d48702ab4b035462855a3811206e4a1a95a1a562076aacfc16104bd567627e9174ab3715940d95599856a0b5a9e8c16902ce4f42acbc2bf26e1565604481b903ad48c69188c54ab27170c9985591891a0e4aac7c5390c0d56362e9914eab1749443c754b3817652caac4c2c11d091e06aa187812965561eaa1878ea3d747ac034558594aa560e5fb950f17e14ad695a9434ab0335ec6f38d76aaff158c313557da562075a122c79d0f421efc3e78244aaf752745d555798f325492883c089220d55de62a92b5263555d67898fbb03363edaab9c2c70e660b7aab8c4f909e61872a57cd11295e55be0448bf4aadb02245fb556b8bbe1c6a2ccc5db0b3155a6605931b2acf0ae4a5b555998ae0b04aac5565a6321e3c371c2bd0dc5558e5cf931b01121e543e381de9e2b038478a5561a632328ca5fc78f057e52faaafc795011206e43e381d6aabb2e245a080bb1bce2e12aadc0891ef15566a5b931aaa331474a8c554d8afe398a9cdd54d20364e6c79b554daa9a06640cf9010aaaf0ae407355559d661e8c44c9370aaa7036c79755518e7e16ac9b1d36305bd553e79d904103224092aa6cf2503263caaaa5c4cb09a217a2a97d52f171155269bc86772a59551e29485eaaa8b1ca416f4ea3a2463a8aaa1d123257555063528260aa7f148c2b5553d8e7e16ac30f477f87a61dfaa9dc5c327fd54d6759879d0f7a1d7e08e953525491d763af875caa730474a9a929eaa6f047474b953580fe1eb2a99d05b2082065479d526b858249ac9ff5531993e19d464b552f81aa2e0aa96c0d5193954ae1978f58a9f30b04a7c5529911e4ffaa93c2bb2729549644686ee805300a40f5503ba076068479555239e263de40708fc09f873c4c7e18fbaaa43364c72a81a11ccd547e7898f0d01ba3cd27e1c1a11f8554762a884da9f733cac7dc80db1f19546e72a8e35032a364a999c0bb26663eeaa8cc51f0e4149367dc8f13032a3eea03cc079249a07c2a88c7430e5e54426f3c67726f1375e0b18273206d36ae6f38dab01b6375aa8bce9b1dde06846d754dda9ba3e9a90ec56b243a147c38d54c58b865312a8ad5111815441e08e910701c5544e1608ddd021e49aaa88cc9d1946543e15e94faaa1b2ccc5c18b4117120adca7d550b857e4e4aa40ce9722ce5202a84c44d19b5541e349825ea67b02e475985d1267a1e82a82c0b12241540e9ff88990f463a12a7cc1c1041645c405885c329f2049aa80cd7b29f635caa7fd3a728121c6a7e2c5d31f8953f616791b4a9f7174475994f9a23a4ffaa7bcc9d18f214e464f54f585ae1fc4a79c88f26e10dce1b986f2a95352a465054f18d461c82a77ceb3173d53b67598c52a9d7223c6c354e98a8650d45e954e78cda361aa72c7910fe5538e3448eb28b33166498754e18a4a1ac2a6fc66d0b861c32a6ec0db1e91445615a82710cee4452a6dc7230d26499437f54d98596535e3498260a9ab16b40f754d388b2353aa68c3c72995533e1e98d28a99b06dc0eb54cb9d0a02ec8a654c981a63eeaa63c5390d8553163368720a98702e47e554c1a4a21fc2a5fd1231d6552f69398542a9771a242a154b9a5762ccaa5bc6891d0952d61e3910c8b9306f42e48202a9670f1c07254af80c2038aa56c5a923e152ae2d681eca9532e1c0b18c54a94f150c69a54a585663a12a4fce1d1ae9527670e8c9ca837506c5d554978b4a0fba985cb2d178a018405d930aa9234aac3f8548fa67e361a235c46b08f60e6aa46c5630c3d521e0e082cd0bc6146c768852d22e152065c18e3316dd51fe0c09170a7e30ad49f851bfa7fe46fc0935473816208429c5d12d2715519e379916702394f0623493c0a46348c462854498dd60714152541ba6ae2fcaa01c44d17cd4fc6440888d27d323ec8995385888a358a9acc27120b54cf63e78204a6731fcc16b533587824432998c72b24c54c8e09383c1229b45343d0531d8afe1bba98dd435173d4c66a1a8baaa627186c0d9531187820c541d6530b8782039a984c3ef0c454c1e16892f7a24a) (ReplayFast.packedGroup 6 0x4f4c1089239019e02c400681572ca60224883819b1f09594e13c8bf28a0b0b0c28287432616555cb28d123111e523c14c91beaaaf1e3c4409556aadb07043af88930f3a46fa985c2791af1141616182df054e09e42828bf32c9635e2282c50500c2066c0d0930b286a0474a748bc501c20f742b09070a61701843c7879522461f1c98580b12c022fdcab68d13221a077c2b083b30afe189a985c0bb1f6e3f0e99d8fc28a0b594408d82352ca21414160943529d202ecb27879d225a1bbc2bf9207261559463c791230176593eb00910717ed592ea1a9643858252da102c14504750806102827f0401565622c8c3ca9db1e3c3cc9123111a4544a765563a2a245849c9514982c2098a753cea700be4524aca95632b0a592c39796432429592eab1958505860b7c14494d714aa2fcc13c905aaac72e7cab1858d18a14526753805f05860b3c15382df22923154a8091a12c8635da8a4d64b22915936279856b0992198ab1fc1b72c7d592eb119332ac9307c40db87beac8f1b743ce87a3225a1bcc378857f045e07c40db8284ac8b11146a8514980be3a9c16182a705be45243978c532c8709e4999564181aa315ab1fd3730de558f627b81eeab2b31545fa95952a861f0ab1dc57f072d58de5f994ef0f364542b1ad57b2c4949a61ee92689d4f3a9c999557798a61924abb4ea7ac621d0c753563181b23b62acac1472b293a9e75382791aed3a9e13c8c531d4e0af498cd61d024d017e06c81332632017c1538b2d286a1e3c89195c316814c6606c9319026558863de957b27531164646465d8cba195473c531980be0a9c9d48bab2632051cafec0890f1e1e5489187c703ae54d613f8e84a753017c16e93a8aa1b046c8158669846e1bc202fc66900be2e1c5a082190dba5434afe8b5104d20abcafa936d0fe21fcc5bc878d0f7a44b40db8e97286a047437886f32a6a2cb2afecb872b72578c59655b9970e56e4afe86490e862e12af1d62d168156063ce95c2aa1b017c5c386dd16820864334962116660adca868b5104d2220c9b687f10fe62de43c687bd225a06dc74b811d0de21bcca9ac07f2a6954369998b4104da2e1439787432a1955ee081811aaa6b18fc2bf953480bf017c8da5579abea1fcca88c7bd225a58d29b6c10326d93c4e5db963119cd1d7e3de912d2a21017e7898669059e017c650826b28e61d7c6b982b92af246846bb8e852ba20f1c3d0807f10d657cc8ac5579abc635ca3afc7330e861d7aa39cbf52ade051cabc475f9942070416295812ba651ca02fc6691e260b1402f875f2af632740e0962b2246223cb1b91bf194558de0e0872f193e192413c9151078e415c4448fb910d657ce2bf938ca37f0b048df475f8e86327c3249151256a222c5d5910f03821d7a02fc6691e2658dc0fb962d2be61cbc90a864900bd58e62a191671c6538ee15c8e3aac6f0b1439987432c5a58cca9d878f110258d6a1a915117e558ce5fb8d792c63192495a562dab8a58ae3c788812a2304748b286f29e27036409986691e264cca9b5d36b26ad3c4e1358c0b2a2209e464f46699e2619a2a9acd8303e60c1c182815c8cd358b4a9a8b33170e19a4b158b852c5f1924858562daa6a2ccc5a0826d170a58ae95d879d0f7a046c081845916f154d606c9535026558a622c8d50abff11646685535ac0a54d2aafc0892bfd54d606c953502654bd66c1803f807e4bd2a9ad53527522eac605955f2631589e3c987d90471589622c8bdcaac72e7c0a39562aa6b4ea4a9a5623a57658763ce95618f7a44b4aabc11b046a1bc2a9acc0b05be0a4c15682c72a6a54529d4c26b20b509560878255275204928a4d5a518ad19a63348f1381b25814099475d85a2452411d405f84d6086478986dd043225144a18bf12aae0ae474295d10652017c3ce80810f7a44b43df811b0dde03ec2c0875ca637051c8154f13828e5874a1a46699e2618fcb109561267a19a481b931b263231b43de8ec326414c6e0b18219263558865968b33170e2d04b0fc219037250d415b86dd0f2d557e0a3955ea6372e7c98d81472c3b4fec3c955619e260b7c16386692ac209ac81b8163173e051c0449579a02619ac7c75561aac2302a789c0d91e2604caaaec4f30cc519a60c284c9097a19a299ec26b04ea31b2789d6051e2549368c1823c9e273c4c16f4ea39d462202334c66308b219a2789c63f05260ab41638f132a1a3ee42bf924d2a2a4cf40f5807f297355e408e533d81b2368497e800d001603341359552a49b3154a548d7b267a35ca7dcc1f103da00ec97e4f139e2616b40f881ed01464bf2789c0d91e2655747dc800d0016060c06680bb24993ee606c92fd03d648fc05d95749e27036478981eb03e24bf4006800b030603347dc95532a3e185ca5c8197032a3cda789cf13001600ec0c186d52c393c4e06c923f014e4bf400a81831e2658769cd94b89e2707b42b086171b6202ecaba8f131f7a3f0419d8b60aa6f007c00880a6a97352e43ce87bd2a6d586e1e38bf0a72b4e545f85619ac2e35e433e8d62ac2f19dc3418d5eac2b02245db4fcda9d61fc27d2cfa51e82036c7e65613856a4e52aa9cf8f2aa63eea73cc5e51cf1584629485e8ac1f02247cf5549aa9235d2a96d52d1945583606a95499ae202ecaa4560b8042004c0525609aa761e3a47dc2bb11f61e3ab03c2c10249))) (q (ReplayFast.packedGroup 6 0x53636e81d11f562eac0a6816702d20ff45db964f2af2178c39588330a36570c5f3866d0f3e043c3f0884087fb178c166821905721ccc43d851b2b86125c336879d0f3e2f9c3df87e1021e06dc9a6825682d305a45fb95111126506a0b4cbf722361e3cb1a4167a5e207447d58bab0572059ca88879d1d09059e0a681d11f562eacadd82cd05721cbc1098eeb17ce1e7408795611ffd05360e88fab17562e7c0b385f50172086415c86dd024e1e743de87d7225a1efc08e85432af606f45ee845917e6192413686ef04760534275859282cf2e7c06c958302662fc44b782c701722eac10c82b9128a250c36e872f0ba6084c7758be70f3a1e843d187bd225a1efc3e7811d023606ec0de8201010e03ec0b481670ec20ff4327864510710ff6377858710721a041fe86309f5703648e481d11f862edc1618fab246256143a187332c662fccb289656a4632edc0b982c32462517eac2927fa8423614387927ea4632fc4a4f94e89f5707445cf82bd2c6e53bcaf2879c92df54443ce920883a353f4a1a878f22463f0c4b781d1293a3eacae18c6c9f5750d43c791230112036416387332462178c28d91f5092e51fcae18c9f192e1924a5c857f0c3e58144378565051657b4a2f8c792bb618cc18a8faaa8ff0b1c2f195e70e66146c2b1868f0d16187c312960510de0a2c0ba8211019e117c0109496a46355a405d961f2ac9074691894350f261f640449643194635e410c82b90c9209b4a9a94b903a208ea918d4350f3222343c7955f2237448cac44f139c7639b62268c4692df50d43c791231f8651fc88d896f1cda3c4a90ac20d22870a646c24e6d8d261cac28d9209183125be16594350f2a205c3c7919d22460224399957324165614144828b0176536474e920912de25cc62386491cda52e461a857f0b32098473a855b0c4e187c1d983dd0b860ec418a8c28a23750d43ca87c70f1e448c044911b2286339288dc2cb286a1e64446911b242a2954abb9230a2370b2c349872f14aa52d40b9911aa96b02eca5a8c50a8ff50d43c7912328fe5624675547fa86a1e3ca4f8799111a1e543e38089058651fca7696512cb95616161957785be55661448d84a9db50d4abb82bd29d951fe7e182c30ac61d0ca3f82df05123614aac549fab0a48c41649651293d594e3f99598ac9f2eac1348bb6abcb1ef4b1a55b9843a3612201c4050806088aabac78f0f2a1e343e39574a42b48543a455b581621edaabac283044a075aa3fc1b928fe075aa9ac6dd0f2e50d2a92c66d2759491e15d8683248e3772a40c0fb01fe1d8aa3fc145036951ce3f69524a42b1ccc8a892149f870364099805f8696017c751cb871d462cb4adc8b2d286a1e5440b87c70f1e448c04482c305be0a241458fc328e62e0c8a1d535228551ce48b891305860364ac48b890bc6146c8fa95db0d421a6c23484751cda2dbc2cc85a5073639d427a861e9f872cb459980bb057a06e4ada4ea3854e245c48982c305be3a8c0e0956d17121b9cab9872f29022e148a8888b221e047403f804f22b20a942d985a1043e39e4a3f84da9d472ccc15e8ea31712543c7598b830f3a1d0c896915117093a8e3978b851d464542753d16b02b9141610e82a486973a9c02f85051f860b741a58d732aea51cc13c95e51aed55d66b982c3059e55d48d08d7704f214ec828962909e24b6ca9f9170ac5307048ac81ed2c3b00ecafec4f702b955d65308a5d1af61d24a7c965102fe06043c785432af634dc6a78e8722b216842d98e1109b6195610f865524753a1e051809b273a00921a5cfc30a0a3a9c02f82c306963a1ca4f872f242a09e43249057268a404c0a38bf10a7659348284e87aca21e3c74394e991024f343c78e1d2aae046c08e94e90de21bcc5ee807f0c7e08dc2bf8d831b7e404a1a5cfc305ba1414753805f05860704aba86e70e5e57f406c961d0dce07041a586f322b60a94445821f221e047403f915903d613f40ae800d0026002c73c946aac3b1d7c3c1857f22b201fca5955fd9ae209e4ae9d1510c92221c44587d9221e047403f804f22d155d67538fc305ba141402f8749058655b4aaf888b221e55ecb14555fa79a58a2aa9d56d1ae93f0e7e1805f05860b7c1538bf52ade54a60a394af9f3e19ac8125107828e57f4a1a4fc38a0a3a9c02f82c305be0a2414582a720b6017ca5780bb220e066c7e195292ca6557c2c682791ae154a634992630412097a7e1cfc32ae9441e88394d72ca552bea5795290336554c5fb948f2aad554ea1a955f0f1e163489196011ae954a6b0e964ea95f02c410885c32aae54a4a4f450581b23a9c02f82c30a0a52bc16e87330e86574c6bd8d7704f251cc0e080bb2c021e743de85431a6e16b4aed9158a95f0b0c16f82a728e609e46bb80bb295e58049ec8d7aa95f2fd40a3956f0f3a1e843de87c50f0a150c0ef94af1a6e15fc903450580be3a9c282965b0e661d0cb30966300c2554cb2a9435023a53a45e280e107ba413ab2ac78f0f32448c446965eaaa702c406f9553209e19ac30d9654acc7017c75385051e5d59863a1873305ba1d7c3ce8f2f2cc2597c445910f023a01fc07091590c32413ab30c0b101be492c309904eacbf5804b2ed1511af1596e02f8ea70a0a416ab2cd48f2caf22048a85655a0a2067c80945058586036428295730bc60a2414582a72662) (q (ReplayFast.packedGroup 6 0xb248b8529f856a57a28f5d6172a61472618a909884431ba411082a4a2c7226c3854fc3829e06aa531c01d001e029a318c043029a298c153960507fa18c439f960c9d5b448c44791be8c630a9c16287492ada18c2743c3d30a861e54435945b035614c40a785ff247e458a531c2c5054e53c41fe94d92b9258aca939552808703640998e8718ae02e40a68ead055647240218d390116150c3ca87930f0a1f643d38d750b561cfca0286fd25ce123c31f8ca323ae354410c8fc280873a1c0a68ead2392315c15e82ab0b6a455431f931d0f3a1f5c0218ca323ae086411d814503da06dc72987be8087053475682ab1d0e315c15e85b50c521cfc6ba91eb2af6354498e87a10f9e1e1405c8a6514d2299c53185d3008547aeac38c56a393472462b4e87a9c605347568f1318a60b047438c192922529a743cc53055656942d5873f25ce18a4a0286fd18164a7c247863f043209b43c995e51879038e743826304c205e414c80e29d0f4a34353820382f606ca071ce8703e1010e10181b7037607c403f8e87022e0394071804301fe03ec1ec91eaa9c7053475694e3058252dc155929f2af616d48fc8c3ca9c70af48e494e329e749bc75954e39d661e743de85432af63314ac18cd0a3930af4155873b0c520424a7195349d5b3ab48e48d7b263a1e74896965ca63b4aec62b51c99e26314c62a915105824aac4404f13857a5552756c0d9239205347568ceb1af6315c15e94b70dba0a9c62b82bd1d0a1e7498e93329d5b05347568c19054e53cc60595a529b20a4ca9c878f22463c4aa79c14d054e0b0ca6c95a49d5b0364aff8133057a53cca71957b1d5953ce15382bd29e653643d7807f29c60472a79c2bd0dbe5404a8a821929e6047403f9597112644b4b1f87beaa2306dc9b9531da25a046ca888235263957fe06c8133054e0b0ca6c95012b0e0af408e811b00fe591c7595371a4924dc2af2c7d91f8556f62b2861eab0b454489e94a6ab07196c8aa4ead88b23ab23aec21904d21d72abcc7bd2af555de1348ca0aadf55ec8b393ccaad3452cabd55658f7a594aaafc5630c4e552622f83eea9e753cc3c75535aaf63ab2a97c14f036954b644991338f7a55ecaff489b9126226cab09132aa4704f409f81acaa231ef408e811b00fe089cb2454fd8bde422a084c48f021153b61af83bb075d25bea76896f18ad53c639d82dea49b040c92654ef829e028c0f754ed8bb2173c62854d98e860b7a0edc21d04c105b6440878f023608bc378414d81b205340ed816d29b204caa74c5390d81536615494b58e5258120b6c16d236952ceb0187f0a94f0ad4a4fc27705a952762d486fa82db05b45fb8b2d03b6053415482c5293a2eacb02873b17e6477633b91dca93b0ff45fb416d82da46d2a4bc277193d51fe15782b51945517e3879420a88f448c447960127fe02c495853fb8592511a3f2d3fb0fc9377e17582ef2c16377aa15c27720b5506e19583f49dd7124477553dd8516576a9d6c3dd0aca189a9a6c56303654ac62e18214a3bb0aec13682191b0e4de49f98895016206dc3f093ad0415450e2bf87b282db053495887290e7e05b4a9747c38cea02c49bc47b38c7e1c0a0b6c0d9029a076c95887c30156022439d8729058a3e3c0b6808923ae450ca53826d254905b67c7873f02e63e3412181f71f02040c07f823504623e747c286f51b7e3e647c884e91e1a01240b687b310020bfc94b836f06560fdc7ca51d7994609b46bc51438f1e223c89186df058246fc0db95748f87036404487c30e761ca439f952d2ba255223e1c7290e7e05cc3e18f8f1f0208c411a91431f0a3e741b283632856002c06781b323ae083a8a1c231046a3e147ce8dbf23b91f0e0b991430f6e1f0c92b52b183b605343eec2a92c09076e0a680d903b61f745fb92b102664bc61549572a563076c0a687dd17ee036495892eb8e5204ca958c14d03b62e7c05c8bf125d603649588132a5d7548c5e991098a860f4c88452b197e2174c15491f10afe48243d0886b2c36180a3eecb9f057a1bb4759879d22461ef43f8854317a61244a878bf10fba4bac39f92b0a5d75014958c2d7176d076e06c81db02653bae2d787c98cb21bea3b6c2cb29e108ae24891f10dfe16742d792ea83b7053415481db0e7e52b452a929f0f1e448c97395c31815076e52a8c51011205341548eeb0e5248c413f822b03b61f243b694b2a4630224a684eeb94aa31440448eeb18ad446e321864b09753ffe1609123111e04949c98d870cee04427e1c10304793eae081864d04793bae16094d09bc7148426d496f8ba635d2420d57b17b9081631f82048f8700ec0d547c1851209823c0c65b0df51a0622b8cb683af08c411387c103ad164e9ee92b128b9095e10c879728b908ae2bf858f23e230d20a6c0d91f8605342c9813317ea55bc11582c50f02178c399887b0e36561424b866d1942358415c82192b86043c3cf87e10d02095a3c0d64b1af51a060b0886e8c631d0cade422b97ea036462a81b901720af437180d30f1e1f0c9048de3022e075c3ce822b0f7d164e06c8133029a35ccab78fc30d0218c4ab7859318aa0b140b9945e8d0335cc6bd859318aa0ff4318d5d11941164e05c878089d7159c0d943fd859205cc0e887a31132361c9ff866d0b8650420e8d601016205a68a187b682cf0b2c349872f0e39) (ReplayFast.packedGroup 6 0x59762aa8202acb755ecb2ac6891c75594e1e5958eac9f49cca2e5135856a44d49c9564b89aa130c3334781891e1e02b24cdc127de591e3358396ac874d1485856278206589cabd4a5d8f7a44b408e86f300fe2972b1fc64d1d3958de31f86fe8f9b174410c82bb0dbe561c0dc88930f3a1f32ad9d1610de51f363e6870d2b6607fab1ac2192b0d58ce0bf8262ac5709ec82d561f84ea4c2ab0dc4f109f21b62b0bc4f122e948b6324922ca9bb219475e522982e648a43db533da67a2d041348b509fa353747e85247a06e491c8095615801a002c06755ff82ba005c2608222a43b13dc90e46af8d5e1c72ae2c27504f2339aaddc223054955d62d886590df94c2e0a39012a48f06447974043808646d2815c0890566534202fc4972819010e02182c700be0aa416f502784f2409a02fc0d900be04ca7efc639044518c610c8255857209521a5c48f2335075e0879246823f55d40eb811e808757140218b89069633ac15982750c610d2e0218d7506963f7c3148d3907a6150c04587950f0a02ec0724fdf86960aa402195c517122fdcafb814720563f7c985434b808657141a58b88808746d406a804280bf571402f4043808656ec3148d330a861e3c89195ff038258361628eacabff3acc62855bbab8a0d2c5c14eb3857e3acaa94c2c92ca152be5c1814717e14e569a293ef0cd636fc6c14043aa52571415a82d70fe2223c0219395028e0224a575529abfe571402195292b8a56ec021814700be0aa4afb902b04f203546b85603842e523aa39c1cf04660894a3955ffab8a010caff9529976e5854a9455ffab763f7eae28043028e017c15481092bee578c815826b191a040c7ef55f7a68a4fbc37e55e98c7e08eaaf2c18104c5578e15482c329e1575e10c8e9caba70aa408455c983f64102ae2c18d008556ce1278124ab4b09a460546378a5618daacfc2b90582328aac3c1b90f7d559e27e81b4a50313249405553a25a38ca116c7c50f7e08b40ec55438f3a1e843df87cf042e567c0fe51e5a3ca34dc5fa858f1ae54796aa1858b23c9550eafb8bf08c530aac3144043808646d2a93cc9d1c763572a2bc7bd08b255ec6a7425384320abcafa945704a54dd60a79374a97752ec742551d8556194c37f54f7803e0064aeb5125a24a57d2a2fc2ab054919a6334811aa6670fd483d52ab82a207ba0a6c48d073605341cc52a582a206b28b4c55b2a3942960f585771d4713f42db4e9da49a55ea432c01f003203323dcc5cd0a66181203dc07b06cd1dfe2228d288c6b0a0c10b95b280830c1c02043858f7221920a6c30107e9010e021814d070a0e4639482c723490e160a6877f00860a9c1c28b872bc60534021877f1d460e1674e82c7234a0a9cab98e9703821b9c1c28391194234dc201d5670a850e461c8864922a2222c88792a5023a01fc027826d22d10e466b896391a690e166dc8573070a0e446bb826d19410e462b98db903821b9c06c962b2ade448c1c8888b221e047408d807f046a013c1528635266609b464e8c8d078e115ca7b856907ea439a1c8d15126650e160e086e728be35dc6b992ab0206353c2468385009e456415286350806115c2108d110ad20e2c29c83d921450e160e08e51091a35cc37382a50c6a100c22b8421070a34442b4838d07221c4c1ec90a4a557328415c82190382549c0f5814504724aac3ea552799420ae403f94b7022d517e0e086e72ba658ac8919333ab86327a74ec2c7234a517ca6c477f80860b1c0a6877f0e5246923bfc05f008605343bf8e9ca2d345a40f887d90afe221c3774385891a12141c284209d3b0a9c74b8e9d1aee32841369332a45b19346a74e9d8dba0a9c74b8e9d18a6302c3248fc9a2a2086415c826d1102221c445878d0fb2443c0db922c9d3b0a9c7e4811d023601fc74e9491a2a2550c4404e9da9223a727e4c78f0f32448ca934a5d8afe07ba31ac6350cc51e5e15b82190f2d1dfe021814d054e4b9c39993332aa631546b980b92b4a1dfc0db958c8eff013c62a82bd01720a9c97387331ae63a5c6bb8a6114ba0b1c37381f103d60a940a8821f0cc63f242d0877f1a6d3f2606c8e7501a6561c35b8fc8ab4b0af403f94d0aaa70b1c1538e972ac21e74aa9811d023608d411895a50532036405d80d32b0e3edc0a886630d360982ad2c2a7058e1b9c03f804f1d2e07ac1528151043e198cac3c0d9274b02ec9d255538f32549e44691511d39524615e9646a6eb028c0f54e97858e3a1e39782de8087010c8da4a65856618c6a4882d481c71d7c3f94043808605343188b89054e3a5cb02873f1aea038c5328d390a86549c3c744098c7610241114a65858a0a9c74b80e3194653c48eb82192c0a1cfc6ba85b522aa383c31f81450476549c3ea40e39d2e036415396050e7e35d416294f114ca29a40e081730f6e53642e180e31d0e34e2071d4d90b6a45542b9916d0cce11140714e97854e35ecb158e972b8a328a916c11d26ea08ea74bc2a72c0a35ec0e087b729b202c474b87492caa182c9164e97a8b61b2ca104631829a010c0e086312aa6560cb218e96ab070aac2da8fb922a955b62d595559f721bf2aa9c6310086053406c8b87026654e616282a72ad918c631891b4a92f54e41349496aa73339c1368c6caa6b087c12f553182e6545616494f8aa03086411d54e39c763582a6cc173263b))))) (q (q (q (ReplayFast.packedGroup 6 0x140422286608d630654372806d168a2d0c22c8b3d25fa194477445038dd21b9c35844b790ee471c448406d8d9e01b419591b91c9d01b60368e5d0a06364c36781a9031a04f42978d8b09fa14047338ec9096d303e02389a4896f39547398e070d76011c60784b69d9339ac37586e70bea17dc2f48e6e8a07396403686cf027a140a741cee91be708d46f94e4f80da39726fbc02f25ad140e2818df69c9713f47354df79cba362e37586e905da5a8a438c5e90c2636ba036cd930d9e06a473386cf031a1bac374850d066e21c417585032dfa48bc2968e551b164b4403686b91bee3bfa036d283096e17d472586eb0dca39ac0368e609c9717ec7374d8b8d9e21c4b7e852d066e216c90b8e7710aa381a438cd8b1cb239cc271802f0096063437486e50a02269443887750d662004330840b1c3d362e72c818d066e012c6078d8a9c7b1ba43738e3c9b171384286925d243e4b4435985f51b1538f629686a69ba30cbc6e84e1f89c60cf494b4e0b8dd60a8414b86e70a4e4cb410585f29c075064632826d1975378e37586e905da378a6fbc5030dd21b9420f86610da63c226c5ce4b1d35326e37286e70d6605c2607c85f04ca26923f1c37524310c8e0058df306461f8a4d7c41f0cc10126024886c8d6314ac35849a5867a4b0a0b7c04905da1bac37486e7027a5bf426d84dd0a0226944d786b11c3e3bfc35d816e935f1ba437389ae934b1ba437389a5135f1ac477649a58dd21b9c19e8eb50d6310dc358480b866e0cf475046cf853a0a5c12e818d08ee11f40d986cf1016141c2aa85510a3a148421e89a51c963c224d2c297053a097472a8e5d05420a5c10686e7134a380c722824b085226bc64d85d1193126964d28e06935f30346048675181d269612486e70852326c64c87e30b9e37da4cbcecf131b3aec1988dae901704f414e829704ba06cc27b86cf0dd61ba423b847d2dfa136c176843d10161b5436b8567131a26bc71e8ecf132e0cc47058e7f1d6210a434349979b32362c1248429132d202e0d9847708fa0bb421e829d052e0974405898d135e269471ecda91d920cc475a49a58dce2694124824f1c1126be6c78e3d066238e2405c2ed053a0a5c12e818d065615944058e4b1c9e11dc23e82ed087a1b9c7848249134b26bc4cb86751349392e37286e709661d22405ce371c123a0c4058e94931b11dc23e82ed087a0a7414b825d0dce26344fd8a110d063a5472582471c3d1b3e37486e70a3e1b3c35457039d361ae478457019a1a0edc67d56ff8a4e39bab7ec6eb0dd204f4175850309b53aa67628ea90662368ab7dc4e309c23ac2b7cc3eb07c202ac3098f9eadef1d0cb0256f5879e162c95056f389c60cbc92e56f18a3a14a40d756ef8d8e4952ad4c2bf241217643d195a8ad9b0ad4b6656ed8ba23832b75c3db017250eab74c3e50b5a188ab73c2b323fd56be06395aeadcb163495056e3854e1d7ab70c0bb078a599ab6fc2712be91de601781a10a1a1de490f56dd85ea104ab6dd27302355b66246839aaad355a416856d78942478c6c356d5adaa2ba41e48af6adab0f5c1e88cfaada70f541ed8ae2a7ab0fe408193d4a6c70a9c9b156d185521bf2b67c49b23221bc2b1dc8470f7a44b408e86f300fe58ea344c11b0d120492a59d4b305b15b3624f884f108e214489687fb0de21adc16a56cb8b1a462ab64c6032d8f21ac42556c58b525ae2b61c5a90e4a1beab60c2a90e7e52b2ae9c73b2ba55afe166871aad7b051c80c569584ee5a52b5dc52106415ae639b8780a26b09dc89a530f8b3a4c3ab5bc5af0cbe1c0ab5ac2c127255a76063937aa4931b7c0dc924928015636063958ca7ab4f3432893d4a64b0afc4274185ad3a0cf419b905c830706140c184bd26495ace3fd82d883d318640f45575855655d2090c2b9024139260e48e48abcf0a7c000857f051a07c2433c2c110cd1ec6af387b0a7e70aec9f9524584d64912410c2c11041301615d8c048443044c11053a1a742127ab58c28704c15abe960811ca0733cd40c89038ad2f13d4b4b56ada0be3cd41989066ad570d2423056a981725992b53c2c1109d5a9600a800b014946ce8d984a0ad4714bc26d56a18582383279fcf3d065e3cfab4fd69d03420cf4825569da0c20cc4834569b9e6e3cc41978f32ad3312f41935381a7022262403c80709414e869d08844ad2b128c8fd82d8ad2304f4b4a431186220d6ab45c2b51c195a0eb4c96832d165a42b4ccaeb15de513455f5697807a0c3ab4ac14103d95a4e21d8396ad232bf41e48aeead1f15fc000566f858250e2b31d66f2cc62a02b46cf35032a40e2b45c3c9289a2b02b41d68315d55a2627a830ead0f19dc3418cdead0b33340458ae0acf704f4b3d568387922be204fc09f00495a0626284d30b7d50dea1b8122883b0acc16b441b883a106ab3fccc928ba2eeab3ecc711c76337ab3dc13f035559e63de945ca8cb5194734567789f60c22b3ac2cb0d3654d2b39c10f2ce146ce8d98124ace350dc09251278566449ab37c3d707922a0ab36c5090a8940eeb36903b206d59b6b368f37032e3cbab36c199032a4142b35c53f068544f689e82d8a2af455c37856698a7e1b0ab33c2b3287544de89b8126accb0af4a1c566387a22d6ab30c2b92871597e1599438a68716449a146ad89aa132c35651bf911e448c0e082c9237d) (q (ReplayFast.packedGroup 6 0x39640288b4705ca140c03686eb0dd21b94373813d1bda00dc0b884e903d213dc17e836f16b62dd4486890916ee486426d87ff0a0e154c28e851f0a9e2dcc5b885f90b023be4337885285fb07a427b817109d237b401b8051168e140c036813d085e137420582fd100a1dec9538d9e89bb1ba437286d50cc110be37586e908de1b9423e84211db610bc20784dd16fa243c2c584db0a9e2dea0f4c1711bda00dc0288b470a0601b423786e508fa07a428084210be214342a08edb081e2df45b5858b2441150696b917d0a8117c67698ee906de103c5b541e982e213a46f6803700a22d1c172850300da1bac37486e50dce04f40f486db1da60dbc5ba890d12122ddc90c8b710b02136c3ff85f90a0e17c47738853245e14947208eed0cfe4a4236dc1e902e201445a3806d0a2e0dbc2fe8b708a2f014473041e982e213a42bf8ded006e014428186e90dca17d40f4850d0a8a488442e840b081e200431392d71db61b4c33041e982e201445a383130a0601b4769836f06b62d6a0b8cded00a22d1c28186eb0dd21b940b88ed509fa16dc2fa81e91da61434910840b081e3b6c33086d31dc505c66f68051168e140c03686db0ef21eb40b88517081e2d744878e6b00da1bac37486e5027a368427e8dcd09b6153c2db417180da0dc45b5840f02e23ba23d6c051168e1b6c3bc8ded00da1eb41b88b6b081e39ca3d6cded00a21b6c3bc85310626140c0368517081e0d6c5ae47798dd21b9428086610d661b4c36a8eef1c0a3bcc0368da11bb51b6e6f68051168e140c036846f08fa108428086db0f5a1de43f18b5b08aa2dca3f1c06d0a061eb43bc83b70fc62d942288b608fc711542278b848f5b110421f8b5b076e2d823bcc50300da1b9c3bc87ad0fc62d7c22783b717011f8e373867516d2113c1db8b888f5b2ddc33a8b6c8ef339dc373928d1ccd1b6e20586eb0dca143491085f50b6e39aa2a0c50d0bfa487a28bc06d1de236846e944dd96ea24345b584db0c8e154c5b9442f8dca2d745b3864716ca1b5c77142fb806a1f8a0f4c6151dc505c6748806d121a1bac3748297053a04f427b84db0a46147c12f8e471dfe092459d405182e2014417d850303d213746d78e9b09c21434968885d10b6217c4009217085d13760f487ad2a2d10be75d82650db610ba0f4c05102e2138417d87ad0a061b6c25784dd0d661b3475a81e91b525bcc42e885b10be200490b8265085d137627086e50dce1d242fa95210a1a151442f826510b6485c42e88010db639642178d9283d33a540d08da882e31eb40288df31d1101462a086e700a2138c26f81e880a30bec28186db02e2217442d885f1002485c13280511d223ac428b8da7085f14340179297181e3bd490c83f906be10ba028c2fb0a06014426e8df11b361b2602592b889bb140428186e90dca1374330840b05fa387c01b8d8889bb1b4c3648f0882e3143428186e90dca137428080510a8a151c2fa86b302e219842058ebb1bfa00dc17e88050ef636bc02589a480a3140428682fb0a061ba437287791d2a39fc6f786c9006e198420582fd0ffe485c42a8e3d1c12108c028831e90ab38dc0cc8d988ef306840cb8d8f0a021ba43728da90d9219842228e3c89bb140c74884dd0a2f06846d344dd8a8a151c2fa86b302e23c0a17dc5411cb20bec3d695210bea145c281921f10b6485c42a8e090a06364c2fa804b0ef10bee28186eb0dce137473d898d05f63abc49296fb2c2221b217dc98d132e39ec3d6850300da246c25786e52a422d8cb798b6716c2217440096f505f526364cb84dd0f5a140c0368ee71d1219b414b829d1b462634720825f032a484a4cbce7b08be05c2436ce3910da39fa4c6c6eb0dce5842436c05310d9137673d85410f5a137425e8171124a1accb7d898d132e140c036952108be2d8a4cbc5f71cd526363d685030dd61b942db83692a42497442e880105f7364c17d8e588a831eb473344dd8dd61ba409e84dd0a82136a492c6d302e1246e336880b99365c0a2a0c06d0f5a1b9ca90891b0b9e249226ec7ad09fa137473585f71ccd13763d68501131a13f426e85170a06202c7728eab1de2150442e88011ba237d2405c7ad0a02202c4c6c6b302e23bbc35a8f0282e31b9437381709017140426e87ad0a06202c7418e88901715d428b82e50a82216c90b88551016214c3158e1a901729ac22f8a008f5b0d64405806d09ee265c28182a1052e1b9c3d691db041a546c5b48b630ba22cc2405c06d09ee265c73747ad8c3639ea281c32b10161eb48c785031bc62cfc4c64de39bc60cd41988ea49bc7367c1968d9a8a070cac3d6918f0a06202c6ce8ea106763b046e0cecf167f12bc59f49978a3a4caa3d6c80b0a060cac3d6843b168e12c44cb8b3f8dca1b9c59f4b4780da120423783951b420e4a59fc6d70c361d223d6c80b065601b459f85712c3a01b4240846f0f5a37041ca861707352cfe405806d08de11f401f92788f5b0a8414787ac9017202c281806d007e3aa2405c50300da00fc358c80b1b3a0cbc6cd45038a061ac259ec06d007d1b3e705805923b11ac6036803f1cb107a6b7d8eab03d23aea281c503067a364a281c5190a06368a28cc13d09ee378a281c32b06473a2403686e9052e1b94373829d1c2612dc720825d032a091c5a385031dda146419186b10d661adc33a8ee9167e) (ReplayFast.packedGroup 6 0x28441d0839f223d17c624494508a8f05c425b85078a0e0bb417782f1063612cc25284ad065a3b2c76784848a0f0bac25984a5095a3aec75b9146896f05c41768507096e0cec1968f32896f05c425b85468a9f0cf4a95454785da0bacb56450785d612dc283905e8a5f0cfc7a5450785da0bac82e817105d60cd47ab817106660cd41758f4f02e20cd419584c305d61b5c949839f1ea112deab784b714620bac178852f0a0e286c24684208a0f12dc2838a5b22a212dc445888d221e1fec2a188d70256274c2a0c27728d114be28386ed098613543314507aade12dc22c8a30896f55bc1d9817105d612dc28384a3108a211c89187bd225a046c08e86f10de601fc31f857f1b0623342978a4322a208d451c85410a8e036cb00454785da0bac79f86d71e85150617682eb2142425c1988f488a5f0eccab785070946211c3de811d00fe44b4379857f02360bac378863f1b0612dc4669435127e0bbc1cd846902e214bc2a0890f00c2151c8a88a388a8f243c265801b0e564fb4a438995236e25a40b18f2c8a831bc417682eb22a208d451c872b0ac6428484b832f215914bea0d81708a2f0a9c74b4507896e05c419583ee896f55bc1d9812b0942211c42887bd225a1fec08d86f122a208d4a3489c508b2278a254c13902761efa1bac2bd2dd50c8e36784a282e302dc19181712ade28c2191c507063712c425984a5095a3b7c771914682e3115c25440b78a0e12841ba85170646141c25482e105d62114423919d0f7a44b425b811b023a1bc4379807f02e218fc2bf87ff100a360c1cb889f07ba0f7c51988cd0b02020432284ed10a652042e580b706360ec21bac3230a5e211c3de912d023a0dd4379452f8a0e128228bc50709460c8c2548847096e145a28cc08b26a50c8e191845f09510c8e283852f0c6e141c297832300fe15042a382eb09521284423912d0de64d7c28c454785d628842a383968a830c8c283852f0952130c00980932dea1504537894f09b21284423815d14b9150628385530a5d136617682eb28d90c8e28383230a5e12a437685410be219fc03f84d907d20f7c3a9854f01265bd44a582a722b212844ba86cfa4a221122a7c5070946153c510467f8a0e14bc31bd43f02391366283852f09b2154c47144d980fe14bc2f8808b011213622f8c5070a8f15fc95044d98a82141c191852f09521bb426c84d10996130c26a82eb0a8e0f743a9855314de253c88188472dc63af44bc85ed017a174c7e945538946153e9b488468a8f141c191852f0a8e12a437684570925151e17782eb073628848d582eb05e21bc49af863f084228522a0c2eb20c914be28384a9064655bc22b8a3086470bac19184b32189141e25485072ade115c22d8a308a0f14bc28388788a5f21e41d982eb0f7a44b408e86f300fe15fc1cb851726be117c51045198afe0e5c28bc4571429143e15a82d48a0f1ef489683730239140e1db83c3143912de3de912d0236103c37844a98026008425489f5096e2304053808b0a861ef43cc8847111a127c37989ff09660bac7d4836f09623ec225bc12d096d13763738495228d12de25b84a913ea1b744ff849f108e1ef4896811d0de21bcc1b687e907f227e422c8649141112de25489f50dba27ec22489ff093e211c3de912d0236047437886f306da1fa4206844513f112a625b83b3095212c44ff849f2d9e1374423848d0f7a27e4207811a89bb0bac178849f2d9e211c31f87bd0236103c21089f8895312a425bc2eb096e12244ff963b093d12a626e89ff064712bc254832289bb0ecc17584a32d9e211c31f87bd225a0474379807f0afe360cab789f8896f0bbc1759451072a10d62bf807f28cd0c8e1758eb71d76129c8a342fd881e0bfa17dc61703dd0a8e2bb8579042107a625e84c70b7500ce0238032830b0614b4d417189d20bea0b7d071033a413a036c49507e9016602c8b851ae214f4687405980b22e0c29c8b6080b314ec29f8d0c80a3211c88140499cde0e7c72e4035967a012401a80590a5e4ca48dc40359cb200d402885031b26012428c8e670bfa37dc400885d05f901467358051006a01b46d081711cb1014672c80490a32399c6c9802f009200d41d98b470a06138c907880510021dec42e816f054607a402885f52cd90a8e0b782a31b2505be02485191b2604f47338e6b033213f46c58e3480a30bb437586e9027a13f4b7f84da806b014401a816f1b4614646ce416f806a3984028816f1d8a01446e0416f806a398428c834d064500d621a8e61006a01446ce86eb0dce36942938870806b00d4024c0511cb900d621a8e61006a137c1a686cf069a14c4281806d052e0a7474781a1009212dc12e8e191c8a2ce4125816e809314bc2958e4500923be221ace61006a137c29885030bee142472c8d932a42151442f8265181e381a17ec50f1c6900d60288e5d0a32399c17686eb0dd21b9c09e80350a4e136c2f484fd0c263bca01ac13d006a10bc7258d8a806b00d472c42a3981e385201ac03509c60bb428186eb09020a8c23b846f027a39bc735850909fa151c90f86370bea202a01ac50300da21744008e6b1b4236f401a843506d207a430c8e7a80a3145c37586e705fa014428e85e90c1e39ea028c2fd00a20e840368e671bca3fe4217ce350332364a17ec39f1cdd07a637586e51d4505c61b88dbc80a3))) (q (ReplayFast.packedGroup 6 0x6c0028da29b4b5b242514da3895a451a5b6c2c12741106ea18942e85e30bbc17582f108362db26d0c6b11d51367e25b8a0c9b3b50fca2e4d9b8a8e29f2521d6a11485366601a82a1051e07b26c7c2a92a89362e2c794589b13134426182ef05d6582c1ca83971a1b12442dc486d90da237264dc2691467449471d4a1b8786286a515d5530fe528161ea899493f30fb45284995893a243eabc884689b3117c26c83c302e20ef450244d988b2113424e88470f7a1364abd8a2a89b31274422912302e213442658e3b121e17b44ca926309b12656391920912fb151c4be490f893a211489188470f7a38ec4ca8693093a211c3de845f08b205c4abd89f9062a046ca1089f91466132c26182ed002615b40ae890f0a7a426c118902e932b1164abd8994981f151c4754b7dadaa0f3cb694a5185da0bac5288f63065e0cdc7a64a5185da0bac85a854f21a127fe40b884a93d70b344ff41718cca05c24aed1fb05a9241647588bba86a254a41ed44528b90d2e1558a390b560d2cb25481f93a618a46ef4361876e128217bc54714e905c645d812b103e22ec17b83e9093229440b88461092e2df20b8c445139a22ec17b83e9136e0c54528881f13c60f944de835f02e2130c17682eb093a0954422884b1316448c8ce881124120eac1d689610b8602c428d942d06c22414b4f966a903f116445d812b11760bdc1f489b70e56113445d817105ee0f941f4881f05da0bac4de89c5139a0d7c17a83f9062a3a7c41e87e90cda207438d85c30755207e16382cb059a26f44db89cd131625841af80c7103d1366904895c85ef22ec09582f688ab448c71d42f782e222ec22a89d3137a27ac52880d90986004c5be8469092e0bdc26c890502ba40640a38a3112652df60b8941d0646258217bc9b713c60d7c44e82ed05c20bac4e683151d7e42d417b8fe7093a21148ce87eb21323d6480383ad01ea09e402391ed1bd527ae17682eb08b211344e289cd08be26dc18a82f521691156528817113d60bb486b849b108e44b48a893cd13c62714221845514b7273418a89b694a305c4395872513c6154c4f548bb917629448ea801b0042033c05d8a5a968f0b1c4ff8a69851655ca52dc4c3002655cc153815b1f6e3eec1188fb494a322ec0b8801b0042294406787712412570c4b0898b0bc650b2528d5730552130c24c8013054e057c5288a690042006c52d80d12c1606d4308951e94d31ccc90582c709860bac178887b0e36498c2349255036a1594210846094b71ccc2f1817310dd2946ab9801309860a9c0af93d72ae60a9c00984c302be132c00d8a510bc646dc0d54a518e660b1c43d871b092e1ab245dc8bb0a8e4bc4475417194a205c452d96c10a8e2d1a530c2cb0d261f04973417194a2274c095817113d5296e1e288ba82e30ef40b84a5194a20edc1e2812b118d29461db89bc949319348a24a39855616ac37e4a3185564e0a4e9c3e512f312444bc4415aaf64e6420a49738372031c8a7437b87720dea3f1d4e505b11afe3f189d30d7e0accb6d4947898613543318667122f123c46bc73f0b5650123f1c7e314c20aa448b89730d7e235c08d878f2246251a46bc8d7008628e246bc4d50986132c2688a510fc6298448b89730e5229a415f812b29f6235a4a3d57314d23acc51c47e38dda1f8a48bc91714d2251c48b8a69058a0b7c145812b0036008446b80cf008627fe2f18210922f0b1448b82df05521f8a4cec5ab1c1d245e26884cb098613544ce891716fa151c52d8a6104f21cfc528856b277926765be83fd14b60b148ee899c928f1ca43f146bf9936251c4e986bf04ee296a450d4c105ad1afe52d8a4913fe251c4e984b714c20acc17682eb05e251a4b5787f50ed21afc518848f084218fc3618f3f066e0cf484746bf928e274ca3487f50ed21fc4891803114b629244ff82b311420b8407e86bf14d25804092804d00de49ec7ff4b6d891e108235fc2ed05d60bc42058461092e10f433686c10d7e3cfc19b840f211d292622b8c0e89b30fa426c49478986004c5b68c9b14b604ac0818a3108ae11144ff8a4904aa2674161894702be469439f87e2928f235c17682eb1b12251cb058d0d011208c47c38f0b06623e226c4c2a72aa21f8a686c8d705da0bac4a3960b01123e8478783311f45095610c826d0cfa095264dc459181f040c5184b6d8256235c0218b6d16fb1cec3f14b6d8986132c17682eb020628c422b89ff0ad206125b5c2ef05d616d4050918896c7151c51184d10986004c1758021015a16fc4a9809328ba3ea47d987bd06de4a3a2b0c5610c4d2d6e2c890cc968f0f144754b3d857e4e8259dcb3b228e0a3437f82eb1d6e0bc46fd8421081e29ba59dc0351c6208dc6fe4a6f8a8e28f2535c2ef05e23c047818484947304ac46b4a21a9da46743c740e781720af40734a1b878a237250ac27505b1265e1e884a0931b17d41f947b58f321ed24bcc2ef05d650924b4c9f5140a134426182ef05e228342db858b1cd23bcc242493f8582022ca68491b878e0ee44634909944e21344ac48cd81de001244fc547141921c68b0935e90db02e44ba485d8172260a42dc85b143a16444a5485b8b16163449c48558a8e27aa405c2c5244d1f8e2a38a6087e30fc41fa848909b91eb64de82f513891de624b84848db72374475858d11551b3e15c91b28cff) (q (ReplayFast.packedGroup 6 0x119c22384271399034649080d0941b006c0029147051e0a8401a81ea93eb0d2c35f84a5095a008c00d801300421b949cb9147015a0012490c34b025a1afa486c5471445230648689210b2223da068c9f506961afc28380d108b62842068c34b0d7e141c0108013014e008c00d85e30e62034425684dd08b636ac46049f586961afc4fa850708b623024fac34b0d7e170c22d89f5056a56fc2a149f58a0e27d24b4c34b1ba1246e2588dc71b9212b425291468f5b1eb44db434b8696170c5b64717878a0edc4634487a18a435c1988f688697008c1a58171090e289c38b860f02e20bb4175891b06b6284248dc2ed05d60f24466d0710a9e417a38bc02302e2121c51383b720f60d2e24380230c2605c438b834b0b860eccb50434b9b36289c0098021069602b44ac80931f3d1c5e011860d0c260ecc0b885c30e2e1e044ca8a429177051c7c2485b89320fba243c023090e25e4309881e890f008c0b884870b861c5a1f8cf5707e23d8238bd6a11b3512dead993fe890f008c1d9897902e2170c2438b6d14f9121e24c84b68067366c9ff8e931125008e17782eb00460ecc01986bf090e1c5c248839507c701fc1f1471780661afc0118547078629c2243c0330d7e140c01143e3893e0bde74988468067008c1d9954b006612242f8968f09b900ce0198022816f03a40024033825a246c50e83bb11b9008e17b80330046552c00982ef05d6008405b8717090e029405683e325a51c5e2458dcd051a466a05bc033016e008c35f84a310a21fec42387170f7a5b9c39ac2ef05d61b6c53a811c8e2f107442a44ab89561c5c87a86b721591c5e35a86bb216512ae85890f90d7243ca17bc033016e008caa5871305ee12ac35f84d90ea6124435f84a3108e1ef4b7386db926651744de42f78dce451c73482f705e21c9c35f96e713b624cc2c789bc85ef006c00982ef05d600841cd8393119a0292019c0b70046552c2e184d1098615fc2dc80330e4e1afc6d296e713b500ce01184d1098616e42bf954b00661afc0008dcc8067552c01182f7098615fc05b86e7002612640998001228e125c38b803302be0bb436d90a1206608c47f546dbadce296a1f8c32f1edd00ce06c82ed05d60caca4290ef1fda431486b900b1ed200dc01940b7825602da17bc4d1098634342dd40b7aa960fc42e18023016e0bdc227c2c71b1d0bdeb0584c309aa121c35f84d90cc229bc25182f7108e1ef422784d1098616e487b86471b4a29c2243c6e7092a12b426884c30b720bbc175914707360bc473443f1aa961ca4228954b004602dc39a87290e5e130c26a866109a216e435f870f0b8604ac25188470f7a0fc4227c6db0a8e22ea1f8d08509460bdc425886b0bfe1ae435a90ae816f552c01186e709a2130c00d82ef05d60fc405b87350e5216e42278487228e39a417888cd0725121e24686bf0a8e254c6ce8a2288a3151c538444f8046134426185b90d7e170cb058a0d05e2369446e944312950bc642d8a7112a6163c51140b787e2552c37380b705e2123cb479404816f0fc4011954b09a2132c26182ed05d616e405b960b141a2d8c35f848708a2113c4b484dd0ad212c40354a0d85de0bacb6c40b78046134426185b9016e121c2468b630d7d02de05b81310d7d02de01183f12a961b9c8a3801b05de0bac4669591016d0fc6011954b09a2130c23484790e26125435f845707e216e409582ef05d6582c1cd80b687e3134426182ef05d604aca02960b07e2518a4d4c8dd2882252a05bc4d1098616eca028b628047008c18d86bf135236a42e18a0d016e128c423884b0f7a21ac52885310bfe15fc35f954b09b2132c26185690ad6070400984571b5e082407481ab03e2472cabd8a6e94a31afc25188470f7a0bb4175835b14a226dc6e09666816f283415381c12a960b34011831b0d7e13644d48da90b86134426584c305da0bac05b835b0ad6367c05080e9041606a46c785b71c1d367e29882a703e215fc25196c70bfd02de16686bf09b2132c261856914a2363c05b4a0d89a2132c2f64023aa961b9c4d48da90636369c26884cb141a17b416686bf07be367c15580230afe170c6d2402383820a942618023002613540f881ed01d6082c0ae81730445367e26884c30b6e367cb7388549b3f070415380ef03e12836aa5831b0d7e136426584c30ad20bb41758a0d030a367a506c31b13522dac1f640b7816e283253ac07f231126a618d954b09a2132c2f689a90042004c0538a750265373624584dc94eb070416684d109860a9c0f88d8f0b6d26a6aa589a914ea151c47586290e4e04ca53acc0f147b1ca431449a99b52373426884cb0bda0704aa58ddb0d7e151c88188470f7a26a4246957b147926a626c854714ea440c425886b108e1ef4422912300360bbc1758021019e570c4d4811d0f6e01fc49095f30735376e17782eb0912137400084b12539374618d86be9b9b552c314872725d536a6aa584d109960c6c35f8da911ba151c53882ab0bda127442388151b9a18a439496e113b537360e088dd002600840538a1d01164dcc7314da9aa960c6c35f85c309a2132c2f68da90a8e12745388845108e2dac8ce87bd143a0d7c1d78dc1816236be72b80f09b53070416686e70986008c00984d51b4e151c07680ef14e20aac15281eb02ba1edc1114da7803623326d1c4950dce) (ReplayFast.packedGroup 6 0xe3c7408e7d005e012c3b9806485df004c26182ef1399130e225852e85df004c297845b0d7e151c4f9817113b60f0c011866d09b2278c26584c305da0bbc175867d13160b2c390846908ae27141fc849b109621ac30286070ba615fc4b0871706b60e4c2b589bd29b2163c4994717802614bc22d86bf0bee151c4f9817113b60f0c24d884507be0d644de835f1cca1faa2a3c0130a5e151c422888f1b0e117c22589e30cea27322a3c52f08b6127c35f452f8026151c4f9852f13c61c5c35f844908a627344e2867507f2361c44a918d14b610aa38bc0130a5e278c2a389f30e2e11144e686752d4d1c5e00989c50d5b243c24f452f8026117435f8459089a151c4e689f30bee0bb417586ad13b614bc24f89d30e6e211416087ad2246213c092842921791ab600989b708ba1afc22c8a051389151e2a384d908ba1afa2a3c01313c6132c26185470d7e05c42b48013136e17dc2a386bf02e2276c29c83d510aa127c423884b0f7a21ac3568b6b13f11ab600991850e6917de00981330a8f004c22d8507136d006e24a801a8a5f004c42a44d18fe251a21a5c7510c51062624f91fb0a1d00ce1ea85f08043125438c401b8e3e1c6416586ac802704ac009812f0042006c0678189004600cc925834b0d7e286c46e88b10ba63f541f98dbb0a8e23cc51e88ea88a31cec31441898066008c00d80210312004c09786bf09a2132c26184d529ba114429789751b76260a297c12f0d7e004c297886d10ba0f6c2f8c2bf2dd914be09796650d7d11460098023058e363c228897d01723f12256cfcb2b92422a252c2c522e1004e252812b002604bc35f8171181e366c789897c894b04ac0198023003600840c4c0cf2495004e01982a70046130c009953d0b565b0439f8a39128e04ac2b1815d2481056e153960481531ca48fa4039a0363cdc0cd90508067056c095960b006600e41d9812f0d7e0bbc17580a91156238c452854711d6062446e853b0942211c42587bd10d6517430388c70afe46220c4c8ab1bbe367446340a9815200e41d9812f0d7e128442387bd031212b40b884a4895b50d44a5418980720ecc09786bf0942211c3de8845224600cc0958eb30a5e0b1489196010162008c265801b1d5a083c14c948f031102a60198039076604bc35f881f02b617d409786bf00720ecc05484a5095a14eca21894e895b04bc35f8039076604ac0ad85f10996130c019856b0036008439480cf01763f6a054c12f0d7e00e41d984a1108e1ef4422812b02b617d438284ad058a50d4054415b806604ac01c83b3025e1afc2fb87171352056c40fd44111ed056e09786bf00720ecc09585f70e2e13640ad84a5a88225620adc039025612942fb960b0026130c019815b025e1afc1d984a1109621ac42291230e761c5c17782eb2c0202c422f83f71fa246242bf860703420674794471789b223cc6dd88dc8bef04bc252873b025600e440f95488a5f22c4a1a8928895b14bc25682bd1161129609584a4806704ac01984a5825e1afc01c83b30be100ce00d84cb094a00cc16191b7025604bc35f82c7055a00e41d9852f0e7e207cacd83ee8a5f12b445888f32dda23720e5c2a929e100ce00d812b2c1600142528039076604bc35f803305be0aa42f84033804213440e58039076600cc09786bf05ba0a9410b852f0be3151ca1f89048a5f00e41d9812f0d7e1cfc39484ad1156237447988b10a070af492444ad895a256442e910c895b12844228847111e1ef4a1a894b280224a2054c88f2ca202a2252c4a5007212b430d84cb09861b5c99b44ad803604ac1628023004212b226ecead23251296162812b0046006c01084a5095b5814145946a894b151c0958039076604bc35f945b09462114423888f0f7a2414394873b015250d447988e3289a22d223bc2c70e3502a64ac894f26ae24b201cc12b0072362409786bf05d600e4b0583970afe5b04054803908ee5b042a3895288ef362401c40a9a88602a2178c2c1287902a625288ea80930cc486b40398256004c01080a9007204bc35f84a3108e1ef402488c728ba22aa024d435007224e40458f94807304bc35f8717025e1afc2818171004600e405880490c4615fcb378a2728b22562024c12f0d7e140c01c80b102e21cfca1c849f0582211c53e912d121100e60098021015a03c2019c47708de132c024803906b22cfc2569475006500e617880490dca134426182ed05d600e42dc83dd1b42227a01cc2f105da0bac7358da106d20bac72c82ed1cce39742748035004614347138e6f007217dc980819f1b250bc602482f109a21b9426185bf1cd612b401a86e52a4206d446044ad851e0a5c30d82de85e3134437284c30b7e00d41788e2b1de6249474582331de112963b386f28093008c17680491cc1111e199852e8697031c05d88b081a340e480c4033967629aa011c02301a20d2c35f83e10be225e417582ef09120e542bf800109ba01fc2e1803281a327d422380d11219111e1a584b10d7d03464fa80d106961afc26884c300260bac01084ad094a04c40538a0d0b7e51948a384470126022c455444785d6246c6e7836f1b850346068834b0d7e008c22385e312c248243ce87bd1cae368a223c0d113e60d2c35f8023137a25a422386db272e2152223c2c10dbe0d2c35f85c30f1e1e64891888f024a1c341da835f136e)))) (q (q (ReplayFast.packedGroup 6 0x247a0cbc6e509ae1cd20c9c1971231034609f813d0326399a002c141028603441548004831f04fc09e81ac81a303440c7967b027e04f44c1954f11e9260eb3d8011003e28744c18191025602924c1c13f027a07544c14907920e3c920c8c13f027a3e3478681911f09287609588a3286a1e3c89192bb29ee23e20c7c14102860b74002c2a5025600120c2c18f14e6193451d40d181a2061250dd021141b40f40c88f38830b061409e813f0256229c0a389839e4a404c483c1952021063e32486511469061609f813d035604ac45140d18002456c26984cd098a006450685b92d02034430b838b07ba470c09f813d035e4e6c0c2890681a3004400f80d9014a04fc09e967b01a23e147c68f8f031e247c11994b881a359ec09f813d130603440708a119e5e3c940c78f2a941b0b7484340058022006400f80a5000928260a08143054e5a44b4782a4940b237c32488e693ff16d4155969080530a9c0088141027a007c014969093f704fc09e924693f309a416c49f393e627ba4fad12d0f7a5584a8649f381aa275a4f1c4cd00320f9c8e149db84324db24e9c9d313b63f9c19d8fe293b70cc419a8fe493a73c6478b832d1e352736008801f014a18a4a9b49c584d609d44c349bd82063e024dbc5652a4526be266813f09ae050c12e826305961a9a4d4c94d0c9225424c5d12705b1260e04488f492fb1a3c34585f72d711c7e134863088db165c236871f08d211d48cd828b0af911b61438293233611b42be49798f123fd24bac2692bad25a61dc93868e43178c3904961877a0f0c574435587e60fd41aa839a92b311e423f843c92a70844369820a929f1364b718846929716d43a44947a9f22a3a01cc039128e0674aec49479e4a24e60d09012835b06b49cd88f4802b005400580a69267043c136867d057244ea496c37908c6104a494c2b12c9d249615994f2924328842a1491b8782243e18a83b0921b072498749098d1e179cb5f490585ea106247bc5250e391a7e34f8699052d23ce0698f7891d71d9c9e6438f83820e3a471c1c123620e3e1059159071e07aa46ed4e50a1d0dde4ff8376918f125c38c48c1892a122c38e85250e3d22d6b4e9208882b040c20a41e383c6079c15248b18a3e18e414b48ab8496091c81f42499ff609247f948a585565474aba919b0b3e0a5a292c525233615dc14e489f8d262cba44ec3a50aee195c2df485d80ae471242ac5770a4e0a5a40fc3971b7e4062115c1092d720a2414391e70e36177c2fb4013802608aa3d8c0131cf11976009865c8f5b004c7104789802639d2380c0130f61139600984e48da7004c87d43a580260e92366c013279d1afe0098e168bbb004c2ee46b1802638422fbc013289d169600985a48a93004c9e1453180264e8a283c0130a91136e0099236895f004c917446f8026480a217c0130e010a7600991ee852f004c26d40258026009214ac749008503ae14e86e7052e141c2178e7b0d9a0a5407587ad113e1ac214ac25d052910be2838e351cf6141c3d6829d052e097c73b8e55006a14c40d6842f0d72092442a8b4281d7141c3d68531006a06c43d68507085e39ec23786e70f5a141c2178b690dca2d9c14b829d093e2114423888f225a03ac336825f167251346ee8b6516be110c40f40eb8dce1eb4283842f16d2127c422888f01d60a8414b93250e0e4ac4598446f89662d82075c7ad0a62141c01a81b1016210bc73d82a10dd20a3c37286bf0da6198c27c81ed165619fc03f846f076612bc0758b610f122a02237c7ad0a62141c01a81b1085e0a3c35f8e7b0da61b94374866309f20a840f68b2b0cfe17dc240846f0726398425980e92cc62d82283c7ad0a6200d40da9521113a21743738506913b39ec3d691b90a62368442a889e90bb1eb48dc853110ba22746d0889f8bee1afa44ece7b0f5a14c401a81b52a420a8414b86e716d212cc5b0886d893e3ab4422485d9cf6215636986be903f4f345ae41978b1a39aa0c9c197032638a20cbc035033a065c7114193833a064c71b47ad9cce39ec37486e50e6b1b6c35f4717802659ec8b446db8da2557235fc0350d7e38a471682351bd11afe6fc8233046e37ba33fc0351c4e36f40ea8e6a8bef1ba437284ff135d151eac387f28a6b08242f9452f8a5e31242e78c4e8a5f17642e98d688a0f2da41708b3089b30f1425044d5a4e60472265c3db23fd01d600981f103da01d48e044c3858e577a0efc14703bd027e0098099013d0e3e00984fd21f50be600982f900090c6e6628d391a5244d469a42ef877a0f0c67d42ed802659d473c42e1ab2e4474904402384f60b6200dc6290da64552009c0130036199435f401b8036008c170401b88ba12cc00d42e188b6141c508402388ba132c26a84490d4e0b8422d802305da141c18d89fb0cea4de433f83a321c10b8622e845b0a0e28220b8c49f10a21fecacc401b8892008c00d4013802614bc22d86bf0bee151c4f9817113b60f0c01182e107be126c422884722461ef490486db12c20bae07693ca85c3004c297845b0d7e151c4f9817113b60f0c17084d913c60bb4175835b08ae14c44e2849b10921da432686bc85c3004c297845b0d7e17dc2a389f309b2278c26189cd0cf205c44ed832b01b2227417682e105d60f0c17785310a6a1ae41ad845707be27144de83f909360d7c42287eb1b2e) (q (ReplayFast.packedGroup 6 0xa8614982a08e5b1cb444f49498b42396a49ec0351c4d18d60ea9472856f04dc9e84245856e091213ec27d0c691afe16486be84a709a4129475d855e1d7249bc2cd2bd924ae27895668f5b0aacaa842a185421eb2493c4970d3e1c7247bc49701530aa4163872911ee02a248ec723021123f625191e32d6923d639294ac91df0b1c397821291bf257424f48c18e4e2302464c2ab0b6a4df23e6c2ab0f9922ce05094d4915b1b94a2f48ab859a0a92094c12928d1075e10c81d6914f2824002486584d2086411e47cd8b565a420f9c141027a07ca33fc1032db50d9e155899c850b0b145044197832e03643728367050a2824099428581b20a1416d89cd0cfd1cd68f887030da21d42269c10304ee2372253c7bd108e36da1b3c005050b46d40cbc12f227e1cd406c89cd032e275c14284b1078e3ec2142c089011624c431489ba832f04bc9cb873501b227343e68285227e117426284d713be065c33389c1020619347c1419790ca0a3489f873501b227343e689bb272e11744ef828509161b9426984cd09ae007c1b388a713c60f9c25396f913661214930840113de1a9c4e48675032d229e1dd8f9490cb44fc39a80d9139a1f344dd9397126251743ca8817050a122caa6919a8f9b117424584c509ae16a41f0839729421bea39ac73d0e821c9c89f89f28e2b0acca5e46a98c1a083a33fc141027a0aa40f5800483e716d40f9466387865b9a2f5c64f0c8a12ea2dcd63f0f7a09f49904481825a228a0c2c44903090a16044808b126d061622e828509020acc9dc84530309120613b8269135e268a22ac2b32d950a3e89e883e850b292c22e8453030a28ec124c3f90829073e3f887f30f1a1ef40e7811c845b5b7c22a87f0835b1254a0f41298fe2448c4478128832f0c547d6418f84ee44f48a84129ac0257c49ff40d189225b0a066c2d52d5e1fc43fc807f224620b409384a101620ecc07840ad9f9a143a00cc13f003202b41248ff6815b093c4559036803341644558ffa800b001416184c509ae04f405680190dda59ec0948663019a24ac47e814720410336b3d8005058a0b1c06880cd12a9034626284d700321bb40948663000a0b1c16184cd0d5259ec05682c5027a0344493897711f2051c33b903481a3131426b86ed0cc6063c47a80d11239063e09f8163207904a6b3d8005058a0b1c0cb812912aa249c0c788f48253065cb3d8005058a0b1c09480cd92fe033449141298032065cb3d80ad000a0b1409488f90432051c13591730de1063e0b1813f031e4102094c129032d063e0cb8019015a001416282c7055a134c26687430bd6063a0cbd67b015a0014161813f027a24ac47e8147204a4084368939a832716341ea92a0831f063c10c8192831f063c4a485d121161b4484441938dba06e43f6888d0de104a600c81970009006600282c505860b1c00c8955135625fc066967b1245033609f813d02c6051c8084019800a0b1400c801f0256033416182c7055a133426b819302521aa416d822d050a3acc0d688de850b086436f879d0f46561c44c9357129908b6a6188b2825304ac0c98005058a006400f80cd058600440528129125622cc05c955a825304ac36f8005055a0864094879d1d66239c45395d3050a2322094c00505860ab409495872ba608b20c9c005058a007c008892712f622b40c995d312ce029404489bc83270b0c162895b058e133426b86a9035a25da094c9a72c6a2542056c005058a0b0c16382ad015a04a44a88a7b134e25ec0dc86df04321efc3ce8eb30256239a094c005058a0b0c16382ad0dba04a44aa89ab12fe06e410c87bf0f3a4aec09588ee825304a400282c50022007c0c98927025622b4052960e832704a400282c5027e064c9ff82570256219212bc5c30959064e44c87a31d661b7400282c3032604ac459419391321e8c7598893000a0ab410c9587032504a616d8004815b18fc094873b0022007c00282870dfe124405695d3058a0b0c16382ad045a095c4d5897f144a28fc10c81b926a2024c081878f1b661e3212bc6df051e259c4c88a130372095a147c6df027a0a3c4ad898f03724d4404981030f1e4d547bf428f850a259408180931f010a1610c86df03721e343c7957a845b001416282c712aa249c49e957b0f1e448c75981938256229a094c005058a0b0c16382ad027e04f40948955129a24ac4939245035623d2094c63f03260014143812905b61bf2094c19309ae001416382c3099a1aa416282ad0afe04a453b89a312ee1b7c10c81b90f1a1e3ca2e87cd143e5b0453641298c7e0b1416182c7050e04a437f848f045a19344b380d1132108b63268a3e82530b1c16182c5055a134c266813f0e7e1c5411689ab12fe086413681b920b240dc82a8e53050a07ec12787a3025108b636f81ad1342256ca0081b9045a224a0d6c67704da41620c9c00513520b1c16182c503260a3c0d6864914ed0a3e32489a2835b0b143248977032f06e436e82ad04324dc20c9ca7b14e6269c4bd80d183724fca002c00501a2064c097812b032e03ac26284d70dca198c24084d30022007c052867f011216e4b408dd307ba48340c24197898a135c37286630dce04f45028e2d01d63c0c0a38749136e228a0c9c4c509ae001437280d10cc626a473940d1800a0a3c37284d3098a0b7c3a185b9032e0344a91818f0326) (ReplayFast.packedGroup 6 0x1b7c17482e70fd61afc3c787f1104e224c6c383d308ba55ec51b43d385c60ba41e984110d6e143a1e9c45d08a6112451b883514510f2e22d83d3079622de09688be87970f2c25982b305d20b9c45b84b11dc124c6063890a918b04b44624927859a0bb2491c5cf253d247e31f8414906b0ad441a43d387a6146248cc64d082920d617482e50cea20d49c949138f7a395a28cc2e305ce14642a1490b85ca0b9c8de8126920f04b44784901825a236a47cd6130b9e44c247bd31706f1239e2c5918a91830ba417386dd08ce1fec20e48b79c7e119a3b5c76b1045229e17182e90c8e48949af483785d20b94216c10f085a20dc3d28e3a914b0b34144828b04ce1c3c10a485782a2156c0da4855a15a3dbc0ca90488f9b0704144821d03da456401d80188f630b240b992148f131e24864833121b91e2619e833721791d2e6a8956f1af51b6e4cb86d1a32e150a366c1c1032e52347dc46bf85ce0ba43f446b18592504a34fd2c1022d13569168d4d0ca235da1c5c38b2ced074e13f81d309a917de15f83c50bb238322eec5ad230d16962d586228ad7309c6ee8c3085230a448ae4549859a45c2298c0ed20f5149628f86cb0ad1001600289648a0b001428240a9800a02a2272c00511ed135e0028926899b00144bc422b800a08aa262c00510a911be002869e886b0014292442f800a2292176c005118101d60028074813f001404f429d800a0bb2009c00500250a5e00287b0850b00143c4425b800a13920f9c0050d99073e00286be832f00142ee4191800a1ac20a1c0050bed050600285a4827f00142a4413d800a14c2098c00510ad0296002846e805300142174025800a0a7200fc005052d006600280248023096c37f4005800a04c413a89fa800b0014095813f026204f49cd828500221b44098813f027a27ec50d8233120d004609889df04f227ea002c011003e001400c88b713660a9c03f80a72d2227fc2bf946711cd00661428005027e04c409e939b031a1334262801900521b5c2b54019832e279c0028019050a04fc098813d2736050426b86db014a07b4143814313be073c13c81f32051050e09f8131027a4e6c14281430d96097c3e640a5886a279a00cc197050a04fc098813d2736063426684c5028226cc0f581ef050e18543a5856b13421b2c00c8986800b04c4008801f000a24c405288b701120642451c5d912e51f364e289fa89031244a4e4285935e04c20f9c131027e2832098d67b0261073e32489de830b073c1684131830a1b940cb88a30902240400288a7050a07cc3e682ad058e23e4098890b1232248c48983cf2dd912062408665122512060c281970901061648f8901056606148fe8912923f247c0a0813d000a26cc153807f03da15fca3349b3828204f49568004935f04f409f954e93570acc45049a9a7760b5a4d3c82d2205268e13a8db48b27024c2c9441ba85e106c875833d1ed107ce05081f28e971d2c22e874e934304fc0a19506933b16448c54991a3564f324c7d35d2d69260e44793b71b0d25fe0a88e0e9207150c6a248e389221c0a3f7c6250aee189a386c0f3009a1d52383c21d01f11b2619886c8868f0d1c19246eb8d1a087c130437f8b220dfa32ec4f309e21bea202c0f3049604420f2c2c928aa0704105817f11c61bac0f295e7054a0a9c8d885c30a0a1edc0e684050e0e2d5c5aa870d13d61cb45a98b510786440cab796f52542211c5a68b4b0afe297432e92f48e1b2d649358b5929062d3c160890311fe0364086810704c219b4386889311321ef43d1882d023a046cb00806f00621d543be812d012a0d845a84707880a0b24a2a81c12362170c28287b70fde2e444bf8b9505664e84383497f859251540e0820b02fe238ca6b47ef859251540e0820b02fe238c3db87ef13d609843498b8b025a2e14881897d908e2144ab096b28fdf0b240e091b10b861edc3fc87ef17251fe615991628fdf07043db956f08b22dfa202c405059251540e0820b02fe238c28287b70ff2063c5ca87ef294d1fe615982c928aa0704105817f11c646c40c085050f6e063c13b94690fe21fe4891882d04c2049c351870f235a42841d084a30e0f04b45c34507807e0e5a202c2c928aa0704105817f11c61bac0f295e7054a0a9c28287b716ae59645ac89eb16a64544445882d220604b45a841e583821edc16494550a0a46c42e1820b02fe1bac03f80a111c6152408982a5054e10144f5850703ca297444988470e0e2ddc383836124691c1e164933f0e0d141e5ab8b95023a0ad4adf4405859251540e0820b02fe238c375854902260a94153809d012e028403f91b10a0a1edc4be8405023a1e3c15982c92d5e54a413b8b9529ae2e42202c97d02fe519c202858b0cca04b45b74405aade2dec202850692fb2d4c5ab8b4b0b16519a0b7c16f20311bae16486e90dce46c437581c1041612bc6cc85a722d5238e1648289043a087c2a488e28a0b0b240e0820b02fe1b94155897d0a92044c282497d85561b9416481c12bce4744471497b892e1a4439182cd0e3925de08188dc92cf09dc46f49658e4625f4115c65b045525761648299043e254a0f1c03503c50bbe1db82ee92b7040c52449558e5e298217ec03705f9153e19c854e83e70aac0f9446d8e4a11b2458c1431161254630496168e430b34390494d89225ada44fc4f32ddd))) (q (ReplayFast.packedGroup 6 0x10166dd8b0d080a22dc5874405858a1d0cb02905b05163ab4aab43cd8e7e58121e5c88f27910e566dd8b0c86fb4464586437387465b9a174c2c12d5e23ec08e42e78526523a172c0030c9201348a892ed111603cc07f910f02220474945878a85c71d0c97341678e4a28c2003c07f2d5d00163c78845110204741b984a08007001446586dd00060f3447480070cca0012003c12b13d1000e17184450006001414088ca8007001424f88510ff6000c00381670e460e541be800482cf0b9c0b38a40800f0b9c394812b05d1000e1718423000a0b94465849f115e23141408ecd108e3c1ca1c967106921ef421d811d023638bc00380031d3236b4202819b01b61ddca3c42e9879a23c2171c2e9000a232c14082e305ce116453c88b906fb47f44f042e9800a232c24f88470f7a211441882e305ce0ba4172837d106e10ac336957b148228dc4c98723115e3b34131834923710b8e17183cb000a232c24f828110a21fec1cac395293e270a1e5c0050d660b8c46583cb0e5213121e5c00507960b9445796ab1d991316173839514810b8e00284c505c6272c13b88a885c71314002883711960a0417191fd13110b8e262800511960a0424f88510ff6196c17282e9108a20c4215884b1022527c336800505ca098c22b89b511220b8c1ea8ecd0e4a2762171c2e305ca26d444883410d723a0232dc2e7293e27c2262c00505ce196c41b88cb117213144d6465b8cb60f361e68004898b131446343cd878a0f32262c2c30552001417388cb093e510c14088b9108a211c4ab9439149a1ef405880b9098a04744c0821f00fe0e3c92548c7800a0b9c46588b9025623c245cc48f05c61ca4208841f1d710b9e00282e905ce1b7c97247a5891e029437d4781874a098a24ec3bd0939196e09588d08bb71a4c9f6847308ce499493185df0bb6050c3e4801e88cf087ca38437d9452059eabd81030f2620ac48040058796059c4e882e705d2001453386df0fd60ad4993416782560f2c46a83cb05ce0ba40028a670dbe119c3d29588800b0f2c0b38a5f000a113c4e8400587960014517837d072a2962262c2e905ca20c499f842a872b0ba448c437d87960acc0028a2f02ce297c391957b0f1e1ef489187f3024a48241ca8970800b0f2c0b38a5f06fa29640028a532ba6274448e82ab128a0a1c391865b0512479c3c084c5148e326c4cd869324c656bc4b8961b052d20be8af881384ce1e9e10f82968b2f123c37f86fb051216bc2ce8285099a48ec14b441185521ca437f437d8796059c52f848f0822274415487290dfe195c1be804311f10df61e5816714be1ca415486ff280a13e42bf84c5148e0b8c17396c111ae165c0a18a19128a177c04984cd06fa266c40987df126510461e5816714be09dc2628a4705d20b943d39123106210ac336920912e2104452987250a3510461e594690fee204420847a784ee1342208c41108ae27f2348c09305665aba262c3cb02ce297c24b8691098a1c8c3948a5913a209dc3d391e1291625c23d3c5c30796059c52f84c50e5227443928a5305ca0b9c20e87f10fe646743de957b145e11044fe83bf07551316348849707961c7414382cd12e213141e5816714be1bfc2488a190dfa0f2c0b38a5f0afe164c4a28a3914a60ee43d344c5879613145178691092e1c7416389d12416266c31f8974898b0f2c34884970e3a0a1c463816714be0b8c172848f0dfe466c32f8657098a22e2348c3cb0d46266c3488a59088a28bc10c864d04da040c4178962922b0864136963e9183176c23648238d461c820b3c3cb02ce23044e84395859a0acc1e58213148e043c4cd869328424f1c48a41678dda1b741e582e905ca0b9c4b28a5911de1cbc52387eb10461fa43c791950f3a047471d920900fe266c4b881670d26498c932815b0a3611d42e18945075651741d98a19072a493c1cc49658dba0ba417387eb2cad258e17182e90206105a498c70f0869247e3ce8e3a9217488c20b490788d21c72480c2e305d2104a47cc12b11a9236e392920a91970ba417392e4918b10dc76648b9883e42f245bc76722a122be17182e905ce3ae497248a985d20b9c46f828125c902a624780a8914f178ca6c43cb825e0f2c09688b9079a0f2c22d83c113691e9e15e89308ed702e43d343cd85d20b9417383cd01760a043b5480da7fe0e8cb0046bf8afe01fc8c34519a7622132244d5190ad10f2e22d83cb227e22da208c2e305ca14e41df834087970f2c208812d08a6232a1e5c41107960acc45786b305c60b94173840b025a1afc24488db114e14e41df88f10682146424a8727101a22a4a06448989120ba439e85a9123e1bea1e5c3cb08222312457c12d115d23863118653032d229e1df88a6915f117445748bf807a44e2457c45b140e2384208c3c1082122a62e1919d0755229e17282e711f120d6398832126ee229a28cc931115d104615983cc87a70c2c184800b25f50f3605d890a87970f4c1e5845b141e0f3448343cb8a3220d49cb86ed092a12cca0e812d07960f34457892911510f2e1e5845b117e10448898962906b114c22e845b025a1afc48083cd106924d6336842a9203281c1e688e08a330f2c22d8a0312020f361e68518914f177c01048359416229c4fb46bf91c2232c45388e88d6f0c2c184800b2d31104622d8a0314164e5c49a43d388a6) (q (ReplayFast.packedGroup 6 0x7043ee8d6f1d5a1e3c42289971a5e395c2ee48cf8a2235840148c4d119e219c47d89878a22358401496e119c1233e2fb8d6e90cf14446b080291ace0f6c46782a7130e0b144338e871ad61284423884b0f7a21ac08e957b00fe35248c3857f0c0e14e422b8d0a930f14446b080291ace0f6c4dd8c4c919f14446b080291ace0f6cb738ce08a23144409788ce930313049664965802a48e24a7c57f08d525068b695ba919f1444014913f2ade114c667437985ea0de2434d13f0051144609982cf0a2115aeab082d88a5f156ca2d4511805214bc09985110ad621a45f3943501121e3c3ca879922461e1444688cf22a2357a467c0290e8602ecb0080e51ac6233c1dd8d2890d315ac28887dd2a72358a3eec7330fb915ae28880290ad60f1401488690942211c3de912d286a2602434c743005241ec25088452246117c4349441135d21a63a188cf07dd1e6e399941c8a2300a4288879b1aba57ec6af82a70ebe4544ab788691116351c887811d00fe461c2bf84571a0e0f64ac7479b8a2200a42b583c5005212844239369130d15ae4a780288a2300a428880431aba1cbc6b195392bf51446014856b078a1e6c2508845108e448c44787bd225a50d408e811b0de61bc44a08be917de020404385870b025b5cb00960727fe18ac28880b501e620b63b088388f37128442294432246570c4aa8ba88ad70a9c0ad872f0ebe211c25083db2a7235a2297c9c50a5e25942b5882d1abe00a43248c470f364ad45f3479b854e55cc6b191510f363aca47dc0290e663b62416c029105a5aa4a218b9c905b00a4153957313a2313c47d88811116448c887882d2c02047406e84a093af4d5c60449d1854e55cc01494910bee35b24d6cbeb0cee2ea22b5c0290e8615ac62389ad14aa2f9a4d6c2a70b5a0b7cab982931ac624060f889ad1d6515ae014856b12022e74a2083d708be309a480c90107ae26ea480d2bb0f3a1ef4a1a845f178515ae3a182a70b5a24044d3957305be0a4c0f8807f023a1e3c3de9123111e211c25083d718ee4aec2b549658052305cb548cda924f0f5ca20452f92ca14bc4938c471abe272e8a8879b2411251629d82790d85249e01489272d523122493c02907b6154c4a2452f8052272c49382c1139a14bc1e28e0c939b311ca878d5c939700a4397804301a60f1405d94b11fb127260d095f892cb00a44b28cda938b00a44e28c471a520af4a5d49c580521b6cb548c32938734c4696867719012706a5f8542937b022c0448bd093771dc495d4927924e358a4dbc3db299d218e1dd80bb1325209637491d08e1b218c412400380061c324dac003223526ce0019480856f000c15b4009800600223b1c0030ec51d560018754904b000c4124839800620e225dc0030975214e00188528ec3000c3b0475b80061d6a4d7d58917dd26b6489879c934f0a9c17149a1817624824cdc6510ddd264e8a69600931316b4934498797d638746b24981a2a22faa4bcc3db07a234aa4b8c97107b62fa24b8cbef173a17c45f44965982e0dd466e48679ace35bc1ed886692c71d7c423495782e649fa4a2cd6506ea312a493cc4f06ea35a2480c5ad240d23ee8a88c4a848b06e412248f985821b7c75980b903724de4336954291e354a442247878f0e20fa3e6c1f30f990bb615582ec91d3174c0639209237625a246ac3b711a30d7c90480c70bb24dea467c2c70bc6146c93182df0d1e1a2c1458141291a3b42465c7f32dbd231615a9117280122e60e094d90f6e170c058896883eb18a40fa91548ecf0ad4a7a43918ece4d7a1b9c3c30b9e5a2a014c39115ae0acc01488b905560dcc462892711422ac2462c133072300a41b9839111732c4445c8b0b025e2b5c15988c5161a49bc01482b3039a233c0938125018203142f59338918b0dcc0d68ab1057a04bc56b926f06e606b49048ab0917300a458881cd119e22e456b82b3118a2c349379101024e013488188c7818217ac42348c591722b5c15987f9156200a41b985e3279602c4a1c48b98ff22ac401488af854e21e63af88789153013441bc0bf0bd51fe692892e88bd71ef489685ea8fbb0b348d2478b857a0f0c063943a872b46441b0402980522b5c1598395161a0b5c3f987bd0cc62c2cabd845315fd0e560148ad706e626ac55881ad026500a61ca8a9b06e61ca40148b0d2b5e1f74558402980522c2cb60883d15e50e5654d8b11072a2b5c15996cb161a0dcc4d58ab1035a47f4585439595362c441ca8b111dfa2bcc1b9873302da2ac40d685e30a362c2c974878b05722b1434986a10d362c3c0a086490c3e227c846416d8dba0af4904879d224605b4ac3478ba2464824558812701622d1a1cacb0d072a1c2641f865b934e222a1b9cb1306e60b8455845eb8006046c08e8e3301e600c49824405ac061e321bec2c10dbe448c44795c10f190dce58982c1119e0dcc585840515ae0b5c3f887f32246223c3de96072c021c24385957b009a144457f85eb16220df4160888f0e16170c9cb873d1536593c57985a9295a24341f0861d050e0a2c3d28523288d17ae00182d70fe61ef48ab918b023a046c2ba806f290217aa202c373072b04bc585437396260b041ca8ad705ae1fc4891888f2c020dcc385439596261014588842b0729131613c931a88570aa41e644058582101456b96db22ae1fe411a83732965) (ReplayFast.packedGroup 6 0x299e24b82db054e06d40d981510316290c0be895914cd288e8d38a7485ef098c13081a926c90786a8f80eb80fe029e17b84d8803b005407582db14ee132446b8a230a3e1474291895909863f0c0d58749014e0784456801d0445288e16d82a72a5e06d491e80a703c20074add48d7a37229d22fbca2311ae55bc2fb4a79a2aa1d2253bd1b7143529d650d8a738a4206ca50dc1b3143606aa538c1b3035613dc9494a19a30e28640f64a6794ce10f24e4c4bf02b92156b46904e8dd31ba42d08d98833321544e48f490332410a537c43b119929b602a81b291f707041539391230d16de23f847c85470b140e082a7230e29ac15185b68d0b07bc0f585a1053225c212bc2bf04ae3832257c2c5054e492c40588fb22da45ac34284ae91f70b140e095b72496005c47d4a6b83e213f40f540cf904a1682006c1c1019e48e400681eb03e24e3c27e85b70aee504a23ec47d08120a92533c4070812512400f4a6187b60f4461b4a5f95ba2af448a8ad494b72ae45838a59ab1655ea20dc55b2549012620d8f69218a15a4290804894a70f3c2f84a518d7a092c3614a4d892e5072525c5ef129129268878e5694871c3c5214a4785e60e5a521c94908dd29061af83b7075928fe13896ae947b1a8c1314a3b892e1c8c9f64a37883e42fa411c497104528d691c8a2f8146136a514d57b19b1289e1f7830b1eca434c19890c0944b55ec6ad4a23aaf63562510c7370c51287e21d81ee943b55ec6594a1b89ee15a250cc03b247d284eabd8b0493af48ac4eb4a0f8b565ae22b5c79d22461fc42b54a0d8a8633fa505ccd92ade33da504ca091611275e4eb8b04941355bc5934a0795ca55bc5764a0596122c0c2f88aae94072aac57785f115d127fe13489da89b7136c04d801893fb0f0c1db8af691571b9c0e088aa93f7186c81d49f7951229fc4748a82815f12f426084bf044602ba343d0c1208a3d3434390908f133ebc7b380db1fad133e267878924e9133e26484cf24e901ee2bd807a93e7497c679865119a927c61ed83d1198d27be1708aae86ef0d7c1bb49e9856a21149f4885093cf2b0456183952799278e1db8af093af194459145b3876e599a2d0c5b30b42007a26dc4db003127264e48854939b18640f849c3856a0afc6024789844651221f8c78907e126f67b48fd901b63ec226dc4db24f926de8dc932d22e125c6203863c92d716ac8ac493f843a22b2490cccb279a3302478d44d18e517de2fb8c5e91af17dc6204867a74e502426148338bc620ca431c7dd089e023241dc8630fba023441d88d7091e044431482a900524b9c36d8c811a5a245469046d18da2128a431c1110fba20ec51c808d0b5618a424c82a905be0a4caaf8fb8907700a424c81110fba18a44318e8c82231f7404680290e821ca439f873b022220ec5f380891aba2f9c4338d5f1ac624fc1fe8b810a76051c13c905120263b747c748679abe325c13686ab192e586482c483b82221f7404680290e761cfc394883b0586219c1ed8be91ad250d43c7952911f23122433d44109422fbc4788970907720ec162886717d235a464c96092869219e1ed944110ce5b5c5f7483b92e250d44db878e82231f74046873b0e521d0401482db0222070441d8d631abe3ab48ee878f192e150ca9895831a5120ee0e0873b0e7e1ca43a082a9107624842da91552b0653643db95b90d8a58cc03a492190c6128442288470f7a54a42a18d30907720ec2da915900fe0bdc25083db1ad235948ee8c989077218c25088450da2223c4e18d871a61044604687dd0e761cfc3948741005224fc4de82431076211442391230f7a248495d80b5016625ac6279607023603cc08880ff13bd26f649f89b7108a20ee41d84a0936f448c44792bb1896275c6274979850a146a49fc9cd1ac5248695d9601189d218e4db89791ab920ee1e283c71ab90236099845b011912560b99534811b04cc3ee8495272e00a4046807f10760acc88880bb26462f0a41dcbb5196a02ec99a408d8fba04cc24a808d08ba122c39e85a90df652b4229944b272e0a1c14483e100520e641cb836506c64a2409880cf265e098441d8863011202ec7be48638176219c4908fce907720ec66f408d93c600a43ee8133092a4e5c4de886305660234888893e90c7330c4318ce293c700a43ee8133092a4e5c4de80ab035a23ce05d88f2927f218c5e8408d9a622fbc04683bb299516e613b85b928691256014913f092924861348ba890d3170c4b944958052337424a80d519c5125666e849502661f7401487270c522ed41e39266907731ac48a8cce892b21a424a4109855604223e4c17f22bd125609987dd0052337466187c9017624fc67184950e4e50342e189208f93305c66e88e919851b3639b82ab0b5628e4aba86530d9911b62f1846d283a11a428d868f0d1619040a187c88ce755d412d464184b65afa028c7bd00a10fee07e8763097619041fd8673107510be3919575085e547414b868f2d7d278608889dfa4da00224ecc5d324b527462d8859f003d25a62e98968938b36e42f182cd0ac61cac721871b0d1607ca4d6d5290f1d265e671968718d5261e16493e491f745b411148cf9ad24dbc64c4867935a2fba12cc2590c7257aa3eec8670a221f740148d6128862fb23eec7dd10cf04bc288886919c11f7628880291ac2219c4c388cf058a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1eb41499683029e07c491f8015236e095c4ca8aae87232c945848915159d067e006819e861b17ccade42f7a3aa003400e873f033f05f45048a5b11d627ba0c3c9e7159905f68ea801d014f0a9cab9401d888a003400e8687030e11340538629093e21144239123111e44b40be840728021bc45928647161100760c391d5058e0074477800d09b627dc314819e830f00340c387f90d0d061e8ea801d001a23bc3948187033e112c2b8903a833f2a2c54683911509062e0cf9024830f0a9c24b88670eda14a40c382f70bda002c4e4417da4122ad207cc5d116790076225801c814f27f4053401d803a003424c89612665029e343830d0be2235457b401d81a6112c00e91d5093203e40be82a7058605ec053818b0d2e216c23d418b91ae028c0a781b5262a1a12053c2c3014d05f607c801d093205f40c586d70a464c5453c418b82fa03e400e800d093206d40c58855098625841fa907515922ad45908b1d0bb209b485344c38e924554aa38445263d062e8d3849907ea00344b084c3088629ba0bed1d505b603e48d3801d11de125c0c58a6702fa15a41f1856e880f2c7ca008b2681f3475416d8499003a06ac0d9815101f21b9c2648555080e1d22373c1b30dae286a261cae90f162aaa07cc497036623bc07c401d8896007217bc0eb0bd9007600e86e902f64754006849907ee2df437391b9098621f417b844d0ad10bde8ea82a7003a0b0c00684f105ee1a1c33693250619130e26181b490fb0a9c16188ef0d4615a427882f68dd300740d581b302a2112c29282628d0f2ad4207cdbb15750c3659088e915f907868c78db103d90076225800d13fa12641f9840f0dce469c8ea84990d0e0784186892b02a200740f7430d861a4f1446646e795d22b8c4748aaa8d0f469c00691d511de1b5c0da8a030987463c466440fa3aa06cc0d581510a4a463c0a7800d13fa12641f984230dce288c50d8a710986280c2228a052896289c4e9840f0d0e430a373c6d70365182eb0a896511f500368ea800d02b6034c0068ed689b7482c4338199243a553a21ec5ad275903ae0e2925881670b0c4124027816a02cc3b04017a3361bf4247944a801b00348ea8027002e03ac2ee421d8382490c11182f908fe0a9200bc49923aa1134013800d002e0704153821d094a015491c918714d6215452184c2843b12648ea844d004e00340e082a7087a1d2442a915503da14048b6821c887b009c24c91d5089a003400b8209058a070415384970e1e0be423f826308f90be621e844b136d005e16281c1054e492c40585290dd202bc2ee85ad0146026c0f6817502ba130400b822182fe1b9c17c82a4802f56dc43b80170446490c4ac82a482eb07042b981750442065a057d24b015e1d248b5916d080f455410ec4450ccd02be405924b058a0a9c057817f1c02087c10e8a2f071d02be15382c52496202c26d8529015e168420388770c29136e0e0937509b502be925880b0a521ba416281c1054e461c0f680a309b656dc43b815d002e185423f80ae89b707042b98175052e088611084da801b475401382c50382113415384990f9a182c41286a510fa27344e881f30e921a8cb19800c90fb0f1430591d50946211c01387cd054e070492582c5104a244c1c74615892e1c3c21e460ba3aa0a9c01382c5143227344fd873f0c16185430c84a500aa2594b0a88fb10fa112c0e083c51b62470c46684a1108e1ef43af8a0c93f747540138a19139a02c44fd87cd058a070422682a709321d24456896507e60f14b0a91d303d6289611184c922da129402a8dcb089607046d891c3119a128c42294391d5a0ae463f4a19a3aa009c9258a190c1603ac8c34a19804e475492589fb0f9a0b140e0844d054e12643a488ad22da088c531838e93f7475401387cd03820a9c3998729115627ec4e6896523a629ac9a0822293f7475439480270f9a0a9c39981c1058a11f424c924b054601dc31b844509251a960c086a4939b07041538a189297082413148558b5a252a3e6c001009e1de62bf94a28dcf087c0c087cc8c6f1b9c3bc45f7857250ea2b7c4f12c79060e23492848073125c3b640278896009c22691d5054e126416d856f07660fbc1fa85ad0e661cfc30d885513f600e40c1807f0c6d060e0f88299088a128c423912d0f7a211444781830bee09843368d8722a2289242ac9bb10a915be8ea8027089a27343998a4b078a15bc8274a4bad5221561788b368adf215453a90710a4615bc27b901903363cd24e6c027089a15c41e2904f20e229d453b83c523aa413c013844d0ae241c453a8729149627345c686bb2d9d29de4e689bb0d725b5c59b4a7583423cd2525c9cd0a721e2c59849cd93762cd2013c0d3004d1a96352826288f71d242da94ef07ea11ea42dc0a70e9245542da94ef11ae1a9452580a488d70fbca8f4027888a009a0f0c00b029e29dc0da8523035503e6a8c8a1a814f125c3b686a311ae053ca7796f12529009e225885b03c20ecc8ea844d054e29d4399873f0b5a186c309885729de06cc4a4830f0b82128c4228847111e1ef489680a70bee01fc23589cd053203e426d817d004e18f433689bb1b0e45446314a7583c212641fa485b8896216c0f048d784c629d4130447b8e92455424885b522720e4c87f847b08ea235c21e869d0d4a007c98a8151036929d610e817909b5) (q (ReplayFast.packedGroup 6 0x23a41dc8bab173e5b7c13882cd00be1fc43fa96af04ae1c742e1919d0ed20244042810b020a19b41d5875b10120c7c3604a2786f62fca239c27f08e5196632c8bf10566593a32cc72304fe2fcc32c8a0d888a28345ee465984fe1c8c239cbf317ce27dc13f8be711d22e7c1dc891904ee11cc5ee45c78b96171c4da447388e61a84af2447397ce115c1f68bc506424722203d3ed0d26498c23984690bce1794203801f0cb2586c37d4a2584ee44da15bc6512af6459cad641bd8dba086407d8645046a193c3df8251037a0ada511c9f90fe61ef4abd84431aa128666298c3d141b09dc503d57b22960b62502c75b0eea51e2501cc0b045a314a4fecca313de2fda4fdcd79045a328a4fbcbf3045a2eaa4f7d65528b9279e0498bb693a70a14970491987f224624e4c1031a991f1e09c813b0f19077eabd8d46804751743de87f303be35c467280231705077ea2e87950f8e163c13f81df16a127162e784b6931f19244c749798b2212da4b5c95b27324d424acc5d1096d0de61af83b506f11a3e2f1851b0d1e3b424a5c9b307fd21c643893568f6b4d441fc87b481c7038ca344947a37e13424a0c3b5116924fe2bf93b492570ad4b578091010a143c46e87f12246223c42dd50b10b5235e0a38f8a8a4f149c190489d935a5172441c2771b6920861af83b5104121f6abd8275258121de92595db2c2a23ea1e6c2a70799219e049957d28b9151e15882690432151c44141918e4a064242ed58b28b90dee2c7809328ba4d1c1bd485bac0e58046c380f3018619dc4f0483b85563ee4381452790ba149a405c1c1059224fa293c5272372083a401c64904f2415a299c53b1ce10c7e2998539063d1b663248277277119765308aac863312f42ef84cc862f0c5c18c882c89b7565c60944cf918228c451c957508fe11a440143a5862a31920c8c8c10bc650744bc84690b46197430f415da4ca136c14240eb8ac6189431387ef0b46064436c8653074a06ca007c9a71472194c3668a3108e211a415585ab0dca0574abf862729c255b4075851d0526003c267420583da081438147ad891e15fc37a87ad275d200e32987190bbe007a26dc50109e6136a3e6c72b0bc6271499894868f5b0bcc2104323a8ba2a620a9c153052d0a0e1db832283b3051c0ec828304711de60c084a48edb5a1c33a8c708e0f189431085ab0e991ba660e959719e9074e15a932727e20df40e986f28dcf482c41187528d4b332c5d88709198d0b968a888812246581c17296008adf0fbc312427f8b1e593c13f856e8d334784a92820e89ff13ec27f96d08d2f156415040af806a02ba342c2870ebd19ce1668497281a179426b871d0d32179c0e082ab13a225fcaaa409d8e4a293204bc47b0a0a027404b80cb0e0e006231ac58f1bfd182e28280e908f517c624b879a8bb719249a145a5879e0f4455a456fa8ba024cad041dd8b221b74a2e80930f1e1e54a5c878d0f8e07722b0c3c907a22a522aac80310711496399920a89db465c1b044db83de03bc31344c987920f3c68c44c38dc20022260d20918c105f605d817c892b0f144b04493878a27f223fc7230ce511f6164849484571c8c115447b855625aa236c72308d9119e006883a880f1a3423343918e4a176a17ec1c10f6d0be627682fc85ef03643e642a38dba18d212bc2b3260d088627c889c843b34041ea8d3e84130aac2d58702833f33f41ea8d3a830f0edc1de8cb083070f0c1db8cc682eb51745df415d8e6e169203bc3e90ac101ae9c09596803b2bdc57e85d1155900368ea82a7003a0b1416f91d5003a0b140e0800d054e01dc39981870bba16b404d8d9903da576c307806b015e202c91c8a6d2076251a057c1c1044101ae2ee81c1058a576c307861301460a9c2d681ed1b321d0c03591d3041206cc0ae803f0982060c10e406b8c1e184c2ee80a3054e07042d681ed1b321cfc162880b02ea00fc0578877054a0d6c222806b140d061e8ea801d00ee1cfc39982c503820034153819f030e209435281f3230e01fc2228a091d5a1e3c08e4187a3aa007403b800d0e661d0c16281c1088a21b41c840afabfe56da03bd1d5003a0704153849900ee061c22680af23a6095c3a488552b0615cca10807514da112c2924257892e1db4351894a830f00748ea80770d4a0b140e082a70932061c0cf8825089a1d244e89187139a07b4aed87b700763a9a0c3c00d23aa007403b82c5054e125c3b686a31c0227f4a10821f0942182c1c78913108d01de00e91d5093201dc0c3844d058a0704153874910aa02bc372918723a6576c12b916d08f2087212bc2c503820a9c8c38d991282576a0c3c07723aa007416281c1001a0a9c24c83f313fa11343a4818701622734b0a91d312ca579c0f58a251159061e16282a72496202c8b5916d0da60e3ca51825680ef4754477801d058a070424c8077015e061c23f95e722f6576c02b8614830f47548e98497003a0b140e082a708fa22ac7ef82f880ef47543948445001a27f48ea801d058a070415384990926061c15c943b0162492c151807705ee1de400042f788fa18da12bc2c503820a9c8c38d9914c656ea0cfc0010ef2579a00ec445003905f60638aba81d7189c311854d2bfa03ac2f9401d801a05f48ea82a705ee00740cf844d05be0a4cab682a725ce0e4451c931f0b56005c31491a5061a) (ReplayFast.packedGroup 6 0x49c1278c831c7634a422284bbaaf6348a127c0b1080e34d40b48b6f0a7609ec10d86c30afe18fc37d93e724c908ee0d18011198a34cc5e9841d0fea1da43fb886b0f761fcc3de87f122460acc3918d350476320c13884bb16de14ec0938125043604740ea824e82cb09c43fb87bb0fe61f5c0a38219034a1d7411c8165136626d225dca1701b206340938125018a03040828f2f063e023c08e427f922a1114691423b8e4634d420e87f50ed21fdc43587bb0fe2448c15981fb16de14ec09380b1043615fc3918d3504f621f40a38d23034a123c0b088a50f661b0a10dc53b271a0e8c30041fb859a255a0d1c011198a04ee4d58c34804726cc25d89b5043608ea008c011004604ec6748ce50297162c4e24023802204ec672814b004607ec67281a318da544ca84402384fe2d446728ce70a76008c0d18c6d04e619dc6c3889505d31da43604023976e279c011427f99ca09fc17483abaa5a4f22174c47f18da339ca898cdb122a1114668427f99ca07ee1bd8bb6829704ec67288e9183104ee008813b029644645c182b52c9e2fc40fd827f193a544c1d5427f84ea251a0fdcd7105d209ec4a38c9c83475414282414b81b244645278c5117060ad436f82d72aca1fc43f987f7023a046c891888f0f7602140489607024e4ffc6c380f3009a000c2eb85d503f207ec3b087730f7e18bc41c814b04ea06940d1853700c904ee008882504fe11fc09d8c9d05d209a40eb83ab889a3572174d1151ae104ee13f813b08fe0ba4134892285d3584cb108892827711fc2e79497253d04e609c813b14ae26643df88ca84ff0ad413f8bf1012604743c79123024e02c40b482e9193909fe36f827f06be584c1dc85cf2242224c44b926b01621ef43f49195023a0eac03f842501e2289c5f34825831a004406c882510ca31442ec835f116a0ed422f970090cb1b7c462835f2c260ee42e78893112e49ac3f491950756109473648258e0a17bc3a8882505c23142412c6df104a25b41af96130b9e4484449926b1ee6031406087bd0fd2047407a8091140920962e8908a85cf0a6417341e38e46078a405d1bb02411be69a7864d24991b4e66d8659a69e4e644ad44078e46101a23fc1732b7211fc17e453189aa505a0a9c6932c6648a40b995b9035611f435880c902a60062242d5c504ee2e1205bc2b3016d11fe06580c91f86006215bc2b723064d3a102c2ab0409093e12786c0885f1a8450d42b782060ada1c7c34100960c7e3ad9140856f1934432401180220c7c6748ce519d623a41bd83b918322edc15b8c6d0572162c71988811112448c43581270162468c9e542b799ca33a41bd8bb7056e33447198881110e46743b488b916a2116467395c50c9214ec361431f80220c7c2178d75135631441c78c9d1ae611fc134956f1466352c2218d5c88ff063c6b8438f9ae60acc36c8d710d260e3c13a9421170510be15988e9085e11fc4738d7a88ff11fc242853104d23284299d56f275114c615982d50fe21fcc89187bd225a55ec7198d4f1942110ca714485859a07041598753292e0b543f887f3224644b40938e33016235dc650820b045a05846b084970e3a19b4129447f88fe0acc1c7827503ca02c4093879d0f4255848ca8484871f1a4c16682b305aa5abc3f8807f22461bac1308127051202c41c793ca88ff0acc23f82d6890b22e45c3447f87720acc3f887f30fee448c8ce912d10d6049c45c8e3301622e1c6bb8533279510be15988e718a90c7e8f2831f17e23bf46b9431f85660dec8c58bf4802300446728ceb11d20dec60c8bb710120aac636807b19ce1c8c48e942719a2596c66d407b922a09547638cd0802300446ba82b311d20dec62b8bf700f602dc65182691466288c6b140b78556070428280b101d2032c06480b7024e07ac405912300321fc40a793c7171101ee6ba837b17ee0aac4748c5703820ee415987511af201ec65189fb04e25b7c6b196af0fe601fc3eb881522b207ac2bf8145275e0bcc48a95011aa218fc247919e80f714c42824011863e004403d87230212352cabd878f224648246288809284e3274b2d8d5c80f735c403d8809292e327415982d5045a10263f98d5d0f7a55ec2228d4a80f735c41598c512412448c3f8949e80230c7c008872300f6078e166842f08d2503438e85e508fd01ee03d844d0e4604244748c471816596c61e407b8e4655d415593ed0d26498c234919923361b4c1314011863e01ec32c8809292e070416682b305561b94b5782d900fe1fc48ac81eb14d6579c89181e3024e02c44a98639120e004203dc2b3063e0aac372865903822024a4b96af00fe4564af38a6b0df2167c4558825092e11bc204848523c201ec0788a2788960fb2412c3b906be070416682b305565abc16c825700fe1fc43f987f522b2579c5359123233a1ef440a87691156049c08d80b12796254c2e1863b07561eb40ef89c9045a10a49c48c8c9013070416682ab0a0a03a406580b722b229ac41289d1052e06042a4424f849e069232cc8e918a609dc47482b32d5e0b6403f87f12246049c0588a1901e2115c1f6431f8cb20c7c5f8945d0f1e448c9048c5108e635c4a1384072a4d11ce1598882863f196418f8809284e11ca404c37b11d22e7a239c27f17ce23a45cf840719362eaa18fc659144e09fc23989430846482c24b82b306be))) (q (ReplayFast.packedGroup 6 0x205c14382d1123a1fccabc878082bb0acc894862f02ba09c432c415d888a1e0415982d70fe61ef408d80fd02021fd43b487f710d60304412815d2b5e031412b8821166614ec10d86c10b0a162433d824d07f507fe01b8a3b05660b5c3f887cb0072170c3518445143206e48a481fe842b1f4492d41398b2e2294381894d22be4b8414b4037806e0b3c0088139102e004ca4b413985660b3c00882d10fe21fcc89187bd2af61efc009881d024e031406081390fc6115c2b890508273004c06c818d0566394c7f08f2f027203ec07f831e806f0b3c008875d002600dc05281d883bf0a1435840a59b0a0a2405241d9859e1212052c173284206cc0d584f70f4d00de15982d125ee0acc3ae82d10fe2448c09387f50ed21fdc43588110f761fcc3de81d901620a2c3db8289059e004400982cb014a00dc0ef8b810fc6086c0a381a50afe058472488a504ce1a843d240a585161edc144801305962e14abd81471a9a1f8c0d28161114a099c10a85970d421794052403781620a2416780110596124401b853b028e1b0c0d2863f02c22294133871f0df500de08380b105161edc026801301b2244448c80c116f21f8c361863f08ae165c2b88b61114a0efc18a91a906820d0c7f48037063d076615982d10fe2448c09380b105660b443fa87690fee21ac3dd87f30fae1f143de87f122460b3c008875d0026090c2488773104e180452281df17021f8c0ec8147034e049c07f80fb008e518406089de904f12443b9801305962e14abd81471a9a25343f181a502c220bc3d3c49112622434142460189221dcc00982cb12321c0c300853b028e1b0c0d2863f02c2238c8af82670b5e1e9a300cb790fc61b0c31f845711c62d842bf86008fc7115c02c470389221a84498871f121a1c0c31f80a50d8614ec5bc477382e648a4498820e8ebb0b3c0088773059612443ae82770c5d1dce16582cf002212443b9875d8d261f043ae477385660b443f987bd2af61fc489187730f02049c09281070fc603fc41280c108ae209c2b8805920a1209e0268820904b56bc4b64013859a1c8c775882500260a244138297121a007a413c7230ca6479a412c4c70bce19020ecc1d922864fda410c0d9031a0c7c797481d9a9a32341168d46902f56bcad247bfa2461dcc71d86588f6755ec6a64781ab5e30f23b9d5af188d1d7616587230d26536c37592630f02466a38fc59d0b5e0a12348d11918ad1966ad78c0a8c5f56bc6294601877e181a186c2cf06d200420aed48b18150426a458c4680ef068c00885ab02ba1cdc0848077099e08e4226830c8a6f17641af894086fb25d4abd958b18150c3636f830d2af61e3c891835f2412508c623430d987a340c4108d468473315c52c8d5082bb068c008815d292e08e451c863f1462123c2d5830d06f911ce65189751aa10df664f89751a990c361868c3d122a302a186ca59191a48243ce87bd0fae04749cf950084730574a4b81a304720042102c7d70f7e06dc10242398e4a3b0c15585ab2d5e51a403f87f10fe607bc0f887bd0fae05140db957b04721b7c1be8139181624ac64f423999463544a80848f0c7e08220aec011034608e40ae424f850a1964280936082bb28c42478a390b560aac00b82b302ba093c1868d51088721f45c4415d9462123c51c931f0b560572186d31f0c7e215c333863324ca354418681032af6344c3c982f51056106211cc01103460aac2d58239049f093c13b82e118a5093e15996af28d201fc3f882e703e108e63928c571af2075e13b948a8347093c0d180110b4608e45d5846d17ee51fc0eb42398022068c12785a30472024c08e878f0f26448c4159607088609a422c8c8d0206113464b845f07f25b7429b444388da51fc6da423988da2fdc651821904d227f4239945d1ac64f5c3c98443028a1f646a881030471168e12780110346168c5d58bf30c0244545fb4601813a09545f345a3a92e1a4229bcc79021e341a012c8c10a3650742348024849f00440d1824f08b2064429b8bf717ba1b7cabd878f06be508ca014537875e064444e84738566268c5c443af8ac6516a127c0110346093c1bcc6df05660de44a18bf3226a529c13b82570fe22374b579123111e0d7c07f80fb02060214b008d870fd6013433784c286f30acc239945d13461e3c5c281d1a2460742127c1911af211cc5fb41a38022068c1278c57173e0ad4b274371856a2e7c1b88c530e6e116461e809326a21e5440b89a3166603ac1f4837918510dc615a8883173d075e13481d705a22f9c3f984430f7a210213fc1471681093e00881a312520b845fb422b86be1b7c08183f928461fa43c78827103a4d3c1d783710825068e12781a3173e302c76182690432024ca2e89a30f1e1e4c59991230fb238ec6238445187a0adc0818c53047205149eb41a3849e068c5d5822b17ce111452c8bdc84571c7c12a965b0cda2fcc1158bdc8347093c76181b91b6a219c0a281a2849f2304392920b07220c6411d824f10ba311c629896b1879093e5f98be712322f7211dc8c10e4a1e9405285a313a6050a0d1d33d27ae525a008c011027634dc66282b322ae19243288d3508b2348a09dc011198a34cc09d91191a7104ee00881a3198a04ec40481e3190634d4116827f1a51068e0088cc5056634cc20e87f10fe61fdc3fa91230f7a21ac3b481a30476) (q (ReplayFast.packedGroup 6 0x8dc24781f703a2339c6298d7906f234d42d483e502be0764094817f273a027a0e8c1f7013a123c00882b7183207442d483e502be08f41098dbf2c8d08f624786fb0c46197c32b819684272d441f285a9091e4e7404f80cb02fe4e6c307820e83a308f415b81f718320274662809303a22d44ae2830d16a219ac99d8f9708ae084a186d30b16a107460e8945c856f08f40fb8011013a123c13b82b70b520c341f282770a1e02b494f87f10cda170c891939d2c02027c058800b02ae1f242ce8b32861b00441f285a9091e143c3f88983273a05e404f42b78022027411b85a3088a0c6a11ec1f70022027411b848f19d6315c1fd82b304ee0b242d483e502be2e240a382d10fe21fcc89187c5024e02c49ce809f02fe03c4105807f2999057e1f281732b72516c0d5809f0ab6002c0af41f78022027411b81f7114635e20fbc011013a08dc45181f6842714fc65b41f783ae33aa04ec12b0139064610c86f8813b0644a4b809d03ee339c6688ceb18da193408182190cee08f4a7587d483ef02740c8949703ee35e44e488dc83ef07dc0ffd4a7222a1fccabc8c8c83ef328c48a8d50813b0644a4b80110e4a07dc04e8ce719a230646368a4d0432084c66d409d83ee00443928191013a327c6a68c53149a596c6af409d802207fc04e830d181507fe00888c10e4a07fc2d483e501a223d4a2582870b2e01fc15b8c8d04aa351a15bc2b71232325a0ffc5a3081107de0c89497002206e40fb8ce719a231b432681030572086411e86f90faa1f6c03f89e70f1a20646628465082e16a41f28a4683ef525ca45419183ee004424285a90322134c6738cd1183233ac0ff957b16a207460e8878e89a70acc269860118a6272408d878f0f7a07443f981d905a11806269827707ca143c50c929f0fe21fcc2e1912303a21ef431096012af64cec5bc859d87465af2269cd791aa2315c13b864d03fe3a745c482171b09064639281912416314c61e8919188d1216008848507f60dc42698ce719a23314326935102061e4c3ec882b27ee24145a89271196d134e2d18d3509a6348a242c0110e4a0644905848482630e5c098826083ef07dc17082bd19d635e46a882772ad107de0fb80110e4a2304905848507ca034443495710999165e9e0839702621c72242c40900ee339c66889e70da5102669a8d23123234a2200cc6d0b46320a1b8c01118320dc461a43fb99d6168c69c43ab8b520f9404f430d98a6245461e423b8e6e12442d483e51dd6238437d42378e4a230418c823a82bb2e7c5968bdd056221f204fc09f02b900de5f9913517cd004601b80110256339210dc2bf2815052629d8279029102962008636802300dc008812b176d01ee1ef8396802301ec052812b006e004400983ab19d5077e34a95e480f70294095803719ce077c03d8c6c83bf077c01b8b512b8a339c29d8147029107fe32681032af6460c9fb41df802200dc0ef8ceb1b0a0a64ada912083bf05cc0d581b309ee59d40ff82971c92077a052c12b01490526828933b2025041e1ef80f0814b00dcad78c18806f00dc0838c9d014a35d4a898d5d043609c40a4421b806e02940838c9d1aea544c6ae95f50fe2223c6c38677029311346b84107806e0c346998107014a35d40a4827504ee2e0c6b8965d28b612441678d850f620a242f4859d0e6905260a48d7105920b6494f87f10fe6170ca4789830f7a24343758289030255ec00f894d1a95052689a8409294d02960838037061a34cc0528c9d04d20b640098d710fe2448c71d8d5d088a24546a540a5806e0c3469981070566004c6b8827705a21fc43f987f722461ef43dd81272af602c46a580a5170652bc3f181a502c2086c0a4816582ca165c2ce85af0cae0a5c26641498e261c448af4107806e31441589327006e49446284037806e041c5d583fb061a2f4c0a48bf72a262f9c2e7929f04e211345f941499756004c5f989f72dbe2f9c09cc7f30f7a11144204107806e041c88c8bf6820f00dc1868bd307f6004c5f982b304ee0b543f987bd2af62f743f89123024e030406280b10fea1da43fb87bb04ae250c06c8a0d014a2f9c59687e3020e1b0c31f813902c206940a482370eaa4c0c34f43fb806e099e4d58b9e849b0efc487421b859a086c14488a504ce1c7c0b2421b859a25343d3881323c1084e4ad876f1f5507fe2d7871f27de11f414b86b082cb39242cb87a50cbe179c266415d872e0e641838365003100de88c816502ba00dc159821b1946084c0ff421b856609a416887f30f7a55ecb2241ff83fe59120b2c15d006e0acc167801102ca084e058912882cb44640b241ff856621f40b48b8882cb07fc16482b3059e0b5c3f987f70fea1ef43dd87692af635440b48b8904ea11643a887e302c907fe6b18c9b194505962488d7917121b0c0a3863f034a1bfc0b092c882bb00dcad78690806f00dc167801102ba07fc4bd82b3059e525c16887f12246111409382b3059e525c16887f30f7a1ecc15982d10fe2448c3f98125018203143fb886b140e3234516879101fe04145bc853b043616140b24105820a20820ffc2b305ae1fc489181270566482c351897b016211140b481d905ae1fdc43587bb0fe61f5c3de957b16f235340a380b1059a14ec10d81a50afe058413388a5042e57a447140fd81fa27820aec037056607fc0ae87230426) (ReplayFast.packedGroup 6 0x18ec111428f823a1bcc03f894e84b74bbc310424f8eda265a120c67d159d08f633a8683159508ee05085ad2d2622ca11ccd310cfa322a116c1c324f908ae22b8a36843719d44274213a86a2ffa102d4431741080e15889a883ff1a3432a41d189b2206c48d41a387ca02842d68507116506462de901c830b1ccc2f1886e82d71cac2f1862482bb0a841064131856621f2094c89f24aa13e430f40eba7de4cec30f40c3a0324fbc40f40b7856648143f887f32246049c454812480e300c407d822f0f1a01c404a877d0eaa214c3ab816b0b9a030c10040978dba0b5c3f984a90fe2448c1478125024e01de060804d0bd5004626a90b0800f025c00880770b560f9405082ab26fe070c0db91592d82288400380f10162525405694972966339c9f98c6c815b0a4c2a540778256004404b80b70d9a283c003844d00ee30646628cd119b6031c0754077816e004404b86cd141e01dc05640b78022025c2d580070dbe02dc23d807f0c16525c094848f0262339c6368677057608640c88d868263001c15a96ae8253004405b80970c16525c23d807f06ce0514098800703fe353464f82192c4d02de0948007058202dc60c8cc506be031c2ec9367076a1a0205bc0b703b201dca458c34825304a4668818500fe4d3c3c7912302b90616008812919a2040c673864d016e2d44ae280970b5607bc0a282410fb6443c0c24129800e0ad405b80770252348a0c8c205112502de05b800702ba1e743de8185045a074205bc0110322001c0ae879d0f461ef444c818529ce02da0aec0072c02068c0ae40b784c64e7405b41d1800e361c44c87a3034656a460c41a380ee482461a41918022025c2d582ab03e2004404b8857038a064409f8007030a0b9c3c74191803e1c5c1014185830a01dc25d413f891e195c10440b782f204fa04bc011012e006c05b4185aaf6334204bc12b012d04ee247883a812f001c3828011069604ea003c0110dda001c04b81912342133c0c24191800e06420c2c097000e004437691a10c5202da04bc00700220aac04b818511ea5b046754185812e001c0c88011055616d405091590c521ca460c8ce5119206dcac64097812e001c05b8185032304ac6754185802216ac1558725147228c4234848f0256042403f813199ce31b46689497032104260f781f10a020a4c35740b7825604ea04bc011000e04ac6758ce7027608dc46085ab0e4a334451c8a31241649941278cda800f025c00882ab000e02dc05085b522aa18a48fc91590c7e1c8c1be8d50816f0b3c008813b0e6e1b342678130800f025c0038011055602842da9159016e327c629810184d2522a05bc011055602842da915906d20acc0e680d903ae25b46058a0304e25b7c08482570fe21fcc89187bd024e03042228c3d023a046c080800380064c0a003c09705660b3c008813b016e35e469c8ca300ee09c4003847a816f0b3c09d80110e4a28e4518863f08d2123ca0e8077190625d46914097812e004415581850b6a18a48fc8723016e08e20c2c2cf002204ec3668391026301dc69c4097812e00446bc880905662284629409780220aac35981a3012e02842da91550c5206149bf83e505320a4c0e295410261061616780110ea2202401c84450309025e16780110276025c10988db1a71068e35980110556068c05085b503a223d48ac81d718ad074600886290d660b3c3a8880922aa18fc0eb8c510566028413b94690fe21fd48918769024e1b0c0588539020e30a20d1c2cf0276068c0e88213859e01da0e8c60b0021068e69c823708110616a25931f0bd905760638c18813b0094296820e806f0b846754011802200dc0958737013a2edc0c285a907ca5b1411d957f02b90616095809d176e068c5e9409d806e116404e40eb8bb208aa04ec011006e1cdc095809d0dbe061424885a907ca08ec37d863f01d6270cabf933d03a231b460c8b51043206e40a387e483a304ac4e186df03a2302c4ba8c3c83a3151c646887d168103ae01b81850922004439b85a90df618fca568287051208ec1f2809d0dbe04ac075948303a2334460c8b5119b6040c16081b9028e0fe4109811f00fe0e641ae87d30435084e12087d50f96086a0e8c2b5114630f443e8b32830b00dc095818519a233149a881030f2620ac095845f196e113417a841307f2336a0c2c1d1013a1b7c09581a30566320c691826904320614b1341d1813a1b7c09581d119a2331401b812b089a1ed466d41d1802200dc04e812b03460ad46918a5906e20ebc094c87d16dd027600880370e6e04ac04e84910b521bec31f8129027211cc675413989221cdc2d486fb0ca652b41438eeb1182096cab5801e8253004401b809d07ca1cdc095839101d6354467582b3088502760088037025602742368391025233446628c1918da031c9a8878f22460484a8441298256068c056cd2314b230d204ec12b19d6068c69c403782560274056801107ca2fcc5db812917ee529c09c803682531c9406881f70c7e2f744ba89191756482c5f340ad976e168c5e9409d82560274056812918da339c12a8ec6815b04a4a4b809d015a327c51984451abd02b604e812900220744a4b8213015a08b622291ea84270f940fb8ca3045a4e120fbc5a90e4a230447a87a5050e177c38d851f0c39074620085a31a6a09543bf415f891e0eaa094c011013a)))) (q (q (ReplayFast.packedGroup 6 0x51746634009874a002424f88470f7a1994082806517625bd45de81a72cfe0adc2228bb5093e211c3de811d010a046c07d80ff079e24bc4248769109621ac06c867113661214594831f03f63cea242c53b04f21b0436186790b8e26d42c185fe856f111415b41a792f6101c15b4065893e2114891840b1b16172c63384451986362c24f88452246211c896883f199616bc66487bd023603ec4dc811d0106023c42587bb01b2060c338875b0eea181c195848500ca2d2c0a3853b04f2069a303c6711b16332424f88470f7a046c07d89b9023a020c047884b102232c409b853900bb0c5402e45cb9c76111466145af92f6101c6618e3b18cd0e96004849f108e44b43de8665020a0e945dc811d010616146778589a2a211646764585893e211c3de811b08ae32e41de89d506d221243b4884b102221143ef8459088a33b466e8933062a19c463789b302ca20140fd8b5304f214fc36182f906810e96004849f10921da44258811108e44b43de8665020a0e9408e807f08422ef428ad15108b22eea210c457175e0f0c24682cd08b211145dd8655176a14e40b28315068207ec1798b2904f253a4361866d0c7e360c97084210b5e0a5c72f43a58012127c423912d0cca041441f8023034b06942228ce0834b127c42387bd023644b441f802301f6279408e8457197a0f0c041808f06d2212c408840b01b20c54338845919e604dc29c805d831a0c7c1a14023893e211c3de811b023a115c1e18083109621ac3dd87d708b211140d28cb5138e337c29c83a518d605940fd8b4f028e4e3413c81a70c0a16242c2805d0b96008a1d2c49f108e1ef408d80fb023a020c04788490ed2212c43582b90d9e09b4a1d804d14a21b044d987610c96190c33d85c7107216142ff41a5893e211c3de811b01f6116408e84570106023c1b4840b01b20e940b281fb026f127c42387bd023603ec08e8083011e21243b4884b10d620443dd86070ce204dc4d88b490eb6051c29d82790eea01940d34137862a14e41a083430dc2051c13c8515026e0692370c8ff063d181e65d89dd16aa0c5429e860706820d0c2c4805d05fe26cc40243a5893e21148918e3b10921da4425886b10221eec6388c65074a261429c83410686145418f8671818a0434a1b4009893e211c3de8665020a102c00486711b7605d2338c105081619943388009893e211c3de8845224627545dc8cf1023a046c07f80fb05824e8442796072c02020c0268009074e514c213862d0dc119c63388dbb177d19c61b4849f108e1ef4205811b023a00c422c8dbb08ae19c42228ce28ce30f0c67a849f10921da4425886b10221eec42287df1266155465f89ed19ea14e418a83410a2a05a45ac45559b7631d2242c7b702e6516c0e49675090914560a3938d04f218148c081a50b0a1b0428a82ff0ce215523b7c3d52dcd1d764be849c8eaf0d844068ccc8e6b482460b4721943a014465c471f8ad64822389c9f9061a1fc2381c5e302d61cac23784f10c8119fe159867e820b041437cc665093e211c3de8107820e55ec5d94107a8ba046c0818cc0813b27ac145809c820b04141f28703093d0416332849f108a211c89187bd2af604149048c14820b199437c849f108e1ef4abd912d1766334c41f8cd702360474041807f00260f0c0838cd5059a00c44df849f10921da4425886b108e1ef424c8a1d08c214e424b8713169a05a4634826d0d9e042c082471384f21814a6286c08df31be4332849f108a211c3de8a290e23223c891880c8df31be41f2870b89461c0e42386fb8f7a36ba061cbb3169a051c06146f98946211c3de96e7145255ec30046d3ac660b240ed80188b472a4c2d18ade8da32a941e88bda8d5f2a943688bda8d47300c2a98c008d3f2bf45908d8b1549176e1af85da8c6b304c60d80930c691a4615d8ddd0e16173c66e457d854215f2340c45f15c9197618a8a408cb333842a58c728cab2e8c2a58bb48ca71caca0e42b797722e8c5d882b7176918ee5df8bb901aa2a4a31bc8f119e502762f18725013a5afa186c9e909420acc186462f9afe2e3c1388169195118066dd8cd28bdb36ec59245cd954a36ec54f446f8bc61cac31143978bc633241f28e49278218841cb872109ea0a14237967c8b4b33dc6dd8cee8b471c2456d459d8e12334a2abc6df063515361788bfc8a970ae4b39452d888a1f72109c2131645133e0d484ce86470c8c578417582ea3332287cbad28862b2a283c75f0f390c6e24f884522460b049d0884f2c02581c213831a838f0f6c1ea8aec823303144634099a88a046203ec1c701920d9404c807c8a03413479981a120d10e1e545853915110e0e1c183870c39134e87a90dd085240320c5d08103163cea267c20f0416147415044bba01610a486b44858aae157c00f4473852e08320bbc1770aae06ca236c35d277d119605089888887163425b4417a4120ef43b844138c4618942a681408813127465e440185c233621fdc5f30a3a189a1d5c58d12b10e6605081ee87230af4b389439093e013405f8847225a20fc2f540fd8566127cb2f88df2ce2211c06280c104e21ef407e811c86fb169432e43798572127cb389439108e042c1b8c7bd0bd601bc08e434b874e1faa18dc3a725c90c36891888f024e0e8c9ff40fd823600c407e42b7879e0ada173cdbb18410ade08786ce8447) (q (ReplayFast.packedGroup 6 0x1ab408f8b05029a2c0c0af96c1116e2c1a0afc3230f7a211c4f184a0829b362c5788dbb1612053458282a909221ca4272802904aa4b9c561411f8d5a0344001811f288611340a68b030e862c1c3ee845f15ca127c20b8315108e2abcab08527214105363848b06823f510c001873b05521ab4068814d16065b04b7b80ab15e22abc049811e829b1a046c58af11b762c240098417155d04e6b60873f09fe0c2208fcdd91f4e06e415e811e820f11343ee40d18256000a056d17f093d027ea948880813b0f2417a928f102a20a44964023a2461fc44fc4009850e4f72001c0090b2e000c011866f108e0d8466488b71995008e22c809c8007027c2cb8009013a008c00180b1088a08dc32a9439093e0ae4423967918cd027e2cb8009000602c4b378174813b1be4004c4990266165c0118003013a03442e5809f0b2e008c04e83690826115c004849f108a211c89187bd225a0474379915100fe15fc1cb40098046027c20980030b2e02740688cf313ca2ef405883e5019603642048cbd287250dc42383bd05721ef4639811d0236208c018808301e633848e28671062a00247ac82791409027e00185970162027c0329438813f000c2cb8023013a03441f280b1019659bc2468cf708ae0e9405684a1273a211c9c5809e81a30f9405884572d8a07dc068815f0196190a068d39d2cde02b61d285f718e902762cb8023000602c405680d1013a2ecc66b816d182903462cb8003016259bc505802308260326064956f116e3352064c6ad19ad02b605880ad01a20194093879d0f7a28a4170805c815b0f94b3780ad01871ab466c40ad8bc619ea04ed57b2ade1e3c3718c1e80cb0b0415e8c208047165c00180b10046060ca1d84a1239a0a044228847233a1ef4083809d28ba331c03286a4813b2ec41af8a41088a1fa42128bb480cb165c01180030162060ca1d84a1108e1ef4083840b102a211489182c102ea0af433c80d90c6a51742d784451986115c30340238b2e000c058849900460194b0a85a324ae510c1e284d9125e2ee45de91cd2542211c028857f0b02161c3de912d015a053408e811b0de211141ae8087010203cc322808d062e46ba032c0230b2e01945dc8cef2ade167409c859700ca2ee40118cef2ade16742508847225a1622032c0230b2e014405683c3094201944238bbd225a1452032c59700460144056809d2dca0694032405180a255ea056ccd70b3a2eca011d1d5013a165c00180b100462ee405683bd19721ab422b8cd2815b50ec25082bd108e306c3de811d2af6020c2c28cd280470f0c04e8597000602c4a1d84a1055a0ae415e88470f7a047403f802308ae01741ef957b18d2030c0b9945b2cea02b42af847280bb55ec60a4023800602c4a1d85970942211c3de811d00fe21243b4884b10220af404e8023172e55ec2108bb28047165c06c809d01921164011805c8193000c058943b0b2e128442387bd023a01fc15e82b9013a55ec60a8c69002603b40618173085e508204ec5970192027209cc3bd0271027604e863a8193165c00180b1019233c41608105287655ec1de8cd30273115c65c40c98786165c00180b1093250ec25082c105720af44238c7518421ef406480cb14524e7422c845700321d441838445016250ec1608cbf057a308406591c501da121a068c3e503ee04e40684597800602c489540d187ca16a439288c111ea0344143944b01d2165a33dc5a90e4a188a209c72b07ca178c28d868b082519e633c8a9317622ee4253c4a70a8519e633c89f1288119e65698d8b15b5000e24c80030265130e4be8360820b1e3c3de8711251d0276a218ae11b762b6a001c6650986000c082809d1761041624f8845108e448c3de920928ba304a04ec283172d023e6658283183d000e261808f0cca000c082809d08b219e4423866f8f7a44b4337967f22a22ef233cc4a106c20ecc6658cc922a203c4524888a8cdf1ef4896945d2cfe454466545cb88b2115c2c185cb1822272c65d45cb882e0ef42a98c1c8b07307c20b8cbc89870414001808f08b20f9422b81f70cca130c38583bd09db22dc65d44c3997a0ef438540f5843209b49d5408f8b061994082840b02ea1b7c16085cb011e24bc5d88bbb06c20edc1af821b108a211ca1d88070fd6448c3de80c5018219bcb03811b01ea252a047c2c10dbe13b4250943b100e38344228847018a03041d391230f8e1ef4a299607023a18b421380f5011e130a276c3b30e221e3c6d7417582ea13b46664643888a190a325c2e11821190e2e382c1093e2114891888f0e6a4e4c37445cb88b204122e3cc21082e32fa2c1c665000604141f284590e16115c1d282c1077a32ec10d83cf888a32d21d2c3bd197d0ade61182e11a01069e0c78c2e826f0acc46f849f04ee21144be91232412317a004c315077a4262001c6650012000c09b8c1b0506331a09bc0030012199409b8bb111d22e5a09bcd8b2b5e304a05fc41719710196ad78c1e80070da4004866501b2127c4229123000601949048c1a8007127c42387bd125e2e5c08e811b057a00c4a1c9671017e000a032c1050012199406c845708b2017624f884522460da4205805d088a1cd202ec78b00ca127c42387bd023603ec1e1811d010600c4425881112be304429c867100ba04da032c78b18390026332849f108e1ef41d280091772) (ReplayFast.packedGroup 6 0x1284422884710a2448c44787bd0ff6047408d807f03e206dc03586e905660b54113878d0dbe1302035c4a110a21fec03585410b8d01ae25088470f7a21443fd94a700d6190c02e41c7a94e18da0dfc4db1999069615585ab11821c940b386fd0c46189c23484f30bbe159400f8fb90c660a4c38e41938aca06bc22b8310827716ac09d409d8792126c17a809d108e56c420688f6830b0f2424d82f506ed05d6405824c82bf13dc26741578e0a093a0a6c2c92821050e211876c81ef132410e40d187ca08ea012c725004901961598064815b131c18c406d839a01b2054c0f70445012604d822c804f0aacab6400380da000c06880a90286009c36d839522a2117c550402780da009c05680d10152000c0a180490942211c3de912d0a861bc432484591541050e36d8aa2815301b40568003004e11645ec88b717ad01262b08a9707ae2f02001c02708ae034400182a9004e123c0a687292336104432b82c7015a12641f780490286177c38d851f0c490126056849901a20fbc001802701560aa4247814d0e52466c05484790822197c16384e52ba61b9403684950b7607a424f8fb10aee15e41908845083e3fb47b490ed0e360a9486b919d2156012401882590752144c5e08bc7208e25a443a414d80060aa403680ad01a2057c0a6873f05e20b84b028a90829b057c160943d0b9902b6013845701d602b4013806d179622dc22c8bc881d7000cb6080ad01a2009c246806d01d60534272872900522fa43c5943d173a0ae40b28ba8829b17341e2814d094221148918441135d05361788bcc81d7000c01380ad00da127c42291231c7603ac394814d2576115c5d281651731053605680d1004e01b422b8a9481d701b40138003015a0344ae9849f108a223c0a696b508ae2f32056c0d1004e02b4075852c829b2a841788c0081d7000cb6080d100da05d4075854d153d03ae6dd806d004e02b42228bee815b127c423912d0f7a2114418919d224605340688027091a000c03680eb02ae02b40c2811d0de61bc403f857f0c7e360c6df81930e6627d20c9c3bd0aa62fe20c2caa317f64aec05d83150e660814988851b02b3118c49a4157893e212c4088847225a1ef4422919d065612642fa83d507ea055c950811d0afe01fc334881e82af0cac24c85f507ea0f541098157154503ae24f8845111e05340688027091a000c03696c102ea05640754175804e000c154894d01a25b041de832b09320fd40a6848d08221ca420f804882b30ef4195849907ea127c4258811108e1ef4422919d1b762a946008157823a02ec18a853900fe4c442368340823f4dac17240eb97f25ad45fe40ad893e211444780ad0dba0c6c1de86a2815b2ffcb5a8c0280db009c22b802700060344036814d28862bac075811f116e02b208fc73f2d82123ca028ae30afe5162075cae91b162b8c6dd8aef023e03ac056411f891a139439480290f16152c5558165157d03ae4b096e4815b510c576406d81a2009c001892700da1bb40a680ad023e22dc07583bd082e128455b8185108a17c40b991230fba38ec28740eb8e662a2c0a38417156e17c42f185270fba03ac18a9032823f22dc3768927164a155c29640ad8326249c041c8b7163901b649380d1004e000c036814d010606fc59180ad164e105c55c85f1030a1f740b9854b1599020e0a6806d124e0344013800301062c8c546853f04f2127c42487690d8219b40568b270e66146c20b8ab8815b0b0410d852c81070534036892701a2000c01382a90e7e5b0424793df0dfe02ac31f8083107a127c541811f1091020e545910511ad01b649380d1093205340368b1f11ca2c8c6c581c70a722bec25080ad108e212c07f80fb1d262044435807f0106055c0c6817482af249c068814d00da2c8c58f80270ae22a340ab940680db249c06880270006123c0ac80a908221ca403689610cbe069480c90ab046202b20acc0d102b2249c0fb80ad093e03fc42288472246223c3de811d0106088446c8b2126ae216c56483fd1569088606881f7093e211c3de811d010601fc425886b1022056405680fb01fe0634493849907aa14e46dd869f11da05d60ba82f3230a42fa0bac38f06890566013848f00060aa449380d10ae24f7c0ba8159015201b44b0901921d6051c1c341598ae20344493815883ef249c2f68b1c82eb249c394815982ea05645448dbb151d05d658e8175151506fe00180d1004e1264154873f2d82123c37f94050cae050c2a881b3044215ba0d2cdbf009105660a3853f204d055e24c8dbf27de055c3358159268a002c25e8d83088a0c9c5be83f7119905d629e9176829b1164013411f8ed20532013c11f0d5a034454c802702ea2f8c0df81a517c906fe1e284d9287a26ec42382b9173644b45d3915127b22f820d2c6ad023e03441788a9882eb009c08f86ad01a22a6400196c10db62f3a013c11f0d5a034454c849917be0f6c0138be309425bd49508847179e15fc5f1912d22a22f843de811d0cd201fca58881e804f047c3568bdf00060aa4356811f01a22a641ed837509422e6c42288470f7a046c08e80fb01fe02040ba8be1004e52d45f24027911e448c00186ad023e2e6c16280d1153224ec36f82c12c024ffc9ab80270b8a2e9c0df840482eb0aa439d960482db0f44a1f415f8da21aba0a6c2792cd1047ea21800301a2))) (q (ReplayFast.packedGroup 6 0x136032821b2872031c6104033887a068a018c2ab07d2115cad381a3263e512c2b285f30e0d00960018031009a02140128d1b0066345488188470ebe0a9c4be8cba8067021401880251a36000c0268033038204ac4f58cbb01620acc048d319226d0096001804d0062021401982cd03820aac40488c918f6009417782b90d9e50ec0488d08810b00c404280c10256042465c8cbd0cb64542084c2b301ef09dc06640c1806600c402680850006070440488c905de128442887fb0256380c16c872118ca152c1e740858062000c0268033038204ac4f580b10006009404284ed197902161598a24809b00c40268085185a1e2c68a408582560134018808503ae1e2c65c4085985630449dd8540809b00c4095804d0cca32ea026c0310256013404282bd12ce22dc65e4085834e3042026c033000600c4155872502ce52b424786ad184a0a0c67c40318256013403680d9010a03dc01880c101fa33b44ee8cf318e20f5488186cf023250ea060c0c107aa1284428897d0ff627e465540c18eba35f2018c04d01ee03f404280030062070424c88c901820fb424f943b108e02c437d40f7810a000c0188033009a1264404847f0ea6482c293857109321d4c08483d50942067c5aa8cdf0a7a03da0cfc8510ff60acc4be93c7172104266768d7d12fa127a042c003006200cc02681c113d602c404280fd077a50ea07ec2b9056631c2042c003038227ac05888a71046068c24f88452246467409382b319be1974664404d825600cc018804d093202143a9849f10a21fec4248769108e44b4166800322a21504677853901fa31cc32c826d092e505436040fd88fe482c2b8852719c203de18a90dc810b00cc018804d0109024605886730b6e4f2c10591b90c29021600182ab038223240f0849907da0ef4404849f10a21fec425886b108e20543eb87bd059a1ab408e807f2bce45640f588ad0afe0514054854100d614e42ff85c3279615244db91db119901ae6638c6f19a64f8424787ad2c6d013624f8847225a21148ce9123000607044f580250162597c09382b922a207044f580b118e6229c41181a319c219746654025855616ac3928017004900c609580310cca105c60e4031837e013433280d9077a105c24f88470f7a046c07d811d006201fc424876910962044422919d2246000c60d895f00ba14e42228735062a19c41a0834305e601ac60985b522aa462431f835d128a0eb4037831e80d703ec01888490ed2212c43580851366121418f404d806606fc00182ab0b561c940b38a3908d2123c1f18108806704ac0018091006601ac24c8751009a32fc68e82b301ee11fc066827118fd03de68c8d1d0ae24ff45b4404d80d600cc0268cbb06e63452026c06b09321d440198dbb000632e415a804c812304ac019806b012232fc61882031a31013610d8a011972047c0268d170c5233ea019c12b01ee01ac0198cf50ede35fa019c06b09321d4407b8003006601b406c819f07aa14e42518847109221443de87690ff603f40e396df0d9e29444f6863f03d20de467b41e985561bfc2478a28838f150463a40fd80d600cc00180f7033e0f5425188510ff6211c89688450a7212643a880fd038d067e678965f056602c446f827b0c5d03de095803300d603dc0cf800319da127442289e9237e329207bc03300d603dc0cfc3d509360f2c42240fd8382232423f819e81ef000c24f8845111e51348df96b5133e31bc64c80fd088a323a019c12b006603dc03580d90cca30846788cf713da0e42019c0f700d607a40fb8c1d006633b20fbc3bd2dcd07a624f88510ff6211c89694a722a233bc0198c1e81ef01ac24c8751000618a404880f703d25b9c67a41e980d6000c24c87510c52024407b82ab0946212c428886b0ff610746788ccd2ca615fc8cd848f0185067e1f6857121d503061e4819e8123127c42288470f7a0194b389439111e361c9ff86df0d5a047408d87c7006203ec060406b825601ac04881f703d2081465d8d1b043a1c4c63d421d800611fc8df81a3000a33f2102c205289a31f4b668c64840b000c8df92e883ef01ac001809108f6182c03f80c5197e347463f82b3147d0316082811c812304ac03580c5012207a665f8d1f031e3472048c499018a1d340358003012216b405083e501a207dc1b191ce818b01ac0628cbf1862031cb2f40c580d6000c2d582ab01220f9406881e925f102468bc864b056e013446a8c2c809b445410d86df04ee529cb5788dd04ae44dc3f88085012203ec02692a90f8e277a035c12b000601ac24f88470f7a081406242138006070475691bf050e1d7c679830d1955031642887fb108e44b442281c7018a33d44be8d80818b1ef408d80fb023a00c4abd888f22461b7c160960127fe581c6c387c701830e9c06280c10fd61d8c213862d07fd071e8a881c70a8233da0e3c003237e071a102ce5708f507de1f285ad03ed07a620f95a680d7000c24c806b0b5a02841f280d10256473c1b181e90e9a07de1fd96e883d3000c03580a107ca03c42d680d1239e0d9406b92f905564a24ad3406b80d604ac0df81e907921284422884710a2223c3fd86e905660b54ab08d8111aa317a0dfc49f108e214489687fb22a215042c1406b800616ac095806b037e07a661c82e11a8506fe24f884510a2223c3fd8541037d01ae00182ab0792) (q (ReplayFast.packedGroup 6 0x149c1fa8c7d0ad2046629c921a8213030400180c9054e3a5c16380f70b86179c38781050212042e3af8caa82130f6c45b915316890416b1981db146a033e0e082a7230e579c06740fd80060a9c0608e9708ce0b1c24f8845108e212c89187bd10d638ec06881fb01ee170c07e875f164503f645b83c3151a14ec08e86bf0bfd03de0e0887681d7000c2338083054e03ac2e1887901761ab40e88d5508ae345a041c083163d03ae0e084672496576c058961511f653640759661194903ae45b854b194d034656588b71599033623380028183030439480c9858e469400140c58e5218a407540c38a862dd2060c00301821fe40618517004a00343ee86db11d622dc15380bf058e126461c8c5918820f6c25092a1108a211c2bf91230f7a38ec08e8457181a01fc85f830503e20a640e2828504c1030e47588b7004a2adc22c8aae818302fc0608c5b004a2ae41ed89951886034c62d802515720f6c25088470f7a047403f849908ae0fd4a8f40c18f16009405f96a9163d02fe0538002815b148c13140a9862a405a050c07f0bb9003eaa4800e813b09045924099964a0954567407d87e60fd42d0830280e7507423a84690a361a6c2f180ad0282166430f839b09ea1332028c2cd0a36178c484948d0d160504aa4805080d724242be864080bb0a24b584051a7b205ac38181c90ac61a3a026c14319ea19f463a403387ca16b4abf81a28063448c4478405024e07e49ff40258256009422f800300ba070402888c9004a013403e80330cca01b406c806b0942211c3de912d013200c404e8a5d0ebe1bc421d828903ce18fc1478e49014226542508847225a1bc43de811b0dba21144df8c69045e0ae4367810b0f1a50ec03985ea81431a4c369863d02aa073a04cc5a50132282a035c3c300d502660e084a109ba1a1442340518cca01440c184a1108e44b4019800300ba009404c81e3013a248471980308133199402881830942211c3de803314521994028818309422114447800300ba00948df80f7089a1a42028c02508be009402e80030d9a1f3401981c10cca061c250884700a21d7c14384dd141501463328187004a017400186cd0f9a00cc0e08cd719ee332c65e86df09ba0a1c0284085aade305202ec02508be00cc04c86650006034402e84a1078602fc042405d908a211c89187bd00b90266012845f013102764ca8cd6813319940c384a1108a211c89187bd00660176904805c811f3114ab78c62810b0ef41e18c2a80d70ef465c405186be000c0c29165013901362d680a107ca068c23f934d0ac6096c078403388b20092018ccef1322334a012c12b006202140358003004a00cc035803121fa00c4042806b2dce332467696f519e500ce05083df08ae03c4058804d0066014466a40338786599a018c12b000600c40e0803313d602c4042965f011d00ce0428025000612643a68033010a01ac04c80fd015202140358031199233cc67a800506c2084c42340a9819a09a464384c319550266042806b000600c40e08025059211fc22b8099015233ccab78cd481530acc13a80cc81332e4c0548b72810b04ac0018031038223240358025010a026487e84a1108e21443de87fb08ae55ec64889f919a90266042800300620704464806b10120b2428290fd01621374b338cf4810b000c018806b004a12641f4847b06ce182c04280c101fa01fc24c80c30e0e170c9d0809902063562061c5652c3901ae095806a81530edc26e406b821201ac047c02508ae0322035c0310006023c01280850382232408481830942212c4358847102a1f5c3de88450fbe202416682ab0d5a047403f95e703d6456445581450afe085c054806b01860ae413693e1287602c49e5820b0b860584ae785fe8187115c634408f8d5a042404780c30c02030c018800308f601fc06240f78aaa31ba060c1c107d20d9c09f813b02a215940cb870680bf017c2f284d6809b35f422b956f1aa500c60958031009a030407b8105009a00940018203018e1c7c90482832cce35f43ce8d3b07661ef42da957b25f20c046a940f780620304026802500060fa40d280f719e60a0cab78cc908ca335207bc02507d2000c0d281368183013460e80c10cc63162060c04d004a000c1f481a518be25f4ab783611882119461c4031809a030401880f7020b1e2c67640f785c2080c6bf40318182013401280030932041467a80f70e3e00c46c0410585c2030207bc2831a85030602680250006318460e8dbb020a19fc62c811d18820fa403f846501e230e405885b2810b0fa40d2404d82560304012804d010a1ab404781d70f16334a060c12b004a013404286ad011e30543318c3e811f115c01240858d5a000c09583e9034a042404282bd01821194047915101af22044459123221e370409340c19396335a042c00302121ab40608465183e021460940c1982a063c6214085872a4542026c12b00ca02144b3804d18421e2c678404d810a0194026896709321d440018065018218a40c18e0d0bb20b9c60d404d80ca259c026408582561264042874d00ca009400180f7006601340608c2105063332060c2e112be047c60f408580ca03dc356808508023052042c49900060094018848f0412021403f811d0f1e1ef4891888f108e1d5c25040858b560aac1f481f103de03c40e180d7292a002c02b819325f9) (ReplayFast.packedGroup 6 0x15fc06b86f281f3000c15a91350db2358200dc10307f24f34440888b0fd6443c00d934e81eb000c0968006819b000c5fa93cd17b903261c691e88023000c2e08010818b037c7dd40c380060764673827916a1027600195768133000c6748ce718da4dac675408f800614c201bc003006e3062042c0bb01e9020e16493d32c660a6410f92bd0e0101a6a6c81730836065a028c72b00a101962f182cd02e61ac4b3a820d0d4214bc1504053800631b412a8ce6804b0cac034401f8dba0864ad58120803b08f404e40058006001200dc65106d60db4485899a801b174c05e83c713b225a4301820122a618142e483b10f72137c2ca8053070a4afa002c27f1755000e012801b001a007400280030382127c422801f2c1a021424f8845111e007c6ee884700ca22dcab0818908b231c2032c085093e2114447801f1bba21443fd8c73294e1164655401f810a127c42291230006020c032801f1c7632ba032c49f10a21fec03288b708b2020c65689f919e901960418cf713f232ba00fc8af000900768ea80050592003400181c1054e127c42387bd0ebe047403f886d000a461c164815b010612645938903019e077c42a400d801a03f400d800d003e00140018085011e127c36d8845108e223c3de8ddd023a01fc23d801d190a0194062408f810a127c4228851111e1fec6ee95991579007e002800d0036000c15581c1093e211c3de811d00fe007c0028003093e211c3de811d00fe11ec42280830932023c22c8750811f000c00281c105560b2424786ff2336195c4e88181288d003600d808f000a020c0018085093e211c42887bd0ff6047403f800d2ba6461c2da80990a86152c645400d800a047403f847b0106007400689f91916150c567408f800a006c00182ab0382127c42387bd023a01fc047801fa30e056caf38a6b0b3e02cc00f8181094a3bec131408f800a000c24f88470f7a047403f847b10a21fec422919d01060074006808f0a8634fc1ed969508b2350a047c00d000600140418afd164222e450a8a8e8037006c2ab80848037006c041808f0d5a127c505897d1ab5023e002808300060a9c356849f12c6356a00dc0c3019a006c0428171000a1ab424f8845108e223c3de8ddd023a31a403f808f0005006e042842301860014041849900060324314849f108e1ef408e807f08f6006c3a840cd827e5b8407c80850a96033207cc0c3010a00140418423093e211c3de8a2901930aa40418003038211448aa85b528963ee44bf92b308fa199a061c0c9093e21443fd9599010a032424f88470f7a21144478ddd01f2030c07ec0050006070424f960d1089030e06280c281f3032424f88452a520012064c0c9027d033604186ad1929032624f88470f7a020c35685431a4d023e2da9186810b000c012846680cb0ad4265401d810612640fa400d810600945708083004a5a14666816d02390016012801d001a001403282f10106318c45b80c880cb5aa4002c00308ce007400280830932019455c8abb116e544c55b8085154d019600682e108ae0192042c9a702650196041841715dd00760068005010a0334032801d122e000a032ca0f000500760418065003a023cb70821b1839023e04196e118410216001800d000a245c50782e1057a5aa40418ae112ce2c9200ecabb156e44d4554400d800a003407c80fd011e1ab462196e1010a000c1608467054e544c00e82e3180d023e041808e81fb5aa407cc00d01f22abcab78ab881f300341708083141100360028499001a01b6b608132803b086c07e400d801a001404184990006119c00e96a901f20b0410d806d01fb1ab462040f981061ab4622401d800a00743568aae803b000c233800d0106126409f801d00db1cdc0078132803b0af410d80fc800b0074178800480631ef408d84a9136500160188083003a31740368c45000a318c0418c5d07b6154c064c45918c1001600280310106007462e806d188a0f6c24c84a1108e1ef400185b501924552036c3db132900c6b54801d803a2ad4041840e803b0b84041878b1641001600296a9003a1b6c06a8c36803b020c61d84a718b9001607c8005156a5bd4556400581f2042c0068029010601b40028af7003a230ca00926b112659bc0868836800b003401480f9057a042408595130dba294c56482c300620012085c08315fa5bd459041098cca042207cc0830d0e042c09b813b0cca0424ae9814301f21ab45814143aba604fe04186ad161104ee0418b25163a294c57c410b801a00a4041810b15760df447e413781062c9c58f8a5315f5042e15e800d0052020c10d817d287104260418ae115b62b4c5298aa881fb511450940d181623932064c11d00fe08aa062c54318cd020e012808323a900360068002818755ec56a40c18ea6482a041c025010502fe16380cf0bce1de2041c0bf0932020c39480c509263a32041c0c9018202fc00182a708ce3a5c24f8845108e212c891886b010603441ed87bd0182000c153875f023a150c03f8d41230e152c2bf8c89271a4b9c0fd80c281a3000c1538e9708ce38ec06880fd25cd020e24f884701061ef43af85431a7903aea6c81730539032616380bf0182000c1538e9701d6032423380fd07b6128c42288471096448c4358e3b021236e42b981fb0216000c23384a3108a448c71d800d093222dc3568c9308ae))))) (q (q (q (ReplayFast.packedGroup 6 0x9dc001847f00ca0e443a680d707190e4613b8202871f022c884438d84ee05c21c3c22f1dfa084a1c2c0070ea50df627a84fb0c4d0de66f5877728c109ce156827304450dde3a9831f00210dd6190889114e50dce4d5830c86e31164133436da41206fa0ecc2571c760ab2001c00303b10dae001896e800f000c00343678006279a14ac00305290d9600184d486c7000c3a5405980060162021c00300850d86001933c86bb000c916434b8006567a1a1c00323c90c8e001947e863f000ca4b431d80064a1a18dc00311a50c660018ac6862f000c559431180062e7a186c00318a90c1e001896c860b000c527430380062c52180c0031ae50bf60018a5685e3000c6bb42ef800634da173c00315b10b960018d3485c7000c57a42d58006302a165c00319050ade0018c78855b000c63642a58006327a150c00319410a760018ca2851f000c58042838006348a140c003191909fe0018cd084fb000c61e427b80063532133c0031a9d097e0018d5084b7000c5f34259800634a212bc00319b509460018d5c849f000c6b042418006358a11ec003139d08ee0018ce8845f000c662422d800632da115c00319c9088e0018ce68443000c54e421d80062eaa10dc00317e9085e0018bd28427000c5db420980062fc2102c00317b9080e0018bf28403000c48841f980062cca0fbc003165907d60018b4083df000c5a841eb80062e1a0f4c0031711079e0018b7883cb000c5b741df80062e0a0eec003150d076e0018b6083af000c5c241d180062c5a0e7c003163107260018c34838f000c62341c3800631420dfc0031831069e0018c52834b000c69941a38006352a0cfc0031939064e0018d708313000c6884187800633aa0c2c0031ae9060e0018d3882fb000c6bd4171800635e20b6c003163505ae0018c5682d3000c5fb41678006344a0aac0031a1d054e0018ae68287000c614413b80062f12075c0e901d64f8c2b940e982e603a4a6c813b026e0a24929413f8b8225c209dc0e929b204ec0cb821f1b0904ee2d392aa81d30bf44b280e905f904de0e090a522b104c6001812d19d1042e27b946e8213286c2b840fd850e4bca07cc00323ad038e001964081a3000c5b78b87170658e4543409d8122000c60c809d0006001c67489cb19cd02760018c1900064824899879c806f024401b4097800633ac674956319cd02460018091025a001c05480951ac2025c64d8ca0812f000c003809718aa054c5c3813129a5025e00180072412515c3ce4095800604b404a80330122025c1348532812f036404b81cd056601c204bc0030566025c1348455175501c636e82d92d5e4ee49da87f10fe6191432785810b161f2c3e387bd00e2046a03bc07702490256048812d006602a43498095013a0b2c07182752ac207943ce80d0813b55bc22a80032c4902560548091006604b404e81cd05660b2c34982430dba1c1435980d9016e48148c591570fe21fcc2bf85810b16161c32287c70f7a558408e811b20b201fc07d80ff045e1e340db81bb03e20254144877d04be21cc3aa8853235212e418e904c816f000cab79594813b000c15996cb04cd00ce001812d000e024405480331ac235cc05b800305661cac003809d194218c410c810f1c7619b43cf851b0fc209440b0934d295102de001845927b2353c52c8c54806704b40488033016d038e3e080e2816f116400180f8806702a40488459000602440968033016e351c64d8c8d00064f6422f8c3d01fa340a05bc00327ea4f545f387cd016d00ce001812d012200cc6948d47082602deabd958b188d00ce001872b27aa348c2098033187a2f7464d89732b263232054c003025a001c05b80a91af6353cab2957a81f355bc6a540a9800602dc09680070e9604b405b956f000602a46a3401b8dba006a05bc459012102a615a86df264e448c44796072c02361c9ff8427069502460018091016e04b40038d770212000c07c80071aee042c69a83e5026e314c0018d5f021634d40e68c9b2ade327c6a6806508ae2e14b248d0f0a4e051c054413780060acc6bb86dd0a8e327c1659209018e1e743d095870f9e09f2085c00305661644a2e81dd0b261e3c0db8c5313d6448c43040f98006001c6bb80f9021311546b840f9800635e4003874d01af000c15a80071aee3bf444d8d3527fe0f942e180d6816f000c05b812d000e063c6b040b7812204b40018007016e063c08440b78006001c05b818f01f102de05b8277031e000c1598007039a0b646da87f11a6e448c09380b102d22e1c9ca961e8213095465040f99232353a05bc00304ee001c0c7948b18a90246001810b0212000c08580f901ea03640968d7717e6295c6bc80911ae2326c05b8c9f18a611fc06182d9026e095a048c0031aee0acc09d8c530bc64f2c05880908277000c38f8d76826f262c3f9810d06e1042e08585f501ea04b43a9942a8217000c07c80f5031e04b46b98bf51af609dc00182b305b252243f88c552246070406889ea81fb48241af8315076a031c8de40f9800603d407e80f9021304b46af40f981ea03e407e8109000604b46bb4109800603640968bf314ae326c05b8c9f18a611fc8df80c309a103f600191352b0a04b46b040f980061c1407a812d0e9a03e46b88d7717e6000c6af82b51936327c44d93ff0b86035c07682e118a60b248d840d78c46) (q (ReplayFast.packedGroup 6 0x44e162873b2a76073c44095390226088209fc3ab0605040608089f3056604fca5b957a827f04044f98d570ad65292080c12f06c902f61b3822e804f1a7410f8445027d005e1c3823a801f070c0808023001e005c03682ab017a1cfc013829305bd02f68da810080db46d4036821708060872036c09301b202ac39f82a92bee22ec0f2840303e9005e011810103865b048da400f8202036401181c300da040401181c301b204cc39f82a90856113c16f8293017a245c2d581f1147200540078017263e46dc2f9959b2611003e227873f089a003a05ec0d901a602ac04980bd08be11aa05ec0d901a63de47c780bd0415024e06c809284170b5413681a68387070c17882a1122a09541338445049d077e18680b92991070e150844d049e596c1b841a3821e093a080c1a303860a8410582f103be1d340e78219047609c415780230066125c080830d05b2178c3f891230fbe218434c420b8346073c0e1823b089a00ca0efc1a3038608ec150802303be093c10582f104560c34080c101047508ae526911502f9082e226824e8413070407680ef0d5203f410541df8346070c11d81cf084602420e1c1a30256073a0d1c023000e067c0d18917079a0a3c52c83168347001c1108319000e5b0417182a90e7e581418b844f037205b4a2e86df0f2d067e00381328323116414740938116024c10b418582da02e40b5416586860642011c023236a05940cf802304560abc09e8007030a0b5c0b2819f0fe2448c71d844d04a1064e166829702b906161158165033e064c3a9935880470a64011844f06021b740b2819f00861cbc0c9821922a21924443888b111a1f6488793e1028a0ae4a1a811d0fda082403f81b72559008e0c2802304a20594a89819e80470614011822b02ca067c88a844d0325008e09583c3038605940cf8185057604f402181a3004608ac09393790f3a19dc3de829f2a720f12011c165033e008c72641a3817604f20b2c1df026605940ef956f077a11140d141df825604f40ef830507870b840c24305827a077c182819300861ca4a48830083bf0c140c980430386077c0c2872906024544324888b256a443c1048543023a069403f80be83bf070c18281930e0a54a41fe82950f1e077c154957b0a8609e40d181a5091e0f0c10481c12b050f0e0e6814727be404a182c04305860b3c18286b30e5e0a7c0c283c3038654a4a9c878f078b50d410443c39d6602e447c89c10f3a447c89685d50bae1bcc37884e710fe191438643bd845602540b24299825604f2103c299040d0eee22c836a876f54fc25243b19afe4dbc65243ad840616340c943a984f20bc21d3d07d0bf241fa0a4c1470291027e04f86f2874b414c80e819d20f90e760f581f71dfa0792049c08901260b8a1cdc1cd011251f21cbd09121320cc47a042bf872e06fc15f8186872f0ad4158816a872b1b7c36e817c87270ab413f8915044500463a6801086d709fcab7823a86ab17d41a4c74f06d653f2181c5d1280249ac88f88a9112509d613a88cd0a9e111a168c43706925262148ca2b083909d6466827506760cb47ad42759e9e0cd485b42699b8a4b2c010421586d617bc87841a5842a0a440d24215834a04b409e826904ea34ec10a8925186d085610a835484eb09d469581a51232114c6924269990a09a4168427584ea34ec13b8a65027909d616882690606321210ac2d104ea2dc40d2873909161cb469f82150f3a1ef4abd84591a4908560b982c9042a58021aac1a50e5a34fc15a911105a22f5413a80e916e10c0e0d284451a4a4abc3968d3f2af61e3c89196010522069413a8b7102e630dc05c830285a30d541688cc686ab04bc0d242d185660b443f89123034a04b4a52813c860704b409e4165800e0c0209ec303025e0c0c56d813d1642059458e8277226a25dc014843f1605059622e8302827b04f40148449060504f61818adb05660d5458e86d904ee095448c8b1f15922c0c393813d153e0e4c0b28db515ed0e4e56d948b15690d56181872d19362b22037c06f10590a7e14f822b06021cec0c9429f853e33b439c8cee853f1d143a08d7c852304bc663415782ae0134671428dacee287a10ac0b1284209741448435052107b654983eb177105de10d956f040a080c13c8649298e115c09d4175828e080a08ac26b0549044e41f81ce819704ac18b4055897a5732027c2bd0172085495d403f825e044c146812b007e0a7c16282df25fe083402a917a807f45ec089829f051a11e41628055019600fcb7b96050f361d1c106860f14e240ec02781e929f25a9201fc29b27a6032c02a811309060a7c146847101620b1408a89652d4a056c8b8812f0002170c2bf94f9072607b401f8a710e5e11340b3829d030a05d40884115822a013e0278d91025e1d640ee4115853e0a3416296050366083436b8a708227120c0898471022a00042bf812b025e0e7400c805502ee461c0278d9104421d640ee959b03660c0c1aa858f1dee0b8a0bbc29f022a044c095839d0032015409789652d4a05dc1cb83952b0607ac22b956f03cd0e5e08a8113073a006402a8359036505de000857f053e0a34095811502260e7400c96a503da259402a848308e20e4c01f959b036613ac0bb8842872b3654afe8d8c87230f1c1dd81a48037116400d827e871b1a3423e40d7854e52aa001c133000e) (ReplayFast.packedGroup 6 0xd60c081c105860a9c06b80cf013602ba013c12b006a01aa00cc12b004e006405382e10081009e095806b004603540958019830a53240b5800d025601ac053827902e21cecb11817c801b003400c81e9025601ac17081f9058a0704a9c8ead03d61e3cac1854303c90066095806b014e009c00c803f006a010618387430e7e069c0a5830c807f0b8400c403581aa008a00cc027025601ac053816b0032060c04585430f2a1e643c2888d0ed6008c3a1873f02e245440be4019804e05ac095806b014e0a9c00c809f053a05c43a1873b004604dc0be4019804e05ac053812b05b6034c02492090f3a1ef4abd825f273a123401a8019029e028c020403582f250a4131825d0366016c01a81510c720a6c365851f11621a9c4a4857b0871009e053812b00d60b6c15381c1004e1edcadc94d9007e170c059806922d60ff44d0818301061d24a1086cb1df629b403a408383820a9c3db803f016605cc7e194d92b72072c8aa85b50cce461c03a8083088229c2013c0a7025601ac16d809f003e02d4013845101a303540b840b58046003c3a1953902e1009e095806b054e009c14e8079ac5a05f2013c12b01aa01aa00fc01f0e861cec01181c1004e060ca9c82ee804f58e40be8ead0f1e150a00fc171054a0b94b048542801b007c00680a70e661ca4163872f0256009c08380f701a2179c3878104804f029c39980230e5204ac03582a701d6009c3af96390f3a570c1654027814e1ca4075812b00d60a9c013956f2c5a0a02013c2a70ae6029c39480eb025601ac6dc873300461cbc222811108ae149c1e3856907ea009c3af879d1c76046415b4027854a141c71d401f801a029c394872f025607ac17880eb0542095448a8111088a099a006c0a70e52009c1869209004e029c3948733004604ac035830d057a1cbc178801f04861e843e7919510d60032013c0a72ade1ccc011812b00d658e400f82c70e5e0a9c013811100f24aec3ce912d22a2049c0eb4079aade58e418381a704fa19248a892ed1102221c444888b01fe03ec891880f0ed221ac887811d08ae02040a1853907b21af40868123016a036c3aa8079068904361ec810d08521d541a080798ffe460417f4027803e029c394872f025601ac1538445147a009c2e081e704fa0d94141817902f602e42d080791f8d049e05c82bd24121b743ce87bd225a297408e86f302a201fc2bf81f1036e07141429542803f029c394872f025601ac15381270222051400f825505e1007e08f81a7017238ec15c810f003e1e743cf8689037644b43f080ff037a1bc20a2c2d5054a52441504127824e0b5415289cb054104deae883c70ba6563403f9511225d049e09382f12ade111413d412780d609b40ef811f8c921b747e4410780d6075c0f581f5017f571c8a840a781f2010c153957301b2029c15392e7013e041cb7b80bf02d5029e15392e7014e047c14e8eb3138246943ce81270595047e06c82a725ce029c04f811f02e23acc4e091a50f3a049c172411f814e047a093c9130f5d047e05f844d0482596c22c825e817f116438282a725ce04ac035809f023e1c1415392e70256027c035827b2dee469413e8293017e240208fc5f5054e4b9c007957b0386040c328878f0f2615fc89187d9023e5bdc9b18145047e086475982d4823f55ec3c791231d66041e0ad81a6817f17d415392e7001e15fc2d680bf01f304ac03540bf83862704141409f80d60d2c04f829d1d0a1e74896915101aa003a04fc09f00d6379c48a825f04aa090435980f90696049c3ce912d088245440b3800f07b217d41fa904e813f02ec035c06b013e02fc0e88319122a041a05fc09f084604cc05f806b03a20c6c905816d023e044c0e7409f805204cc05f806b03a2095418c8137039e19248a8888122460744904831702b64b9c1109559013d04de03581d104aa0c6409980bf02270aa497340bf826601ac089831903c60c5c05f806b02260c640f18317026e00a40b695290f1e55ec083413783a2064401180bf02da0ff4b5a867503ba225413c853b05d102fe0e8819100460b0c39481cf22a2222c88781fb023a077403f87e704420b7405f813701ed078e03581d103c61ca44e581ce83c70b840b6419186361ccc39f816d039e052e4c7811e822701ac0e88255122a00a4083c445051d027e0e681dd04f2590c262406b80d60b8c04f810702da117c29b8152820f04cc04f816d00d60b8c18b82c50396073c0a5813d0e86056c11093f50321027e03582e3013e04cc42e8221014e23a4011409f80d60b8c18b809f0046041c397815b06f60882083c09f00460b9c0838319080e0a440e74107813e008c17381070fe627e2083c7bd225a5174719822103c6073a04fc8330f9a4f64014822113de0c62035c09f02261cac08383170ca6178c28d890908ea1a2c0a0806b0ab2187a089c09f02261cbc09941138266027c01181130026056c0e782210b1a06440e1d57b22ce266a089c09f11de00a401183170ba6482406387a1232a093422f8152813f027c18b8107a4121e743de81c2813f04cc0b681072bc6073c0898023013e54e42c68220822705b4b7b820b05160a2416282c12246223cb0080b104c2537c9ad4107826605b418c81132d82082c8918e3b020d082e3c781c3aaf60642089c2c50046044c0ad82df04420aa42e78443039d))) (q (ReplayFast.packedGroup 6 0x3dac873814f21b106de33e83b0834b01840b380e6833b3c3c0ce8f10832351740b4418b843a09bc0fb418984260874519825a830b4ddc131417b83ee07ac22a81ee82eb0c740ba81ee82f305a477e818282ef565c13e4175863a09ca07ec0fd2361019e195806682df0cac2a2416d86564862009c33d00250186030801282cf0f040094163877e004a0adc3b5002505661ec801282ab0cec00941538672004a0a8c3370025053e19a8012828b0ccc00941438662004a09ec32f002504ee1968012826f0cfc00941278a7e004a091c539002501ce3998072822b1cac08a411f83da084a019c2cf006502561678094823b113437340fb86ae03ea08cd1e90519024616780908217148c085411782622b7a08ac2cd0d1d043605087230085041e15689db04fd041621d80a281ff010c03540fb88a6477a075d07501d60e9a07bc001026503ae83a85fb0bfa420a062d04f018a3cba05bcfa5016e3c547bd40b5816a004a071c31101bf0b840b440dd862a004a06dd5af0619035e164820d040e083a00cc0190619033e00e8028819705d40eb40b781be037478740b5872e50cc79e8335211d02ce39e94ac815f004c1f8918f0315029e1be830e81470d6c13a801281070bd40094005800a051c13c8231046600040ba873b25da086a002c005000207da002c1cd0106001413681d70e861cec0118e1d03d5020e11282310146008c39987430e7e07a401382c10546020a051c0a303d21cbc3948e1d004d028e28181f9011226b408b4083804e051c0eb823127d64542020c14703d5004e0208013010632f4053956f1965020e0098041045a114c0098041045a028c65f8727196602d40098041014632fc48a89190106482c65a40a38146029e020801308a608b2051c0410026028c56880a70f3a5622053c04100261ef450e40a380260104096822c808304bc09580010082054c0538043004638740c4873b0e52028c0b3809f2a1e050c1fe814903b5029e097812b02a6010404480a71d261e72053c12f015e076c0958153014e059cae19209010601940a140a7825e04ac05340af825e04ac0a991070083000409d4013808204b44d58013227e2aaa045c5912691004e89f8013015e010405981ad016e115409e4013815e022c0598041059e032c57680130892028c229808d12322b92065c0cb205602da065c0af0116010405981ad016e04f468b80130146114c2dc8d04811702cc02081ad0566022c09e94bb0349022e05b837b016e07341598ae301165342059c0b3015e44fc57740b7a27e02cc02080b7025a2bba05bc2cd008202dc176812d152902de05b80bf8fe6107205bc0b7015e2bb205bc041035a02bc45e813d056649bc03bc2b300ee393205ac45d014502ce02080b30146112405782cf226a0232059c45d008102be0968041808244fc0a94041800e0104051818f031101060038189059e0102053d58902a5028e05180a715d644fc65d40a7825e0552051c12d02a9028637685f508ba001c00795e3013746d4035408b873651ea041c0830116319409782b6811744fc55f4083825a0ada03ec621004501d600080c280d304ac1f283b300ea01a203cc00320b501d6003812b0122088c11d8257131e061c2f182ea80d3001c0488223047608bc10980bd0bb5016e22a8022809300fc05b81a68083113404a403f8032063c0df4019808200fc16a8019062204acae58316807f04ac0208317009200fc0214049862e010416387330a4a02ec0e3801925ce0c44144943512321e3c13e919d1062115c0a18261062a0564988404182d60c1c0a5403f8e520c34399802300020c442c690cb019500d6021872f0e52008c000820306224544443876902ee07ec0fb4027875207aa00fc21d017e080a006c6dd0489000609580010032027c006818d00d6029c1538027058a070400f9583006a01e405380010032009c095806b058a027c00f81c1001a0634ac18035016a17d4a7c826b1ca212bc97780f6806b0a74a9c82a0804f04ac0008019013e003403580a7004e1d0c0118035053a543c16a4035801a04ac03580a70002006404f80270e86008c071800d025601ac0008163031a02e413592c4804f063408a82a5034e02e40b192c480330004006812b00d6029c153872f0e661ca40118027006a006417881370549006600c8023031a14ec828934b2c9a375c40182a0806b069c186811f05a9009e39780190e66008c394818d054e009c828853b05e21d7cac082a4803309e408a4001801a04ac05380190e5e1ccc394800100d6008c0c68035007e010429d827920a101060d392bb2ade1e7413d956108ae0164828403f831a15c4b2688032ade115c13d403580d60c3417880b904f25322000c00d025601ac05380190e66008c394872f0586063415381c1004e00d42f3870f000204147dc83f3072241e483982f10b160b92000c5e703820a9c2bf800101660a5c2d084fd09f201f41c8816e806b0b0c07b4027854e58a496d84f1076d0066161800d031a04ac03580a7054e00640e08027006a05f439d873f2b0605c401182f7030609e429d88ad071e414405896290b62257201ac0a7004e1bb41b1812b00d6006401a84590e9100d63a1817122a2222c8878543023a02840c140278032070409582c300d60a9ca7c8181004e00d417b80b303e6273492585c32a05) (q (ReplayFast.packedGroup 6 0x12401982ad04fe596c12b422b83ae191c0f340a18bea003c115822d0142255411d422d8bea003c11682190462099c3ee82f107f20d7420a423182260122116c22b000e04ac11d422b8bea003c1678048843317d410c800f0a4a012210cc6ed0432113424b879b0b8208961b2812b04434e940354219809211340c7c3930432063c13d4219831e27fc15241d183a2050c949420d8a3a48cc2b442079e623ccc09e8f36828f05a40a381e8835f06bc83e41638c4203ac011414382c613d42af8143041a46e40fac1f520bd06460c890c4828713dc27a84f10abe08348dc8207043208847a2909d02864252110c23320623c9c0a1902c840f081c258806b09e213dc2af855b07da0e6427a84f30442418c00384f709ea089410d802503aa03bc7c842258aba156c32483ad05e1088627b855f041a46e42798025044208cc79781432099088683681431e71086627884f321be37540a18f708417082c7ba420d8ab612f42ae855f1435082e867814321c5081e2ad855f261907d679a814320cd058e2ad8163097a081c27a855b02c6008c2af81f4840f526c01141f5896607720b1c55f02c507b60f68f492156053c09b90a1253642b20f8d0c51ed2004c87541ef83e207bc0aa81531e8507c68488f410026428a0f7cf3d026e424a0f6cf49212e055485541e3a012055480241df8286401a0eec1dd0276053c7ab41dd9ec2055485e40f181e2434c7b28143218103c607890b9029e3d4a078c15501e101d603a88ce83b742a47a3814f213d07463078570839f15c402c9080838b050c7a4411d84fe020c11740c1818246d403580070239012609980c1000e012408ec11d01210126060800713560124186410d9356069a060c13300970304003823b021a088c8a8888122460db4003823b0446454444387691056192408e806504ae030c0f7895b009609fa060c007047604341118649004603048a8809d110e1da40e2821308fe25140f741c5800e030412b82230476008c8a888871056256c13f87e703de115c064410d838a04341dd41c5889a0244099410d800e043403541c3800e01aa060c44d018107062de8343210d06be09e906a832b419483781431e7506467b4814321ad05be044876482cb01b41f741298126036405588f281cb059c7ca4027826603942fa800f00d6000405580931f1e044c22f802681cb01ac37680010156024c22f80e51f3a4d14000806b004a032c04980ab02ca09e47c740e58dda117c094406d88be06541f3800107d205bc03583dd01ca044c03640e5832a0f9c00083e900d60f7404980ab01ca3e74094c45706c903961ee83e707d201ac04980ab032a0ecc05d8f7901ca264ca4987830f7a064439985e30252146a0c8c191030505be0d78565031a0fa41f3806b07ba17d405580931f2e070430986191f363e6428484df02de217c1a9834d04ca3c347c88f930d923e020e0c1af07d20f7405583e700d6024c7cf41b78e863e7a0d7c3e7000206561f483e7026505960fb81eb25be079209cc73308ed049e1a78611041d007e00080d90406027c227801f0435044e39f8112822350d43c7912327aa079c13e934d1c7605cc1404109840a4f5410d41059eaa04ec7af40f3a18643540a18f6681e33d7409d8f64819305cca2d81090a3e1474358407d9122041201fc03f034d006600c81a680eb0ec40db86751951012e22b81270d8500be0c38683055900aea8f80f100d50096012901b005601d41a683531e4a405c80a850d0096138c017807d08b6117c4d2877504ca200442f816d02de0da42fa80c9037a001c00081648193138c286826510be26340b74075a3ee01d203ecf25004a24e480d407580560094225845f08ae3c9480c901b202606d40d081d70d721aec812902320421b143fe92e300f900ae012901b0056406409b8f24805712c4012901b0056405c0a88f248057389403a901500560e041c4893d0866224401281af273640447ee8ff1202608d4123902103ea4a24168826280eb009480d80131e4900ae0158f2480df09ec04182e480573fc4012901b02a2004c09b8047202e405480c8f051fba408401580f309c201d435b80c907160c2c1848449089a10dc7c2901d001612f481192c7068e142c35a862b203e3edc17e857500dd01d6012901b08a611642228891273606bc0eb86b5038900960128f2480cf03743ee4025804a40640e0901706b2050c80a8fdd00ce044403a86d528961704a3a8007027204ca03ad01300ea3f72088d013083e01d611a902080cf070c012d0250966009401183c7004a008c0e09017029e01d42b3855f031a0d5c80a802f0096019c1cf806b0eea407c00381bd10020ee40b684e9203a00048ba4075804a01d47c280e123ee01ac81280070dae065203ad1f7004a070480b814f204a1b5c0e090170896115c7f89013018604ac16e811100ea10a4811851f25aa4b6481088e306c906560958752804b070480b8025073e407a03ac0ab00ea404a012c1c1202e053c2b28357202a0e847db802f00963fe43049011203a13a41b7816d100a1dec01281952025072e005830e838b371481141c3896240620e0c1cb1f6e070c80c81c106a23c940aa9015253207141d1901e839714841a88324838b183c81241c38382070c30d902483870d442b891b90355070636b9024837b001c3a990248377) (ReplayFast.packedGroup 6 0x206224844d0102001c22285c081031114040844d0b824c7ca2586f70dea04cc39f84e500460fd498a85e901d50206224844d088a020400385c0810707740c8408181fe04cc08985c080df01bc2b88143059a45bc106871880df12240a18570806304bc00dc01b00220ecc0358001006201b6933816880d30224035403185820ecc00d801100d60594b60803100020e5405d95890f3a1ef4886811b0952040c0a580a1040900c6000817d043602ec04489928037004400d81ad0bea00c400786ed00da042403583b3026600042f887dd14d200fe0d689eb016211648868203010a0872018c011003606b40b285e301821ccc973828b001201ca00dc4b1006201b4084801100d60ecc00d8001025202ec0698069091a3ef46f0910d07020c4405281a50a2207dc06e83751f7d00c600880f700da042400883b3007e0da403486dd00d602ec205910d22160c440438081057a4824073879d06521ef489680310236201417c82ff09d21bba034c01100d602ec0368109076617d4007823704360c3415e816e807f00440b2401b8266004600d812b07d6001c1f2803f002208bc4d581c8807f0dcc11d40119dfa0fac095801100360f941d9803f043a0124037403f802203642fa812b023e006c1f58311056201a4a4482710141006e095806907d6001c1f28011076617d400d803f001e026400b808301163bf488a80a188b2080a04cc217045e03840c1408b811605a2041c00f01160872034c12b00d101be0b4821711a20c42034c3eb0136001c1f2801100d200fc15f80bd015e01bc4ce80e280df061c10981bf12f101a61f583e5002201b41d985f5001e01a4041821280d30ecc036801107ca0fac2fa800f00d201bc10e406987d6026c19183b300da0f9400880690bea003c04c826f01420b4c3f9912d109a074c0c140a187d60f9400885f5001e026c0b4820510e20284101408381de08ba037c28101fa0b2a034c06907d60044003809b017a0f9403683b300de02a410c80830de6458408a40bd82fa086c451830c815f060c0e488a3042d01be03780a9830607243b3822e80df0afc9d9859102d20c441af85d9018e4d9a034c06f00d102660fb8177015e0792037c44d00da01bc8dc8127036501be1f5800700361d341f2806d00de477c122406f87d601b4003801b0e9a09141f2806d231e06d2034c3eb00da118403683eb0bea00fc007801b00220f9406c8069022205e2034c3b3023e08bc08e80bd06fd00fe00883eb000e0f9403483af073a0fac03683e5000e004400d803f00d21134293806f0132033409080a90c3204f483081a1040d04f68c791e9074a00940cd81d503390486036861b024103360368069089a149c17980cd0c360652066c06d00d2113429380cd20de04f484040cd80da01a4226852707d60f940038011007e18640d7821904b20374280409987d601b41f280070022006c01f8069089a149c03780992096416c826861b027a414204cc38b231e47a4aee406f872a085c102825b06be508c44080cc80d300fc095801b00220fac00383e500da1d3403486170c22477c3d8809902ea0474b15806e82eb01b41f28121a3be4192034c03f00220fac00383e500da0ecc034945b03d608ac0fb817703ca4f6c1af8591276101a609583eb000e006c1f2806d00d103f604180ae81df0474057c59106be146204cc1e503d605dc5ad81f6807f00fca2d812b003600441f5800707ca01b41ce845900d31d34054403f81da0b241f58611041e08440c0803f088a01a201fc1ff0d2d006e07683eb07ca00445a3809b000e005c2228090802303bc076801b002200fc2f180fc803703b411a806d015e46e404c83eb07ca183430c85a70b36004404d93cb099a53fc143829303c2116400d40af841200fe1f58001015e001c01f80e9889a0272057c3eb000202bc063806d0022026c02482ad08b2088c074825701ba043c33e8121023347cc21840e987d60044222809a815f0fac00080af00920042057c3eb0132004404d82b108b20c74a4440a9815e46e40cc401b82ea0712008c3eb000202641f2801108b20fac0008099000e030c3a6905a8023001c00d80c30021006e003844d015208bc11d801b04ad02661f2806d07d6088430986110002063c04c81b30482046204cc44507d60884000818f07ca001c04e80a901d2116404c418f831e026a105c2e10539063e2f1823e8233001c29491b90232063c94085f3097e1984105418f800e17d4074818f001d088611083eb048e116404d4247844208d41f58241800e116422680a906d5088611a822107d6001c03682410e9a06541f2885700da463c42c82fb036906fe0c385d9037d09162e0820b86ca082a0e2d0a1038a425a120c2eb07d608d404d823f888a0272110c3eb000e01b48dc82210366158c1a7820f095a00fa11ac3eb0001088603691b92625086604182670b2208120bbc1e70106079201fc03f061904560bb825e822317d400780a11dfa03860e982ca814317d4007821d089a4fc4a8986f304b6164412c409b81360424036822d00d60284376873308be0d942e0822120ee178c311857f2972038479c410984321184116872b01421bb410c87dd00d6026c16380011d2e0424145895514aa022408881b7031a0184335811529fe284204dc22d013508c608a85790e0508b609582190bea)))) (q (q (ReplayFast.packedGroup 6 0x4400b803b00f500c600180230002070ca99817a801b000c00f800100d600341c280190062125c03784410006000403583850386023a018c00d003e00c2006c01f001a0004074806a808300040e181a305410036001801f000201ac01f8385003200c4013814309ee553c0064031800201ac0488030807f007c00081c300d6113404883ba8073000c011883f1102448c0ec800300b500ce00081c300d60244098402f8006008c000820103f204fc0f44027859a017a008c0030002070c02a80030002070cace95d5130215e40c989870031003e00081c303d6000c011806b0b1616340f2839903ed00360eb8003000201ac1c281c303d6030cb26962e8007003c000806b003e0274000806b025600040358003002200342378240801f1134001400d801a000c000806b0022003c118812b0031003e001844d004e0004035812b04ae000c007817f03020b24008845f235a0374833815b005e08ba013c003001e060401382c9005f1bac0a04027801e060416480030bea0004035802703e600cc10f9482804f0004035812b00064f64004857f0de62204a948178801f000c00786950bc20532007c0030592009c00785590c120572007c0030592009c00780d6804f1a34a9a400f8b860004035812b00064f64004857f001a065c27e939b096e07a2006c00300020034035400380060004035800f0256088a007c00f000201ac013822d000604ac22b82ad088a095c087867d01ba046471d402b888a095a013c00f0032007e00080f8801f000c000806b038604ac11e81170446012c0a5818680070004035801f045a1114000806b00060254007401f803e0b3c00081c300321d3403c401f8006007c4d5816a803f0004035822d059e08fa007c2cf000217d40e1817d0092003a001c027059e0004382801900d60044015800305c2007c0d387c3038d00ae1678705001200040e1874d056a01ac008929f0b8624fc311402788960b3c38280050031007e000806b1b5e1ef405f4019800201ac00f8011003210743f887f322461ef46e08e4c801b1134006401f801200641a580230002070c1ca8455083a1fc43f991230f8e01da00dc00103860d2200cc2ad0032095c087834b024a006412b802f030e0d2caf0400d8022158c9a6800d27ad00662268009030e0ab41119357112644b49af844504fd003622c845f00f9002600081c300d604c40be8009000e0242004d119001d000600f91b500360024006801f007e49c406c803f001200ac01c80190002007c0139649004a04d406581470296010410d403f801200e400680d902ce0014293806720cd00ae004800d0002007c8da80d90e662d1cb0a925700ca4b9c1458073012600ac01380e48013006400080d900120d2c742879d0f7a027ca1a82028013007c8da801b0bea003c3768019001a0b1400080d901361ccc2f1813910f64fe431187ab2bde11d43ee85bf05be0a2c004803f241a059a00cc01f236a1d0c00680d9003602ec00c845f0ac601440b387ef0c4a3f042f085350365006605d801f236a006c00080d908be059c7e0961524ae3cd40db8061011207da006c0d901a602ec7e5801f0bea013c00786ed01b2034c05d91b50e861ccc00c820b00864aec0068fba809f036406980bb003e46d416180392c621d0c3998019072a0af495d879d0f421f5c3e780430372561c7dd81fd2a8608a411388f91f8e05c40b093f703d2227c0d940438002037a01cc01f022646d2000c001236900d609d8f1e8063014c12b401fa36a010c00f87290002008c1e380d500d9007e01a801f236a000401882950086008c10d82f101b607ec0a481ea806b46d400f8031052a00040118e1d0406013c01a4031a36a010c3978030803f007c8da80430e521cec01180d9013e034200fd1b5008601643978001004600e415c9231003d01668da80318002008c06a8030809f46d4000802301b20af405c92bb0f3a44b48a8821b00d2013cad185f90ec900e601182a11c3a0872018c02302fa38740b4402b82ca0fca003c44b000b00e40038005089a1114015812b005600c41fa4039800e12d40024007800e04b42268005000e004401c803d8ae2050c0524039800a001c00880230256113401c8059024603240868222807300140038011089a482c10a945b039d001e22280050102113422483f50266044c1b2908c800b1124222844d000a00e4099800701b202042118243007a0d940c68fef201e0de47ba403d818607b201cc005010211340978445058604ac07f811306ca4b3c79c90772372053c8364005889211142268005005704cc0038385045a1d32002c0390892111422680050132021c8dc80a3061e00f401540998892000401c8445013100162248001007211140028099813206c41318dbf086e028a04cd1b9014610ec0da4005889200e42228081089a021c8dc80a3087613ec0b18ff9000a1ca4292805906ca06ea002d16b0e7e04ac0358365018a00148104087889211141318a3d0cda10dc05182f308764e6c0f381e903ae361c32688931052040c20c4039888a1124040844d03a200e404c8571010e1cfc050836501e2371495b4099889a074401c8445089202040a180a527f6026404340a5810a02b42b440a1ad1200f4043802b825658540154099825e1cfc112408b8202275a043c19f0e9902162b8814322dd) (q (ReplayFast.packedGroup 5 0x437409b8f6080831474007403f8d560134006403b9e423c740a98f22800303ec00040398166000201bd2d3000100ce1348000804300840004031906a0002017d49b000100b69cb80008057114c000402788920002012c12d0001008e22d8000803f1cf4000401b8e62000200cc12f0001005e1f0800080231174000400d801a00447b381531ed90046009815521d100368638f55026e430a004c14502a23d9a003c885010500162598000800712c4000c00100d604ac01f8003004600040e18007000a0bc4111845504050016001800100d60e140028023038642040918457011d001e003803f0002070c0e6831f00120acc00b800d0db20dca006c03f039a001c18f80090566005c0068010802f000c0118001038601c41784011800201ac01f8003070a0014840400d800e0064000806b007e0024048849700060e14166871d0cda009c0028023038614ec00682a103d6094c0b092a4801b0acc01f831f039a000c011800100e1002618f80010386045c1568223020e454444087df126600aa003c03f009200040e1806b000e024412b81870582025a002c003000a0024291800d001f15c40a18568801b0004035812b001200340c68003000a000403583850216148c0de8f3b005a51dc3ba88010f52003c4219064801f000c00081c309de05b40228369039a0702006c003000a000403583850012042c29192d9210e06f479d800f0336416a002c011000201ac0958049000a000c00d400580220004035812b001a0024291800302e6117c00288910ada13d40ca4011800201ac0958009003e06a4000802500320044166802f031a005c0018023038600c479d905b1ffa011c0168063046601043ba908d0f5200cc843895113021c6c36389368067161c2c692108063000c000803100d50046017801080631b5c1c2402f8012007c0a18523000611342258568803f005c001801f089a112c2b8401f8066007c01c8212803f000c011801f08aa062a00fc2b30006008c3c38188802f000400181c3003e005c1b0800100d602441568257021e3fda00fc00100d6007c00c8009028606a4013809100660ab412b8a5d123d009e001800100d611341c28026803f000400181c30022005e226844506ed0046000809d00d500360018001038601243a740098022003400f80030046000403581c3255e01243a795330012159c0d5801706ea0d54164838d1b7e057c0768082801301240048003004600040e1817b03d254540174011801a007c00180490022005c00d92dd2639005e024800100d611fc00380368023000c00f800100d60e1400681c3000e00c40a181ab013a02446df940f0192) (ReplayFast.packedGroup 4 0x44051801303de224419392010a56187400682630afe092ca338caa800f009c01580052d2e001a00bc011005a02acb528481007218fc45f931f28964714051803524ee02d438b8633008a0174125824919210006013802b004600940018019000a005c000803326ee00c400e40338066028a000c001009900760118047004e224404686b304c6003401f867504721c5400e4033a3be010a00bc005004a008c013801700665aec9bb84aa8067008c00280270032014c046401f8046009c02496bb26ee003200bc0170d6600ac2e0401ba1ca43bc0a78f76802f008c01580270036005c35996c10072007c144828728960c8495980f504c2020c359944b25660c8445f91392c2a00cc0ed80b7019d00ce89c9615117e1acca2592b3006609dc0ab81670f1100ce359827714bd006e01280230036009c019886300a70374837405182aa054c7b74035806a400c0ef8f20806b00d40a781552001002600490e91eda053c86d403b800a010a009c03b03c6004c09b9002809b5aec0414035806a3c72021c051008601340a78f6e80a343ac86b81511ed1013e2698009097601360a28042809707d4025813b02aa3cca025cf31029e4172024c027005600be01791c5097a072a023c02b07a500260048f5f026e4352022c0f3020a05540a790ba8087))) (q (ReplayFast.packedGroup 3 0x440158027007a001c00580cf00ea056404196892d2e58544de400b810a010401040078a42003a000c023000600940038005004e00a40008052800f0004015800701b20014a8f804b2c2a029a000c0010056001c013800b00ae009400c808d2a3e22441898011160a0fe421681851595002e01391c4800f009c0128005000e0054b5285ad0016012401b92cb2d760e0a005c025000e002c013802b0002001400c808d002e0044016808b003900b600885c0803b03c4b44802c800f009c0158001004a001400c808d002e004403f8007003a4a8c45f861d2402022c016c1bb005a05440a28f64805b3d7409b90d2803b) (q (ReplayFast.packedGroup 2 0x4008802b004e002c004800700350026001800d005e0022005c027004600ac007802f0002009c0158023000a0094001800b001e07c44488263002200bc00981ef002e005435c80512191005e125802f03dd005656581591949003e0058019004e00940468003000a008c027400b8006009400280230002) (ReplayFast.packedGroup 0 0x180050cda007c01180030002004400280850075001600180050046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38964 : (runProg 6 (evenMask 217) (s38964,get4 s38964 0) p38964).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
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
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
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
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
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
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 51] [60] 0 0 (by decide))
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
  have Z6495 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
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
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h26 h39 h46 h64 h76 h79 h80 h88 h103 h108
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u90 := (R u26 Z1307 26)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u29 (R u26 (R u14 Z1506 14) 26) 29)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s38964 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,(R Z7353 u75 75),(R u1 Z3 1)⟩,⟨(R Z1171 u24 24),Z4573,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 Z2110 109),Z5507,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6242 u75 75),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u14 Z249 14),Z3873,(R (R (R Z7677 u24 24) u64 64) u88 88),(R u14 Z249 14)⟩,⟨(R u29 Z1476 29),Z4789,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2325 109),Z5674,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3015,(R Z6499 u92 92),Z3015,Z3015⟩⟩,⟨⟨(R u14 Z477 14),Z4270,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1749,Z4884,Z1749,Z1749⟩,⟨(R u113 Z2557 113),Z5760,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3208,(R Z6706 u64 64),Z3208,Z3208⟩⟩,⟨⟨Z980,Z4419,Z980,Z980⟩,⟨Z1951,Z5403,Z1951,Z1951⟩,⟨Z2736,Z5872,Z2736,Z2736⟩,⟨Z3392,(R (R (R Z6905 u24 24) u74 74) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3688,(R (R Z7509 u24 24) u88 88),(R u65 Z30 65)⟩,⟨(R u93 Z1299 93),Z4612,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2187 u74 74),Z5541,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R Z2889 u88 88),Z6350,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z289,Z3954,(R (R Z7704 u64 64) u92 92),Z289⟩,⟨(R u93 Z1497 93),Z4810,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),Z5700,(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3043,Z6536,Z3043,Z3043⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4308,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R Z1812 u103 103),Z4900,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2604 113),Z5796,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3263,(R (R Z6771 u68 68) u75 75),Z3263,Z3263⟩⟩,⟨⟨Z1009,Z4498,Z1009,Z1009⟩,⟨(R u39 Z1984 39),Z5429,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2770,(R Z6006 u68 68),Z2770,Z2770⟩,⟨Z3464,(R Z6982 u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3741,(R (R (R Z7577 u24 24) u64 64) u88 88),(R (R Z87 u68 68) u74 74)⟩,⟨(R (R u26 Z1333 26) u30 30),Z4671,(R (R u26 Z1333 26) u30 30),(R (R u26 Z1333 26) u30 30)⟩,⟨(R u108 Z2270 108),Z5569,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2949,Z6428,Z2949,Z2949⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4012,Z7745,(R u39 (R u15 Z315 15) 39)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z4840,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2508 113),Z5718,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R Z3077 u44 44) u64 64),Z6572,(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4345,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1839 u44 44),Z5358,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2649,Z5814,Z2649,Z2649⟩,⟨Z3306,(R (R Z6831 u68 68) u92 92),Z3306,Z3306⟩⟩,⟨⟨(R u93 Z1070 93),Z4526,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u39 Z2037 39),Z5464,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z2786,Z6062,Z2786,Z2786⟩,⟨Z3524,(R (R Z7110 u24 24) u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z160,Z3800,(R (R Z7646 u24 24) u88 88),Z160⟩,⟨(R (R Z1409 u75 75) u92 92),Z4704,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u108 Z2289 108),Z5585,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z2993,(R (R Z6464 u24 24) u88 88),Z2993,Z2993⟩⟩,⟨⟨Z366,Z4039,Z7792,Z366⟩,⟨Z1659,Z4858,Z1659,Z1659⟩,⟨(R u49 Z2524 49),Z5741,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6627 u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z936,Z4380,Z936,Z936⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5377,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2671,Z5855,Z2671,Z2671⟩,⟨Z3325,(R (R Z6855 u64 64) u68 68),Z3325,Z3325⟩⟩,⟨⟨Z1127,Z4543,Z1127,Z1127⟩,⟨Z2070,Z5491,Z2070,Z2070⟩,⟨Z2820,(R (R Z6122 u24 24) u88 88),Z2820,Z2820⟩,⟨Z3575,(R (R (R (R Z7227 u24 24) u74 74) u88 88) u92 92),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,(R Z7371 u75 75),(R u1 Z18 1)⟩,⟨Z1193,Z4580,Z1193,Z1193⟩,⟨(R u109 Z2122 109),Z5526,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2867,(R (R Z6252 u75 75) u92 92),Z2867,Z2867⟩⟩,⟨⟨(R u14 Z261 14),Z3877,(R (R Z7682 u24 24) u88 88),(R u14 Z261 14)⟩,⟨(R u93 Z1485 93),Z4795,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2357 109),Z5678,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3024,(R Z6512 u92 92),Z3024,Z3024⟩⟩,⟨⟨Z528,Z4277,Z528,Z528⟩,⟨Z1759,Z4888,Z1759,Z1759⟩,⟨(R u49 Z2576 49),Z5776,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z6712 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z986,Z4471,Z986,Z986⟩,⟨Z1961,Z5411,Z1961,Z1961⟩,⟨Z2747,(R (R Z5964 u68 68) u74 74),Z2747,Z2747⟩,⟨Z3399,Z6950,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3708,(R Z7519 u92 92),(R u1 Z36 1)⟩,⟨(R u26 Z1311 26),Z4651,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2209,Z5546,Z2209,Z2209⟩,⟨Z2893,(R Z6360 u92 92),Z2893,Z2893⟩⟩,⟨⟨Z296,Z3991,(R Z7710 u92 92),Z296⟩,⟨(R u93 Z1530 93),Z4815,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u108 Z2472 108),Z5704,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3047,Z6548,Z3047,Z3047⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z4316,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R Z1817 u103 103),Z5316,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2614 113),Z5802,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3294,(R (R Z6805 u64 64) u68 68),Z3294,Z3294⟩⟩,⟨⟨Z1019,Z4508,Z1019,Z1019⟩,⟨(R u39 Z1996 39),Z5448,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2774,(R Z6024 u68 68),Z2774,Z2774⟩,⟨Z3489,(R Z7000 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3760,(R Z7622 u64 64),(R u1 Z91 1)⟩,⟨Z1369,Z4676,Z1369,Z1369⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5573,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u26 Z2959 26),Z6442,(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨Z329,Z4022,(R Z7758 u64 64),Z329⟩,⟨(R u93 Z1590 93),Z4845,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2512 113),Z5722,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u108 Z3081 108),Z6596,(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨(R u26 Z897 26),Z4354,(R u26 Z897 26),(R u26 Z897 26)⟩,⟨(R u108 Z1846 108),Z5363,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2653,Z5841,Z2653,Z2653⟩,⟨Z3311,(R (R (R Z6838 u64 64) u68 68) u92 92),Z3311,Z3311⟩⟩,⟨⟨(R u93 Z1083 93),Z4530,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2041,Z5470,Z2041,Z2041⟩,⟨Z2791,Z6072,Z2791,Z2791⟩,⟨Z3533,(R (R Z7116 u24 24) u88 88),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3827,(R (R Z7654 u24 24) u88 88),(R Z165 u12 12)⟩,⟨(R u26 Z1414 26),Z4708,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u109 Z2313 109),Z5656,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z2997 u90 90),(R (R Z6474 u24 24) u88 88),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R u80 Z381 80),Z4043,Z7806,(R u80 Z381 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4864,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2528 49),Z5745,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6664,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z954,Z4396,Z954,Z954⟩,⟨Z1924,Z5381,Z1924,Z1924⟩,⟨Z2675,Z5859,Z2675,Z2675⟩,⟨Z3333,(R (R Z6862 u64 64) u68 68),Z3333,Z3333⟩⟩,⟨⟨Z1140,Z4547,Z1140,Z1140⟩,⟨Z2075,Z5495,Z2075,Z2075⟩,⟨(R Z2834 u103 103),(R Z6180 u74 74),(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨Z3594,(R Z7259 u74 74),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3656,(R (R Z7489 u24 24) u88 88),(R u65 Z22 65)⟩,⟨(R Z1198 u88 88),Z4588,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R Z2157 u44 44) u46 46),Z5532,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z2872,(R Z6270 u75 75),Z2872,Z2872⟩⟩,⟨⟨(R u14 Z265 14),Z3881,(R Z7689 u92 92),(R u14 Z265 14)⟩,⟨(R u93 Z1489 93),Z4799,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2363 109),Z5690,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3031,(R Z6524 u92 92),Z3031,Z3031⟩⟩,⟨⟨(R Z536 u12 12),Z4293,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1763,Z4892,Z1763,Z1763⟩,⟨(R u49 Z2586 49),Z5781,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3243,(R Z6725 u68 68),Z3243,Z3243⟩⟩,⟨⟨Z992,Z4486,Z992,Z992⟩,⟨Z1969,Z5415,Z1969,Z1969⟩,⟨Z2754,(R (R (R Z5982 u24 24) u68 68) u88 88),Z2754,Z2754⟩,⟨Z3452,(R (R Z6972 u24 24) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,Z7534,(R u1 Z40 1)⟩,⟨(R u26 Z1321 26),Z4656,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R (R Z2214 u44 44) u47 47),Z5550,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z2916,(R Z6400 u64 64),Z2916,Z2916⟩⟩,⟨⟨Z300,Z3996,(R (R Z7731 u64 64) u92 92),Z300⟩,⟨(R u29 Z1555 29),Z4820,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z5708,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3051,Z6560,Z3051,Z3051⟩⟩,⟨⟨(R u80 Z823 80),Z4326,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1822,Z5330,Z1822,Z1822⟩,⟨Z2628,Z5806,Z2628,Z2628⟩,⟨Z3298,(R (R (R Z6819 u24 24) u68 68) u88 88),Z3298,Z3298⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z4513,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨(R (R u39 Z2002 39) u47 47),Z5455,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨Z2778,Z6030,Z2778,Z2778⟩,⟨Z3498,(R Z7015 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3764,(R (R (R Z7637 u24 24) u88 88) u92 92),(R u1 Z103 1)⟩,⟨Z1381,Z4694,Z1381,Z1381⟩,⟨(R u108 Z2280 108),Z5577,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u26 Z2965 26),(R (R (R Z6450 u24 24) u88 88) u92 92),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R Z349 u103 103),Z4027,Z7770,(R Z349 u103 103)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u30 30),Z4849,(R (R (R Z1627 u16 16) u24 24) u30 30),(R (R (R Z1627 u16 16) u24 24) u30 30)⟩,⟨(R u113 Z2516 113),Z5733,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3089,Z6606,Z3089,Z3089⟩⟩,⟨⟨Z922,Z4362,Z922,Z922⟩,⟨(R u108 Z1852 108),Z5368,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2661,Z5846,Z2661,Z2661⟩,⟨Z3315,(R Z6844 u68 68),Z3315,Z3315⟩⟩,⟨⟨Z1102,Z4535,Z1102,Z1102⟩,⟨Z2045,Z5475,Z2045,Z2045⟩,⟨Z2796,Z6090,Z2796,Z2796⟩,⟨Z3542,(R (R Z7127 u64 64) u92 92),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3840,(R (R Z7661 u24 24) u88 88),(R u1 Z200 1)⟩,⟨Z1420,Z4716,Z1420,Z1420⟩,⟨(R u109 Z2317 109),Z5660,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3002,(R (R Z6482 u24 24) u88 88),Z3002,Z3002⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z4047,(R Z7839 u64 64),(R (R Z402 u68 68) u88 88)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4869,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2549 113),Z5749,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),Z6680,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z960,Z4403,Z960,Z960⟩,⟨Z1937,Z5386,Z1937,Z1937⟩,⟨Z2679,Z5863,Z2679,Z2679⟩,⟨Z3341,(R Z6875 u68 68),Z3341,Z3341⟩⟩,⟨⟨(R Z1145 u88 88),Z4551,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2079 u103 103),Z5499,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R Z2838 u103 103),(R Z6196 u74 74),(R Z2838 u103 103),(R Z2838 u103 103)⟩,⟨Z3614,(R (R (R Z7308 u24 24) u75 75) u88 88),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3677,(R (R Z7504 u24 24) u88 88),(R u65 Z26 65)⟩,⟨(R u29 (R u26 Z1255 26) 29),Z4603,(R u29 (R u26 Z1255 26) 29),(R u29 (R u26 Z1255 26) 29)⟩,⟨(R (R Z2162 u44 44) u46 46),Z5537,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z2880,(R Z6280 u75 75),Z2880,Z2880⟩⟩,⟨⟨Z277,Z3885,(R Z7697 u92 92),Z277⟩,⟨(R u93 Z1493 93),Z4806,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2435,Z5694,Z2435,Z2435⟩,⟨Z3037,(R (R Z6531 u64 64) u92 92),Z3037,Z3037⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4298,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R u39 Z1783 39),Z4896,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2590 49),Z5785,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3258,(R (R Z6755 u68 68) u74 74),Z3258,Z3258⟩⟩,⟨⟨Z999,Z4493,Z999,Z999⟩,⟨Z1974,Z5421,Z1974,Z1974⟩,⟨Z2763,(R (R Z5988 u68 68) u92 92),Z2763,Z2763⟩,⟨Z3458,(R (R Z6977 u24 24) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,(R (R Z7570 u24 24) u88 88),(R u1 Z45 1)⟩,⟨(R (R u26 Z1328 26) u30 30),Z4664,(R (R u26 Z1328 26) u30 30),(R (R u26 Z1328 26) u30 30)⟩,⟨Z2229,Z5556,Z2229,Z2229⟩,⟨(R u113 Z2934 113),Z6412,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4007,Z7738,(R u15 Z308 15)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z4824,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2496 49),Z5713,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3061,(R Z6567 u64 64),Z3061,Z3061⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4336,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1830,Z5353,Z1830,Z1830⟩,⟨Z2645,Z5810,Z2645,Z2645⟩,⟨Z3302,(R (R (R Z6826 u24 24) u68 68) u88 88),Z3302,Z3302⟩⟩,⟨⟨(R u29 Z1044 29),Z4517,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z2033 39),Z5460,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2782,Z6050,Z2782,Z2782⟩,⟨Z3506,(R (R Z7095 u24 24) u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3774,(R (R (R Z7641 u24 24) u88 88) u92 92),(R u65 Z130 65)⟩,⟨Z1401,Z4699,Z1401,Z1401⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5581,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z2983,(R (R Z6456 u24 24) u88 88),Z2983,Z2983⟩⟩,⟨⟨Z353,Z4033,Z7784,Z353⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),Z4854,(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2520 113),Z5737,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R Z3100 u92 92),Z6618,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R Z931 u90 90),Z4368,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u108 Z1861 108),Z5372,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2665,Z5851,Z2665,Z2665⟩,⟨Z3319,(R Z6848 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R (R Z1117 u24 24) u30 30),Z4539,(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨Z2049,Z5479,Z2049,Z2049⟩,⟨(R u39 Z2807 39),(R Z6099 u64 64),(R u39 Z2807 39),(R u39 Z2807 39)⟩,⟨Z3566,(R Z7151 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3860,(R (R Z7665 u24 24) u88 88),(R u65 Z232 65)⟩,⟨(R u26 Z1428 26),Z4727,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u109 Z2321 109),Z5667,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3007,(R (R (R Z6490 u24 24) u64 64) u88 88),Z3007,Z3007⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4258,(R Z7852 u64 64),(R (R Z455 u74 74) u75 75)⟩,⟨Z1734,Z4873,Z1734,Z1734⟩,⟨(R u113 Z2553 113),Z5754,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3198,Z6696,Z3198,Z3198⟩⟩,⟨⟨Z970,Z4412,Z970,Z970⟩,⟨(R Z1946 u46 46),Z5398,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u113 Z2714 113),Z5867,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3357,(R (R Z6889 u24 24) u88 88),Z3357,Z3357⟩⟩,⟨⟨Z1164,Z4564,Z1164,Z1164⟩,⟨(R u45 Z2084 45),Z5503,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2843,(R Z6224 u74 74),Z2843,Z2843⟩,⟨Z3618,(R (R (R Z7334 u24 24) u75 75) u88 88),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3639,(R Z7354 u75 75),(R u1 Z7 1)⟩,⟨(R Z1172 u24 24),Z4575,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z2115 109),Z5508,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6244 u75 75),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u14 Z255 14),Z3874,(R (R Z7678 u24 24) u88 88),(R u14 Z255 14)⟩,⟨(R u29 Z1477 29),Z4790,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2326 109),Z5675,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3018,(R Z6500 u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u26 (R u14 Z478 14) 26),Z4271,(R u26 (R u14 Z478 14) 26),(R u26 (R u14 Z478 14) 26)⟩,⟨Z1750,Z4885,Z1750,Z1750⟩,⟨(R u113 Z2558 113),Z5769,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3209,(R Z6708 u64 64),Z3209,Z3209⟩⟩,⟨⟨Z983,Z4420,Z983,Z983⟩,⟨Z1954,Z5408,Z1954,Z1954⟩,⟨Z2737,Z5879,Z2737,Z2737⟩,⟨Z3393,(R Z6914 u74 74),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3703,(R (R Z7510 u24 24) u88 88),(R u65 Z32 65)⟩,⟨(R Z1304 u90 90),Z4616,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2189,Z5542,Z2189,Z2189⟩,⟨(R Z2890 u88 88),Z6352,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z292,Z3986,(R Z7706 u92 92),Z292⟩,⟨(R u93 Z1498 93),Z4811,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z5701,(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64)⟩,⟨Z3044,Z6538,Z3044,Z3044⟩⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z4310,(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R Z1813 u103 103),Z4901,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2605 113),Z5797,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3291,(R (R Z6773 u68 68) u75 75),Z3291,Z3291⟩⟩,⟨⟨(R Z1010 u24 24),Z4502,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u39 Z1987 39),Z5443,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2771,(R Z6008 u68 68),Z2771,Z2771⟩,⟨Z3465,(R Z6983 u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z88,Z3756,(R (R Z7587 u64 64) u92 92),Z88⟩,⟨Z1360,Z4672,Z1360,Z1360⟩,⟨(R u108 Z2271 108),Z5570,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u26 Z2950 26),Z6434,(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R u15 Z317 15),Z4013,Z7746,(R u15 Z317 15)⟩,⟨(R u93 Z1580 93),Z4842,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2509 113),Z5719,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R Z3078 u44 44) u64 64),Z6578,(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4349,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1843 u44 44),Z5360,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2650,Z5815,Z2650,Z2650⟩,⟨Z3308,(R (R Z6833 u68 68) u92 92),Z3308,Z3308⟩⟩,⟨⟨(R u93 Z1076 93),Z4527,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z2038 39),Z5467,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2787,Z6064,Z2787,Z2787⟩,⟨Z3527,(R (R Z7112 u24 24) u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3813,(R (R Z7649 u24 24) u88 88),(R Z162 u12 12)⟩,⟨(R (R Z1410 u75 75) u92 92),Z4705,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u45 Z2306 45),Z5586,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z2994 u90 90),(R (R Z6470 u24 24) u88 88),(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4040,(R Z7795 u64 64),(R (R Z374 u16 16) u24 24)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4859,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2525 49),Z5742,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6628 u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z941,Z4383,Z941,Z941⟩,⟨(R u109 Z1905 109),Z5378,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2672,Z5856,Z2672,Z2672⟩,⟨Z3327,(R Z6857 u68 68),Z3327,Z3327⟩⟩,⟨⟨Z1128,Z4544,Z1128,Z1128⟩,⟨Z2071,Z5492,Z2071,Z2071⟩,⟨Z2822,(R (R Z6123 u24 24) u88 88),Z2822,Z2822⟩,⟨Z3589,(R Z7248 u74 74),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3649,(R (R Z7376 u64 64) u75 75),(R u65 Z19 65)⟩,⟨(R Z1195 u88 88),Z4583,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2136,Z5527,Z2136,Z2136⟩,⟨Z2868,(R Z6256 u75 75),Z2868,Z2868⟩⟩,⟨⟨(R u14 Z262 14),Z3878,(R (R (R Z7684 u24 24) u64 64) u88 88),(R u14 Z262 14)⟩,⟨(R u93 Z1486 93),Z4796,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2358 109),Z5679,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3026,(R Z6516 u92 92),Z3026,Z3026⟩⟩,⟨⟨(R u15 Z529 15),Z4278,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1760,Z4889,Z1760,Z1760⟩,⟨(R u49 Z2577 49),Z5777,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z6717 u68 68),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z988,Z4472,Z988,Z988⟩,⟨Z1962,Z5412,Z1962,Z1962⟩,⟨Z2748,(R (R Z5968 u68 68) u75 75),Z2748,Z2748⟩,⟨Z3424,(R Z6958 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3710,(R (R Z7521 u64 64) u92 92),(R u1 Z37 1)⟩,⟨(R u26 Z1315 26),Z4652,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R (R Z2210 u44 44) u47 47),Z5547,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R u49 Z2895 49),Z6384,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3992,(R (R Z7711 u64 64) u92 92),(R Z297 u78 78)⟩,⟨(R u93 Z1535 93),Z4816,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u108 Z2473 108),Z5705,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3048,Z6552,Z3048,Z3048⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4322,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1818,Z5317,Z1818,Z1818⟩,⟨(R u113 Z2615 113),Z5803,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3295,(R (R (R Z6806 u24 24) u68 68) u88 88),Z3295,Z3295⟩⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),Z4510,(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨(R (R u39 Z1998 39) u47 47),Z5449,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨Z2775,(R (R Z6026 u64 64) u68 68),Z2775,Z2775⟩,⟨Z3491,Z7006,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3761,(R (R (R Z7633 u24 24) u88 88) u92 92),(R u1 Z92 1)⟩,⟨Z1370,Z4686,Z1370,Z1370⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5574,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R u26 Z2961 26),Z6444,(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨Z332,Z4023,Z7760,Z332⟩,⟨(R u93 Z1592 93),Z4846,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2513 113),Z5723,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3083,(R Z6598 u64 64),Z3083,Z3083⟩⟩,⟨⟨(R u26 Z898 26),Z4356,(R u26 Z898 26),(R u26 Z898 26)⟩,⟨Z1847,Z5364,Z1847,Z1847⟩,⟨Z2654,Z5843,Z2654,Z2654⟩,⟨Z3312,(R Z6839 u68 68),Z3312,Z3312⟩⟩,⟨⟨Z1091,Z4531,Z1091,Z1091⟩,⟨Z2042,Z5471,Z2042,Z2042⟩,⟨(R u39 Z2793 39),Z6078,(R u39 Z2793 39),(R u39 Z2793 39)⟩,⟨Z3536,(R (R (R Z7117 u24 24) u64 64) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3829,(R (R Z7655 u24 24) u88 88),(R Z166 u12 12)⟩,⟨(R u26 Z1415 26),Z4709,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u109 Z2314 109),Z5657,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z2998 u90 90),(R (R Z6476 u24 24) u88 88),(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨Z383,Z4044,(R Z7807 u64 64),Z383⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4865,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2529 49),Z5746,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6666,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z955,Z4397,Z955,Z955⟩,⟨Z1931,Z5383,Z1931,Z1931⟩,⟨Z2676,Z5860,Z2676,Z2676⟩,⟨Z3335,(R Z6871 u68 68),Z3335,Z3335⟩⟩,⟨⟨(R Z1142 u88 88),Z4548,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2076,Z5496,Z2076,Z2076⟩,⟨Z2835,(R (R (R Z6186 u24 24) u74 74) u88 88),Z2835,Z2835⟩,⟨Z3595,(R (R Z7264 u64 64) u74 74),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3671,(R (R (R Z7501 u24 24) u88 88) u92 92),(R u65 Z23 65)⟩,⟨(R Z1199 u88 88),Z4594,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2158 u44 44) u46 46),Z5533,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨Z2874,(R Z6272 u75 75),Z2874,Z2874⟩⟩,⟨⟨(R u14 Z267 14),Z3882,(R Z7691 u92 92),(R u14 Z267 14)⟩,⟨(R u93 Z1490 93),Z4802,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2381 u78 78),Z5691,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3032,(R Z6526 u92 92),Z3032,Z3032⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4294,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1765,Z4893,Z1765,Z1765⟩,⟨(R u49 Z2587 49),Z5782,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3245,(R (R (R Z6736 u24 24) u68 68) u88 88),Z3245,Z3245⟩⟩,⟨⟨Z993,Z4487,Z993,Z993⟩,⟨Z1971,Z5416,Z1971,Z1971⟩,⟨Z2757,(R (R (R Z5984 u24 24) u68 68) u88 88),Z2757,Z2757⟩,⟨Z3454,(R (R Z6973 u24 24) u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,(R Z7538 u64 64),(R u1 Z41 1)⟩,⟨(R u26 Z1322 26),Z4660,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u108 Z2217 108),Z5553,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u113 Z2921 113),(R (R Z6402 u24 24) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u15 Z302 15),Z4002,(R (R Z7732 u64 64) u92 92),(R u15 Z302 15)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z4821,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u108 (R u80 Z2480 80) 108),Z5710,(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨Z3052,Z6562,Z3052,Z3052⟩⟩,⟨⟨(R u80 (R (R Z827 u78 78) u79 79) 80),Z4328,(R u80 (R (R Z827 u78 78) u79 79) 80),(R u80 (R (R Z827 u78 78) u79 79) 80)⟩,⟨Z1824,Z5335,Z1824,Z1824⟩,⟨Z2633,Z5807,Z2633,Z2633⟩,⟨Z3299,(R (R (R Z6820 u24 24) u68 68) u88 88),Z3299,Z3299⟩⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),Z4514,(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨Z2030,Z5457,Z2030,Z2030⟩,⟨Z2779,(R Z6035 u74 74),Z2779,Z2779⟩,⟨Z3500,(R Z7030 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3765,(R (R (R Z7638 u24 24) u88 88) u92 92),(R u1 Z104 1)⟩,⟨Z1382,Z4695,Z1382,Z1382⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5578,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z2973,(R (R (R Z6451 u24 24) u88 88) u92 92),Z2973,Z2973⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4029,Z7773,(R (R Z350 u79 79) u103 103)⟩,⟨(R (R (R Z1628 u24 24) u30 30) u64 64),Z4850,(R (R (R Z1628 u24 24) u30 30) u64 64),(R (R (R Z1628 u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2517 113),Z5734,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u108 Z3090 108),Z6608,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z925,Z4364,Z925,Z925⟩,⟨(R u108 Z1855 108),Z5369,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2662,Z5847,Z2662,Z2662⟩,⟨Z3316,(R Z6845 u68 68),Z3316,Z3316⟩⟩,⟨⟨Z1105,Z4536,Z1105,Z1105⟩,⟨Z2046,Z5476,Z2046,Z2046⟩,⟨(R u39 Z2797 39),Z6092,(R u39 Z2797 39),(R u39 Z2797 39)⟩,⟨Z3543,Z7133,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3850,(R (R Z7662 u24 24) u88 88),(R u1 Z206 1)⟩,⟨Z1422,Z4722,Z1422,Z1422⟩,⟨(R u109 Z2318 109),Z5661,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3003,(R (R Z6484 u24 24) u88 88),Z3003,Z3003⟩⟩,⟨⟨(R u1 Z408 1),Z4048,(R Z7841 u64 64),(R u1 Z408 1)⟩,⟨Z1712,Z4870,Z1712,Z1712⟩,⟨(R u113 Z2550 113),Z5750,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z6688 u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z967,Z4404,Z967,Z967⟩,⟨Z1940,Z5387,Z1940,Z1940⟩,⟨Z2680,Z5864,Z2680,Z2680⟩,⟨Z3351,(R (R Z6880 u64 64) u68 68),Z3351,Z3351⟩⟩,⟨⟨Z1146,Z4552,Z1146,Z1146⟩,⟨(R Z2080 u103 103),Z5500,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R Z2839 u103 103),(R Z6212 u74 74),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3615,(R (R (R Z7320 u24 24) u75 75) u88 88),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3680,(R (R Z7506 u24 24) u88 88),(R u65 Z27 65)⟩,⟨(R u29 (R u26 Z1261 26) 29),Z4604,(R u29 (R u26 Z1261 26) 29),(R u29 (R u26 Z1261 26) 29)⟩,⟨(R u108 Z2165 108),Z5538,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2883,(R Z6284 u75 75),Z2883,Z2883⟩⟩,⟨⟨Z283,Z3886,(R Z7699 u92 92),Z283⟩,⟨(R u93 Z1494 93),Z4807,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R (R (R Z2456 u44 44) u46 46) u47 47) u64 64),Z5697,(R (R (R (R Z2456 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2456 u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3038,(R (R Z6532 u64 64) u92 92),Z3038,Z3038⟩⟩,⟨⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),Z4300,(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R u39 Z1784 39),Z4897,(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u49 Z2591 49),Z5786,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3259,(R (R Z6756 u68 68) u74 74),Z3259,Z3259⟩⟩,⟨⟨Z1003,Z4495,Z1003,Z1003⟩,⟨Z1975,Z5424,Z1975,Z1975⟩,⟨Z2764,(R Z5992 u68 68),Z2764,Z2764⟩,⟨Z3460,(R (R Z6978 u24 24) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,(R (R Z7572 u24 24) u88 88),(R u65 Z67 65)⟩,⟨(R (R u26 Z1329 26) u30 30),Z4666,(R (R u26 Z1329 26) u30 30),(R (R u26 Z1329 26) u30 30)⟩,⟨Z2232,Z5558,Z2232,Z2232⟩,⟨(R u113 Z2939 113),Z6414,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z4008,Z7739,(R u39 (R u15 Z309 15) 39)⟩,⟨(R u29 Z1566 29),Z4825,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2505 49),Z5714,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3067,(R Z6568 u64 64),Z3067,Z3067⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4341,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1831,Z5354,Z1831,Z1831⟩,⟨Z2646,Z5811,Z2646,Z2646⟩,⟨Z3303,(R (R (R (R Z6828 u24 24) u64 64) u68 68) u88 88),Z3303,Z3303⟩⟩,⟨⟨(R u29 Z1056 29),Z4518,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u39 Z2034 39),Z5461,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2783,(R (R Z6054 u24 24) u88 88),Z2783,Z2783⟩,⟨Z3512,(R (R (R Z7107 u24 24) u88 88) u92 92),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3793,(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),(R (R Z139 u68 68) u75 75)⟩,⟨Z1404,Z4700,Z1404,Z1404⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5582,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z2984,(R (R Z6458 u24 24) u88 88),Z2984,Z2984⟩⟩,⟨⟨Z354,Z4035,Z7785,Z354⟩,⟨(R u80 Z1642 80),Z4855,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2521 113),Z5738,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3105,Z6620,Z3105,Z3105⟩⟩,⟨⟨Z932,Z4374,Z932,Z932⟩,⟨(R Z1867 u68 68),Z5373,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2667,Z5852,Z2667,Z2667⟩,⟨Z3320,(R Z6850 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R (R Z1119 u24 24) u30 30),Z4540,(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨Z2050,Z5480,Z2050,Z2050⟩,⟨Z2815,(R Z6100 u64 64),Z2815,Z2815⟩,⟨Z3569,(R Z7162 u64 64),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3861,(R (R (R Z7666 u24 24) u64 64) u88 88),(R u65 Z233 65)⟩,⟨Z1431,Z4730,Z1431,Z1431⟩,⟨(R u109 Z2322 109),Z5669,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3008,(R (R (R Z6492 u24 24) u64 64) u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u26 (R u14 Z465 14) 26),Z4265,(R u26 (R u14 Z465 14) 26),(R u26 (R u14 Z465 14) 26)⟩,⟨Z1735,Z4874,Z1735,Z1735⟩,⟨(R u113 Z2554 113),Z5757,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3205,(R Z6698 u64 64),Z3205,Z3205⟩⟩,⟨⟨Z971,Z4414,Z971,Z971⟩,⟨(R Z1948 u46 46),Z5399,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u113 Z2719 113),Z5868,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3359,(R Z6890 u92 92),Z3359,Z3359⟩⟩,⟨⟨Z1167,Z4568,Z1167,Z1167⟩,⟨(R u45 Z2089 45),Z5504,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2846,(R (R Z6230 u64 64) u74 74),Z2846,Z2846⟩,⟨Z3619,(R (R (R Z7341 u24 24) u75 75) u88 88),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3641,(R Z7356 u75 75),(R u1 Z8 1)⟩,⟨(R Z1173 u24 24),Z4576,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z2116 109),Z5521,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R (R Z6246 u24 24) u75 75) u88 88),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u14 Z256 14),Z3875,(R (R Z7680 u24 24) u88 88),(R u14 Z256 14)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u30 30),Z4792,(R (R u29 (R Z1483 u13 13) 29) u30 30),(R (R u29 (R Z1483 u13 13) 29) u30 30)⟩,⟨(R u109 Z2328 109),Z5676,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3022,(R Z6502 u92 92),Z3022,Z3022⟩⟩,⟨⟨(R u15 Z524 15),Z4272,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1755,Z4886,Z1755,Z1755⟩,⟨Z2574,Z5770,Z2574,Z2574⟩,⟨Z3211,(R Z6710 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z984,Z4469,Z984,Z984⟩,⟨Z1957,Z5409,Z1957,Z1957⟩,⟨Z2738,(R (R Z5907 u24 24) u88 88),Z2738,Z2738⟩,⟨Z3395,(R (R Z6947 u24 24) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3706,(R (R (R Z7511 u24 24) u64 64) u88 88),(R u65 Z34 65)⟩,⟨(R u26 Z1309 26),Z4618,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2204,Z5544,Z2204,Z2204⟩,⟨(R Z2891 u88 88),(R (R Z6354 u24 24) u88 88),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R Z294 u78 78),Z3988,(R Z7707 u92 92),(R Z294 u78 78)⟩,⟨(R u93 Z1499 93),Z4812,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z5702,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3045,Z6540,Z3045,Z3045⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z4312,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R Z1814 u103 103),Z4902,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2612 113),Z5798,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3292,(R (R (R Z6794 u24 24) u68 68) u88 88),Z3292,Z3292⟩⟩,⟨⟨(R Z1011 u24 24),Z4504,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u39 Z1990 39),Z5444,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2772,(R Z6016 u68 68),Z2772,Z2772⟩,⟨Z3467,(R Z6984 u92 92),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3758,Z7589,(R u1 Z89 1)⟩,⟨Z1362,Z4673,Z1362,Z1362⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5571,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u26 Z2953 26),Z6436,(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4015,(R Z7747 u64 64),(R u39 (R u15 Z318 15) 39)⟩,⟨(R u93 Z1581 93),Z4843,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2510 113),Z5720,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3079,Z6580,Z3079,Z3079⟩⟩,⟨⟨Z883,Z4351,Z883,Z883⟩,⟨(R Z1844 u44 44),Z5361,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2651,Z5816,Z2651,Z2651⟩,⟨Z3309,(R (R Z6834 u68 68) u92 92),Z3309,Z3309⟩⟩,⟨⟨(R u93 Z1077 93),Z4528,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z2039 39),Z5468,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2789,Z6066,Z2789,Z2789⟩,⟨Z3528,(R (R Z7114 u24 24) u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3817,(R (R (R Z7651 u24 24) u64 64) u88 88),(R Z163 u12 12)⟩,⟨(R (R Z1411 u75 75) u92 92),Z4706,(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u45 Z2307 45),Z5653,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z2995 u90 90),(R (R Z6471 u24 24) u88 88),(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4041,(R Z7796 u64 64),(R (R Z377 u16 16) u24 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4861,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2526 49),Z5743,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6656,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z945,Z4386,Z945,Z945⟩,⟨(R u109 Z1906 109),Z5379,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2673,Z5857,Z2673,Z2673⟩,⟨Z3328,(R Z6860 u68 68),Z3328,Z3328⟩⟩,⟨⟨Z1138,Z4545,Z1138,Z1138⟩,⟨Z2072,Z5493,Z2072,Z2072⟩,⟨Z2828,(R (R Z6124 u24 24) u88 88),Z2828,Z2828⟩,⟨Z3591,(R Z7249 u74 74),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3652,(R (R Z7387 u64 64) u75 75),(R u65 Z20 65)⟩,⟨(R Z1196 u88 88),Z4584,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2146,Z5529,Z2146,Z2146⟩,⟨Z2869,(R Z6258 u75 75),Z2869,Z2869⟩⟩,⟨⟨Z263,Z3879,(R (R (R Z7686 u24 24) u64 64) u88 88),Z263⟩,⟨(R u93 Z1487 93),Z4797,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2360 109),Z5688,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3029,(R Z6518 u92 92),Z3029,Z3029⟩⟩,⟨⟨(R u15 Z530 15),Z4280,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1761,Z4890,Z1761,Z1761⟩,⟨(R u49 Z2578 49),Z5779,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R Z3237 u47 47),(R (R (R Z6719 u24 24) u68 68) u88 88),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z989,Z4476,Z989,Z989⟩,⟨Z1963,Z5413,Z1963,Z1963⟩,⟨Z2749,(R Z5978 u68 68),Z2749,Z2749⟩,⟨Z3427,(R (R Z6959 u24 24) u88 88),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3713,Z7526,(R u1 Z38 1)⟩,⟨(R u26 Z1316 26),Z4653,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R (R Z2211 u44 44) u47 47),Z5548,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R u49 Z2907 49),Z6392,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3994,(R (R Z7722 u64 64) u92 92),(R Z298 u78 78)⟩,⟨Z1553,Z4817,Z1553,Z1553⟩,⟨(R u108 (R u80 Z2474 80) 108),Z5706,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3049,Z6554,Z3049,Z3049⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4324,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1819,Z5322,Z1819,Z1819⟩,⟨(R u113 Z2616 113),Z5804,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3296,(R (R Z6817 u64 64) u68 68),Z3296,Z3296⟩⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z4511,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R (R u39 Z1999 39) u47 47),Z5451,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨Z2776,(R (R Z6027 u64 64) u68 68),Z2776,Z2776⟩,⟨Z3495,Z7007,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3762,(R (R (R Z7634 u24 24) u88 88) u92 92),(R u1 Z99 1)⟩,⟨Z1376,Z4691,Z1376,Z1376⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5575,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u26 Z2962 26),(R Z6446 u64 64),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R Z347 u79 79),Z4024,(R Z7762 u64 64),(R Z347 u79 79)⟩,⟨(R u93 Z1594 93),Z4847,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2514 113),Z5724,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u108 Z3084 108),(R Z6599 u64 64),(R u108 Z3084 108),(R u108 Z3084 108)⟩⟩,⟨⟨Z906,Z4358,Z906,Z906⟩,⟨(R u108 Z1849 108),Z5366,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2659,Z5844,Z2659,Z2659⟩,⟨Z3313,(R Z6840 u68 68),Z3313,Z3313⟩⟩,⟨⟨Z1095,Z4532,Z1095,Z1095⟩,⟨Z2043,Z5472,Z2043,Z2043⟩,⟨Z2794,Z6080,Z2794,Z2794⟩,⟨Z3538,(R Z7120 u92 92),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3830,(R (R Z7657 u24 24) u88 88),(R Z167 u12 12)⟩,⟨(R u26 Z1417 26),Z4710,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u109 Z2315 109),Z5658,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2999,(R (R Z6478 u24 24) u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u80 Z388 80),Z4045,(R Z7814 u64 64),(R u80 Z388 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4866,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2530 49),Z5747,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3158,Z6668,Z3158,Z3158⟩⟩,⟨⟨Z957,Z4401,Z957,Z957⟩,⟨Z1934,Z5384,Z1934,Z1934⟩,⟨Z2677,Z5861,Z2677,Z2677⟩,⟨Z3337,(R Z6872 u68 68),Z3337,Z3337⟩⟩,⟨⟨(R Z1143 u88 88),Z4549,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2077 u103 103),Z5497,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R Z2836 u103 103),(R (R (R Z6188 u24 24) u74 74) u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z3596,(R (R Z7271 u64 64) u74 74),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,(R (R Z7502 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z1200,Z4596,Z1200,Z1200⟩,⟨(R (R Z2159 u44 44) u46 46),Z5535,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z2877,(R Z6276 u75 75),Z2877,Z2877⟩⟩,⟨⟨Z270,Z3883,(R Z7692 u92 92),Z270⟩,⟨(R u93 Z1491 93),Z4803,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2411 109),Z5692,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3034,(R Z6528 u92 92),Z3034,Z3034⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4295,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u39 Z1770 39),Z4894,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2588 49),Z5783,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3246,(R (R Z6737 u68 68) u92 92),Z3246,Z3246⟩⟩,⟨⟨Z997,Z4488,Z997,Z997⟩,⟨Z1972,Z5417,Z1972,Z1972⟩,⟨Z2759,(R (R Z5986 u68 68) u92 92),Z2759,Z2759⟩,⟨Z3455,(R (R Z6974 u24 24) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3722,Z7564,(R u1 Z42 1)⟩,⟨(R u26 Z1323 26),Z4662,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u108 Z2220 108),Z5554,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u113 Z2928 113),(R (R Z6404 u24 24) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u15 Z305 15),Z4004,Z7733,(R u15 Z305 15)⟩,⟨(R u29 Z1557 29),Z4822,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u80 Z2481 80),Z5711,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3054,Z6564,Z3054,Z3054⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4331,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1825,Z5337,Z1825,Z1825⟩,⟨Z2639,Z5808,Z2639,Z2639⟩,⟨Z3300,(R (R (R Z6821 u24 24) u68 68) u88 88),Z3300,Z3300⟩⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),Z4515,(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨(R u39 Z2031 39),Z5458,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2780,(R Z6038 u75 75),Z2780,Z2780⟩,⟨Z3503,(R (R (R Z7041 u24 24) u74 74) u88 88),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3769,(R (R (R Z7639 u24 24) u88 88) u92 92),(R u65 Z126 65)⟩,⟨Z1383,Z4696,Z1383,Z1383⟩,⟨(R u108 Z2282 108),Z5579,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z2975,(R (R (R Z6452 u24 24) u88 88) u92 92),Z2975,Z2975⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4031,Z7774,(R (R Z351 u79 79) u103 103)⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),Z4852,(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2518 113),Z5735,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u108 Z3092 108),Z6612,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z928,Z4366,Z928,Z928⟩,⟨Z1856,Z5370,Z1856,Z1856⟩,⟨Z2663,Z5848,Z2663,Z2663⟩,⟨Z3317,(R Z6846 u68 68),Z3317,Z3317⟩⟩,⟨⟨Z1114,Z4537,Z1114,Z1114⟩,⟨Z2047,Z5477,Z2047,Z2047⟩,⟨Z2802,Z6094,Z2802,Z2802⟩,⟨Z3563,Z7148,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3854,(R (R Z7663 u24 24) u88 88),(R u65 Z221 65)⟩,⟨(R u26 Z1424 26),Z4724,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u109 Z2319 109),Z5662,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3005,(R (R Z6486 u24 24) u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u1 Z421 1),Z4254,(R Z7842 u64 64),(R u1 Z421 1)⟩,⟨Z1723,Z4871,Z1723,Z1723⟩,⟨(R u113 Z2551 113),Z5751,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3195,Z6690,Z3195,Z3195⟩⟩,⟨⟨Z968,Z4408,Z968,Z968⟩,⟨Z1943,Z5388,Z1943,Z1943⟩,⟨(R u49 Z2682 49),Z5865,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3352,(R (R Z6882 u64 64) u68 68),Z3352,Z3352⟩⟩,⟨⟨(R Z1147 u88 88),Z4556,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2081 u103 103),Z5501,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2840,(R Z6216 u74 74),Z2840,Z2840⟩,⟨Z3616,(R Z7324 u75 75),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3682,(R (R Z7507 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R u93 Z1292 93),Z4608,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2174 108),Z5539,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2887,(R Z6286 u75 75),Z2887,Z2887⟩⟩,⟨⟨Z285,Z3930,(R Z7700 u92 92),Z285⟩,⟨(R u93 Z1495 93),Z4808,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R (R (R Z2457 u16 16) u44 44) u46 46) u47 47),Z5698,(R (R (R (R Z2457 u16 16) u44 44) u46 46) u47 47),(R (R (R (R Z2457 u16 16) u44 44) u46 46) u47 47)⟩,⟨Z3041,Z6534,Z3041,Z3041⟩⟩,⟨⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),Z4302,(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨Z1785,Z4898,Z1785,Z1785⟩,⟨(R u113 Z2602 113),Z5787,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3260,(R (R Z6769 u68 68) u75 75),Z3260,Z3260⟩⟩,⟨⟨Z1004,Z4496,Z1004,Z1004⟩,⟨Z1976,Z5425,Z1976,Z1976⟩,⟨Z2768,(R Z5996 u68 68),Z2768,Z2768⟩,⟨Z3462,(R (R Z6979 u24 24) u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3737,(R (R Z7575 u24 24) u88 88),(R u65 Z68 65)⟩,⟨(R (R u26 Z1330 26) u30 30),Z4668,(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R Z2241 u75 75),Z5567,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z2942,Z6416,Z2942,Z2942⟩⟩,⟨⟨(R u39 Z310 39),Z4009,(R Z7740 u64 64),(R u39 Z310 39)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z4838,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2506 113),Z5715,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3073 u44 44) u64 64),Z6570,(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4342,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1834,Z5356,Z1834,Z1834⟩,⟨Z2647,Z5812,Z2647,Z2647⟩,⟨Z3304,(R (R Z6829 u68 68) u92 92),Z3304,Z3304⟩⟩,⟨⟨(R u29 Z1057 29),Z4520,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u39 Z2035 39),Z5462,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2784,(R (R Z6056 u24 24) u88 88),Z2784,Z2784⟩,⟨Z3517,(R (R Z7108 u24 24) u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z151,Z3794,(R (R Z7643 u24 24) u88 88),Z151⟩,⟨(R (R Z1407 u75 75) u92 92),Z4702,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5583,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z2986,(R (R Z6460 u24 24) u88 88),Z2986,Z2986⟩⟩,⟨⟨Z357,Z4036,(R Z7786 u64 64),Z357⟩,⟨(R u80 Z1648 80),Z4856,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2522,Z5739,Z2522,Z2522⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6622,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z933 u90 90),Z4376,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1871,Z5375,Z1871,Z1871⟩,⟨Z2669,Z5853,Z2669,Z2669⟩,⟨Z3321,(R Z6853 u68 68),Z3321,Z3321⟩⟩,⟨⟨(R Z1120 u30 30),Z4541,(R Z1120 u30 30),(R Z1120 u30 30)⟩,⟨Z2068,Z5489,Z2068,Z2068⟩,⟨Z2817,Z6114,Z2817,Z2817⟩,⟨Z3570,(R (R (R Z7203 u24 24) u74 74) u88 88),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z244,Z3866,(R (R Z7673 u24 24) u88 88),Z244⟩,⟨(R u29 Z1473 29),Z4732,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2323 109),Z5670,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3009,(R Z6495 u92 92),Z3009,Z3009⟩⟩,⟨⟨(R u14 Z466 14),Z4266,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1736,Z4875,Z1736,Z1736⟩,⟨(R u113 Z2555 113),Z5758,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3206,Z6702,Z3206,Z3206⟩⟩,⟨⟨Z972,Z4416,Z972,Z972⟩,⟨(R Z1949 u46 46),Z5401,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2731,Z5869,Z2731,Z2731⟩,⟨Z3372,(R Z6900 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R Z1169 u24 24),Z4571,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u45 Z2095 45),Z5505,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2852,(R (R Z6232 u64 64) u74 74),Z2852,Z2852⟩,⟨Z3620,(R (R (R (R Z7342 u24 24) u64 64) u75 75) u88 88),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3642,(R Z7362 u75 75),(R u1 Z11 1)⟩,⟨Z1186,Z4579,Z1186,Z1186⟩,⟨(R u109 Z2121 109),Z5525,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R (R Z6248 u24 24) u75 75) u88 88),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u14 Z258 14),Z3876,(R (R (R Z7681 u24 24) u64 64) u88 88),(R u14 Z258 14)⟩,⟨(R u93 Z1484 93),Z4794,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2356 109),Z5677,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3023,(R Z6510 u92 92),Z3023,Z3023⟩⟩,⟨⟨(R u15 Z525 15),Z4274,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1756,Z4887,Z1756,Z1756⟩,⟨Z2575,Z5774,Z2575,Z2575⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z6711 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z985,Z4470,Z985,Z985⟩,⟨Z1960,Z5410,Z1960,Z1960⟩,⟨Z2745,Z5947,Z2745,Z2745⟩,⟨Z3397,Z6949,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z35,Z3707,(R Z7516 u92 92),Z35⟩,⟨(R u26 Z1310 26),Z4620,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2205,Z5545,Z2205,Z2205⟩,⟨(R Z2892 u88 88),(R (R Z6356 u24 24) u88 88),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R Z295 u78 78),Z3990,(R Z7708 u92 92),(R Z295 u78 78)⟩,⟨(R u93 Z1528 93),Z4814,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u80 Z2470 80),Z5703,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3046,Z6546,Z3046,Z3046⟩⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),Z4314,(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨Z1815,Z4903,Z1815,Z1815⟩,⟨(R u113 Z2613 113),Z5801,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3293,(R Z6801 u68 68),Z3293,Z3293⟩⟩,⟨⟨(R Z1015 u24 24),Z4506,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u39 Z1993 39),Z5447,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2773,(R Z6020 u68 68),Z2773,Z2773⟩,⟨Z3488,(R (R Z6991 u64 64) u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3759,(R Z7611 u64 64),(R u1 Z90 1)⟩,⟨Z1368,Z4675,Z1368,Z1368⟩,⟨(R u108 Z2273 108),Z5572,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2958,Z6440,Z2958,Z2958⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4016,Z7757,(R u39 (R u15 Z320 15) 39)⟩,⟨(R u93 Z1583 93),Z4844,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2511 113),Z5721,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3080,Z6594,Z3080,Z3080⟩⟩,⟨⟨(R u26 Z894 26),Z4352,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1845,Z5362,Z1845,Z1845⟩,⟨Z2652,Z5838,Z2652,Z2652⟩,⟨Z3310,(R (R Z6837 u68 68) u92 92),Z3310,Z3310⟩⟩,⟨⟨(R u93 Z1082 93),Z4529,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z2040 39),Z5469,(R u39 Z2040 39),(R u39 Z2040 39)⟩,⟨(R u39 Z2790 39),Z6070,(R u39 Z2790 39),(R u39 Z2790 39)⟩,⟨Z3531,(R (R Z7115 u24 24) u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z164,Z3823,(R (R Z7652 u24 24) u88 88),Z164⟩,⟨(R Z1412 u75 75),Z4707,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47),Z5654,(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47)⟩,⟨(R Z2996 u90 90),(R (R Z6472 u24 24) u88 88),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4042,Z7805,(R (R Z378 u16 16) u24 24)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4863,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2527 49),Z5744,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6660,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z953,Z4394,Z953,Z953⟩,⟨(R Z1920 u103 103),Z5380,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2674,Z5858,Z2674,Z2674⟩,⟨Z3331,(R Z6861 u68 68),Z3331,Z3331⟩⟩,⟨⟨Z1139,Z4546,Z1139,Z1139⟩,⟨Z2073,Z5494,Z2073,Z2073⟩,⟨Z2831,(R Z6166 u64 64),Z2831,Z2831⟩,⟨Z3593,(R Z7257 u74 74),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3654,(R (R Z7396 u64 64) u75 75),(R u65 Z21 65)⟩,⟨(R Z1197 u88 88),Z4587,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2156,Z5531,Z2156,Z2156⟩,⟨Z2871,(R Z6262 u75 75),Z2871,Z2871⟩⟩,⟨⟨(R u14 Z264 14),Z3880,(R Z7688 u92 92),(R u14 Z264 14)⟩,⟨(R u93 Z1488 93),Z4798,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2361 109),Z5689,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3030,(R Z6520 u92 92),Z3030,Z3030⟩⟩,⟨⟨(R u15 Z531 15),Z4288,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1762,Z4891,Z1762,Z1762⟩,⟨(R u49 Z2579 49),Z5780,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3242,(R (R Z6720 u68 68) u92 92),Z3242,Z3242⟩⟩,⟨⟨Z991,Z4478,Z991,Z991⟩,⟨Z1966,Z5414,Z1966,Z1966⟩,⟨Z2750,(R Z5980 u68 68),Z2750,Z2750⟩,⟨Z3451,(R (R (R Z6971 u24 24) u88 88) u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3715,Z7533,(R u1 Z39 1)⟩,⟨(R u26 Z1317 26),Z4655,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R (R Z2212 u44 44) u47 47),Z5549,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u49 Z2908 49),(R Z6399 u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3995,(R Z7724 u92 92),(R Z299 u78 78)⟩,⟨(R u29 Z1554 29),Z4819,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u108 Z2478 108),Z5707,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3050,Z6556,Z3050,Z3050⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4325,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1821,Z5326,Z1821,Z1821⟩,⟨(R u113 Z2617 113),Z5805,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3297,(R (R (R (R Z6818 u24 24) u68 68) u88 88) u92 92),Z3297,Z3297⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z4512,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R (R u39 Z2001 39) u47 47),Z5454,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨Z2777,(R (R Z6028 u64 64) u68 68),Z2777,Z2777⟩,⟨Z3496,Z7014,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3763,(R (R (R Z7635 u24 24) u88 88) u92 92),(R u1 Z102 1)⟩,⟨Z1380,Z4693,Z1380,Z1380⟩,⟨(R u108 Z2279 108),Z5576,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u26 Z2964 26),(R Z6448 u64 64),(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4025,(R Z7767 u64 64),(R (R Z348 u79 79) u103 103)⟩,⟨Z1606,Z4848,Z1606,Z1606⟩,⟨(R u113 Z2515 113),Z5732,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u108 Z3086 108),(R Z6600 u64 64),(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨Z921,Z4360,Z921,Z921⟩,⟨Z1850,Z5367,Z1850,Z1850⟩,⟨Z2660,Z5845,Z2660,Z2660⟩,⟨Z3314,(R Z6842 u68 68),Z3314,Z3314⟩⟩,⟨⟨Z1101,Z4533,Z1101,Z1101⟩,⟨Z2044,Z5474,Z2044,Z2044⟩,⟨(R u39 Z2795 39),Z6084,(R u39 Z2795 39),(R u39 Z2795 39)⟩,⟨Z3540,(R Z7126 u92 92),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3835,(R (R (R Z7659 u24 24) u64 64) u88 88),(R u1 Z195 1)⟩,⟨Z1418,Z4712,Z1418,Z1418⟩,⟨(R u109 Z2316 109),Z5659,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3000,(R (R Z6480 u24 24) u88 88),Z3000,Z3000⟩⟩,⟨⟨(R u80 Z394 80),Z4046,(R Z7817 u64 64),(R u80 Z394 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4867,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2532 49),Z5748,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z6672 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z959,Z4402,Z959,Z959⟩,⟨Z1936,Z5385,Z1936,Z1936⟩,⟨Z2678,Z5862,Z2678,Z2678⟩,⟨Z3339,(R (R Z6873 u64 64) u68 68),Z3339,Z3339⟩⟩,⟨⟨(R Z1144 u88 88),Z4550,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2078 u103 103),Z5498,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R Z2837 u103 103),(R (R Z6192 u74 74) u92 92),(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨Z3613,(R (R Z7291 u64 64) u74 74),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3675,(R (R Z7503 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z1254,Z4601,Z1254,Z1254⟩,⟨(R Z2161 u46 46),Z5536,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2878,(R Z6278 u75 75),Z2878,Z2878⟩⟩,⟨⟨Z276,Z3884,(R (R Z7696 u64 64) u92 92),Z276⟩,⟨(R u93 Z1492 93),Z4804,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2420 109),Z5693,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3035,(R (R Z6530 u64 64) u92 92),Z3035,Z3035⟩⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),Z4296,(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨(R u39 Z1782 39),Z4895,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2589 49),Z5784,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3254,(R (R Z6754 u68 68) u74 74),Z3254,Z3254⟩⟩,⟨⟨Z998,Z4492,Z998,Z998⟩,⟨Z1973,Z5420,Z1973,Z1973⟩,⟨Z2762,(R (R Z5987 u68 68) u92 92),Z2762,Z2762⟩,⟨Z3456,(R (R Z6976 u24 24) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3724,(R (R (R Z7567 u24 24) u88 88) u92 92),(R u1 Z44 1)⟩,⟨(R u26 Z1327 26),Z4663,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u108 Z2223 108),Z5555,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u113 Z2933 113),(R Z6408 u92 92),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u39 Z307 39),Z4006,Z7735,(R u39 Z307 39)⟩,⟨(R u29 Z1564 29),Z4823,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2490 49),Z5712,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3056,(R Z6566 u64 64),Z3056,Z3056⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4334,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1828,Z5339,Z1828,Z1828⟩,⟨Z2644,Z5809,Z2644,Z2644⟩,⟨Z3301,(R (R (R Z6823 u24 24) u68 68) u88 88),Z3301,Z3301⟩⟩,⟨⟨Z1042,Z4516,Z1042,Z1042⟩,⟨(R u39 Z2032 39),Z5459,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2781,Z6046,Z2781,Z2781⟩,⟨Z3505,(R (R Z7083 u24 24) u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3773,(R (R (R Z7640 u24 24) u88 88) u92 92),(R u65 Z127 65)⟩,⟨Z1386,Z4697,Z1386,Z1386⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5580,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z2978,(R (R Z6454 u24 24) u88 88),Z2978,Z2978⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4032,(R Z7775 u64 64),(R (R Z352 u79 79) u103 103)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),Z4853,(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2519 113),Z5736,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u108 Z3095 108),Z6614,(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨(R Z930 u90 90),Z4367,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u108 Z1858 108),Z5371,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2664,Z5850,Z2664,Z2664⟩,⟨Z3318,(R (R Z6847 u64 64) u68 68),Z3318,Z3318⟩⟩,⟨⟨(R (R Z1116 u24 24) u30 30),Z4538,(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,⟨Z2048,Z5478,Z2048,Z2048⟩,⟨Z2805,(R Z6098 u64 64),Z2805,Z2805⟩,⟨Z3564,Z7150,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3857,(R (R Z7664 u24 24) u88 88),(R u65 Z227 65)⟩,⟨(R u26 Z1426 26),Z4726,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u109 Z2320 109),Z5666,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3006,(R (R Z6488 u24 24) u88 88),Z3006,Z3006⟩⟩,⟨⟨(R u65 Z452 65),Z4256,(R Z7847 u64 64),(R u65 Z452 65)⟩,⟨Z1725,Z4872,Z1725,Z1725⟩,⟨(R u113 Z2552 113),Z5752,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3196,Z6694,Z3196,Z3196⟩⟩,⟨⟨Z969,Z4410,Z969,Z969⟩,⟨(R Z1945 u46 46),Z5389,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u113 Z2708 113),Z5866,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3355,(R (R Z6883 u64 64) u68 68),Z3355,Z3355⟩⟩,⟨⟨Z1148,Z4563,Z1148,Z1148⟩,⟨Z2082,Z5502,Z2082,Z2082⟩,⟨Z2841,(R Z6220 u74 74),Z2841,Z2841⟩,⟨Z3617,(R (R (R (R Z7332 u24 24) u75 75) u88 88) u92 92),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3684,(R (R Z7508 u24 24) u88 88),(R u65 Z29 65)⟩,⟨(R u93 Z1293 93),Z4610,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2176 108),Z5540,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z2888 u88 88),(R Z6288 u75 75),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z286,Z3946,(R Z7703 u92 92),Z286⟩,⟨(R u93 Z1496 93),Z4809,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47) u64 64),Z5699,(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47) u64 64),(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3042,Z6535,Z3042,Z3042⟩⟩,⟨⟨(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),Z4306,(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46)⟩,⟨Z1789,Z4899,Z1789,Z1789⟩,⟨(R u113 Z2603 113),Z5788,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3261,(R (R Z6770 u68 68) u75 75),Z3261,Z3261⟩⟩,⟨⟨Z1005,Z4497,Z1005,Z1005⟩,⟨(R u39 Z1983 39),Z5426,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2769,(R Z6000 u68 68),Z2769,Z2769⟩,⟨Z3463,(R (R (R Z6981 u24 24) u64 64) u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3738,(R (R Z7576 u24 24) u88 88),(R u65 Z71 65)⟩,⟨(R (R u26 Z1332 26) u30 30),Z4670,(R (R u26 Z1332 26) u30 30),(R (R u26 Z1332 26) u30 30)⟩,⟨(R u108 Z2269 108),Z5568,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2946,Z6426,Z2946,Z2946⟩⟩,⟨⟨(R u15 Z314 15),Z4011,Z7742,(R u15 Z314 15)⟩,⟨(R u29 Z1568 29),Z4839,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2507 113),Z5716,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3075 u44 44) u64 64),Z6571,(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4344,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1837,Z5357,Z1837,Z1837⟩,⟨Z2648,Z5813,Z2648,Z2648⟩,⟨Z3305,(R (R Z6830 u68 68) u92 92),Z3305,Z3305⟩⟩,⟨⟨Z1065,Z4525,Z1065,Z1065⟩,⟨(R u39 Z2036 39),Z5463,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z2785,(R Z6058 u92 92),Z2785,Z2785⟩,⟨Z3521,(R (R Z7109 u24 24) u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z153,Z3799,(R (R Z7644 u24 24) u88 88),Z153⟩,⟨(R Z1408 u92 92),Z4703,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5584,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z2989,(R (R Z6462 u24 24) u88 88),Z2989,Z2989⟩⟩,⟨⟨Z360,Z4038,Z7788,Z360⟩,⟨(R (R Z1654 u88 88) u92 92),Z4857,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2523 49),Z5740,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6626 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z934 u90 90),Z4377,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5376,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2670,Z5854,Z2670,Z2670⟩,⟨Z3323,(R Z6854 u68 68),Z3323,Z3323⟩⟩,⟨⟨(R (R Z1121 u24 24) u30 30),Z4542,(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨Z2069,Z5490,Z2069,Z2069⟩,⟨Z2818,Z6118,Z2818,Z2818⟩,⟨Z3572,(R (R Z7214 u64 64) u74 74),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z247,Z3868,(R (R Z7674 u24 24) u88 88),Z247⟩,⟨(R u29 Z1474 29),Z4785,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2324 109),Z5671,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3012,(R Z6496 u92 92),Z3012,Z3012⟩⟩,⟨⟨(R u26 (R u14 Z476 14) 26),Z4269,(R u26 (R u14 Z476 14) 26),(R u26 (R u14 Z476 14) 26)⟩,⟨Z1737,Z4883,Z1737,Z1737⟩,⟨(R u113 Z2556 113),Z5759,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3207,Z6704,Z3207,Z3207⟩⟩,⟨⟨Z979,Z4418,Z979,Z979⟩,⟨(R Z1950 u46 46),Z5402,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2734,Z5870,Z2734,Z2734⟩,⟨Z3375,(R Z6903 u74 74),Z3375,Z3375⟩⟩,⟨⟨(R Z1170 u24 24),Z4572,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2107,Z5506,Z2107,Z2107⟩,⟨(R Z2861 u64 64),(R Z6238 u75 75),(R Z2861 u64 64),(R Z2861 u64 64)⟩,⟨Z3632,(R (R (R Z7352 u64 64) u75 75) u92 92),Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38964 ok38964)
