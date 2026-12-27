import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s35033 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 1153052357497307172) (lf 57349)) (node (lf 57727112241161) (lf 1135019267223158860) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412634141899923931268) (lf 8265042163909842763828) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 8560036922513145774088) (lf 7852597349) (lf 7852597349))) (node (node (lf 11342520455) (lf 3457393) (lf 8781713136357328388164) (lf 11342520455)) (node (lf 131403384938639) (lf 9371729701549977747484) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939107644646129676) (lf 9371900864724097204300) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315497005) (lf 1153055654421626892) (lf 7315497005) (lf 7315497005))) (node (node (lf 1946329093) (lf 878297596123529256) (lf 1946329093) (lf 1946329093)) (node (lf 101717107957927) (lf 7379562412976084877352) (lf 101717107957927) (lf 101717107957927)) (node (lf 117112149942421) (lf 1130511268676403222) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980549813) (lf 8781695095570539806740) (lf 16980549813) (lf 16980549813))) (node (node (lf 122058542596238) (lf 900818892459933748) (lf 122058542596238) (lf 122058542596238)) (node (lf 4094009373) (lf 8265105209906579554348) (lf 4094009373) (lf 4094009373)) (node (lf 8389369933) (lf 1130533262130511942) (lf 8389369933) (lf 8389369933)) (node (lf 14093884496544902529118) (lf 1098986069003108384) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1335435) (lf 3227973) (lf 8781587019075087368230) (lf 1335435)) (node (lf 128104447402121) (lf 1144030862041055299) (lf 128104447402121) (lf 128104447402121)) (node (lf 4899528773) (lf 7822284278442500816950) (lf 4899528773) (lf 4899528773)) (node (lf 16443547845) (lf 8781532959386884407304) (lf 16443547845) (lf 16443547845))) (node (node (lf 42334217805837) (lf 3391869) (lf 1153055658313941062) (lf 42334217805837)) (node (lf 532521) (lf 8265006121918684200988) (lf 532521) (lf 532521)) (node (lf 8707854109071898132620) (lf 1130493675550572552) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 8560027918612425900046) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957683957892) (lf 1008913530189774888) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737953558581) (lf 9371864816135868874792) (lf 35737953558581) (lf 35737953558581)) (node (lf 7986667543) (lf 138004547862560) (lf 7986667543) (lf 7986667543)) (node (lf 16577880247) (lf 7305739397988488773654) (lf 16577880247) (lf 16577880247))) (node (node (lf 88255274414894044026257412) (lf 954863182198366262) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592303) (lf 7527091332868290822190) (lf 4362592303) (lf 4362592303)) (node (lf 8523620447) (lf 140754334580840) (lf 8523620447) (lf 8523620447)) (node (lf 141304224555201) (lf 1071984262045827104) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 9463472261) (lf 3162451) (lf 8707755016679445807160) (lf 9463472261)) (node (lf 11745452171) (lf 1144052852273938499) (lf 11745452171) (lf 11745452171)) (node (lf 114912455614661) (lf 7527172407557188288576) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257831) (lf 8781713103371979554824) (lf 15638257831) (lf 15638257831))) (node (node (lf 95118293049477) (lf 878296495806578716) (lf 1153052362329145452) (lf 95118293049477)) (node (lf 64325255864341) (lf 8265105201110486532124) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223437) (lf 1130511268005314572) (lf 6510223437) (lf 6510223437)) (node (lf 7449976937) (lf 9076861011850404134926) (lf 7449976937) (lf 7449976937))) (node (node (lf 466967) (lf 963864884029186092) (lf 466967) (lf 466967)) (node (lf 106115288703145) (lf 7822203208151649861676) (lf 106115288703145) (lf 106115288703145)) (node (lf 712789) (lf 1130537657895387172) (lf 712789) (lf 712789)) (node (lf 17249001705) (lf 9076861016248450646038) (lf 17249001705) (lf 17249001705))) (node (node (lf 30239724216359) (lf 963877535526600768) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362543137) (lf 8265042160611307880494) (lf 4362543137) (lf 4362543137)) (node (lf 1153045214564942032) (lf 6124985639985762959368) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178765) (lf 8560036937906308562980) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617434119) (lf 3440993) (lf 1153055657374416952) (lf 2617434119)) (node (lf 1062952877763674276) (lf 7379472334386467536924) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1663051) (lf 9298122889031309770816) (lf 1663051) (lf 1663051)) (node (lf 15638012073) (lf 1153011673955860492) (lf 15638012073) (lf 15638012073))) (node (node (lf 14026924169) (lf 954870333855924252) (lf 14026924169) (lf 14026924169)) (node (lf 134702322458773) (lf 6715398561528040243240) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430150867) (lf 140754333843470) (lf 14430150867) (lf 14430150867)) (node (lf 16577880243) (lf 8707601874500905631764) (lf 16577880243) (lf 16577880243))) (node (node (lf 51129237020685) (lf 918829986596020270) (lf 51129237020685) (lf 51129237020685)) (node (lf 2056381) (lf 7822284272944942678060) (lf 2056381) (lf 2056381)) (node (lf 2056413) (lf 1130531062167699512) (lf 2056413) (lf 2056413)) (node (lf 2072827) (lf 1062940778772611104) (lf 2072827) (lf 2072827))) (node (node (lf 127005338427527) (lf 963880284506996808) (lf 127005338427527) (lf 127005338427527)) (node (lf 1728707) (lf 9371954891426951331886) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 891787497707929608) (lf 1925349) (lf 1925349)) (node (lf 3195173) (lf 8560181053094384680996) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548875) (lf 3359035) (lf 8560118003799113007142) (lf 548875)) (node (lf 31338833158153) (lf 1144026463994478659) (lf 31338833158153) (lf 31338833158153)) (node (lf 5839069255) (lf 8265060178308352278580) (lf 5839069255) (lf 5839069255)) (node (lf 7315693637) (lf 1153012773199069192) (lf 7315693637) (lf 7315693637))) (node (node (lf 13490004101) (lf 3228021) (lf 8560226107782356140102) (lf 13490004101)) (node (lf 1071961176664260750) (lf 9297969746852769595420) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130305886871749) (lf 9371954907919625748556) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639725) (lf 747675606019473422) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 46732801187861) (lf 900812295390167080) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669479) (lf 8265006128515753967656) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470204565) (lf 1130537656955863062) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664461525) (lf 1153051256911921172) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 6510092321) (lf 954862087988478004) (lf 6510092321) (lf 6510092321)) (node (lf 12953559213) (lf 9371954890327439704108) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 140754334302278) (lf 15101305037) (lf 15101305037)) (node (lf 141304358953199) (lf 1044943972181000224) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 1153051258119880742) (lf 7158066364012550996100)) (node (lf 128105521160329) (lf 1135024764781297750) (lf 128105521160329) (lf 128105521160329)) (node (lf 7047028807) (lf 9371810780636921724982) (lf 7047028807) (lf 7047028807)) (node (lf 1892455) (lf 7674737322161552801800) (lf 1892455) (lf 1892455))) (node (node (lf 10537246859) (lf 3506557) (lf 1153049061915164752) (lf 10537246859)) (node (lf 7717969971) (lf 7896107269240841109532) (lf 7717969971) (lf 7717969971)) (node (lf 7449747527) (lf 1130512367248523272) (lf 7449747527) (lf 7449747527)) (node (lf 909359) (lf 1153012773601722382) (lf 909359) (lf 909359))) (node (node (lf 12282159251) (lf 783720904101576748) (lf 12282159251) (lf 12282159251)) (node (lf 4362543159) (lf 9371900844932887904296) (lf 4362543159) (lf 4362543159)) (node (lf 118211661586583) (lf 135247849324571) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 1153022669743390742) (lf 16577781975) (lf 16577781975))) (node (node (lf 99517145063557) (lf 1144014371850010678) (lf 99517145063557) (lf 99517145063557)) (node (lf 8523341871) (lf 9297978763947629002798) (lf 8523341871) (lf 8523341871)) (node (lf 15101321431) (lf 140754334613612) (lf 15101321431) (lf 15101321431)) (node (lf 3195139) (lf 1071986461069115424) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000375941) (lf 3473751) (lf 1153030368606601272) (lf 10000375941)) (node (lf 1417261) (lf 7084306414808068325404) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 9298059838636526469184) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781959) (lf 1153055654153191432) (lf 16577781959) (lf 16577781959))) (node (node (lf 7527046286980775231620) (lf 810737553593761820) (lf 1153056760509939822) (lf 7527046286980775231620)) (node (lf 93091568025198314593337364) (lf 9371954881531346681884) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 794705) (lf 1130534357749841932) (lf 794705) (lf 794705)) (node (lf 909417) (lf 882786895388737556) (lf 909417) (lf 909417))) (node (node (lf 3825377289) (lf 1135001675037114412) (lf 3825377289) (lf 3825377289)) (node (lf 864792845495992488) (lf 9371729710346070769708) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6510256201) (lf 1130511269750145062) (lf 6510256201) (lf 6510256201)) (node (lf 17248985273) (lf 828752495148040224) (lf 17248985273) (lf 17248985273))) (node (node (lf 88859811120685952419553314) (lf 1135012670153392192) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1153027620231151800) (lf 7896125293534955274286) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589668560) (lf 8559955857719852957704) (lf 140752589668560) (lf 140752589668560)) (node (lf 3162383) (lf 1153012775078117412) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10134560903) (lf 3539297) (lf 8781541999571487998020) (lf 10134560903)) (node (lf 1062952877763625100) (lf 8264916049926136627228) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 13758980235) (lf 9372081002112122585152) (lf 13758980235) (lf 13758980235)) (node (lf 16040960235) (lf 8707691942095406694412) (lf 16040960235) (lf 16040960235))) (node (node (lf 114358739894408) (lf 1008892084880957468) (lf 114358739894408) (lf 114358739894408)) (node (lf 9002839869819446395028) (lf 9371729708147047514152) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134419) (lf 1130511268542185492) (lf 14430134419) (lf 14430134419)) (node (lf 68727329169461) (lf 8781478922788425629716) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 103914386137229) (lf 1008901984982138926) (lf 103914386137229) (lf 103914386137229)) (node (lf 1466539) (lf 9371810775139363586092) (lf 1466539) (lf 1466539)) (node (lf 1728715) (lf 1130538758749208632) (lf 1728715) (lf 1728715)) (node (lf 2072701) (lf 882806686598234144) (lf 2072701) (lf 2072701))) (node (node (lf 8486322021408760414342) (lf 1135017070347386952) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681115943860034904130) (lf 7896026217641687826484) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925351) (lf 1107960283042938888) (lf 1925351) (lf 1925351)) (node (lf 3326245) (lf 8560226089090658467876) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 7674728331454972461094) (lf 1204357)) (node (lf 7046897705) (lf 963886881576763476) (lf 7046897705) (lf 7046897705)) (node (lf 127007083520135) (lf 9371900851529957670964) (lf 127007083520135) (lf 127007083520135)) (node (lf 6778560549) (lf 8560117987306438590472) (lf 6778560549) (lf 6778560549))) (node (node (lf 1006739467) (lf 3162487) (lf 1153035867104346182) (lf 1006739467)) (node (lf 4362461229) (lf 7896026204447548293148) (lf 4362461229) (lf 4362461229)) (node (lf 114912724033677) (lf 9372081014206750490710) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307497500845) (lf 1062927584633028622) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 99516339626117) (lf 954855485616750627) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968320663) (lf 7822320299542938452008) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098995421161226388) (lf 137999849668640) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9298262528114529304756) (lf 1071939182068498454) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1368227) (lf 1008913530995081268) (lf 1368227) (lf 1368227)) (node (lf 12685058205) (lf 7527082325669036064814) (lf 12685058205) (lf 12685058205)) (node (lf 16980353237) (lf 1130534362313244752) (lf 16980353237) (lf 16980353237)) (node (lf 9408965512754617893054) (lf 1107994367903711264) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2483101701) (lf 3342663) (lf 7674728341350577111096) (lf 2483101701)) (node (lf 8560118005452542083208) (lf 1144031961552699459) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729796874309) (lf 7896125297933001785398) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927751) (lf 9002902895471056437256) (lf 7449927751) (lf 7449927751))) (node (node (lf 112710479093899) (lf 3408255) (lf 1153051260938453072) (lf 112710479093899)) (node (lf 12282388627) (lf 7822338307344378200092) (lf 12282388627) (lf 12282388627)) (node (lf 7449665551) (lf 1130534357481406472) (lf 7449665551) (lf 7449665551)) (node (lf 140203773485231) (lf 1153022669206519822) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14429905047) (lf 864785690951942188) (lf 14429905047) (lf 14429905047)) (node (lf 4362543145) (lf 9298167911833444024360) (lf 4362543145) (lf 4362543145)) (node (lf 1108007568553951430) (lf 17181925408) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204310421687) (lf 1153029266813255702) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 125905692565637) (lf 918839888039215168) (lf 125905692565637) (lf 125905692565637)) (node (lf 17114341567) (lf 7822284274044454305838) (lf 17114341567) (lf 17114341567)) (node (lf 1827031) (lf 140754334629998) (lf 1827031) (lf 1827031)) (node (lf 3482023) (lf 1108016358136594464) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221666949) (lf 3391835) (lf 1153035866164822072) (lf 13221666949)) (node (lf 7315234829) (lf 7895963154052764991516) (lf 7315234829) (lf 7315234829)) (node (lf 128106595131529) (lf 8265060184905422045248) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 828739301008474124) (lf 1908841) (lf 1908841))) (node (node (lf 11745222795) (lf 864776894858919964) (lf 11745222795) (lf 11745222795)) (node (lf 103916265447589) (lf 6715389554328785485864) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709085556937) (lf 1130493675953225742) (lf 123709085556937) (lf 123709085556937)) (node (lf 893009) (lf 1071938082556870676) (lf 893009) (lf 893009))) (node (node (lf 270345) (lf 1144008871808360492) (lf 270345) (lf 270345)) (node (lf 1007677) (lf 7896017206044386557996) (lf 1007677) (lf 1007677)) (node (lf 1549291054145634376) (lf 1130533259983028262) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 1153056760913526968) (lf 1062939679260966944) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 100617059377319) (lf 1144019866924638272) (lf 100617059377319) (lf 100617059377319)) (node (lf 140750441906360) (lf 7896161322331974303790) (lf 140750441906360) (lf 140750441906360)) (node (lf 827459) (lf 7305586267904576503816) (lf 827459) (lf 827459)) (node (lf 3424537) (lf 8560118002699601379364) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208351879) (lf 3342691) (lf 8560226106682844512324) (lf 11208351879)) (node (lf 7449468967) (lf 6715398554930970476572) (lf 7449468967) (lf 7449468967)) (node (lf 59928820162629) (lf 8265105225299742343240) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 8560181039900245147660) (lf 16040943787) (lf 16040943787))) (node (node (lf 10134659219) (lf 1135014318951071772) (lf 10134659219) (lf 10134659219)) (node (lf 31339772698647) (lf 7896017203845363302440) (lf 31339772698647) (lf 31339772698647)) (node (lf 7852433491) (lf 1130533258775068692) (lf 7852433491) (lf 7852433491)) (node (lf 13724936101521842143284) (lf 8707745989688981749780) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 120958896808076) (lf 1135002774548742190) (lf 120958896808076) (lf 120958896808076)) (node (lf 1548349) (lf 8265042159511796252716) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 1130531062973005892) (lf 1810525) (lf 1810525)) (node (lf 114852565098911132447113276) (lf 1062950674377408544) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 31338833174565) (lf 954875282128011340) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681115943859833552900) (lf 7527136372163099492404) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 7674584199774221926408) (lf 1990891) (lf 1990891)) (node (lf 3260711) (lf 9076734923155465437220) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 8560181054193896308774) (lf 1204359)) (node (lf 92919941079177) (lf 1135023665269669972) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486466154191170060422) (lf 9371954894725486215220) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241445) (lf 7305793433487435923464) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624270987) (lf 3449251) (lf 8781713137456840015942) (lf 13624270987)) (node (lf 532527) (lf 7379562406379015110684) (lf 532527) (lf 532527)) (node (lf 130305886822541) (lf 1130484879457419272) (lf 130305886822541) (lf 130305886822541)) (node (lf 1067481769849749676) (lf 6125057700878335901710) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 810733704834072708) (lf 963862690173468712) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076626847213796245654) (lf 9371846801737359360040) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5839151175) (lf 138001863180320) (lf 5839151175) (lf 5839151175)) (node (lf 13798732086116386390102) (lf 8560027923010472411158) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 29140078370853) (lf 878307492667850806) (lf 29140078370853) (lf 29140078370853)) (node (lf 16980091037) (lf 9297969756748374245422) (lf 16980091037) (lf 16980091037)) (node (lf 16980353181) (lf 1130533264412213352) (lf 16980353181) (lf 16980353181)) (node (lf 17249067233) (lf 1071971067906097184) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 4630618117) (lf 3539277) (lf 9002893914660080746552) (lf 4630618117)) (node (lf 3154485291) (lf 1135030264486920288) (lf 3154485291) (lf 3154485291)) (node (lf 57729259970569) (lf 9371909859828724056118) (lf 57729259970569) (lf 57729259970569)) (node (lf 6912794663) (lf 1153035862943596552) (lf 6912794663) (lf 6912794663))) (node (node (lf 13758472325) (lf 3539327) (lf 9076861061328427384936) (lf 13758472325)) (node (lf 1482805) (lf 9371864809538799108124) (lf 1482805) (lf 1482805)) (node (lf 12322920488879407022094) (lf 1130484879725854732) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 131407344877742) (lf 1153030365788028942) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3825475607) (lf 918841537910636588) (lf 3825475607) (lf 3825475607)) (node (lf 12416639157) (lf 6715398563727063498796) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568553853078) (lf 1130512369127571492) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9372058511608756486326) (lf 1153035863883120662) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 8412490009117514285188) (lf 954868679756505152) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564847) (lf 9371810776238875213870) (lf 1564847) (lf 1564847)) (node (lf 6510223393) (lf 7231763262812585050120) (lf 6510223393) (lf 6510223393)) (node (lf 3178761) (lf 140753998102560) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617319431) (lf 3539291) (lf 9003074058645175894072) (lf 2617319431)) (node (lf 130304812884133) (lf 6420241642551826022428) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560226109437932765320) (lf 8265096213702441074752) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257833) (lf 1107962482066194444) (lf 15638257833) (lf 15638257833))) (node (node (lf 11745222795) (lf 918820090991370268) (lf 11745222795) (lf 11745222795)) (node (lf 134702591025317) (lf 7895981175048344272936) (lf 134702591025317) (lf 134702591025317)) (node (lf 123159329734856) (lf 1130512367651176462) (lf 123159329734856) (lf 123159329734856)) (node (lf 7852679251) (lf 6125057704176870785044) (lf 7852679251) (lf 7852679251))) (node (node (lf 237595) (lf 864786796906020910) (lf 237595) (lf 237595)) (node (lf 94905178124558540946620442) (lf 7896026213243641315372) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 104576584825608356753915930) (lf 140754334040102) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140753864818872) (lf 828753594659684384) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 127005875314855) (lf 954873077803057219) (lf 127005875314855) (lf 127005875314855)) (node (lf 680003) (lf 8265105211006091182126) (lf 680003) (lf 680003)) (node (lf 942147) (lf 738665108095631368) (lf 942147) (lf 942147)) (node (lf 3473693) (lf 7674728330355460833316) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13356032135) (lf 3309929) (lf 1153035866970128452) (lf 13356032135)) (node (lf 131403384971431) (lf 7822203199355556839452) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928551661581) (lf 9371954905720602493000) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792478797) (lf 1153049057351761932) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 14161207443) (lf 774711505823563816) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 7084369471799921393704) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7852433429) (lf 140754333892628) (lf 7852433429) (lf 7852433429)) (node (lf 139104664576213) (lf 8560226080294565445652) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12751913102) (lf 1144021519413788718) (lf 12751913102) (lf 12751913102)) (node (lf 8389140541) (lf 9371864818334892130348) (lf 8389140541) (lf 8389140541)) (node (lf 6510321693) (lf 1130538759554515012) (lf 6510321693) (lf 6510321693)) (node (lf 9445872513900345000124) (lf 936856480001851424) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 2751782921) (lf 963882483530252364) (lf 2751782921) (lf 2751782921)) (node (lf 125908377247941) (lf 9298023803242437673012) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 1153011673687425032) (lf 1990819) (lf 1990819)) (node (lf 3244337) (lf 1153049058962374692) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 90117) (lf 3424567) (lf 1153055656032239652) (lf 90117)) (node (lf 3825541157) (lf 1135019264605519939) (lf 3825541157) (lf 3825541157)) (node (lf 8412670170696942895236) (lf 9298059832039456702516) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 8707610875103090622472) (lf 7047258181) (lf 7047258181))) (node (node (lf 13490004103) (lf 3482023) (lf 9076861041537218084932) (lf 13490004103)) (node (lf 855780147877691534) (lf 7084360458003596869660) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100344827939109294114897932) (lf 9298122895628379537484) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792429645) (lf 6051207674188580175886) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 3557007381) (lf 810740302842593320) (lf 3557007381) (lf 3557007381)) (node (lf 101717107957911) (lf 7527136365566029725736) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704470319253) (lf 1130517865746268182) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443547861) (lf 8781713109969049321492) (lf 16443547861) (lf 16443547861))) (node (node (lf 4362346525) (lf 900818886352986164) (lf 4362346525) (lf 4362346525)) (node (lf 8389107757) (lf 9298122878036193493036) (lf 8389107757) (lf 8389107757)) (node (lf 6241755165) (lf 1130534361642156102) (lf 6241755165) (lf 6241755165)) (node (lf 14093884496544902398014) (lf 1107993268392067104) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1597579) (lf 3260741) (lf 1153035864956862502) (lf 1597579)) (node (lf 101716168319113) (lf 1144030866671910996) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259987013) (lf 7896071254737473241142) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547813) (lf 9002893888271801679880) (lf 16443547813) (lf 16443547813))) (node (node (lf 9887652997285959254020) (lf 3416479) (lf 8707908152260916215888) (lf 9887652997285959254020)) (node (lf 1369129474180087848) (lf 9298023790048298139676) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 8707854107422429315212) (lf 1130494775062216712) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735143) (lf 8781388847497343172622) (lf 8523735143) (lf 8523735143))) (node (node (lf 954862087519248516) (lf 1134999476013858856) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 31339772813353) (lf 7896161319033439420456) (lf 31339772813353) (lf 31339772813353)) (node (lf 65426781003847) (lf 130849265942555) (lf 65426781003847) (lf 65426781003847)) (node (lf 17114783975) (lf 7674674279463350894614) (lf 17114783975) (lf 17114783975))) (node (node (lf 99517413531813) (lf 1008906378532118582) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523358271) (lf 7822239238048180518958) (lf 8523358271) (lf 8523358271)) (node (lf 778327) (lf 1130534364192292972) (lf 778327) (lf 778327)) (node (lf 17248821441) (lf 1099005860212703264) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10000343173) (lf 3293523) (lf 8781541992974418231352) (lf 10000343173)) (node (lf 15772016811) (lf 1144052856904466556) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147973) (lf 7822320312737077985344) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 9076861008551869251592) (lf 16577847527) (lf 16577847527))) (node (node (lf 112710479093893) (lf 783715955829489692) (lf 9076897092324469669996) (lf 112710479093893)) (node (lf 64324987297813) (lf 9298122869240100470812) (lf 64324987297813) (lf 64324987297813)) (node (lf 663629) (lf 1130512367516958732) (lf 663629) (lf 663629)) (node (lf 7449976913) (lf 675621310113693716) (lf 7449976913) (lf 7449976913))) (node (node (lf 2214764553) (lf 1008900885470511148) (lf 2214764553) (lf 2214764553)) (node (lf 12953526453) (lf 7895990184446622285868) (lf 12953526453) (lf 12953526453)) (node (lf 6510272585) (lf 1130538757407031332) (lf 6510272585) (lf 6510272585)) (node (lf 17249001657) (lf 1153051257046138902) (lf 17249001657) (lf 17249001657))) (node (node (lf 56628540153895) (lf 1008911880586788928) (lf 56628540153895) (lf 56628540153895)) (node (lf 11806208975238779568160) (lf 9298059828740921819182) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 123709958095056) (lf 6789068426640514777096) (lf 123709958095056) (lf 123709958095056)) (node (lf 3195149) (lf 8707610890496253411364) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764917767) (lf 3473761) (lf 7674737355146901635140) (lf 4764917767)) (node (lf 1062944631225090188) (lf 7527046286976412385308) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 630859) (lf 9371909865326282195008) (lf 630859) (lf 630859)) (node (lf 1049465172316979368) (lf 1153012773467504652) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14026907785) (lf 963856087936163868) (lf 14026907785) (lf 14026907785)) (node (lf 6936804533563976614036) (lf 7379481348182792060968) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309199059) (lf 1130493676355878932) (lf 16309199059) (lf 16309199059)) (node (lf 9224480056519836713138) (lf 1153011674492731412) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 85837127663781805736280084) (lf 954858784151855150) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564851) (lf 7896071249239915102252) (lf 1564851) (lf 1564851)) (node (lf 1827027) (lf 1130533261190987832) (lf 1827027) (lf 1827027)) (node (lf 2089211) (lf 1071947978161569824) (lf 2089211) (lf 2089211))) (node (node (lf 127005875298439) (lf 1008916274136809539) (lf 127005875298439) (lf 127005875298439)) (node (lf 1613893) (lf 9372080992216517935150) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 936823494652723208) (lf 1990885) (lf 1990885)) (node (lf 3227941) (lf 9002902910864219226148) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 8707691956389057855526) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 1144026468625399884) (lf 57728185999397) (lf 57728185999397)) (node (lf 98531217821732469624815622) (lf 9371864822732938641460) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693605) (lf 7231952413996934955016) (lf 7315693605) (lf 7315693605))) (node (node (lf 13490266249) (lf 3277173) (lf 8707800060372300988486) (lf 13490266249)) (node (lf 1071961176664227982) (lf 9371756723147742019612) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130305886871693) (lf 9372081008709192351820) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307900154029) (lf 882783596853854222) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 99516339626131) (lf 900827139132686376) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802102669463) (lf 9298023796645367906344) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269653364932) (lf 1130538756467507222) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104664461493) (lf 1153052356423565332) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 303139) (lf 963869287243235380) (lf 303139) (lf 303139)) (node (lf 12953559197) (lf 9372080991117006307372) (lf 12953559197) (lf 12953559197)) (node (lf 16980386013) (lf 1130531063778312272) (lf 16980386013) (lf 16980386013)) (node (lf 9445881521099734106334) (lf 1062958370958917664) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1089541) (lf 3211591) (lf 1153052357631524902) (lf 1089541)) (node (lf 828755251310133384) (lf 1135024762163740739) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 4899528713) (lf 7896107283534492270646) (lf 4899528713) (lf 4899528713)) (node (lf 7986815079) (lf 8560181037701221892104) (lf 7986815079) (lf 7986815079))) (node (node (lf 11610988683) (lf 3539325) (lf 8781713142954398154832) (lf 11610988683)) (node (lf 12282405043) (lf 8265042150715703230492) (lf 12282405043) (lf 12282405043)) (node (lf 5436399631) (lf 1130517864806744072) (lf 5436399631) (lf 5436399631)) (node (lf 8523735147) (lf 7231952417295469838350) (lf 8523735147) (lf 8523735147))) (node (node (lf 14429642899) (lf 810742501865848876) (lf 14429642899) (lf 14429642899)) (node (lf 3825655849) (lf 8265105207707556298792) (lf 3825655849) (lf 3825655849)) (node (lf 135804653068487) (lf 135248185573408) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577781943) (lf 7305793441184017317910) (lf 16577781943) (lf 16577781943))) (node (node (lf 125906229469349) (lf 900825483422728227) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575607) (lf 9371765740242601426990) (lf 12953575607) (lf 12953575607)) (node (lf 17114603743) (lf 1130537662861443182) (lf 17114603743) (lf 17114603743)) (node (lf 3219847) (lf 1099008059235991584) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074117765) (lf 3490135) (lf 8560226100085774745656) (lf 11074117765)) (node (lf 3020251149) (lf 7379454319987958022172) (lf 3020251149) (lf 3020251149)) (node (lf 128106595147913) (lf 9371846814931498893376) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 1152999579327774732) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 810733699330375708) (lf 1171471) (lf 1171471)) (node (lf 101716973740197) (lf 9372080982320913285148) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436448841) (lf 1130537656284774412) (lf 5436448841) (lf 5436448841)) (node (lf 909393) (lf 936830091722489876) (lf 909393) (lf 909393))) (node (node (lf 172041) (lf 1135001672419401772) (lf 172041) (lf 172041)) (node (lf 516157) (lf 7084360466799689891884) (lf 516157) (lf 516157)) (node (lf 794709) (lf 1130512369261789222) (lf 794709) (lf 794709)) (node (lf 16443580601) (lf 891802890870751264) (lf 16443580601) (lf 16443580601))) (node (node (lf 88859811084653856798556166) (lf 1135012667535679552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1153027620231151800) (lf 8265060175009817395246) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589652176) (lf 8781316786604770230280) (lf 140752589652176) (lf 140752589652176)) (node (lf 3211535) (lf 7231952429390097743908) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11208302727) (lf 3162467) (lf 9002902928456405270596) (lf 11208302727)) (node (lf 1433647) (lf 9297933718055750565916) (lf 1433647) (lf 1433647)) (node (lf 1053954476615417994) (lf 8265060189303468556360) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906726091) (lf 1153022669072302092) (lf 15906726091) (lf 15906726091))) (node (node (lf 13959807116) (lf 1008913529384468508) (lf 13959807116) (lf 13959807116)) (node (lf 9002857884217955877012) (lf 6715425583125804515368) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309182611) (lf 1130512368053829652) (lf 16309182611) (lf 16309182611)) (node (lf 13724936101522781798484) (lf 1153022669609173012) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 103364630315148) (lf 1008901980485607470) (lf 103364630315148) (lf 103364630315148)) (node (lf 2056371) (lf 7527172396562072010796) (lf 2056371) (lf 2056371)) (node (lf 2056403) (lf 140754334187576) (lf 2056403) (lf 2056403)) (node (lf 14020088513050675347548) (lf 891813885987192864) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8486322024707295297670) (lf 1144024267454660680) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926090784102505085681668) (lf 8264961099116549947444) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990887) (lf 140746615422984) (lf 1990887) (lf 1990887)) (node (lf 3162407) (lf 8707800041680603316260) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 8560172046994641551398) (lf 1335429)) (node (lf 7046766601) (lf 1008922875703066708) (lf 7046766601) (lf 7046766601)) (node (lf 1035945575462789314) (lf 9298122882434240004148) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906709733) (lf 8707691939896383438856) (lf 15906709733) (lf 15906709733))) (node (node (lf 9597722763) (lf 3252619) (lf 8707908146763358076998) (lf 9597722763)) (node (lf 385069) (lf 8264961085922410414108) (lf 385069) (lf 385069)) (node (lf 130306960662733) (lf 9372081019704308629600) (lf 130306960662733) (lf 130306960662733)) (node (lf 139104127393965) (lf 1071934784021987342) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117108525670533) (lf 954855490918711336) (lf 117108525670533) (lf 117108525670533)) (node (lf 7010591510958326464662) (lf 7896107275837910876200) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002017000365523092) (lf 101158828113947) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023543) (lf 1107967979624333334) (lf 2023543) (lf 2023543))) (node (node (lf 1400995) (lf 1135006073083625524) (lf 1400995) (lf 1400995)) (node (lf 16980091061) (lf 7822230230848925761582) (lf 16980091061) (lf 16980091061)) (node (lf 14832803997) (lf 1130537660848177232) (lf 14832803997) (lf 14832803997)) (node (lf 17249067261) (lf 140750776483872) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 4630585349) (lf 3391821) (lf 8560172056890246201400) (lf 4630585349)) (node (lf 1044936279962468488) (lf 1144031966183538774) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 44535120437257) (lf 8265060179407863906358) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 1153030365385375752) (lf 7449927719) (lf 7449927719))) (node (node (lf 112711552835723) (lf 3441023) (lf 1153052360450097232) (lf 112711552835723)) (node (lf 16308953267) (lf 7896125283639350624284) (lf 16308953267) (lf 16308953267)) (node (lf 12322920488879407054918) (lf 1130537656016338952) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 140203773452463) (lf 7305793436785970806798) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 963870385950048390) (lf 878307491996762156) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11511056563710617616424) (lf 9371954888128416448552) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 999917328870719638) (lf 1130494776941264932) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140204310323415) (lf 7674737329858134196246) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 125906229436549) (lf 918839882200670272) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819292335) (lf 7896071250339426730030) (lf 12819292335) (lf 12819292335)) (node (lf 2089183) (lf 1130538762775740532) (lf 2089183) (lf 2089183)) (node (lf 3514795) (lf 140753461166112) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221798021) (lf 3440987) (lf 8707908139066776682552) (lf 13221798021)) (node (lf 59926403915789) (lf 8264898035527627112476) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035209) (lf 9298077853035035983936) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047028777) (lf 882782497342226444) (lf 7047028777) (lf 7047028777))) (node (node (lf 1171591) (lf 878307490923020316) (lf 1171591) (lf 1171591)) (node (lf 103916265447573) (lf 7379472340983537303592) (lf 103916265447573) (lf 103916265447573)) (node (lf 14027432137) (lf 1130494775464869902) (lf 14027432137) (lf 14027432137)) (node (lf 860241) (lf 1098959680723746836) (lf 860241) (lf 860241))) (node (node (lf 466977) (lf 1144021519279570988) (lf 466977) (lf 466977)) (node (lf 516147) (lf 8264952087519248678956) (lf 516147) (lf 516147)) (node (lf 778333) (lf 1130534359494672422) (lf 778333) (lf 778333)) (node (lf 140753999134904) (lf 1071946878649925664) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 96218610196615) (lf 1144021520621748288) (lf 96218610196615) (lf 96218610196615)) (node (lf 565315) (lf 8265096203806836424750) (lf 565315) (lf 565315)) (node (lf 942183) (lf 7674521149379438624776) (lf 942183) (lf 942183)) (node (lf 3375389) (lf 8707691955289546227748) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355835527) (lf 3178857) (lf 8707800059272789360708) (lf 13355835527)) (node (lf 7449468943) (lf 7084333436405832597532) (lf 7449468943) (lf 7449468943)) (node (lf 44535388872717) (lf 9298122893429356281928) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023324234301610) (lf 1153030365653811212) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013707411) (lf 1144003926019784732) (lf 12013707411) (lf 12013707411)) (node (lf 65424767508519) (lf 8264952085320225423400) (lf 65424767508519) (lf 65424767508519)) (node (lf 6241820741) (lf 1130534358286712852) (lf 6241820741) (lf 6241820741)) (node (lf 16980549875) (lf 7674737328758622568468) (lf 16980549875) (lf 16980549875))) (node (node (lf 990895282651824268) (lf 1135002771931029550) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4362575925) (lf 7896125292435443646508) (lf 4362575925) (lf 4362575925)) (node (lf 6510321749) (lf 1130533261996294212) (lf 6510321749) (lf 6510321749)) (node (lf 141304224719085) (lf 1107986671322202144) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 22542605918217) (lf 954875276826345539) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111747322053) (lf 7822284277342989189172) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925315) (lf 8707601867903835865096) (lf 1925315) (lf 1925315)) (node (lf 3309863) (lf 1153035864822644772) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 1153030367398641702) (lf 1335431)) (node (lf 128104447402149) (lf 1135023662652096579) (lf 128104447402149) (lf 128104447402149)) (node (lf 1035945575395639430) (lf 9372080995515052818484) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443613413) (lf 7674728314962298044424) (lf 16443613413) (lf 16443613413))) (node (node (lf 909820592747806859) (lf 3187075) (lf 9076861042636729712710) (lf 909820592747806859)) (node (lf 4362444841) (lf 7527136358968959959068) (lf 4362444841) (lf 4362444841)) (node (lf 8707854109071898132676) (lf 1130485978969063432) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135037413930401964) (lf 6789140487533087719438) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 954848892909928580) (lf 963877533915988008) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651826838) (lf 7822338313941447966760) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376054855) (lf 108856349032475) (lf 6376054855) (lf 6376054855)) (node (lf 13798700558169410289718) (lf 9076536757075279380502) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 88255274414894044227608610) (lf 900819985864613942) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 9298023808193998979228) (lf 9371756733043346669614) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1826911) (lf 1130534363923857512) (lf 1826911) (lf 1826911)) (node (lf 17249067201) (lf 1107999865461932064) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 2483200005) (lf 3359055) (lf 1153029269094957112) (lf 2483200005)) (node (lf 11745468587) (lf 1144037459110920259) (lf 11745468587) (lf 11745468587)) (node (lf 7047094345) (lf 9298167919530025418806) (lf 7047094345) (lf 7047094345)) (node (lf 16040927463) (lf 8707908112678497615880) (lf 16040927463) (lf 16040927463))) (node (node (lf 11611119757) (lf 756694358065217564) (lf 1153051262549065832) (lf 11611119757)) (node (lf 64325255864371) (lf 7896161312436369653788) (lf 64325255864371) (lf 64325255864371)) (node (lf 12322920488879004368910) (lf 1130493675819008012) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 139654017663150) (lf 8707800029585975410702) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 270359) (lf 954857689941966892) (lf 270359) (lf 270359)) (node (lf 106115288719529) (lf 7084333445201925619756) (lf 106115288719529) (lf 106115288719529)) (node (lf 9076798001593970114710) (lf 1130531060825522212) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249001717) (lf 8707908120375079010326) (lf 17249001717) (lf 17249001717))) (node (node (lf 8412526037914533249156) (lf 954870336271843392) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325167) (lf 7527172397661583638574) (lf 17114325167) (lf 17114325167)) (node (lf 12986944728738600452128) (lf 5534689829625983565832) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3211529) (lf 6789149506826970382372) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764803079) (lf 3318163) (lf 9076861034940148318264) (lf 4764803079)) (node (lf 130303739076749) (lf 6641602571436743295004) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044945627757707400) (lf 9298113881832055013440) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 128108608430249) (lf 6789140486433576091660) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11745222791) (lf 918841536836894748) (lf 11745222791) (lf 11745222791)) (node (lf 134702591025301) (lf 8264916056523206393896) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728595) (lf 1130531059349127182) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 7305649324896429572116) (lf 16577896691) (lf 16577896691))) (node (node (lf 1286173) (lf 864786790463569966) (lf 1286173) (lf 1286173)) (node (lf 1564861) (lf 8264961094718503436332) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 1130511270958104632) (lf 1827037) (lf 1827037)) (node (lf 2056315) (lf 882796790993436704) (lf 2056315) (lf 2056315))) (node (node (lf 127004935774343) (lf 954873085252239432) (lf 127004935774343) (lf 127004935774343)) (node (lf 1614019) (lf 9298122879135705120814) (lf 1614019) (lf 1614019)) (node (lf 548899) (lf 747672307484590088) (lf 548899) (lf 548899)) (node (lf 3490077) (lf 8707745998485074772004) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122313) (lf 3285391) (lf 8707908145663846449220) (lf 1122313)) (node (lf 131403384971407) (lf 7895990175650529263644) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939109294114947140) (lf 7896161338824648720460) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792478765) (lf 9076861010750892507148) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 945853788350218387) (lf 878296496611885096) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 93696104703966975552176150) (lf 7379517376979811090472) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 64327135043605) (lf 1130493676490096662) (lf 64327135043605) (lf 64327135043605)) (node (lf 134706483601589) (lf 8707800032884510294036) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14899396750) (lf 819754099167117364) (lf 14899396750) (lf 14899396750)) (node (lf 4094074925) (lf 7896161321232462676012) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 140754334285892) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513899808129212) (lf 1044942872669356064) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 7046766631) (lf 1008918477656555596) (lf 7046766631) (lf 7046766631)) (node (lf 117111747289221) (lf 9371810779537410097204) (lf 117111747289221) (lf 117111747289221)) (node (lf 8929278100447367282850) (lf 6789149491433807593480) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375413) (lf 8781713118765142343716) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 548869) (lf 3506487) (lf 7231952430489609371686) (lf 548869)) (node (lf 2751766537) (lf 1135019269370642508) (lf 2751766537) (lf 2751766537)) (node (lf 8412670172895966150788) (lf 9371846808334429126708) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258149) (lf 8781397851398063046664) (lf 7047258149) (lf 7047258149))) (node (node (lf 110512261111943) (lf 3178869) (lf 1153051260133146692) (lf 110512261111943)) (node (lf 1071961176664260774) (lf 7896017197248293535772) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 114912724082885) (lf 9371909871923351961676) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792233005) (lf 1153003977508569102) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5704491029) (lf 819747502097350696) (lf 5704491029) (lf 5704491029)) (node (lf 105015777091751) (lf 7822284270745919422504) (lf 105015777091751) (lf 105015777091751)) (node (lf 134705007206597) (lf 1130531059885998102) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443547829) (lf 9003074038853966594068) (lf 16443547829) (lf 16443547829))) (node (node (lf 6509830173) (lf 918833290969448500) (lf 6509830173) (lf 6509830173)) (node (lf 8389107741) (lf 9371909854331165917228) (lf 8389107741) (lf 8389107741)) (node (lf 8389369885) (lf 1130537660177088582) (lf 8389369885) (lf 8389369885)) (node (lf 14093884496544365527102) (lf 140750642249760) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1335443) (lf 3293509) (lf 8707908129171172032550) (lf 1335443)) (node (lf 128105521160357) (lf 1008923970718318659) (lf 128105521160357) (lf 128105521160357)) (node (lf 40136939708425) (lf 8265006136212335362102) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369543845) (lf 9076680864566774104072) (lf 15369543845) (lf 15369543845))) (node (node (lf 9887797121270128132100) (lf 3441021) (lf 8781695128555888640080) (lf 9887797121270128132100)) (node (lf 3691421747) (lf 9371810766343270563868) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898083468) (lf 1130504670667014152) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1040495) (lf 9076536752677232869390) (lf 1040495) (lf 1040495))) (node (node (lf 1237015) (lf 1144006675268616232) (lf 1237015) (lf 1237015)) (node (lf 3825655861) (lf 8265096200508301541416) (lf 3825655861) (lf 3825655861)) (node (lf 65426780905495) (lf 138004682096672) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114783959) (lf 8707691947592964833302) (lf 17114783959) (lf 17114783959))) (node (node (lf 95119098552453) (lf 1008913531129298998) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228309039) (lf 7896026214343152943150) (lf 4228309039) (lf 4228309039)) (node (lf 8523604055) (lf 1130537662727225452) (lf 8523604055) (lf 8523604055)) (node (lf 1157564759124213952) (lf 1108013059601661984) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 11074084997) (lf 3424597) (lf 9002902921859335503928) (lf 11074084997)) (node (lf 15771984011) (lf 6346436651858344083484) (lf 15771984011) (lf 15771984011)) (node (lf 110514274869385) (lf 7896107289032050409536) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 1153051256106614792) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552835717) (lf 783712101566103580) (lf 1153055660864077932) (lf 112711552835717)) (node (lf 93089501971846011145191444) (lf 9371909845535072895004) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510223433) (lf 1130531059214909452) (lf 6510223433) (lf 6510223433)) (node (lf 909421) (lf 738671705165398036) (lf 909421) (lf 909421))) (node (node (lf 3825475605) (lf 1008900880973979692) (lf 3825475605) (lf 3825475605)) (node (lf 12416622761) (lf 8264925065921484406828) (lf 12416622761) (lf 12416622761)) (node (lf 794711) (lf 140754334023716) (lf 794711) (lf 794711)) (node (lf 16577798329) (lf 1153055655092715542) (lf 16577798329) (lf 16577798329))) (node (node (lf 56628540203047) (lf 1008911876090257472) (lf 56628540203047) (lf 56628540203047)) (node (lf 141300197728441) (lf 9371846805035894243374) (lf 141300197728441) (lf 141300197728441)) (node (lf 140752589668572) (lf 7231790284410349322248) (lf 140752589668572) (lf 140752589668572)) (node (lf 3244301) (lf 8781397866791225835556) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4765048839) (lf 3490145) (lf 8560181070686570725444) (lf 4765048839)) (node (lf 1062952877763674252) (lf 7822194192156302082076) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 876619) (lf 9298167925027583557696) (lf 876619) (lf 876619)) (node (lf 1925227) (lf 7231952416195958210572) (lf 1925227) (lf 1925227))) (node (node (lf 9530605704) (lf 963877533110681628) (lf 9530605704) (lf 9530605704)) (node (lf 9002857885867424759972) (lf 7527055300772736909352) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916691) (lf 1130494775867523092) (lf 14295916691) (lf 14295916691)) (node (lf 2007157) (lf 7231952420594004721684) (lf 2007157) (lf 2007157))) (node (node (lf 85837127663781805736280076) (lf 954870335063883822) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564843) (lf 8265006130714777223212) (lf 1564843) (lf 1564843)) (node (lf 1827019) (lf 1130534360702631992) (lf 1827019) (lf 1827019)) (node (lf 2056435) (lf 1107976775717404704) (lf 2056435) (lf 2056435))) (node (node (lf 6715398561535624495238) (lf 1008916280780783688) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 46734412161093) (lf 7084369478396991160372) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 1044909887320227848) (lf 1876163) (lf 1876163)) (node (lf 3260709) (lf 9076689887159191650340) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1106053) (lf 3522875) (lf 1153022670817132582) (lf 1106053)) (node (lf 57727112224777) (lf 963886879429279828) (lf 57727112224777) (lf 57727112224777)) (node (lf 127008023060679) (lf 7896161325630509187124) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564549) (lf 7305739390291907379208) (lf 7852564549) (lf 7852564549))) (node (node (lf 900812293645844612) (lf 3309941) (lf 9002947965552190685254) (lf 900812293645844612)) (node (lf 8781505959233624260750) (lf 7084369465202851627036) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510062301381) (lf 9371909876321398472788) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104127590605) (lf 891790796242812942) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 117108525670547) (lf 918826688060915747) (lf 117108525670547) (lf 117108525670547)) (node (lf 100617327796375) (lf 9371810772940340330536) (lf 100617327796375) (lf 100617327796375)) (node (lf 990909030104334484) (lf 140754333909014) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104664330421) (lf 828744798566613014) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 319523) (lf 1008905283517022260) (lf 319523) (lf 319523)) (node (lf 16980123837) (lf 6715425586424339398702) (lf 16980123837) (lf 16980123837)) (node (lf 15101304989) (lf 1130533262801600592) (lf 15101304989) (lf 15101304989)) (node (lf 9445881521099733975230) (lf 1071965570347876384) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 872488965) (lf 3227975) (lf 1153055656166457382) (lf 872488965)) (node (lf 1044936279962468516) (lf 1135024766928781398) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729259986953) (lf 8265042165009354391606) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274567) (lf 8707754990291166740488) (lf 7047274567) (lf 7047274567))) (node (node (lf 13758472331) (lf 3359103) (lf 9003074071839315427408) (lf 13758472331)) (node (lf 12148170899) (lf 9298059818845317169180) (lf 12148170899) (lf 12148170899)) (node (lf 7449747471) (lf 1130531058946473992) (lf 7449747471) (lf 7449747471)) (node (lf 8523735143) (lf 7305739393590442262542) (lf 8523735143) (lf 8523735143))) (node (node (lf 12282159239) (lf 819749701120606252) (lf 12282159239) (lf 12282159239)) (node (lf 4362543157) (lf 9298122875837170237480) (lf 4362543157) (lf 4362543157)) (node (lf 122609976533143) (lf 138005219033120) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577650871) (lf 7674728322658879438870) (lf 16577650871) (lf 16577650871))) (node (node (lf 99517413499013) (lf 900825483422752832) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575599) (lf 7379562416274619760686) (lf 12953575599) (lf 12953575599)) (node (lf 1843423) (lf 1130538762373087342) (lf 1843423) (lf 1843423)) (node (lf 3318163) (lf 1108015258624950304) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221601413) (lf 3277145) (lf 8707800052675719594040) (lf 13221601413)) (node (lf 3020201997) (lf 7527028272577902870556) (lf 3020201997) (lf 3020201997)) (node (lf 128107132035269) (lf 7822338327135587500096) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 1153003977374351372) (lf 15503777959) (lf 15503777959))) (node (node (lf 1215997189164187654) (lf 864776894657355804) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 99517816152213) (lf 6420241649148895789096) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223437) (lf 140754333827084) (lf 6510223437) (lf 6510223437)) (node (lf 7315726417) (lf 1044916484389994516) (lf 7315726417) (lf 7315726417))) (node (node (lf 466965) (lf 1135014320024813612) (lf 466965) (lf 466965)) (node (lf 499763) (lf 7379508371979579588652) (lf 499763) (lf 499763)) (node (lf 696393) (lf 1130517866820010022) (lf 696393) (lf 696393)) (node (lf 17248886969) (lf 936838887815544864) (lf 17248886969) (lf 17248886969))) (node (node (lf 88859811120682653817520134) (lf 1135014321366990912) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140750441922748) (lf 9298077843139431333934) (lf 140750441922748) (lf 140750441922748)) (node (lf 843877) (lf 675614713043927048) (lf 843877) (lf 843877)) (node (lf 3244303) (lf 7305739405685070168100) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13355786375) (lf 3195235) (lf 9076689904751377694788) (lf 13355786375)) (node (lf 3154468903) (lf 9371720694350722990108) (lf 3154468903) (lf 3154468903)) (node (lf 1679437) (lf 7896161336625625464904) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 7305793435686459179020) (lf 15906726059) (lf 15906726059))) (node (node (lf 13959807112) (lf 1134996726765027356) (lf 13959807112) (lf 13959807112)) (node (lf 9002857885867424645268) (lf 7379508369780556333096) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8929188018558074372242) (lf 1130517865612050452) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724936101522781667380) (lf 7674728321559367811092) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 120956816359564) (lf 1008913530592428078) (lf 120956816359564) (lf 120956816359564)) (node (lf 2056363) (lf 7822320301741961707564) (lf 2056363) (lf 2056363)) (node (lf 2056395) (lf 1130512371275055172) (lf 2056395) (lf 2056395)) (node (lf 14020088513050675216444) (lf 936849882931986464) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1384489) (lf 1144024264971190339) (lf 1384489) (lf 1384489)) (node (lf 97926681079912863791333380) (lf 9371765743541136310324) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 7231862342004387381256) (lf 1892547) (lf 1892547)) (node (lf 3211559) (lf 8781587017975575740452) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 1153029267886997542) (lf 1597573)) (node (lf 57728185999369) (lf 1008922871206674499) (lf 57728185999369) (lf 57728185999369)) (node (lf 963880284776317062) (lf 9371909858729212428340) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443580645) (lf 8781478916191355863048) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624254603) (lf 3277175) (lf 8781695123058330501190) (lf 13624254603)) (node (lf 4362461225) (lf 9297978754052024352796) (lf 4362461225) (lf 4362461225)) (node (lf 130306155323533) (lf 137998775836694) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135037413930598604) (lf 1107963581577822222) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 117110136348821) (lf 954855485616971816) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651925158) (lf 8265042157312772997160) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653250196) (lf 138001057775648) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 69826975260727) (lf 7305649325995941199894) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1466531) (lf 1144013272338382900) (lf 1466531) (lf 1466531)) (node (lf 12684992669) (lf 7896017207143898185774) (lf 12684992669) (lf 12684992669)) (node (lf 16980353229) (lf 1130538760359821392) (lf 16980353229) (lf 16980353229)) (node (lf 141304359002337) (lf 1044949469739221024) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1409392645) (lf 3457357) (lf 8707746009480191049784) (lf 1409392645)) (node (lf 1044936279962452104) (lf 1135030262339436640) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 7047028805) (lf 9371864823832450269238) (lf 7047028805) (lf 7047028805)) (node (lf 7986798663) (lf 8560226073697495678984) (lf 7986798663) (lf 7986798663))) (node (node (lf 10537246853) (lf 3473791) (lf 1153055658985029712) (lf 10537246853)) (node (lf 16308920467) (lf 8265060165114212745244) (lf 16308920467) (lf 16308920467)) (node (lf 12322848423588385046542) (lf 1130538755527983112) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 139654017663206) (lf 8560172033800502018062) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1543675913) (lf 900814494413422636) (lf 1543675913) (lf 1543675913)) (node (lf 106115288719541) (lf 9372080988917983051816) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108007568553951382) (lf 1130504672546062372) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204310323383) (lf 1153030366324899862) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 6641602578041397330052) (lf 918841539252813888) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564855) (lf 8265006131814288850990) (lf 1564855) (lf 1564855)) (node (lf 1843297) (lf 140754334679156) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 1108019656671526944) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 3473755) (lf 8781695115361749106744) (lf 1006706695)) (node (lf 130303739125925) (lf 9297915703657241051164) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044949476249747652) (lf 9371864829330008408128) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13282128667113555558440) (lf 1062926485121400844) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11745222791) (lf 900805692213452828) (lf 11745222791) (lf 11745222791)) (node (lf 134702859493557) (lf 7527046293573482151976) (lf 134702859493557) (lf 134702859493557)) (node (lf 15101206733) (lf 1130504671069667342) (lf 15101206733) (lf 15101206733)) (node (lf 1657385143260479568) (lf 1107966880112705556) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 466953) (lf 810743601377476654) (lf 466953) (lf 466953)) (node (lf 516123) (lf 9371756731943835041836) (lf 516123) (lf 516123)) (node (lf 761931) (lf 1130537658029604902) (lf 761931) (lf 761931)) (node (lf 135256306679992) (lf 1107975676205760544) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 127005338443943) (lf 918844280247222339) (lf 127005338443943) (lf 127005338443943)) (node (lf 581699) (lf 9298113871936450363438) (lf 581699) (lf 581699)) (node (lf 843843) (lf 8781325793804024987656) (lf 843843) (lf 843843)) (node (lf 3391773) (lf 1153022670682914852) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208417415) (lf 3211625) (lf 9002947964452679057476) (lf 11208417415)) (node (lf 61026049777679) (lf 7379481341585722294300) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162573) (lf 9371909869724328706120) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941613) (lf 8707800028486463782924) (lf 1941613) (lf 1941613))) (node (node (lf 14161191059) (lf 1144000075715338268) (lf 14161191059) (lf 14161191059)) (node (lf 65424633159703) (lf 9297969753449839362088) (lf 65424633159703) (lf 65424633159703)) (node (lf 7852433477) (lf 1130537656821645332) (lf 7852433477) (lf 7852433477)) (node (lf 16443662549) (lf 8707754996888236507156) (lf 16443662549) (lf 16443662549))) (node (node (lf 12819030159) (lf 1135014320159031342) (lf 12819030159) (lf 12819030159)) (node (lf 4362575917) (lf 8265060173910305767468) (lf 4362575917) (lf 4362575917)) (node (lf 6510321741) (lf 1130534361507938372) (lf 6510321741) (lf 6510321741)) (node (lf 9445872513900345131228) (lf 140749836845088) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 57727112241189) (lf 954875284275494988) (lf 57727112241189) (lf 57727112241189)) (node (lf 112713432342661) (lf 7896071253637961613364) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925283) (lf 8781388844198808289288) (lf 1925283) (lf 1925283)) (node (lf 3326247) (lf 8707908128071660404772) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597575) (lf 3178821) (lf 8560226090190170095654) (lf 1597575)) (node (lf 101716168335497) (lf 1135023667417153620) (lf 101716168335497) (lf 101716168335497)) (node (lf 1646665) (lf 7379562420672666271798) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 8560172030501967134728) (lf 15906676933) (lf 15906676933))) (node (node (lf 1155085) (lf 3219847) (lf 1153051260267364422) (lf 1155085)) (node (lf 368681) (lf 7822284264148849655836) (lf 368681) (lf 368681)) (node (lf 8117504253868195217548) (lf 74768938393608) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298226494919463764140) (lf 7305649321597894688782) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 954862087519248530) (lf 1008898686447255592) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9076653868811560468630) (lf 8265060171711282511912) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7986667591) (lf 138001997414432) (lf 7986667591) (lf 7986667591)) (node (lf 17114783987) (lf 1153011674626949142) (lf 17114783987) (lf 17114783987))) (node (node (lf 88255274378863047984037892) (lf 918834384642531382) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564735) (lf 7084369475098456277038) (lf 1564735) (lf 1564735)) (node (lf 6510338135) (lf 1130537662458789992) (lf 6510338135) (lf 6510338135)) (node (lf 17249050849) (lf 140751447654432) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630683653) (lf 3408207) (lf 7674737348549831868472) (lf 4630683653)) (node (lf 11611234443) (lf 1144037463741677664) (lf 11611234443) (lf 11611234443)) (node (lf 5436416009) (lf 9371954895824997842998) (lf 5436416009) (lf 5436416009)) (node (lf 16577798375) (lf 8781695088973470040072) (lf 16577798375) (lf 16577798375))) (node (node (lf 13758603405) (lf 878294296783290396) (lf 1153052362060709992) (lf 13758603405)) (node (lf 31339638464533) (lf 9298113862040845713436) (lf 31339638464533) (lf 31339638464533)) (node (lf 1712209) (lf 1130494775330652172) (lf 1712209) (lf 1712209)) (node (lf 139654017630382) (lf 1153035863346249742) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 3825393673) (lf 954857684640227372) (lf 3825393673) (lf 3825393673)) (node (lf 12953526455) (lf 7379481350381815316524) (lf 12953526455) (lf 12953526455)) (node (lf 6510272597) (lf 1130533259848810532) (lf 6510272597) (lf 6510272597)) (node (lf 16577896681) (lf 8781695096670051434518) (lf 16577896681) (lf 16577896681))) (node (node (lf 8412526040113556504708) (lf 963875884313002048) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 2089151) (lf 7822320302841473335342) (lf 2089151) (lf 2089151)) (node (lf 141302345490641) (lf 666607513789169672) (lf 141302345490641) (lf 141302345490641)) (node (lf 3293449) (lf 7305658340891777351716) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617368583) (lf 3375457) (lf 1153051259327840312) (lf 2617368583)) (node (lf 130304812884109) (lf 6715389547731715719196) (lf 130304812884109) (lf 130304812884109)) (node (lf 1044949476249747592) (lf 9371900858127027437632) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15638241481) (lf 7674584201973245181964) (lf 15638241481) (lf 15638241481))) (node (node (lf 9597722761) (lf 954852741669879836) (lf 9597722761) (lf 9597722761)) (node (lf 103915996881045) (lf 9297933724652820332584) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839167571) (lf 1130534357884059662) (lf 5839167571) (lf 5839167571)) (node (lf 16443662547) (lf 7674584206371291693076) (lf 16443662547) (lf 16443662547))) (node (node (lf 18143888187405) (lf 900827139535339566) (lf 18143888187405) (lf 18143888187405)) (node (lf 1548467) (lf 7379562415175108132908) (lf 1548467) (lf 1548467)) (node (lf 1810643) (lf 1130512370469748792) (lf 1810643) (lf 1810643)) (node (lf 1024123) (lf 936839987327189024) (lf 1024123) (lf 1024123))) (node (node (lf 100617059360903) (lf 963880282359513160) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630403) (lf 9371909855430677545006) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 828737101985218568) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522845) (lf 1153029267752779812) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4899282953) (lf 3375473) (lf 8781695121958818873412) (lf 4899282953)) (node (lf 105015105872015) (lf 8264925057125391384604) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827885064449117683724) (lf 8265096220299510841420) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8389501005) (lf 1153051256375050252) (lf 8389501005) (lf 8389501005))) (node (node (lf 1220629) (lf 783718705078321192) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 7896026211044618059816) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726246480931749908) (lf 1130494776001740822) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16980549861) (lf 8781587009179482718228) (lf 16980549861) (lf 16980549861))) (node (node (lf 14899724438) (lf 864790095440904244) (lf 14899724438) (lf 14899724438)) (node (lf 4094074909) (lf 8265096202707324796972) (lf 4094074909) (lf 4094074909)) (node (lf 8389369941) (lf 1130517868967493702) (lf 8389369941) (lf 8389369941)) (node (lf 9335178535360133824700) (lf 1062957271447273504) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 31338833174537) (lf 1008918473160097859) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412670172896167502018) (lf 7822320306140008218676) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 7231871349203642138632) (lf 1876069) (lf 1876069)) (node (lf 3391797) (lf 9076861023945032040484) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 548871) (lf 3178809) (lf 7305739406784581795878) (lf 548871)) (node (lf 7046766629) (lf 1144026466477916236) (lf 7046766629) (lf 7046766629)) (node (lf 1630279) (lf 7896125296833490157620) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 9002758780282980319240) (lf 7852630117) (lf 7852630117))) (node (node (lf 11342520453) (lf 3195253) (lf 1153052359644790852) (lf 11342520453)) (node (lf 1071952929991475342) (lf 8264952078723155656732) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 114912724082829) (lf 9298167931624653324364) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127639757) (lf 738668406630514702) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5704687637) (lf 864783498371137576) (lf 5704687637) (lf 5704687637)) (node (lf 101717107859607) (lf 7896071247040891846696) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330671253) (lf 1130533258909286422) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443416757) (lf 9076861015148939018260) (lf 16443416757) (lf 16443416757))) (node (node (lf 53330676293661) (lf 918833285130903604) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953559221) (lf 9298167914032467279916) (lf 12953559221) (lf 12953559221)) (node (lf 15101305045) (lf 1130538759688732742) (lf 15101305045) (lf 15101305045)) (node (lf 115457101795695841518534718) (lf 936857579513495584) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1597587) (lf 3342661) (lf 9076861025044543668262) (lf 1597587)) (node (lf 128104447385737) (lf 1008923977362178134) (lf 128104447385737) (lf 128104447385737)) (node (lf 5436416071) (lf 9298023804341949300790) (lf 5436416071) (lf 5436416071)) (node (lf 9003074085041038983332) (lf 1153029265873731592) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9887797121271134789636) (lf 3473789) (lf 9076843033735778336848) (lf 9887797121271134789636)) (node (lf 3691405331) (lf 7527172387765978988572) (lf 3691405331) (lf 3691405331)) (node (lf 5436432455) (lf 1130511267736879112) (lf 5436432455) (lf 5436432455)) (node (lf 8523735087) (lf 1153011674090078222) (lf 8523735087) (lf 8523735087))) (node (node (lf 5838921751) (lf 1144021519011135528) (lf 5838921751) (lf 5838921751)) (node (lf 35737953558569) (lf 9298113868637915480104) (lf 35737953558569) (lf 35737953558569)) (node (lf 103367511432038389123694614) (lf 138005084799008) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17114783927) (lf 8781478923887937257494) (lf 17114783927) (lf 17114783927))) (node (node (lf 125905692598437) (lf 1135007172595253302) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523341879) (lf 8264961095818015064110) (lf 8523341879) (lf 8523341879)) (node (lf 1040479) (lf 1130538762238869612) (lf 1040479) (lf 1040479)) (node (lf 3187075) (lf 140753058463776) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221568645) (lf 3424599) (lf 9076689898154307928120) (lf 13221568645)) (node (lf 8633859947400709554314) (lf 6641584557038233780252) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035271) (lf 8265042170506912530496) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911015) (lf 1153052355618258952) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552966797) (lf 878297595318222876) (lf 1153055660998295662) (lf 112711552966797)) (node (lf 93091568025198314593337380) (lf 9298167905236374257692) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 663625) (lf 1130533258238197772) (lf 663625) (lf 663625)) (node (lf 7449944145) (lf 828743699054985236) (lf 7449944145) (lf 7449944145))) (node (node (lf 270357) (lf 1008913530458210348) (lf 270357) (lf 270357)) (node (lf 12953526441) (lf 9297942734051098345516) (lf 12953526441) (lf 12953526441)) (node (lf 712777) (lf 1130504672680280102) (lf 712777) (lf 712777)) (node (lf 17248985321) (lf 747687700647411744) (lf 17248985321) (lf 17248985321))) (node (node (lf 88858040197222780681601030) (lf 1008913531800387648) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115624304824) (lf 7822338317239982850094) (lf 106115624304824) (lf 106115624304824)) (node (lf 1153045214564942032) (lf 7305577260705321746440) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3293453) (lf 9002758795676143108132) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9597689991) (lf 3514795) (lf 8707755023276515573828) (lf 9597689991)) (node (lf 8707709974640019669132) (lf 7895981168451274506268) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772262603) (lf 9371954901322555981888) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 7305739392490930634764) (lf 7449976939) (lf 7449976939))) (node (node (lf 114358739894408) (lf 1008895937198424092) (lf 114358739894408) (lf 114358739894408)) (node (lf 9002857885867424759956) (lf 8264925063722461151272) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309215443) (lf 1130504671472320532) (lf 16309215443) (lf 16309215443)) (node (lf 68727329415221) (lf 8707691946493453205524) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 85837127663780156267462668) (lf 963865983540813870) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056383) (lf 9298023798844391161900) (lf 2056383) (lf 2056383)) (node (lf 2056415) (lf 1130537659237564472) (lf 2056415) (lf 2056415)) (node (lf 2056427) (lf 140748628738080) (lf 2056427) (lf 2056427))) (node (node (lf 8486285992611741450374) (lf 1135017065582231619) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 46734412128261) (lf 7379517383576880857140) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876131) (lf 1071931485487104008) (lf 1876131) (lf 1876131)) (node (lf 3309861) (lf 1153030367264423972) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 7305793449980110340134) (lf 1138821)) (node (lf 3825541129) (lf 963886874261880899) (lf 3825541129) (lf 3825541129)) (node (lf 118210990497927) (lf 9298113875234985246772) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852564517) (lf 7674674271766769500168) (lf 7852564517) (lf 7852564517))) (node (node (lf 1138699) (lf 3342709) (lf 9076734941847163109446) (lf 1138699)) (node (lf 3154485289) (lf 7822239228152575868956) (lf 3154485289) (lf 3154485289)) (node (lf 130306155323589) (lf 9372081013107238862932) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127590573) (lf 936826793187606542) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117110136283283) (lf 918841537642201128) (lf 117110136283283) (lf 117110136283283)) (node (lf 135801968418967) (lf 7527172394363048755240) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098999269653364884) (lf 137999715434528) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 134705544077493) (lf 891795194289324054) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1351843) (lf 1008905279020490804) (lf 1351843) (lf 1351843)) (node (lf 12685058221) (lf 7084360467899201519662) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 1071971067906097179) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099197104318) (lf 1098987168514752544) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1409359877) (lf 3293511) (lf 7305793459875714990136) (lf 1409359877)) (node (lf 1044928033423917192) (lf 1144031964036055126) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5436416069) (lf 9371846809433940754486) (lf 5436416069) (lf 5436416069)) (node (lf 7047274535) (lf 8781541966586139164680) (lf 7047274535) (lf 7047274535))) (node (node (lf 95118293049483) (lf 3383707) (lf 9076861048134287851600) (lf 95118293049483)) (node (lf 16308936883) (lf 9371846795140289593372) (lf 16308936883) (lf 16308936883)) (node (lf 6375923727) (lf 1130533257969762312) (lf 6375923727) (lf 6375923727)) (node (lf 8523735087) (lf 8707691943194918322190) (lf 8523735087) (lf 8523735087))) (node (node (lf 14429642887) (lf 864785697394393132) (lf 14429642887) (lf 14429642887)) (node (lf 3825639465) (lf 9371909852132142661672) (lf 3825639465) (lf 3825639465)) (node (lf 135804116066455) (lf 17180131355) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310421719) (lf 8560172038198548529174) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 125906229502117) (lf 900827140743299136) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581247) (lf 7527136368864564609070) (lf 1581247) (lf 1581247)) (node (lf 17114587351) (lf 140753461166107) (lf 17114587351) (lf 17114587351)) (node (lf 3350935) (lf 140753326932000) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3359067) (lf 8781587028970692018232) (lf 11074183301)) (node (lf 7315234853) (lf 7822176177757792567324) (lf 7315234853) (lf 7315234853)) (node (lf 114912455598217) (lf 7896125303430559924288) (lf 114912455598217) (lf 114912455598217)) (node (lf 9076870068535266164902) (lf 738667307118886924) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1171595) (lf 864780749122306076) (lf 1171595) (lf 1171595)) (node (lf 134702322573477) (lf 6641602578033813061672) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510223433) (lf 137998239006734) (lf 6510223433) (lf 6510223433)) (node (lf 893033) (lf 1062930883167911956) (lf 893033) (lf 893033))) (node (node (lf 3825475593) (lf 1144008874291871788) (lf 3825475593) (lf 3825475593)) (node (lf 499739) (lf 7822230229749414133804) (lf 499739) (lf 499739)) (node (lf 794697) (lf 1130531060959739942) (lf 794697) (lf 794697)) (node (lf 140753999134952) (lf 1044925280483049504) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 88859811120685952352403462) (lf 1144019869408149568) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 140750441922744) (lf 9371864819434403758126) (lf 140750441922744) (lf 140750441922744)) (node (lf 942181) (lf 6789077433839769534472) (lf 942181) (lf 942181)) (node (lf 3408153) (lf 7674674287159932289060) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10134610055) (lf 3309923) (lf 1153030369411907652) (lf 10134610055)) (node (lf 3154436111) (lf 6641611578635998052380) (lf 3154436111) (lf 3154436111)) (node (lf 42336231399437) (lf 8265096218100487585864) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943819) (lf 8560172032700990390284) (lf 16040943819) (lf 16040943819))) (node (node (lf 13959790728) (lf 1134992876326379548) (lf 13959790728) (lf 13959790728)) (node (lf 1499191) (lf 7822230227550390878248) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 1130531059751780372) (lf 1744981) (lf 1744981)) (node (lf 13724904574675183108148) (lf 8560172037099036901396) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 120958896808084) (lf 1135002771930857507) (lf 120958896808084) (lf 120958896808084)) (node (lf 1126004373065187498) (lf 7896107278036934131756) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1126021967398977738) (lf 1130517868833275972) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 14020088513050138345532) (lf 1044936275599491104) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 2751782949) (lf 1144024269602144328) (lf 2751782949) (lf 2751782949)) (node (lf 97926681115941660810297348) (lf 7379562419573154644020) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 7305649318299359805448) (lf 1892515) (lf 1892515)) (node (lf 3227943) (lf 9002947946860493013028) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138823) (lf 3506497) (lf 7674737338654227218470) (lf 1138823)) (node (lf 101716168335525) (lf 1008922877850550356) (lf 101716168335525) (lf 101716168335525)) (node (lf 1035937878814244998) (lf 9298167918430513791028) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638241477) (lf 1153022668803866632) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476787339) (lf 3342711) (lf 1153049061244076102) (lf 11476787339)) (node (lf 385065) (lf 9371765730346996776988) (lf 385065) (lf 385065)) (node (lf 130306960629957) (lf 1130480481410842632) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135037413930598572) (lf 140747018076174) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 117110136283269) (lf 954870334661230632) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651925142) (lf 9298059825442386935848) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 107756703186971) (lf 1761367) (lf 1761367)) (node (lf 69826975031351) (lf 7674584207470803320854) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1351717) (lf 864791194952532022) (lf 1351717) (lf 1351717)) (node (lf 16980091053) (lf 8264952088618760306734) (lf 16980091053) (lf 16980091053)) (node (lf 14832738461) (lf 140754334384208) (lf 14832738461) (lf 14832738461)) (node (lf 141304359002305) (lf 1062963868517138464) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 2483134469) (lf 3490125) (lf 8781532985775163473976) (lf 2483134469)) (node (lf 1400875) (lf 1135030259721961539) (lf 1400875) (lf 1400875)) (node (lf 4899512329) (lf 9371900852629469298742) (lf 4899512329) (lf 4899512329)) (node (lf 7986798631) (lf 8707800026287440527368) (lf 7986798631) (lf 7986798631))) (node (node (lf 11610988677) (lf 3506559) (lf 8781713156148537688168) (lf 11610988677)) (node (lf 8929043885775664726162) (lf 9298077833243826683932) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12322920488879407054862) (lf 140754333794312) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 1144045712696983726) (lf 8560181040999756775438) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 188437) (lf 900827139401121836) (lf 188437) (lf 188437)) (node (lf 101717107974313) (lf 6641611587432091074604) (lf 101717107974313) (lf 101717107974313)) (node (lf 1108003719927611542) (lf 1130511269615927332) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140204310192311) (lf 8560226081394077073430) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8412526040113757855906) (lf 954868685058244672) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114325175) (lf 9298023799943902789678) (lf 17114325175) (lf 17114325175)) (node (lf 6510321745) (lf 140754334695542) (lf 6510321745) (lf 6510321745)) (node (lf 3383707) (lf 140753863868448) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1543577607) (lf 3490139) (lf 8781713129760258621496) (lf 1543577607)) (node (lf 103915460010125) (lf 9371702679952213475356) (lf 103915460010125) (lf 103915460010125)) (node (lf 936859236700815496) (lf 7896161332227578953792) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15638257865) (lf 1071933684510359564) (lf 15638257865) (lf 15638257865))) (node (node (lf 1433743) (lf 900827138327379996) (lf 1433743) (lf 1433743)) (node (lf 101716973625493) (lf 7822194198753371848744) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101206729) (lf 1130511268139532302) (lf 15101206729) (lf 15101206729)) (node (lf 7986913395) (lf 140747420729364) (lf 7986913395) (lf 7986913395))) (node (node (lf 10330428900450144256008) (lf 819750800632234030) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 417819) (lf 7084369473998944649260) (lf 417819) (lf 417819)) (node (lf 778315) (lf 1130538757541249062) (lf 778315) (lf 778315)) (node (lf 140753999036600) (lf 140748494503968) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 100616656707719) (lf 918844288233209928) (lf 100616656707719) (lf 100616656707719)) (node (lf 614467) (lf 9371900848231422787630) (lf 614467) (lf 614467)) (node (lf 876611) (lf 1153003977105915912) (lf 876611) (lf 876611)) (node (lf 3440925) (lf 7305793448880598712356) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355901063) (lf 3260777) (lf 9076734940747651481668) (lf 13355901063)) (node (lf 96218744414351) (lf 7527055294175667142684) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132458639373) (lf 9298167929425630068808) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389501035) (lf 1153035863212032012) (lf 8389501035) (lf 8389501035))) (node (node (lf 12013723795) (lf 1144021518205829148) (lf 12013723795) (lf 12013723795)) (node (lf 93694038668630720082395158) (lf 9371756729744811786280) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5704818709) (lf 1130538756333289492) (lf 5704818709) (lf 5704818709)) (node (lf 16443662517) (lf 1153030366190682132) (lf 16443662517) (lf 16443662517))) (node (node (lf 14966513807) (lf 1144009971319988270) (lf 14966513807) (lf 14966513807)) (node (lf 4362575901) (lf 9298077842039919706156) (lf 4362575901) (lf 4362575901)) (node (lf 8389402717) (lf 1130537660042870852) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513900345131196) (lf 891820483057057824) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3825541159) (lf 963882476215304259) (lf 3825541159) (lf 3825541159)) (node (lf 117111478853765) (lf 8265006135112823734324) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 9002749773083725561864) (lf 1990851) (lf 1990851)) (node (lf 3211569) (lf 8781695104366632828964) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204363) (lf 3195205) (lf 8707800042780114944038) (lf 1204363)) (node (lf 128105521160359) (lf 1144030864524427348) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535120453701) (lf 7527136373262611120182) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676901) (lf 8707745983091911983112) (lf 15906676901) (lf 15906676901))) (node (node (lf 42333143932939) (lf 3375485) (lf 1153052359779008582) (lf 42333143932939)) (node (lf 532525) (lf 7896071240443822080028) (lf 532525) (lf 532525)) (node (lf 8707800064226900869260) (lf 137997836353544) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135037413527748780) (lf 7674584203072756809742) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 954862087049461892) (lf 1008898681950724136) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1515577) (lf 9298077839840896450600) (lf 1515577) (lf 1515577)) (node (lf 5839052823) (lf 138004279394336) (lf 5839052823) (lf 5839052823)) (node (lf 16577880279) (lf 1153012774138593302) (lf 16577880279) (lf 16577880279))) (node (node (lf 88255274414891845003001860) (lf 954863187500105782) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362592311) (lf 7379517380278345973806) (lf 4362592311) (lf 4362592311)) (node (lf 794719) (lf 1130538761970434152) (lf 794719) (lf 794719)) (node (lf 17249050817) (lf 1062977062656868384) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4630814725) (lf 3457359) (lf 8560181064089500958776) (lf 4630814725)) (node (lf 15772000427) (lf 1144052854756982908) (lf 15772000427) (lf 15772000427)) (node (lf 7047028745) (lf 9372080996614564446262) (lf 7047028745) (lf 7047028745)) (node (lf 15638257863) (lf 1153049057083326472) (lf 15638257863) (lf 15638257863))) (node (node (lf 13758734477) (lf 774708756574732316) (lf 9076870070726705397868) (lf 13758734477)) (node (lf 64325255864357) (lf 9371900838335818137628) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436448841) (lf 1130504670935449612) (lf 5436448841) (lf 5436448841)) (node (lf 1144045712696983726) (lf 1153049057485979662) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 188425) (lf 954870334929666092) (lf 188425) (lf 188425)) (node (lf 12416639145) (lf 7527055302971760164908) (lf 12416639145) (lf 12416639145)) (node (lf 5839167561) (lf 1130534359360454692) (lf 5839167561) (lf 5839167561)) (node (lf 16577896633) (lf 8781713111068560949270) (lf 16577896633) (lf 16577896633))) (node (node (lf 1368103) (lf 963875879145463872) (lf 1368103) (lf 1368103)) (node (lf 1581121) (lf 7896107279136445759534) (lf 1581121) (lf 1581121)) (node (lf 141302345474257) (lf 6051198663690790535176) (lf 141302345474257) (lf 141302345474257)) (node (lf 3326217) (lf 7674593222366639472676) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764852231) (lf 3408225) (lf 1153052358839484472) (lf 4764852231)) (node (lf 846771849111306380) (lf 7084324429206577840156) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1044949476249731208) (lf 8265105220901695832128) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15638241449) (lf 8707601870102859120652) (lf 15638241449) (lf 15638241449))) (node (node (lf 14026924173) (lf 954848888547205148) (lf 14026924173) (lf 14026924173)) (node (lf 134702859460757) (lf 9371720700947792756776) (lf 134702859460757) (lf 134702859460757)) (node (lf 102158438002440724053245970) (lf 1130538755930636302) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880275) (lf 8560027921910960783380) (lf 16577880275) (lf 16577880275))) (node (node (lf 33537050976269) (lf 918829992434565166) (lf 33537050976269) (lf 33537050976269)) (node (lf 1548459) (lf 7527136367765052981292) (lf 1548459) (lf 1548459)) (node (lf 1810635) (lf 1130517868027969592) (lf 1810635) (lf 1810635)) (node (lf 1040507) (lf 1044926379994693664) (lf 1040507) (lf 1040507))) (node (node (lf 127005875364007) (lf 963880277192015939) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663171) (lf 9298167915131978907694) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 882780298318970888) (lf 1892581) (lf 1892581)) (node (lf 3178789) (lf 7674737337554715590692) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740205152082650513412) (lf 3408241) (lf 1153049061109858372) (lf 9740205152082650513412)) (node (lf 131404458746023) (lf 9297942725255005323292) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344827939109294114947084) (lf 9298113888429124780108) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389500973) (lf 1153052355886694412) (lf 8389500973) (lf 8389500973))) (node (node (lf 1946329107) (lf 783718698635870248) (lf 1946329107) (lf 1946329107)) (node (lf 93696104730988573316399126) (lf 8264961092519480180776) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134704470319301) (lf 1130504671606538262) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980549845) (lf 8707908119275567382548) (lf 16980549845) (lf 16980549845))) (node (node (lf 14899724430) (lf 900818886352863267) (lf 14899724430) (lf 14899724430)) (node (lf 8389107765) (lf 9371900847131911159852) (lf 8389107765) (lf 8389107765)) (node (lf 6241820701) (lf 1130531063107223622) (lf 6241820701) (lf 6241820701)) (node (lf 2089087) (lf 1071964470836232224) (lf 2089087) (lf 2089087))) (node (node (lf 57728185999399) (lf 1008918479804039244) (lf 57728185999399) (lf 57728185999399)) (node (lf 7822338331541218279556) (lf 7896107282434980642868) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315726437) (lf 7674593206973476683784) (lf 7315726437) (lf 7315726437)) (node (lf 3424565) (lf 1153051257985663012) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p35033 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21b42ee4825832207a23d6c7ad1049224644d8890a48b007c06451cb8c6e472a921c6690d31490618481e8a47f0f4c01983eea47b19a435c523b8e9a3fca91cc24306dd46de8db881e824305a40905237806646b291ac18d0c7207328bfc64122fd48ce13781caa4630f5431a851d081548be1de922d8b6605f2915c2db023d48a642d87f2a44f159424d52258bfe1952911c6430e7217c435f5221a34e21ca90fc1511e99487613881caa35b0f4c30684f507dd14e61ee8445235914de29b85630a71454603c9150a437138429a46db8db618842fd521989ee0fba435c3db10d5485617a92148f7b18d4292840a86c7216c3de431b8c9201b420c431986320d8c18d519b8316466a90ac18d2429485e13586ba9127063413781cb019a1fbc3e6c8930f99485631780610399104e1ee8412a42701cc20b42ed8352045c174c2ed06ba0ba2908c587241f16a42e1512f80f244ba906c5610ab60edc3c6520b82aa052c7634fb79f6e3d5c1618ed6a413063c02581b4a40f481c76381411d85481e0a681371e1948160788118a407161c2e1469f803e02c4870469b8d3e178434d52018c5a19528ffc625037947f6280856ea3f70d6c8fcc5ad02fd47de2c491d283d70ed41dc81eaa3eb16348e951f387660c4a827d04b209e1b0482651f18ec61aea0cec18b006e094c0ce51ef81e2047a8f6c17f23d703c40498028a3ab0ebc8ea50f1a1e215ba8ebc10d23ad47a632581eaa3cf1e8c2e451e5875a451a8f0c3db23c1478e1d783c6a3c3161c2c484048b970d1c1e745c98b96156c2e4480d91720d6440d880ca3bf16c429851dd85f2476e45988039132200a8ecc3db0c4210142c9850902dd475e2c9816ea3ab0d1c1e351d38b5a170a8e8c4e30dc5221e415889d110d473e0c9823d005147361a08118a3970bcc0e651c9875a0f1a8e3c26b0d71471600d85faa3870f54032840aa3831f94445c87b111546fe155836ea37b064432385faa3771af43dc51b9843a191c03581e68fc301fc3f091b7913a1eea3fcc8930ff146d635e8872a36701fc414889b0f7146c611d8282a35f359c15e8cf4908b229444c8844a35b011c20146df8bf61d9436f856ea357062c89481a0a35315dc3b543ed87a60fb28d3c89b105146968d28f5f03de3d3a8d2c20703f63d1a8d1c2f315f546860c5819c8ed71d743b546dd8eca1b728cfc7c50fc5467635c823b06dd1b7636e856ea3370af4302803b033d466630184350ca9201e3f5889b100d465e3868778a32b03c408d51938b6206028c8c5b3077a1e3a8c7c58f07e612728c6c3830d0a1dba241c86510ce205a23ec47d0aaa120a8c5c7610b221bfc3be477b8b2a1dea3d5c4c90d4a42ca091c7610ef21dec36d861b0bf5047608e801102450f460c780450c460b6411181ba879f0f441ad83ce8f5301441ff400b80161eac3d451898cde11aa20dc0770835461e3b1871d0f1a158c37151858b761e14456885c8fa322643e8441b87ba14bc324841aa307185c1fe51818c32086c331517f83220c1c10f81e8a2fb18140ce515d89fe14142b74007800e00048ae517b85660dba8bcc58f094145de3838754a2eb0aac18a517380a2047a8b8c89b10e545be07881328f231d8c3c8516d8882456a8b5c4e10add223622191608f5b1eb444651698c4a014c200516790b620928b2c89d0fc1458e22391618c7e456a8afc0f306dd1fa602782e1023d1ebe3d787e8a2bb180c32a912307dd213643d884c882b0f7420a515b87ba105a8a8c3dd22a145662c28579170d455e30f8698a1bb16843af86a509721e1441fd0dd107d455633486b4a2a71d8c0f586470c961e428a8c64d082d453e32581e8a29b06440f5514b89a2170a41dc59f0af212d42dd883b115e21728a4c113021a00a28a3c23b051145162c7850ca2870f7420d5141909616ea89fc3dd0c9a106a89ec1910c9a07aa89dc7990f361e4c632513990421f1644987c4a26f0e341e65135915e20ea899c7610ef544c644e881ea25f19340f447b18f6220fa425c8a110bd20164258867100944b62cb912b871605c2894c82510b61f9a893c38921fd43462cb90d0a24316648905125847643ca891c81f113a21d2890c39902e1447e889911d8cd21a5a88dc7ff1132229288cc6430d69445e7cf86c51f4144562f585f10d69444e2ef85e10d6944463d988a8a21f027433a90fea21b045c1fd851491031ec444050eb870243aa885c8ad113d44263af85a70d4a1e02883c389078d44161a682f8a207030c0b85101832606541b750d38ebe169c1d186a521a60f0a87fc23b04c943f6065817ea1a7434c3c250fb8fd6226c40e50f98ec20e5c349877ca1bf1d7486f50f7a1c60f0a87ac8130fab228c3ea50f383460e3c12f50f181f205f23fec8a30ff943be1ef83e10add43b607e86e50a1d43ae2c2867f0edd43a615590e784760e3c1b750e582b216140b150e39142204a870c17102da0e4408f50df8b0a1db2435c621080520663ef86bd91361faa35dc6bb0bd21af23dac7b510311e9e3d3886b0bb9437644188b4a1b703c401450d989c2143a450c8a3114122b645788ac8f6f22b445a87b70f62227c41f876f0aaa12da1a0c34121af0e1c1e350d5871e0982869c8ad115e2042868c0c70fb70e540b847b38f661f6a867c4c9219b167c2dd50cb82b215e41bb818702c5) (ReplayFast.packedGroup 6 0x142a8c6c61d0801462631d86630f32444a8c1c1e91fe612ac8c0c6d31d4145fe0548028a2fb0ed48fc51538b1a0e440b8510d8f321722881c58d02d93a8e25584a91d453f0610881f71f8143ae32381e6a1bb10bc2138fd69fe71b4c7f048af8e8e0f3a20cc64d0831228e31f84188f6f1d743db489da1de4a3a449c05d1125226e31792929133132486e48978322454a28ac3db0a292256214928491070bcc44b487b80b248ca36dc3db0db521c60c5917c90df1d748c648678ec2465a432c58f2219058e0ac816290b7165c88147718eba1dc20cdc18b033506860c581a0833f062c0cf416582b205920b3c15902cd0fa61e983e887d70f4c1f543f187a60fc20e7c18d039d071e0c681c688170f5420541cb831a072a0e4c18d03911e1e3af87868f071d7c3c147818ebe1e0242cc75d21d51db63ae876c8edf1d743b747858ebe1e1240dc4351fe51f7640d87dc9087219c421483790ce2192407c867106d1efe40787be9017216c405482f90b620ba3e3c85b0f8d20d644188348fff22643ff4841914621021acc8a306b120ce4518832909f22bc4274801915e200242bc87b11291f0e44e87c289bf226c26f45dd90e2177242ac86f0bb9156642c855890a321542ac484f909e1562421c8570ab12106428855889bf210426f480b9086137a1acc80b06b145a63228412a29f019491a431b87ba0c6a89ec42b248d43e61ee9212a1bf063c8ff4fdf8eca47420cec60b03393f661ef91888ef71d843bd4fcf8416466a3d4c3db0f513efe1d691069e9b0f6c8c14f178c824602371c7650dc5091e0c982468f171d8c3c5478d8ec61e323c7c7630f1d079e0c881e688d70f7c23541bd831e06f20ddc18f037506de0c781b68373063c0dc41e5832207921ffc3db07fd10161ed84048ce71d9c33947798ec21de23bbc7610eed1dd63b0877488330f7420c42b7832a0ada276c3e109d906d60c781b48efb1d843be4edd870a437a200c3db08010ff61ed83fc9d3f01d48a74e5d8c9249f26f8c07522fd214e3b19190903f01e489e47eb87b645a23dec59521f11456248840084d30da41b2831483d309a47ef87bd1be23c5c0328fbf0a2a1fac1088fcf060e01a40f6819103d2191c42947eb84d23f7c3de805f1d3e37c47a6881f01121fac0328fbf03223c5c0348e5d060e3f3c0a28edd01e2033c06b80290bda079a72ec19101ae079240fc7eb04d23f7c3de805f1d3e37c478b80690a2a023406e804700863d3472e8fd91dba05742118a4b24b205ac5888391020e2bb23f5c2691fbe1ef40328fbf1be20874932441789c214c2134cdf11e2e09a41f7926484d314547df81fb0a2a37c420b84451fb210747df862f031a4a548cc8edd10ea21cc44e889b103e1fac92d8fcf04d2000401c81cb1cba09bc06e8e9e882f0f746f88f1700d24a2420b521f819e00a290cc435252946e637f87a487df087489742699e2e03c46f880430a2a180c1e983ee839b18bc0c692910399098e131835f04d13fbe222915a9e2f497478b43ef87de46b4277922b1fdd45c6324915a9fe700f490c4ff180da3fb6322915a9fd719a434a48298c5a4a7c8b892008f7b49846f891b90a2a07ec3de8f1700d23f7c31684290d923fb402180f1253e226c4398655244a46649428ff30bfa3fac7ec8fef0ee619a41ed85090d2e047c90f92a68f7b14547ef84292372050441487bd1fe23f3a925c61d249520a60c6862d07aa4804439889b0fd620a493681cca1d30ecc87451b99f7e497c76e92651be201ac10e92710a2a194422a83db0086497494d8f1684f3087403581912372191c13c827f252d4a9e1c791cf04bd4a9632386b4a5470ae408f524180d6087492047f5901e1fd2950d0e123294a7e0c683d50fd620a40e6840b05de4a7628b8132a537064418380f122de079401485b1019e4a661dc817ea52f07a4180c30106dd4a5601e9199224648628c2c5a123094a4e0ff91cb252346d432a514f83220c448a741eb832207ac0bc469f8b2e1a7a920c191248148661e9860324313fc63008ff10e7e3fba945c3d525154a3e36e856f01f213b28fec079227d141e28391fca503186c940528d87a60fba927c18d0399487e026921ea3d301d40c8831123d1487e1ed85150c5a480491285fd249e3faa6f8d21f1be144be0c8912ea517147c205521d831a4872944c5150c8a214e3648fec908f1564423889910a544be183912ea50f02542b752858c024802920c64b24814a0e335856ea5031dcc34a527f8fea17744078870a4fb0f7403b852f083149ee2c7850ea4f318fc93bc3dd00da105a44bc1fd00b218dc44b52758c76198a939c60d09f61bba3e4c89b0f9149c6021808c901322bc4048358a4df197c2fd5233831a07e4919526d824e102a935c613248549a62f886b8a4cf0ebc0bc523b87ba18fc22584169fd306448974897a3961b5c38d88970fe914567f4923b24c91446288855d0a29499692d8fcea453019491452638e820f3a930cedd24bf051c7a6525d82763d32201c3db0805496e0a98f4c905b1f3441652598b2605b292bc5e10d7149562b485650a61494e1c5816aa4a30d7c141524f89321012925c3db009a492a914d2312452472e0c691caa49b0c0c1b747bd87aa0bd43de9235245348a4417524b89321002924c71d0bf5491e02d9230912f203c44b486d913a)) (q (ReplayFast.packedGroup 6 0xada74dc0711d354bce01887e125b54bc62d8817ca5df16ac3c652ed80e63fb2975c6190cc54a4627d9290a4d31ec44284e8380e23a0a7d6c62f0ca9390e31791988147028c7d68e42a38f471c0e545eb8bd649a2964c62525914ba61b1807ea573013c95c4e9d8c223a72973c5b102fd04860248120a5cb189402992a2a5c701d41838824a5c3013c16e81b5072a4812170c04f0c460b840dd52df809a0ffa96ec52d22854b6e302905aa5b318940298404a5af02547ec52d5848e0dba969c671048d4b462169200a59703c416b811ea593014c20152c788821452960c617089a1452435c05110d514560268514a57f183c82d52ab84364aaa95ec51722854876319921ca573089430c929385ae06ea8e8c0791119430e15f90c2a36b01dc8b051398c220fb2841c63f2105430e307819ea17f18448e8467388ce19ca85cc2ab062d42be31f90f89f5b05447d6509ba376072a841c44721f1095e1688256a0b700dc12691a0a04f0184178924e9ffb188c0dd4ff3807e108c7f9819e9e830aac1d983168147028c95c80a300da3d0495f4fe3871e43fa7a0d0eb01453c1e05f849e9d8301ac0464ea180d2023273dc227008a01ac95544ad8c3206e2051c4ad1ffa3eb4051822325a124d61d683408147028c2568ffd008a24d40464da783f64a3c8da9198926b01a409d8f408147426c2568ffd008a369c20e808b126a420c7f190af01c2038c2298ec11cf642e401c80910c06028c0da81b90c46430c8d6913110ea12c490090bf042207ec82d902705a209e2051c62d210639ec01c8fad095a3ff402282491d4206ec31190c3235a207441091a70f8a02140518f4102b605749028f069fc724d404584ad1ffa011425e84550c3206ec750cea120b6054c7d64ea1895a3ff416b92c6926b114475090b8895b3f8c25680e1215e24d422886d3217124d625680e1215e3f8c06e819704c639ec12691392136109c7d68067008e0f6c96489351e82051c7438f06a273019c2228fed215e1b2c85f44ad9fc64a4c7a08069095a42bc227913921364afc2279160a2733b0425690af01c639ec048824d006e3f8c22792931e824b04034804700be44e485c927d08da02943e087c70d7a1f9c8d085cd251e4af404651398c0a21c42148ff3a2ca21d490044ada5263d047608fe300d23fcc25584ad2272426a7f9c4451fe54b26092909b0a6e147c2138b6e9fc73f8c9498f409fc7420c9648fe31cf603740718ec11f5a4b2c968c15320b54b3e01f8611258a0af4966c8270f5e067a965d0af00d21b4c25590b92136112c114808c9fc74b049648069007e184412691a10fc61f9c3e291671fc64b1494683ed1e0e13bc2399195215e056c07080a301223b02964c043258f3c1c0a38faca58b13dc9464ea1889e3a82961c7070a214b0610381ef040642e48138df120b54afe95f90b884af095c0da52bf8d9244e295ec221204d4aee30891a122524a327f1c42f086a10848578fe321714ae622584491d4242e2955c6410c324a8e41281e7037643a40dc529382763eb2945c6250375487e1c483c723070d9413251818c4a06e289fc045036944e67f690bea1d701b491d4ff38956426a7f2c3b506dd3f8e8b1909a9d470c7c18c82f115f93a8636990ae9d3b00fc946819f09de4a8a252c62f0402072a24fc49f0abe129274dc2810c8e4532743c0f1243d3a0e14090ea83d70ed418b408580c64a2a001c1eb1d0607ac7508e9d000607a40428e8700d63a8c3238825060e054c74d4fc5848617ea0f5d29303d53c6628484049d4b17a434a41eb80064aac7508fe103d63a947e641eb8c8201ac6f881ea9d4b3a840a98f4a9d43000c035913e9d330ebc1e6400383d2460c20e80031d323c6474e86d31d423a9c3a687411d363a947dec1f724513c6622591809e2b1c1c2854003a526000a76dc63b24791f36304809100720944052913907d9000e0f480031f7a01b47e24003a3063c642258f4b000604ec78a4003a3063c642258ff304de11447eb8f4b00ba107403481471db645bc177830b1fca18dc0e787ed0fde44c43e680cd000646b47f14ff78a16047a7f9cf4b02a63f3278cc1e91fe63fdc3698f189fef01a40f486d31fed4ade3e480cc9fc71d2c7f152b5a22a1ce2959c58b0ee94ac61af8170a55f0c0c09952ad909e1f4a78ccf1902763d3a042d1830cc2460c0f4808525571b4c0f440859d4212ac7f08ea1010a3fda954c3bd254f16cc0bf529f8c0619527e2c4ad228619147e2529b90e648027fbc4ad228619147fb5297a26221d48cc5295821e03ea8c8c6010ca9460e8c18e8323224a4e25581e8a52318349465191a30646444518f1502763d2a8c8d19123063a0e741813b1d0d4a3e13781caa5130884046527d808e49b630b8400a4cb0e2c0b74fd1855a03ea7e0c74b0a1d3eee7e08fd103f63eea930c50d0ad212728c8d247232207a292fc51f0a423f9292ec40107fe1884287525b8b5a05ea435c50910d5491e0368414914701b445152358442190433152338b660602915c4690135484e69c856e9e370bc41798f1aa307460c8ffc04101d5474623983eca337184c33150dda1ba07a28c8c4ab1fe5460e03481e9232210548c1808d0452466a8c1c069082a460a8cdce9b09563f328cbc05d04de18bc0e5519183d2054c03484151d0e12ac7a542df85be) (q (ReplayFast.packedGroup 6 0x125a78cc6211e3146060299180a7db16649f65303844e4c0a93ec45124f9106603c8418a1bf014c86f549b8aea526626685baa823160ca0854978b5a1712a4ac16f02e2024c8a45377870a16143ea88a102c64ddc76e54938afa04141c28162a3e707448f9533d8b4a4cf2a48c5ab076e1e32a47c7070a1d52363938316a61b0ecc986457b8b660ef43c6455988c615ec2ac548b8e021ddaa44c36906ba068c1305351871e4d441725487871e0d140d1935126f952162c28164a907165c0b854818d261dea924c723249148ce1de9232a8ff1abc5df44978096096c0de44898912125c2b7547d8c3650b2922c62d0c064804019887510e644c48d3928d05fb1504a1742fb85fa0d4c17d435186a20d3c4284121809205a49228120894b0164252547b8c3e09640dc4e9da262459474e4f1980a23c62a3cc45124f151de01f8611251951d6034916ea8e719a4a38c6450d6951be161819ea8db00348ad546b87e6117aa34c6b50e4a4d92a33c48f0d2951863089460a59b184401f92cca8cb02fc34a5461807e5182966d29105864b328e3c63900ca1af48e35463807e18448d051c5803a4712a30c3ed22524682a2fc26b0395517630183ec90f718e443d54278882509aa2dc44128b145068a0876ea8b3123c3f5545580965152a2bc737063949ce02480e68f5b1eb493954558c3e096c0dc54538e020baaa28c6430d71513e308803f0fc31f848d0544d83e601faa25c585070a1dbaa24c2f51749511e322923ca88b1faca21c48f04c951063928530a87f00fc308943f260d508630e8047089e508259ecae3053a2cf2a1fd12907d950f62f285f30d3150ee3c98778a8730afc56743eba36e0faaa1bc25f0d35120e24190cea33f467c05254359032072a8d9c05b236644f2a19c63b0d694b6e10392daa8630144902542f80b6102aa16c669237950ae27b88e0a8530f6c1ee845aa84f1874a1054258bd21a62a11c62b0ca950862478400a83f1474508541d85e62baaa0dd1ab07d9506604880a4a82f0fb48db807e8f9b11e43e647f7a2ca1fdaa0ac64103cd219e2c8839310cd4b96326807925c9504e08a8348a82302840b247d9898215d405081650fb24fe2a07c61d0c36142aa06c57721ee1dbaa05c5b10e5a04c429a4815873e0bdc1e18803102950262c98099012615bc1b08170a80f15e49ab5405822e4b0aa01d12100924f82a00c12b025e00a29ffc5a10ebe05642bc8840a7fb138428653fb87b60f7c24d53f98aea4efa9fbc3b50b6204c40be53f588be115c31f914290931ec442453f3876a04b40bc40c3818605ca9f8c5690aca14d29d1c75d27454fbe335846aa7db0e643bc53c78b324f1a9f0c59927c14e1e1af835b03a64e1a7facdf31fea08047e1428b8e4a16bc3c6428785160d9414353eb83a20c629d1d3a30edd4fa60e8826905094f9e2319346a7cb18640de53e3817a44823cac58b0b561e542e353e1873205ba9efc0bd02d944ce1c69132a7bb01c40f253db87621e5c1e547b78d4a1eda9e4c61f03714dde07e9376a66b0e0499a86e90fba22ac9e452f58b021dba88dc6e125e906de30f81b6858f446c16353d98b0e4cda9ebc859113e4f5645693d3874e4e129e8c1b70c46187c3be53cf817a44b29e6c38d27971e7c9a053c98d0a16043b853c7873244ca9e2c5ab0f321712437c58110dd4f0e26c81e8a783188c3aa53bf88c611fa9dec79d26914eee44f93b9915a4e129dbc1dd23e54ed61d18782a70b169c9c253b386fe1ba43b653b18f3e0f3a9d7c4070a614eb626a85890b854ea605b93a8a757068c17153a9815600a29d3c1a304554e9615582e6a747210c45453a183ae0c4a9cfc2a5271d201640282f8a73b143c2b484a0a73719f423193998ede4e5e991847aa72b0be48edd1db0f054e4e05f80eea723118c23d538f8dd24d529c6c5ab0f2a17129aac37f26aa1db29c1c39527054e2e26a85c2a713139407d538781aa0a0a9c2c6a50f094e0e2c6931ca70319d43b7537f83464df43b98260a6fb068c172537b89c214ca9bcc0bb22414dde37282e6a6eb02ec0b553738b164cda9b8c463096d4dbe07e82e88be3178c2f847b78f6e1e129b6c0bf04c94ad632192b4a6d70eac19e83c6a6871d7c38b82a526854da61d59367867a0f2a999c3b926654d963248412a6c720fc25953618f460f329afc5a726bb118c9a9535b813a19d413253598d5e1e129abc10302c54d5688d82c8a6a71e1441f84b6a6a30da4130534f8f464d2a9a6c11502dd4d2e1a183ce901f203c45b53498e021de29a3c843116d4d1637f8778a68720343c35341875a0f3299fc3ad05114cf638b8782a6771e8c9985339854a202299bc5a90b894cd61bd857b014204240b3533381ae47e2998c5870b894cbe23f87d902cd4cb63d185caa657035c1445329a22649d298dd31b02ad1f6641a87d8a64f011404653258c9249da991c80f11514c86235856ea63f0f8c23d531d817605c298dc7d50f9d4c6612f9317847e1a5298ac50b262701448c645f18be21a52988c3ab066a435a987c04f03694c360e88282a61716340b8530980ee1052983c61120b54c16101889ca6071864980c04503714bfe101905aa5fb112c04648a38896228a44ec03f218644a48d645038aba140c44e50db80de436a97dc0f500514be631c81caa5ef1f8482d52f581e6) (ReplayFast.packedGroup 6 0xd1c1e453b1868e4ec2ae8c6610465573e1db87272b9b1e6c3c655bd8dca436213dc3852b79025e13d8096ab970e9c38b91dd2679570612f861f2b815726158836eab8f08ec87f82610096571630c81baab871bd47ef55c1808a06eaadfc61904c556f63ea88a121ca0b0476e55bb8e061bd435855b985863b72adbc7030eb156d61be857f0212058a9c7c58502124e3aad9c8132b630e7c1e1510f870a16143ea88a1221d56be0218118a21f5214887876ea517014c94555ad8fae1ffc16255ab8e0617eaaa6c585070a5534a424ffd84ca09840258ffcab531c849a4c3e107b6142a378c39326911bb638085952b49173e37885cf0dd952ee1d193848d631ac4a5d412d825a48caad3c00d023556961c995770ef9568e173804f05c956861c9870d0b221df2acfc3fb022e4512acec58f094615a4289559b8d4a28f286bc3b921ad4c8e3528fa888fb11f4991886eab33158c0c0559789563ac2058c241016248aa9b7c6e526dd565630c861505d1564e2259048ab231384ac7c3f322894ede09693b6ab1b186c34b41b383660ba2ac5c075050d5436a868784ab13064c0c88284ab0f0b8cabd81b8ab0b1c5c3c341df85561c1437b81dea4731d9c91c558389c256062c783f30a1555fe0968129005153669f680750505534e3b294d2a877012402582e8a7db0a24141864710494b4e1c98701287545ae2c7916a9bb337946ed81f51bb1025e04b92d28ef71c043c993ec824716543bd86870245030e2cb83910185216e9a683910b2e216c34f94d9294555f60c7819505c954961da952493f727ec4ff8028aaf70b8c31182e6aaf30ed418a53a1876a4e827f2c2ab1fc955de172861f29c955d6021811aaad755ac3b755738f3652a2ab8d0e31db955be1d7817eaadb163c24d556b8aa61e12ab4c5b102620602ab3c7b3116d55363ee954caacb15ac2b0850caa7f18eca9f5563a1ea0f0aab0c23b04c155762bf955ca6a7169c9a9555f8afe0ddcaaec10502c50b3e1b482cf04c1048e3b0857b10a616cc3218122aab7096c0b9554b871e0b2caa555598bda17cc35a5557841e084c0fc9008a9cf0e1487244e789ce1c7c37b94e6aaab07047b3554faa9e1ad2aa9c6a51f65553e3b3954eaaa338fc1038df8aa9f19a4a644fe3870a3f8aa9bc09d2a6d55364558770aa9709541b75549824e3c4aaa3c17d00de05faaa2c38f022203040b55543913e22b499e5541994a0844656553f8c7a1e42a9ed53d041207f47a3553d9bb607c46ec531b870a4c6c87242cd859a0dbaa9dc8010fa554e68068e0904123f22a9bc7b3290954d615587270629545e3d29516aa6701a4099535b870a4d6aa98c1af26a154be0358824aa5b0ebc1a0552b883a19529d0c12d274154a627a903aaa4f0ee487355258e5a04c418b54c18b265302a91c58108ea1dbaa8ac2ab2a0a43a43b29514aa430e7c19483c2a96f03f4a5b539d8b1e4e72a8fd1c10ddd01c62d983bd00e154761bc876caa371cdc3c855198b4a5282a8bc6bb1f65545615590e907661d9c0ef55138c861ce2906c7930e4e48343bc4123a1de048a9acc5a726b154460e88314aa1f19843ac550da96222e2a85d2c92a1315742b484a2aa0f0654a6f5377a22252127f1c8a10faa1614a42876f013a19d47f1535b91421f541c7858526ee52143b7836926b553ce3b394f2aa0b0e3c0d7870505c952b61de94acaa0716143b7550191421dbaa7fc2ad21cd53f62c2838529fa058aa76c0db29d9030e08880c2a9fb444476e54fb819648ca3d6c6d70f59079e03a81e6a9f3042c0888028a9ef156c0b954f58cd2098244bc13302f901c644b8071254d12b633084aca4af177c92b54f3847e0dbaa78c57121dd3f161b4835f1f8953be1b4835f05c953b606c8028a9d71174247845aa9d315f43b754e7855e1b8a3d6c7ad2521539617282e7009e06e2a71c943128e17eaa70c67f16e9461e15786f7230d537e1568028a9bb1c143a854a78b1e0fcca53850aa96f1b9417547358e6a52daa6dc1d301b60a1aa6cc10b00513f168808fc506dd53561d094d4a9af01c441254d5873e2e9aa69c2af06dd53261c794c8a9a3013420254cf803e04caa66c06b03c9532e0d68262a9930984a63c2cb06dd531644286eea98716cc1de8790a98304540b954bf85ae098aa5ec37925e952ee35985faa9730b2c13354b78e6217eaa4ac593292952d611f8672a9670e7c87b54b18f6a0f0aa57cedd01fa1b9428854ad81964a9aa55c6b10ce552a6393857aa69b0e449a654a78ad2126a97ac67d25e952961f9851083bf17ec39081df06291c86390872b0bf507ae15581eaa9470e440b752f7840a4bda281c5690a05369e3178da6a30b1d7c8c252458846491291ac453246950361bc940c8fb30e043ec51b3885646ca979c20725e53fce3088ff28d3f003c34f54a187524d62a4fc601284551be307946ea7f313049fc5407830a501a9abc37d26ad390e0ff8e42a6fb0e3c9be50bf806e42fa95dc03f25754b1601e92c4a55f03dc957528f80ba4a3a405c3d91015137e1ec84dea8230e04a08533d874e4cf2a45c393291552161c29484a27300fc89c52f980ca4be29d9c57d27654f6e1c693daa46f10dc91b5291807a4a4296ec64525b94c761ca931ca69b164c9a6538d8b164e3212bc04b04ad465e0fd9196a93b0ebc8fc44978c3e)))) (q (q (ReplayFast.packedGroup 6 0x20743d386a30d6a417a0e1c9ad16022fbc4d58c1d064640ec830905d1faa54a4373867d0cee310c62091390b1e207428587a709c2070c39c92a720193d0e2fe96cb1e86307458082b90656506a7a1cb010e5a0aac622950505ca2d74b60867f213a5ac428f8e9f1e855b4645888a12895506e81d905d1faa19f433f803f28355b3e3ea96cd90be433ab65c29f05424d445695529aa524182b62c421086e5b12b64c58f0945533ea6793b4ad8f185c30c8fdd2d3e10dc4518df8ad8b385cb61d27720915b061ad835d1cba10641894fcd8b0e142a7e5cfcb08423f3280ad01b08424052b5ece0b084238326f7cded084237bab5bd6b71c4d082621b842b205e08247eb56a7ad4e37e40f88e16ad4f54e47138419084238cab17c38b2c5d43162b4855f0a1542b685684f520e53f0eb5390c49be73f0c6f98e1303e2380a7e1d6bd041207f47e156bd9fa607cc805502d807e07c4b5e902d0fce13d4b5fd16707e15af60d081f1057e40b2b5dd69f203607c482456b98b1e142a8d5c03f09ea0afc8d556b79fba082481d56b583d241e485a96b3007e13d48d5d1ab07e15ace0f490b5057e4142b58d05d1ffe07c481456af82a63e5aad3c0192b4d5aaeb5596ad82aa10dc81d56ab9c4e385c21081411c6639746eb56a9817e098a894d12907e15a9e27a9084ad43161cb504add8d022b72b52d1c10b9d5a8e3a08745079d5a8628585630b895a7e7f384211fb95a762c390d8a9730e3c1b494b8a507503c34a876725055a6e15295caad330e343d083cca2671e7c89956978e0259c2af0c7932bb257842bd561d8f3e5872b4ac63f082559a632b84548ce71a1c33947098d1a1c243be480d8ebe08e440694a0aab7552c2b0955aaa6b0ce4a9a54ab86ee59a237ec3970df951be12194aaa6b30ea49ac5407807651ba275c37d280d0ad615a84eaa5bb01dc96e482980ca20a29d1c37927454d0e1d39342a6ff0e3c9bf4ea3824a3a8a743c06f1d0d45062bb9140ad27152c62e5691874e2e72b3dc3772cf55a3e10381ef203954c630a9530ad1b1cb429852fb8e0e4d24a028f1525f61442b45c5450a9e152c636568987460e841cf8baaad0f0b94b42c86b05c55a0e1c1876cad0315dc2bc88f0acff0e040b25567aace432ab34c3812cd154061bc9500acfb150c2a48a10acf7558c0b2567990be16eab3bc64d0bf5534624c94d0aceb3a7c298555b871e0b5caad56738ad2157c287567187261df2a67d4cf116d598e0c79662acdf16643be566d87464612b35c5770aea2c7ab34c38516cd561e00882ad021e561aa60c39129814a5627292948df70abc37d5541aa82083c1098d60accf53e40b7566586ee0592b31c19304c159862ba8573178d597e5ae83e516c1597630a861905c9596e30b8402a3b70e9c17fd1db05fd59662a58abeacaf152c5eb55578a96151462b42cf871e0b3a708c54b165137eeaab8e1103f608446fd4e11aaae38040fb8e10acab0e44a8382e705ca063ca7c5653a3d214c2b20c18f2c81594620080130bf5593e05c8028a52b0ab494a564d8bce17d434e53018c3e4c02b25c70f05c93f7e2bb85790aea2ada37dc6fb1fbd5926a6183bd2c8f39740be564586b61e42b21c08b01d959060c8822aac7f1f54a08563d8c3a0ff2a68c61d29a1531e1db87312c012dae23c8b6a85a30b44a63563b86d20d7c17556398aee15d462954df87224404a6f836eac6f01b4076560384e609bc7b154cf906e16eaa41c0bd290531fe2bb85750ae631fa00bc017299d56ae2c9931c8deb1bd4ad54123877a048aaecc5912bb106de8c081b72412127aa81c3850faa2284a429503013a580ab1ad4a122164bd2b19c19917ed58c6904930f02d558be2c98170ac5b0cfc0e88269261958ae3118710abef57dc60b56298b261432370c3bd29520a2c099430f861e1b82b13c71d249247140128132a9af53cca2846fd8d1e1bf43bb52a7877a535c95341238ec6440409155e18d0e5782370c0f70dc20adab12c5910a15588e30d8710a6bb0e9c2d386a526b958861c48e98ab0b0e9cac2561f813a44829b3c38d07564d9ab0ec38d268949fe15891f2831b063493f81c8ac372044b0cc8ad2975585e1bc876e8dbf192436f561587163a623b8c37f0ee147ce19f91f2ac270c941645611801e007c08f560f8d76193ab06d3e12806047ab05c8a125e957a688e86692bd153868898fea990f53846438681170d538633e94e0a9030e5ca4055b9872e0dba872d5b921c9582630f8694ac0f1c9490d56058e4e1e4217cc32505f1580e33a8262a6730e9499c55ad86fa040cad69356818b031412f560185660c52a86c3a32a1913ae27586e2a3bb0e9cac28717024e477240ac2a5102957fe286850f0e061002ac4c3b90bde17d435a9588902b0c8440a55fd8bde17d435a55fb8dd215f40839354858b0c94162546b8cc251aaac2c5a52b0957e68728edd01fa56f2afbc321187557d61bf92f4ab6b56d488893b2abe716c490d55f1865a558c9ab55ef831e064411653678f3e4d9a9a2c591268957b635286a917c1574e3cf95d2abd706940628262abd3177c35b55cb824e572aaf3c2b1062d57961cf83a31879578e19f8314abc34924aefc5950d1a1bf43ba551b876e546aaeec63f0bf5576e35484b6abb31bfc3ba55d78f2652a2ab4c3b52ad1575639f8776aba7) (ReplayFast.packedGroup 6 0x89ca108e971d0239cc7308e7d1cc60afc3078639049e066c3ef86bd251e03847254e979e6249f423694211e52089c3a080571e8607b474b8fc9205200dc126819d0fc61f14a0c80e11d513a5e798927d08da3ca411381ed00ae1d040a98f571f2600dc12686390fde038474b47efa51e50643e287ee9e631d0479880569e870884798c15502a637aa794c41d021218f43314eb19d6210ac21e90909d6338e42138e3282430484848842f20dd3a7e21b906e9cd710842158e268243101c21381209c2f241448383211205015e084863d1d3e10743318e9f00ae1d143a0841d1cd6385c21590491cba3d0a735c1ed28f2089c11090491faa4034213863920a25084960905d1cd606743ef86bd251e03847584e9f80ae1d1439e874120c2042431e8e9f1c2e011c93e845128f2100c8248f311e5201a47a281ed044e08847ea900d0c1e3f0c0788fdb1cd6416c3ef86bd234e453c37582ef0a2e54ca7edd47920924b0406e959720a13f0e2c790611dd649ec86c940709ca04cc3ef82ef0d7a453a7a2c4510cc53cc63a087451e613d0e09f8f289dc309440524ea7a1b2104a74fc7450e8205447ba4e5f805a3b82104c0312899015e3a0874520761cf483082091c2e48dc41387bf0066397c78e900d1d4e016c02b90491e5239743308e9e9d4f01fc0f68ea69e3b0164770c1f900fd211e42385269d4f04fc74f8f2884131d143a08ea720a208242dc8f748dd718e48e142098e821cf43a2952920c240ec3068e5f1d4e41441048e6b08e60fa4411884d021218f42a885170da21b2c451905d20be4124334851f0d6a3ca43939627004e54ca104c7410e8a3a9c8288e5f0e7a418481d860d2a52042431e8ee120ba3c747ea803f235a207441188270d7a222c3d78f4303da198411092bb201a0924375905f0952487482480611cba0822375c6bd0cd244748e3876920921bac97685d3251e3ac27a1d0611e3a3f5401f91ad104e1ebc3068fc31e863d140cf4f43a0c23c747ea803f235a209c3d7881d0d7a18f40cc8f43201a3f6c82f84a9243a412403088a30a5e08227edc6692336471cac94fc3a5763d160f7900d1e873a7c7948f3182763dd278ec22728a93b863a087451d4e1b448284ea7821218f422986631cbe1d0439e87452a5240ec0f682271faa4aec12680e31cd5397e3a28741207618f420e96c49bdf4124210903a8cbb40f42109030824341e421090908213042430b86130e82197409083f1a10a108484e41218cba048408486170c3217f43a2873d0e825a7c6f78421007e412485090c307e213d43f3867d2d7d37be81d8dcf82a63e1260ed03b02823cc2104cf451e52082478e465d8c7a070c32e9276841300fc86141c38242042430b86130c3217f43a2873d0e82070cb5682091c9237e470b83f1807e13d415f96a5218508263a087450c2e0424b568e26839f47040cf41c38386391421b908483875ab433f867d1bf2392471384f528c600fc89441218212197c30b86190cba1d1431e874104120484b5b843708425a9c6fc872d03e254e471980791049048610486170c321d0409082031fb904860908c1d0cfe19f410481090cbe185c30c865d0bfa1d1439e863d0e8210bc21096b51b9e1cb4a9796bb205a3f2472e806d01c6420c7f681c31cc23a9c78e8061200200e417882750c660fc487d81ce9b9f10842fe88a32d8e46ac8504c1d8212197c30b86130c321d1431e8741210a5ac4210806b104a427439688a28413042430b87450e8240ec21b8e1702121d043a286172076108432e863d2d850486150812102125a8c32f86170c26186432e87450e7a1d046e7829d052e2d9c5db935104c608ecae38bf9017e0d6c62984cb0412038cb594209983a082406f91510505373e150812102125a8c32f86170c26186432e87450e7a0a7414b820f04062d9c5db935104c6571c5fc80bf0646314c61384cb0e5a07a4b6080e31bdd307681884371c1d26ae09d8dce8eeb3d247ac81f31bb9082610496bc899f40bc21b8e0c834300fc0d0432780da458a0e1cfdd09ea400a090c1092d46185c30986190cba1cf43a0948b2bb21bf4aef87750b160a840908b610a922d92090c12117e631340cc86811ffd0486090868117e231440cc84cf2785048609083e50a923142090cfdb0a9258ca084d6a30cbe184c30c865d0e7a1d040e1832718922c049e3948b2bb21bf43bb95df15322fbc6218b5d188204240cc80a10d023b840908e5e864f070c32f86170c26197439e874105422c5caec86fd2bbe2c445698327161d1a8e1de817c864f1a047e141c3ad46197c30b86130c3219742fe87450e7a18f43a08f4303861a8c4d58aed28360c9c5f349ab8d461d0431e873d0e8a197430c86130c2e197cb518f43038626ac57d8321207641747ea867d0cfe51824d5c7410c7a1cf43a2865d0c32184c30b865f2d463d0c15081c28d471d0431e873d0e8a197430c86130c2e197cb518f4303861c9c35182a116311a8e3a0873d0e8a197430c86130c2e197c31e96a31e86070c39686a305422c4a351c7410c7a1cf43a2865d0c32184c30b865f2d463d0c0e187130d4616949da88b111424ecc1508b112d42151458a46a385422bb20e1c5e30bfa2fbc0e187270bc217f43518c4b22261a9480082bf218d1a8e62589ad135640ec830905d1faa1b9c33e86772272)) (q (ReplayFast.packedGroup 6 0x35947e192311ab9181e0f6818d0d7a48748d391cb1b5a3f0c6968d870dd6145ca3a814519ed09ce5cf8219031a469c1398d4b1faa181c3b387632231181e9188d5684e708641118d47173e07b40c68e8110ea44c43e4804506ce0dac0c78607062a3ce4139814d19c909ce3228d5307ba51d4a00808f019e334c13980cc9e7308641ee80450ece1d942b0856b031e3c7c2fd8d490c4606ac6aa92911e723392303c3dd0ece15b42b38561031e192472e86df1e3e112430f86231a9235346a886071aa92e7e5cf841b1fb93f9e7948d829fbb08641118fdc973f08641118b9f1fbb3f6c0a98d1d00ca34427edcd5d00ca351a7a2cd4d00ca35f25cfc21904462e7c7a28f309fab1b246a94f4581c23d147534fc384460f7411387670eca063c32293c10bf53d160708f450da6357a7a2c2f30da63652798c567185f0d9c0bf4b9f86d60d9c10c8223062a063435e876706da1d8c6178283173e3cc48cb82711e863372798c7670ec6334c1398f431aa52e7e0458b9e985f086411181ed031a1af461781c91e613d0e32286be985f08641118c2f1e63351c0a98d10985f022c10c822304e20dac1b383150196101c3b18c2f0b4e4d6445a87b10da612e20c6c873103a088c10c822703da3a046b08d4f031a35fc9148227043207b411188731d02353c40e818d1afe18e4032818f1b3e3cc40e587f3105e1bac28b8fc30c863c7c6b88f431e893f0e6cd84b10952336c0708d8a9e8b1d9c3b285610ec61ce42fd8da10e7656a46ce84f50116276a7a1c22703da086411188731d0235c46a7881d031a35fc31c80651e62072c3f9882f0dd6145c6cf80450eca0d9c2b0876306d615ac2ef862303561ce46ce8313252233bc79cc0f11fed3cc61138d9f0432353c3b3876304d609c46cd8f298c861afa78fc7670eca063c1ed86250bf5181e30384f508e20fa20c6c2270432353c111876706da15b42b383670ac215ac0c783dd1e3e35c40c68d9f0dbe17f430f86230a1636646ce84f5235a0fa401c8471198a362c06e84490506336c1378bbc831b089c10c82231e3e35c41e983dd1a9e35840f687670eca0d9c3b1836b031e1c4c31b82f3062a3ca42fd85fd0c3e188c6cc8d9d0dae06346cd8f311e6b09ac35f4f319a9e0bcc31b806d03da07243f88857257a1c6a0c6c2710cce0632794cd4f05e60db41b38645050a366c1388b9f081a2e94290814d1a0a51d46774f1f87ba353c6b0876706da15b43b2856706ce15841b5818f0c4a111436f85fb1b3e0c5432282f3050a366c1388b9e9d0301143b38765031e3a041ee8e970c4a17ec32286cf0d921b4c6d194271b213a5e1ee87670eca063c74b85fb0c52191494f8ef78d9235d275cc6c91b453a5e30f86231d2e18bc754c6cf1aa13a5e36791911b493a0674b8e811d723aa477b8e431ad93bde72587670ec61ad432192291af13ae66ae8e4b1ab53ac6316862f1a953aa66a58e4b1a913a063b38765031e0f6c31285fb0c863a043678d5128423a9e3698d4c9d033a0436786d31d4e48a46c094211af93a9e05194211b293a066b494230bfe1b4c7404e979d2e3a7e3648d829d2f1b243678da31c9635d4a108e858da63642740cd632842357a739ce730d923372739c6bd232e354c2588d4a999f34448cb8cce9cd7180c3008d769cc718e40f7928f1032518a730c24f23413936266867d2281392e30184232401392627a860d0ddd382628e86350e35375e6ec820d04023d1a6e7c04324e5307635391848fcb0e0c33f91408ba70e24887452b8726162c9de448587625732193c5ad075e05f2146c38f21ce53cc35c419b80d249c20bbc0570e821074794817703360a3411090151cba050478f428d82ee10743a287412d5509d67358e9f1c65066e3a0805702ee373c3a0873d00ae3ca40bb81ed083a10dc210819b1cba048471990a1044e183427a969f007e0afc86187df0fca1af444586ef0ba64a3c0708eb883371d0479481770e8a10740cd8275044e5aaa0cdc7410e7a05dc3a2819b084210dc85090b5064e392213ac74100ae108413a81411e6909d63a080571e5205dc3a2819b09ea183421b81ed04ea00fc15f90c302821f7c3f28f390d7a222c84186ef1d0a174c94742758e82107431e92771bf1066e20e84bd024239742178c1c82ef3ca43a0827502ee066c213828d1d62088480d428da8f210f48e88e088337408c11091d11d6105de13a80570e8205dc0a98f9c82ef09d43a084851d6249f40848f29044e0a340f680570e7a109c8508177029a3bda0bbc41d1fce0afc307819b1d62011c20184ef02ee14aa0cdc19b25fe093c739924b213905de3ef87e50d7a222c37785d3204e4a3c79a81771d7114ae20e8eb1008e100c28084890da24272242c0570e8209d420e8e5d02823ce421e94791bad0a3613a83db083a015c08487450e7a18f43a083610eca1d9c6da8d970bf610f4213818f032255f465b8d891a8a35644518e5d057e1cb468682f112f509d61ed841d021218f43a092c11c96420c295848506ce0d843b2836d0ece3384a3485fb2ca236c40c78191091e099c6a28d59051a36a412982751251121620e8e4b090a392c20e863d28d914ae960874100ae10747258e5d02823932242c52b02121cf431e84030802123424285071d4d14ae29593649c974b0479481ed00ae1cf43a08f431e62) (q (ReplayFast.packedGroup 6 0x355c36f861f1d5120be21c860300661d943b0862b2846486443a8ce522620b5c41791ad09de58ac6aa4509800e3f6c2848d4b1e3e19147ea45ff82a23442284c0071fb63a9c00381ed1fb60184651842d080e3c7c314805307b6063c284802d005e32f467284911e32355444a8873234e44f40428d5719fa190c7438e728a13001c0f68fdb00c2328c78f91b31aae190c7ea40078a1201840f685ff10e61af40038ca900ca4874658901525f13a1624b80ee800f14240308fdb0bfe21cc35e862f03da1d9c3b2818f07ba3a1479486451e863c7c2fd826b194e188c0e5800709ea32ca794c50900c232c43648fda9d0b1424030865b1fb60d1420e836d06c210d421d8ca719561894963944521bd1fce33c83e88c671d9c3b086d30d9e32aca338cae8bff142403085ff194e18947ed862f03da1d9c3b08633244a32bc3698695091e32aa319c50900c217fc6538fdb083a18ca35fc43b195518ce36986cf1956516465745ff80c214247ed862f03da180c72586551952107436486bf196114267ed865b0c661fb489885091e523f6c2848e6b1fb618cc35e887303da4b442ff45098cb63f6c31987f306c61af443985ff085a142402c81ed1cbe1b3c44a8ccb2036125c6d245098c4a1d943b082d90e2214243a490288bff18cc35e88730fda44c47ed865b03da17fc7429026a053052c67c4e859d0a3c7a2ffc5ff204f3ca4735843f1f593ca63b2876105b2188c38884ef0e9235ec417c603087248fa2ffc4bd1e5220bc2ff4f299e5220be3a4882e9e5318bc794952b28b13ca6794844120471b3c6c04f298c4a0db41b085610ad64b2428a850f04ca408a742c6d31afa19145cf46339fb610fc319482f83923f0c6c445ff8bfe18046d28d9328b63612319cfdb0cb607b43198e850e9235ec019882e9d0b3f6c3198e85204e01640f68fdb0c6621e41b18873234e48748cb862f249e0bbc252826b1aea335c79492151a0201bc7a18d6d0dd6145c8b7807f005e33a27a1c7670ec63d0a794cd750ece1d8c7948d78a04f3f6c3198e8510f20d8c0198f1c9d0b39ac0f68fac905f180c3b2876105b2188c38884ef251a448c7d6463380b23f6c0f6921d0c6620bc742501b8c4a1d9c3b082d90346369466584990d3920be80d8fda8c6707b47ed919700b24874319887906c6397c417901b894a405613591f0905f337406f8cc88c6707b402c921d1e3e18941ed8fdb0cb608943b3856d0ace15840c786330c861b7c6c188950e7e36aa319c6cf00b2487478f882f0c8a18ca417cf1f0c9e516c6d146339e3e129413587632c1d012e6a780591b3648743f983631cbe3314025882f0c66063c1ed8625258e35fc258808519b6341480d9014a0470b5c86f501b80de00b40178cc523d633ba35fc76706da0d9c3b1864525da0a0c35f4fdb8cb608940308fdb195940566a780591b36487497487f29fcf1d0c6d04fdb82a2347a20dcf1f0c8a366c7ed8cc504b6106a7edcf1f0c8a366c1b68361013a0994a2d8e818d96362a32dce8102aa196a740cfdb00c2063c65686190cb23c7c653900d0ece1d9474085fa9e6b32d43a08cb69d03328c3b387631d023f9c79a500d8ece1d941ee95dca003053c68c465b8cb6356c78f8fdb0cb235827eec02d00fd196e030823300c232947ee8d5d084a351c1b683670ec6063c30c90010cb618ec1428d6504e2400e3528bc4a003351c3b3836d0eca0d9c3b185fb1fee0a146b282710d4a25e27fbc7632ab13f9e1b683670d4209c4142866112b93f763b38765031e0f747ed8d610c3257727edc0610ca208ca7e1c7671e731d8ca384f358d6a32c2685c7171ad2355c1788d0a9d633a04653842b1ad93a0621084371951369e02e8da696af10a46ae46079a8e35947ed921c831b10d421d8d6e80c314bc5ab8061083a181c72e83dd031a088c11387670eca063c3aa86230bf6191421a8ef699a70f0468c4b5786da181c78f864500c2107402286250a72088c72e818d044e0d8421d8b9f284214541328b56973f1b246c84b57a2ee06f2303c219044601840c686070c923c7c2b3856b0f931ca4298472b88523472303c60706d60d9c18a841d06da0d843248625085235746a58d8705e610ec6be94210a2a0f1c68e8d8104ca330c1e0825116ad181e32486071e3d192621484351ad9181e20e804506da0d842b0856b0bbe10a421a843b0e5635b46be94752592508428a850f04ca1c1c0de4273878234720e4c6c91b6106361118227031a35820e3c0e102fd06360a98d1e80c3089c1398061038e35fa030c273044e07b40c686bd0446358410c8d4f00c234148d3876300ca4be48a786eb243a09ac17786070a2e488c6cd41c7844e0864111827307ba07b40c686bd1ac2353c0308d050ece15b42b38561031e071c6cd863304e2072432482f30dbe367a324cd9b0c3e106e3628d98838f106c7e140618ece1d8c030902705e2487431481c71e6a366a139c2730a5f159c1b3817c84e707b410c82231d0221d489882730c5218bc79c8eb084e707b4111818d0d7a1d943b18b9f04e6493c17786070f92192429787388f93469c0f686bd243a493c17787c9039609ac3b2876319a651d439c864319e605146924cd38ece1d8c28b840b1fcd1f263b287631aca190c39c85170a5e102c6ae460785de07b40c686bd243a469c11186071ad2) (ReplayFast.packedGroup 6 0x33220a7c47308e2001c32d86070fe62c441f38911029e331464b850980b61424725414f800e51546b18caf029e3482488c0070ace0d9c44dc19b02f91fce17e840708a9181e00382e105fa101c32d8761143a0b5c30f86071b491d6e00382fd0936243c32d8b0f080e1d9c3b2818f08aa186481443e985fa126c203865b000e33b43ad8b0f2aca0fa458d845709ea0f4467a475b800e11c42398cf128aa32e2373c6cf19e10fa617e84070cb6001c1b0876106d6063cab283e90c461864abd8cf50c0f115464f43e9880e1d9c3b285670ad60fa42988cf70a3a246c589851bacd217ea1f4cced0ece1d8c254911919e50bf632d80070eca1d847f390a10c5a0bf431182e12aca1c4416c83e90c064864673851b19ee1cec67c451b880e1d9c3b285670ec615ac389851d113614c448d8b2f19ca46f43528cf287d30bf431187650ec2001c17095650e220b64674814d1ab50bf6850862d1fce181c203865b0ac215ac2858e6b07d235dc32a88730d7a469c0428d010a3613e4674904905fa329a28dcd770ad61584285865b000e0d841b58b1108b64124674851b21f6356a28dc36d06ce3cd40708147199d0fa62b585610a1642843168fe70c0e101c32d8007248a0fa428d8b1108b63f6c373889510ea486489891ad0072038c65c46e78c5a1b9a28dc4f509ee32cc7ed8cf487d342847f392450ad61584285862d0cb60fa427a84f7196633d482491991a1221cc8d3808487d34284735856b0ac2142c3168fe70c0e101c32d800706c21d841b58b1112222c9c22d804507d2412417381bb15de187c28d86e7a43233d228dc62d07aa2254373887510e648643d391310fe633c21f4c76316521d84593862d080e1d6c2b3856b0a662c8c28e851f0a3614646848c95232221d489883e90b02118c42088b1221142867f38607080e196c00385610ad635c4850850b1b3a13d4588902d08b543ee17382c115dd428630380070eca1d8431182e12aca1c4416c90509fcf181c003902d214232b47f382e1029633ba7f3c607214235c48168cad1b3a48dc40e91a7227a367c0aa8fe71ac1428681690a10426329a850c607205a001c3b287612a824284863c62305c20b64ab28710a143181c816840708b6196c3b285610ad6142c850861f042632cc27a81fb13b6328ca1690b58d9232c2850d02d0d9e41861098caea0a333bc0a68d60a09301141b08561232a038c0b84fdb800e287416b861f1fb64c3a81dc1fb0422351a816c56706ce071a79ac06b060e03849f694cc993f2c5c58886e915d907f618a81fd2345226e032889a943b013c949473d86c20d9c1e346078c323cd430384d31d52195c0c787650ece18642fd8023238a158400380152b8a4bec3b186b5205a1cf450e86a5193d28763b08d751b4613d44fa867d14391cf681d87410e7a36d281dcdb30e8e36da816c4070ace1d8c2b587130a3a14c481686a5146540b632d80071aea368c6d680330c1244f44159131235a4b1480dcdab05c233ca64fc0070ec21d8c5058a43144619f46b984f709ea33c41708da494972c643538ae28c0f001c30c92751e6a016c203865b06c2158479880df02e2327c320863d2036354c6d68cc91a4a07e472f8a4b0f72057435e8cf323964ae4303501b9e62196c3b186a901ae400a79ac56706ce071c30c8f351d52134c30c865b000e0db41b392751e2e32c4651828504e22b8c0fb901a9e6b3cd480ad3031fb70db41b08fda9e6b405479a8cb3194e1864203865b0ece1d942b385610ad6063c389850b0a6213d428e8c6d142240a632b85faa03732943a68cb6a02b001c1708c990e9605346524ea98ece1d8434a4c9f800e4baa32dd0152052001c945841d25923aa432d901b257240b42158c9f02a63292816cca902a23472814cea90cb63ac224dc0070ada158424e94550935409e8138ca9087a35f2813c42b084e32aa80dc5610ad6523a80ad0151d52196c656842b1afd405632d8ea9087e40062148ca89fb7038c1324cdd89523372754c3671d52019c2b3806903012be617883c115f13f5620e808c9d5310740039326910b10ec2138d7e8cb710744428fd5000e196a0dac00706da0d840da81bb0c3e0992740c00700c20db41b08d7123023c7c3f58645017e366c13294211d0122260ae8d1e910b3aa4030843f1ae2106e030800708364602004c88511121e9c3e2800901493f567548ca71e3e1914658841d00c232b43638cab000e4604312836d06c2516c7a1c51504c93aa621a800700c210dc656841d0cb701b49934061831e18648064007800e086c32d80611afe33f474f4061800e086c10b8061031e39cc30f864d1d513ca63678d8c9d531d9c3b18d110d9e1b2435a8da29ce71d9c3b283dd2ced018632d8007043601843b38765031e32b465483dd0c9a39cc2fd4ea78ec61ad232dc0610cb6001c10d8cad0ece1d8c36492a5196139ce30f86cf195d196e003821b0cb6085c688c1551ac133f63b387632549196e0aa80070cb61d9c3b2862507b646f410b86df8d92359232dc1ed248a196c6bb8623000e1d943b186cf1ae61b246ba955928590c463b287630c960c4439c465b800e085c32d90011ab5196e0f6842d00b600cc9428509a5d221e2003c06103da196c7ed8007194614246a486df248a352a417c04f25951b7e1ee87670ada159c2b0818f105e))))) (q (q (q (ReplayFast.packedGroup 6 0x192c3aa404b829e3c7c003928b0572196c2778677089e1134220804b194a35846b38d5d0c02016c1f38d690c861b7a3adc08519fd012e0a78f1f0eb6192c3218677089a113c32d95410fe6012c65647f3829e19dc2278f1f0eb6190c0aa90b48eb7053c33b844d000e45dc9454677800e053c1b0862523020db4a2c8f428c671b046d4449b870a43dca25441b9b0614746d641b58da606d21f3c6d72462221c37741b587ce1b440a78f1f000e4a2c31291810ace0d9c2b0856b0836126c2288d991afe515466281b507a22874aad8d9d0a1e33bc27c86090c86367c298851d11122aea304c6cb1b3506d61f3814f0936114420d8d7f1e3e18941ed865b0ece1d946b086331a9e46f40da449b87ce106c0a78f1f000e014c24d808d00ce1c54304463383ee48a42548d9f0c86366a20dc14f07c6111474043e787ce053c78f86d30836126e6bf863b0d96360a1f3c767029e0f6c3b2862507ce46f478f86410da606d21f3c14f1e3e18941f386330d9632b431d8cb087cf1b440a78f1f000e1b4c36586771b36368c24d863d28aa0f9c6d6802d236519de0a78f1f0c52196c00387630c7636646a79455198a00b490b851a8c1312ac66e449b83f2354a17eca1d24f506d62548d9a829f053c17e8061036a12f424d86d10eb6360217ec1b5029e0bf46bf87f30d9a360217ec2fd0c1219dc3f987671e72368a3f9c1b5097a126c3ad46778d8e06d2304c2fd07ba06d425e849b0cb6001c3b3836d0eca0d9c2b0856b031e36646b894550c3e331473985fb08e6353c3228d9b050a09c45dd8ae5081a07dc5e48d610a8218242858bc685fb0f740da84bd09361d9c3b285610ad6063c17e86771ae2366c23886450bf6188c6ce850b09ea12f42b385611a3e170c2dc8c7c8cef1b340da42fd8d8606d60a781b505fa19d433b87f3103624368168cac9037018480a8ca88fe719dc0da814f0fe635fc40d874d1b11206e0a7881b0cae053c17e87670ec61b1435a8d829037357430c865b000e1d9c3b2818f03fa17ec107890a83fb35741b3836b0c7a19046c381fd1a951fce03086771f86366c0da86c505f919de0da86cf05f9182600387650ec2431a303c27109490bf60a7800705fa35b46c09455198600e43038d7f1d3e001c3048ca926020924a2a8cc30072181c6bf86030cb61d6c236945d104244c43e28875283233647418d4b03f63eb2304c00728aa330c01c86071afe196c3b387630d92360c3ad92a508da352ca2e91b71e39181e30f865b1d52181c65486091a96134c78b46098ece1d8c0fc80591e3a1ee435e921d2866360a303c65b000e0db41b3876308a648d493a8d4b1b060a1452581f71b121d346ae42fd8cb6001c3b38765031e0f7403082fd1ae23664a2a861f198a39cc2fd80391a9e18a43228d9b04e2146c656804500da1124046451b83f2016484d8f1c85fb1d9c3b1947105f90fb694b91ac85fb063c17e83ed1ce6187c8a8844920c10fb62b3836703f6084c0e38ca285fb3bdc32d818f05fa3ae430f8e731d2d0bf643a91310cb6001c3648da328aa332401c881b235a406a0dac7670ec2126c28d814f1afa0184488414f85fa053c1f686090cee362c3f98d93121a196c00394550c3e084c10881fb1956357c6a68045248228740da8d950c0e33b2486c60905fa363433b89108fe7084c1088cab07a2357a33bc2fd09361864754860905fa363433b86c51b2119de3b3863b1d4d18263b387630c1250cc17e849b0eb619dc3d6c6d11b3119de17e849b0eb618240a7800706da0d843b187150cee027413287ad008a444c0dc47ad8d9a418238ac76706da0d9c3b186b50d76191c1414677829e001c74186770e2a084c06e8ca28e2b07ec0a7467783f632f2304c4a905fa126c3ad86d11b45181e15c87ac87db0bf424d87670ec2181c6b8861907da181c6b882fd1ade1d9c3b186c3286635d2303c2fd1ade053c00384a9095635d466b8e8303f635221f6c6951ae50fa66b786d31ae1053e17e814f09361d9c3b083e92c1235ca1f4c2fd029e35bc1f486cd1ae10fa630c82fd029e35bc3b38765031e1b0c6ba863b1fee17ea0a7c2fd0936196c00387670eca063c1f483ed0c32053c2388b29161d053e1f6861907d2053c17e849b0cb6001c0c786070e9605346af460781fa1d9c3b285610ec215ac2898d93123613ec594867d164d0fb61f4814f01fa0bf424d80070ac21d842b583ed0c46144c30386cd1b2613ec3f946079b16367423884fb16350fb61f48609029e00f417e849b07aa196c00387670eca1d843b1818f0c0e362c2388b1f121e243459083ed0cee17ec40e86c30c521af46cd87a7237a190c6a78d9f0e2a453a303c6cf07d30bf424d87670ec20fa428dd6091b190fa60a780fd05fa101c32d80070ece1d940c7956507d2188c27b8b11122e146a1f4c14f01fa559417e849b080e196c00383e9192a13ec58884550eb6181a1f4c0fd000e0d842b0809d08e605cc58d81051499053e00385610ad60fa4170850b029d32560038da528aa332a594c90f2051246e27a8b1092231b3c6c5414f829e0fa417e849b0eb6363400382e11b261d8427a87f3964e19f458d475b8ece1d84b04414f800e0fa417082fd09361d9c3b0875b08e2053c30c86950c0f186400387670eca063c6d286070bf618ec2548da28c0f13d448b43e78952) (ReplayFast.packedGroup 6 0x163434a88db0cfa130c7cb4b2985b2474a48bc4a91f611fc63528f9885b31fc416c847511ae163459489ef0be617b448b8cdd0d6a554a48bc7f105b211d446b858d165227bc2f985ed122d1fc623a85f30bda13443f888db0b1a2ca465c8a0b122f1ad43528d248fe31da426885f30bca1a5433e8faf1a42337216cc7f105b20f7468e8423039e347a16cc91719ba0f740e782d899bb0f7c1f085bd0b7e15ba48bc7f107ba10847c947f1922e0f741ed8cdc88eb11d41ee83db039e1fc47bb84291ef51fc623a84210fe133961268e628fe311d41ee81cf086a3e220e7c41d0bda17941ee87f119ca3e4c331874703da05dc3a68f8f1f223dac36b84371bc2089c7a582bf039d339621087f1883a17b42f283dd07b63e147bb86630e8e07b40bb874d1f023e0c7b486d70c6a10ac6ef82211eb6019417987f1249d33762138f7690af0f741ed9063086a4224090874702ee423484782bf0dae073a3f8c7f110ae3822444c88907ba0f6c6648e19084e386a664c42f084238a2444c4371111325666c94e698fb0aac1c793aa92371b6426fc4df298924462c293972895243e44086d488eb3394664891108ea246c50b44759222056c0138015121e0f741ed84d70236115423a85c91d9605343a68f6c922331f46648911192a163c00a8027004600744fd8a3d0ed217cc2f295590d2a19f49914911999232542ad891119da289a64ac3db07c2325266bc1a304c524461ed8cc9121e0e142c28027003a0054011891109a627ec97a88a90f66539c07e85110e0e4d5c4c849119992335c2778475070a16140ac87690eba17cc2f283dd19ba2444231869525ea19f444f908b0a32213a66bccc90b3631f42d38a3d19ae33b61ee83e12881335e2d18a26999311d42c290cd19ae332448783db10be1f5445094852896027433a84d3093d335e6728cd710be1f54450948508f2512a66bc4750b0a4332664c4750b0a33242dd859b19d9332667283db10be335c66489f499db0f741f085bb0b3a16844fc9441141533966768475122e243c2c283db19ca332442f90cd19e133966818cf308ea245c6728a169a0733cc23a8917121e16141f08d031dba22a43d9883729ce03f4ac790cd142d340e1ed8f8508ea245c67986e51a32285c6818585219e217c3ea94e707ba0f6c1f0814d0a8a28447b487430a6134662c7934899e711d42c28cf30b3e16ec42f87d51142539c27c8edc9a0711d42c2859b19e616ec42f87d51142539c76e84f907be0f6c2cd84750b0a156c67985bb10be2284a2586750faa521404e84a31992339667289f499e733b423a891719e2243a672c3850b0a393497a867d0aae4e5a48bcce5122e0f6c2de85bf1a3243ba678c3850b0a009c00e80150046134c9cd89fa99db11d4672c3db1ef111d623a890e99bb285c48889fe96370e8c1e14475899212f41ed83dd08aa337423a8589163511d63b485f30bca1a540ad8027002a31f408d838507b611d43ee88ab25ea27d4082891b1d9111d6a42809d292611d44fa4cdd897a0e143b485f30bca009c00e801507b6008c672869513f6337497a867d115242143d9874d29ce053481a4ce58be617b42f285f707b6244450b94930fba22aca2588590cea3c1ca71447599ba0f6c67284751ef933961ed8e52999f15142a58a1099931f5445094af29cd243e66489e50b0a333c4ed890f10be167c2dd84bd122213044eb4c95992a142a66ec47308e22b9266cd1112895335e3ea88a129ce13ec76e4ccf9992152c4f24cc9999216244eb8c7d13b61da42f985e507b61a5433e891b1ef933262f985ed278a27bc35a86a51a4a32e62d690ee98fb0f6c1f0858718fa325628686e501fa53f263ec3db07c23f32594c7630b5643ba58dc3df07b64fec24e8675161f0274572d3772895246e27a84f729f9245e1ed8f8492230f7c1ed83e10b1e142cab6849d0dca19d404e954c921f22843ea83db1dba539c37280fd09f214444ed488987ba0f6c21e842b20c50c162b4956c86030c1418048878cd219b4144481b8bbe50920e7c60f007e073c72447f3820e040c52747e180d649c236fc05b00621f8232dc3830cfe15dc3b746578716525231ec473287d14e629c8f0f0a423e4229cc51f0a3a3c4a282c5051d9213d4769450589f213dc7c043e789563a52030c60b00c10b6616c8f9508523e1a16cc43b084e3e220dac48f0c360ff428284ff0ee64a0c2de84d8829f00fc9464061849e080c8d0404ba5ca001e3b287670cb6053c1ed86251e3e06d402582d91abe001c27780611b160f9c8de8b9e87cf0f9c29c815519550f9e6a682111afa48a43648d950c863642030c04b036a053c16c8d5f1e3e196c030863d0c8235f46ca8fbd1a99001e02581b505b2357c0a78f1f0ace0d9c1b5856b000e362c030863d0c8214c418a8141029a340c0aa8ced28ea32aa003c04b036a0b646af800707ce0b840a68cec87cf06d4025865b029e3c7c003928b05720f9c6c942d9836a012c003814f25160ae478f86250cb60b6450e8d9319da13e432b8d8b07cf18045cf86450c8e190c6be8f4507ce365232bc007029e4a2c16c8625143a15842b5850f2592195c78f404b800e053c8c0836d06c21b7c003814f25161c1c003814f0096189450e85610ad6143c96484d325b1012e0a7800723020db41b0804b0dbf4b6424894428cef)) (q (ReplayFast.packedGroup 6 0x1624268866313de07b435285ad0b8a15bc3a3874d000e35d46d58d65113a34fa16cd1f705b2290c35285c90be617b435a8a0509863e648fa88f103061e8c4e642d9a3ea0b623fbca0b10de254a16cd1d305b217240e785f30bca156c2c385890d2a1e8c3a087470fee1fe40c189b48ff319f426183dd07b6422c8568cf08fef0f6c46d88e10cfa130c85647e39d723662267c58b0ec232e20e7c1cf07ba0f6c1e584d708a90f2e09089af26660a644ae41cf839e17942fb87a30b5a0ebc2e283cb0b16161c1c387110eb1124e33e867f12710fc61b08cdc839f479c26b84d5039e037ca4e41cf82420d1c1a1890b0be6179400a81bb053a24dc131838904be1a541b296988243133c09081cf07e20384a4e43f187e2153c2a38a2687e3073c09084cf01c20a8e1d792e6839f206415181cf10321fdc40c83dd092604841ed87e30b7e162c2c489cd136a19f41f847e387c20f7440c81cf0ff214c4214842107be0f6c1f088568927073c2148421024220641ee83df07b60f843f184930ff2201c4e0853110af05dc6b8856e900f10240e747f98b521fde20489c0892717cc2f284931a411f8e40c82a38a9e271a0e7c2a30fee054c0e742a38fee179426785ed083a0a8c199c2270cc50a8e1ee87f71d2e0f6c7e581210fee3a5c2f284cf0bda0f7440383331032107433181ed0442518c80387e30ff20384151826f1d59201e2f985e507ba0924127824d2082399c24a869886671fdc74b83dd07b60cca3fbc4cf103204843fb841d003a005404683dd07b6038c73690650be617b40f688071fae4b6c12687e30ff20a8c364826b0d7241a2403c3db07ba3ddc11181531ce51fde0908819099e10741ee801d002a10d404680e101c607b47c48eb71ce2215c80c826f0fee3f8411188068fef09343fb930690af0f747c4821d100f054c81f465d875a46c2090c3dd0242201c2108435085e4222090c4cf024210842178883044e346411483db07ba19740f68856824310742f685e50cc60f7409083db099e08a4199d02f02a63dda090c12107b6109c1ee841d099e1d3432e88190bda1794331874703da089c110874120ea34648089077057e019419948199bde352c2138e811032201c1ed83dd0e9a354c32e48199a9610a474083db103222246a9c3c1039d22261e08f7a9033133c07180e11a9610a47408def07b622240f688191d2e087475a8e6f202602446a9481983da038c07083dd07b639cc7328eab044e08843a38fcb200a40e431c928f10324afa6a5c4cf083a007400a808d07b63a041ee8ea720ca3aa426781ed1d3e40bc111821d1fae403c31780e101c63acc6a58e6c9d3f3a041ee83db1d3d3a9e74083dd07b63a5c7534ea987b63a041ee8def100e1d34753d02f1d3f0f047bb4e81884210d474f83c11d013a7e1ee81cf1f113a062178435084237bc1ee8e8121121d3481e4e81899e038c0708435084237bc20e83dd1d023a5c7388eb701223a7c0f68223043a3f8480c930700ba09bc95b87de9d3f007400a808c9d2f133c11488829d03038c0708435084210742f685e507ba0f6c81f8e671d5a198c3a381ed044e08843a090451f96401c82392bf0532017431b94349bdf37bc4418e809bdf133c6f782291d030f6c74b4def9bde0f047404e979d2e1084214907e9d2f0f741ed906f086a425a740c3dd1f260f6c2108f849bdf0f741ed8dee9cc3182c7304e7387b639cc2108429206539ce1ee83db207e10d4817412187ba0f6c090480787ba0f6c40390650876418a403c429084e41c2199d1cb05e6201c1994e6ba8be1ada729c73b10a5354e31c88929a97352c94747f78fee0a8a6a5c81925b534661ee83db21b9222600a801d1faa133a441c41d0bda17943314549853e251a267c3db07ba22247048d4b083a17cc2f685e5085610dc3318e53099e09d40bb874720da41ac2a488831aa628b468c86951b22419a441c5f30bda0f741ed8ced2b361ad483445498dae07b421b842b07ba0f6c2a185491106403c10d8fd70062183c86182bf2a3d394e1ed83dd111238243a682749c1310ac21f843720c936b62d7856e9b0710842148e1c945b1bfc6c149f9892a4482444c9f911120f6c1ee8421086a28b47154d9193fe19f451c49f99112352c2f985e507ba27e428b84210a86354c68c8d8313fe1a5451c867d1c59360e1ed83e12c4927e64448d4b0be617941ee83db07c210846c18d531a32142c2c8869513f238b26c1c3dd1112108421a8e2b1c620f6c1f08d830a16156c0bb85309b07222427a8d4b0a9e285a6a9d67d144e14fc50b488987b60f7470c84291c3a2224516c74704e9222620e85e50bda0f6c1ee8e19085238743318889068e352c2f98a2d0a7e15245138d830b5e354c51e4d8387ba0f849318530945b10742f285ed07b60f7470c84291c3a198c44483470be60f841e787410f361e7c7128d831a32142c34a855b1c3e14c428e89f993f219f45164d8387b617cc2f68a231aa71ad43528e20911310741ed83dd1c3210a470e88891a9609d40bb87471c4a14742a783dd07c2271c513829f0a62251c2d787a50f7a1362676c5af19d9353621a8e2a9a9722241ed83dd1d62337413a4d218b161a52681c79b2c4133ce1ee83e12d1933c61ee83e10a62507c0514b298e7614c24fac54b13e90b6623a87690be6179416c8b290b12) (q (ReplayFast.packedGroup 6 0xf7c1ed83c901be128a1e4c7610be6179434b83c91422124c3f148db800e34dc27a8d4087930d841b383c90e9a0f1a1e4c3610ace0d9c2b088db0e960f2249cc25312713bde003824f03d128f62f987610bca1a7426484931b1923861b68a3c91b7238446d4e01840a07bc1038e009d73073c12549db8a96276a75bc0d72ad1275e26084c513ad26661d183a713313ace7fc81fb1f913ab63ea885f21993aae1d391849d03389c7408e329d53035c94c4ea781ae05fa74fc797226d27861ef83db13c13a5e18f90b89d03108c71f49ff8be617944ff86988927124c4a68681140939961ef83db2d9133b62c784d8947b001c1304a39a0f2424421190a88a9353c43b085489107220c5214a17800e0db41b082608fb31a043ec4a118be617b444b86b493ff165434b49e18b2e28f24e3c38b078d225e67683bd0b6617cc2f68027003a269435c94c30e4e225a4d2c0d7255126462a289e092eb582c40944d189a2214a431c8c708ea25d2370c83510c51a8e37086a280070664001496d881212ca475d63f10bd22261de828a8a9315dc2ba8a0486570cac0cc82a52b59092e44489910a92271c12588eb07160f6c1f0936b134a0a94192896d13fe1e7c51c95fb142e164c28549ff8a92271c125961511d525b62a489c7049623acb0a8549138e092c475838b0e92478a444c549138e092c475838b1bdd17de00392a28a9315242f985e5111226442fb8393030623aca41859926f2248634c96969217520c9bc8e648bef15240c188eb111226441c894830be617b42f285f70d2a0a7c14c94e312da02ec87f48898a9222240c188ea9113222451c82b9121617cc2f28027003a00542fb802313fe285c38886e9023e1fe46a9869d13f62844782488992420ae489083990be61794013960d23164de44444921924223aa737d35511560d4ca584d918dd23b4a3fcc027002a0e543fc4a3d817a12723fcc0bb2b56047c0b54549921617cc2f685e50bee248447587f90a9228e41bc837f0706271c4c894e3279e02ec34a8d911d9e52fc90f4549924223ac2a489c7147a1e5c7374a3d947a4f1a737c549138e5564acd879f1f651526490854911d528f62f985e5279e4de434c47f9924223ac2f985e5004e007400a80230ff24f3c4fd8e6f14721a546c892f51f5e227c3cd8a3c9ce7130c9df4a3d915a2484475838b147a4dac9e989a49cdf248447587f9279e17cc2f2859926f2279634c91328ff3248447587f9138e15269bc85488ff3271c3fc89e5124223ac4ffc5f30bda17942fb829f2b56538a4f2c2b91472248447585f30bca17dc50b87110dd227942f985e507be0f6c2cb80bd09464c7434b47f99472248447583df07b626443fc92f513fe165c05e84a3298219d4a748a168ff322ac3da89c7147232e44d2889f115a39bc2f985ed0e4e4aa43fc94c29ce319d42514e6fa97628f24f2c6951b223eaa4a3d6190fa5248649083dd07b604844f286610116116a490c24b138e0a84490424b849625b44a38347052e24824a3c24b12da39bc1c491e28497092c51e879b128d092e1258947875a00741e783cd068e0cf41af832381ae4fb2125c24b12420c8c19e8fbf053a251a191c24b124226946fb899106460a940ad890b004e00541ed879f147216149c79355142e1b9408c851084971d7c6fb899106fa05644858e71134a0a941d383470f3e3efc51c89470b0a216444f88a910121ecc12581669ce30eb42f28015067607441e38fbf06ba06f418a8741045939be14989469cdb0e1c733c343078d37de1c38def8686478a485cdef121623aa6f7cdf71cce37bc07e8a17020e26441c88921294605ac2ad80bb01ba251c147929912d9399e6fb808b024227920b9c597017a05ca6f7c0fd1bdd399634c93c69bef03f41ee83db0242279422b84d3121623ac6f78a1702964f842f985e507b61a546c884f71c3d37be1ed83e12c51242e07e83db1216040c288870713210cd61c383349aa7165c9ef4d4b8e0234861c982e69a330aac1db948c99e73f1c0fc8df699e31d842cc90ee99bb43d40b14479a0f211e473b433585560cd41734cb986f25482513c2ab066a0eac1894a1194721a144a34a0b9422588450588ea942306140c19621138d282e0c488d2926f0d140d182e89217041450b48e191c243ba1f8c9e911ae0fc44f248e187b635ec0038d45007e0f746c485ed003a0f8409081cf0a1646b427a881d13b6285c8d3854514221bac67985311ab22094a8786612482116a46dc3df07c236d42b74889817a1a62441c47511ed1dd6a9e877490af0edca9a4819899216ea403c7a50ea51fe606b86b8899f073c4e384cf139a16442a589ba899f073c4e384cf0a8a2702267c1cf0ab6271c26789b50cfa17cc2f287690d2a0f741ed83e119da14c467987a513a61c4c4cc90850b420e9c3c188b1114246a4a2584f511a6164c4dd44d18e82530a267c1cf138e165c46983f1830a11d21e5c4dd13810b6611381ba839f133c16c910d05b2073c2f685e509ae198c1e587990b950b6609082d907e2135c4f443f18be61794268869505b217b435a812107e216fc40386a5218219f426b89d687e316b42f985e509a21a5416c85ed0d6a04841ef83e10b8a15bc1f887f9100f135c4f747f9800e0db43528da304c2124a268c2d90be617b435a81cf024217941ef83db07c2) (ReplayFast.packedGroup 6 0x21d48b283ef196e054469843ef91a6001c6a283ef1ab2465c96d8ce101ba3332319c9271b4210fc21d8cb71b2e01b431949278ece1d9430b91c522b524862b383672c8d23de8a88d5891e303c494e942e91cb00540c887670eca10a42108da11af6190430b85fa91a735ac0a98d30918f190c3b287630e72145c205842902ee3682319cfed284218cc6d8489783da001c6a2820503de32dc3f08d58910735ec6d480071a8a0db42b683610ac2333413384a304a62daa431c0f521e20d6c0b7482789c2142a40cc36906be0b8a3fcc015015a593a3fbc015016a45fa2f9c0151b9e179601480a9023115262a48b250a8a2c8a2a4c54b0a822caa267d557099d149600a861f28590fae01983eb00fd133e62c854118bd124e2a58b7e87e30fc46f281f91ebd0fc610981fb1bb50f864548837219d0f7645693588797035c1dc9146839f0dcc0e7424b8a4a36da0e7c32d078504861dc932a802b048400a40238b623aa200ac0151d7100762d5878a802b005400e8897004626bc0e78a1111a613247cc41cf803a225c4e985a10ebe16d450884bd09a6234c4da8fb31a4615d4a4d84630f4a461442e884f145a26644dd93f70795008e44b8015004616c40e785451465073e0e78a2d199d073e44b85b5003a2844013c7a52aa5008e44b85b5002a2844754802313de257401383f10d5e349487785930925009e3b090ef0b22124a011cea9112e009c3b08cf121de16542c8859f0046217442f88ad0faa231caaf8a2326b22592013c897004e217442f88ad1142073c478854911e2092ca5d897884974d6452183790fee54743b787f90dca0a5433a9487124d073e4318882804f225c00e859f0b6a008c47896810b761e9441340238a92206200ac01d039e092c47280150312133a00ac02311e2009c00a931d07ba4f841f08a2d023d0f862f985e512410f7600e802311e217cc2f283dd07c21a740c489b51266273434285450a9627044dd85b1269243bc298873b1b5123c626989e091cb00740c489ae91af0ddc58d48d3803a1a944e943db89523e6a011c01d03120614469401d803a23940e788d70046282c3cf812111ca008c1c481cf11ae0ebc1e38a0b07ba0f6c1f8874d08aa038422d401d80460e24013801d0546499c9b5813291cb073c12584c9004658843cf88d711ca073c125859f075e008c1c483c72d0216ec1a3885d127222b4431d35910c5235e01185f30bca4f3c9bc88d691cb225c01196210f3e220a46bc695075e008c1c483c70bca02ec3fc925304c6335c50e48c18f3e5202457c5a1294117b61d48c1c895b02ec12f43df8f2e214a1e4c0fd02c5008e1ef81cf0496008c1d783c9118211d4478865b113e22b42a288e50b62225c75388d688eb0e343cf8e988793073c125818500470f2425e81cf0496008c256961d0af217cc2f2869708ea253475694112cfe281404e8e64895b0f7c256889711ed12b60e7824b07be008c46083c9097a16843f2961d11e1008e0e7824b0792008c26984938242276a011c3df039e092c4fa8015004603242f985e50d32009c08d83db092612b4767942b1ef912b62f985e50d32124c7678e55020a028449f44938a961a0449f43df8be617941ef859913ca0f7c2cc9133079227e41ef44798686435a1efd3cf039e0f2426c847907be0e2c1e48027002a037c9298def023d11e61c5936b09260f7c1e48a110bda17941ee8027003a00541ed84ad08b6038c04592530372209408f8287068622f423c44ad8be6179434b8a110bda007400a866108a612b4412828708f237cc3a68fff040a39121efc3c90b2644ac07193cf07b60f841ef850b28521d2c4574901a55e0dba47dc38b23a922f67dd8203040e07bc804480d875220323f8c38d2ba511e647d829312010f7e1e481cf09b10f2644b83c912a6073c12583c908f20f7c50884c90fe10f7e0e7824b030a4f3c46043c988f20f241ef81cf04964f3c1ee83db117a022c3308458917b061414e88bc92730ebc50885ed01ae0a24933828706be4b8c1e348d7830a231e47b9359118d209e50883dd1f2612a47d943df839e092c264847907be0f2420e846d142217941ee801507b63de47c38f99104e07a40dc952d0379209e89c803f104e1efc2588e8f01ba378c02d829d00fd0f2623c83c9024224e49e788d708ea27a42ca90ef039e092c2d889909273048423c81cf04964f3c0c288d687bf0f7c1ed849d13fe127a23cc1cf049611e44eb84790bda179449c8663068e0f6c51e943d20e630bc0f4803f0c220f748458939002a008c73b82211c6e109402d92f71cea032475dc38b23c539de51e943d209a0f6c8398c2f03d218440f68a1121560f74845901f00ca39dc90e87ed22ca4bfc73a80dd09623aea73bc22b185f284451e943d21560f7484583db20e624e423c85e5002a06f4112821b26060e1c80f8e3704e210948e4895c927317cc2f28699127228f661786cf147930be23c85ed0bca124c9d88662947b284436290a4927328443f1d0ab0d92428a23cc3db07ba11542f985e50d321f8c23c8493147a1d34b57904c88f31f8c1ed83dd08ae4c0c0f485f30bca1a643cf801507b6008c9e390b1019211e449c8e76947b17cc2f28699092642c23f1c1cf0992092a1e4c1cf04960f242b087610be6179434b93fb14790f262b38c2f0ec217cc2f286970ac2)))) (q (q (ReplayFast.packedGroup 6 0x13ec3a181c9000e0bd4232807b045e17fc2b383670ec613e443c8363039a18260bf80d70d75073603d800706da0d9c3b182851496073469f820980b20822232c30908ca3f0c81690b48a771b243678da3086a50846ba4465861211948008649284210a4811446583920c2417a80570bfe1d243a184fb09f221cc35e8465196a355c8cb80e119bd11962b585670a6217fc29d84648bff001c10381fb1a6514ee00384f910ea21cc8b2853b1a724b6c0718cc28a77469c003851d0dd634cc07192db19791196003822f0a7632a428e8b1283930c2425e8057000e1d0c0e4853b22a217fc6508cb51952062c302862b07aa40043a49201196621d443986d70a3a469c448886d0e361c6420583a700be1aac23293528bff454421f815100ae072429d8743000e343c6968d1d0c0a44f491094228a77001c1038213194107262b3836702fa01ac10e836d06ce0c1c0e444fb800e18143008d4089f33eb432a862b1aad13de21f86be89e7081c0f78d4e87d722141f543ef8ac215ac92e43e9800e32841278cae86130bd41f4830887d73bdc6c643e987d20fac3d68d8a87d70fa43698f2885df001c1f582ef1a790fae127824d198d0fa619187670ec2187434b4323800e0db41b0825f24962382184c2f5000e0c8c69d8d8b1ae21844184824907d232b42198205289e1b7c02c8d7f22a2353a1f4c36d06c2001c12f856706ce03740bf430985ea0c8c6b88d8b085e0bd41918309000e34ec1028cad03da07bc6a787e119de35c42b0856b0a1a13dc14e8b6c86130bd41918d711b160c243048d8b000e34ec31e8cc50ece15843b087630ad64474af4869b2b1a503c2368d9d07d213d46568b11045e0fac140805519b50c8e1848057000e1b4c0f48207173e35bc00381e90ece1d841918cab08720fbc124869b2b1a11b46c99139226221d4a4f87431b290fbe21c800703d200fc3b3876128c221c423687e70d2a459c30d92371b250c8e1f4800706da15b41b085610ec20c8a1f4c0dd0e290c8e24e943686130bd41f482f500ae0c2436786d11b150c260038d8d1a7a366410384310e9200546cc80070ece1d943138da5061218a431785fb03223542184c0071a7a00fc1f642f58e9a015a177c2511975092e65886c5195d07362ff8ca280c7001c1b6836104c215ac2b385311962106c031842b16dd070e35486a517b90686354900280c7001c69f824f1b45015e0038d4511a606846c481cd1b42018c44b8cf905de35ec3088421258a20748d380571ab2070c375405791a606846c481cd1b42018c44b8cf9000e35141778d7b0c221084962881d234e015c65b84f70ad615842868df106124904686824b18d9015e18f913d00ae36da177c015034236240e68da100c607b446986170e8a36dc44b8cf9000e35143b387650ace15ac298851d05de27742fd86411ab207cc65b80471d4204dc68642ef839a368430b8063112e06846c488d30ac215ac2158cb7008e3f042014063839a36840d08d8911a6159c2b580630e8a070c29882ef0856108465b8d7b0452011c75042ef9a1a36dc1b3836b0856239465b8d59063a08a417a8afc80c707346d081a11b12234c03181c38e8a14746db4063839a36840d08d8911a60bbc0e18db10c62018c41887f506123564032921c8613159c2b58df10a65018e375840b1ab2018c6f88d0c8387005417781cd1b4206846c488d3000e35143b387650ace1d842b5863b0612242458b874b0bf636d42fe86171af64b3467c832310561bac6ac8df10fc2070c29d4323807e44c48b2814f0dd2067a184c63b0ece1d8c10f8d590c72019437588310fea39aa177c1cd1b4206846c488d3000e3514589821f0452356465b86eb00620b6e41887bf1e3907360d08d890ace1d8c2b58429039a36c416d8db70a6214743528c7485b7234c0038d4505b607d41068d59248232da16dc1cd1b6206846c488d3085218b40038d450c0a1cfc32a8db510ea21cc8b291a7280e02142588cf91a1a3384078830b00de20a40998d590a2e4904a178cb6839b06846c484290c5a234c0038d450eca1d8c0e68d590c8e0b6c18492410e7e1ce465b8db50a2e0834a17922111290b6e00a87650ece06846c481cd1ab246f4323819108521944469831f0ace1d842b58db70a621474639874f0e0a1b9437a862117fe31b46bd84f309ee4d5467c82a5112e30ac19f8b12839b10a40038d450c0a07d403281cd1b6e508c9109230839b01940038d4503ea10a431686051f5a073443982ef234e231a0e4c323299906860038d45039206846d081f511ed06860e4889719f224846db88d3000e35141b085610ec20dac2b5863f0e9636d417582c305b635ec28984fb181e262480686131b521b5c3078e49111e1ebc33f81a085b7005467c80071a8a36d4161836b06c20bac3b387650ac215ac30b85fb0a1e13e44c441c9924236dc2b3836706d615ac0e48d7b05b6343429a85210832356418e82f5185610d421b8da1114632da16dc1c9124236dc16d91b51b410b6e0038d451af6184401f88d30eca1d84315843507da48648cc8db519f221d416d80f122623a740a7804909de588c44141c987de18fc32281c91b410fbe4908db7000e35142b3856b124e36843028633284621cc35e83ef1a1a14d490a84191ab10fbe4908db7124e36840038d450c0a18cca1188730d7a) (ReplayFast.packedGroup 6 0x4b3c44e86050eca1d847f99201057221d4898814f09de092c67a87110c361b9a125c56706ce05f4118c0f100863a720fec0071a6a054c68741c7a2a204e20dac13900c606d40318139087e10a421d9151195235f4a109022836b4544324413980c619440e48057000e0db41b0836b207604e411881fd09ee092c13081c7087e32846598435194e188443581b50a2a0b8c64c8caf192e099c15e8253159d098621f8ca4849710fc65141c7800e0dac1b086e505ca1944118903b06ce10fc65082bf0852071c6548e5d0626326c1788aea83fb018c32881c9000e04e4118903b06c215843b0836b0ad607f41728aed0582092c64f850b06462b4c13082bf02aa3282130c0071a6a093c3698d631abe123c989424b9ace055465941fd80c619440e48007027208c481d824b16020724031903b0ca2001c09c823106d60d9c02b873b062a2bec19481fc8497072439e41fd994a054468a418d864256c209cc0630ca2072402b800706c20d9c81d822d031a0c8c09c8ad3053e0f1c580413986ce0dac09c8313000e1944116903b0ace15ac12581fd264a14ca0fec31b03f9092e32887550ad6159c29a804706461944003876706c21d841b5886b2b1a0b8c1f7924716ae092c177849107d5092e3b18ad115be2b645678717061106360e4805700c604e40038651045a40ec125873b04c219240c68fc30a7509863b18b1906ce0dac1898afb0ace15ac29a8d0b1625092e0e4836706d6015c03181390626001c328822d20760d842b087610ad60b94285824b15f6327c6b38d5505e23422125c1c900c61944324806d049504e60038651045a40ec1b0856106d615ac0cd82e304e6143413082c115da2bbc3248e5d02710986003836d06c21d843b2836b03360b8c2b5856104e61434388861b04c2177c034856706ce1d8c1e387a50b86038c8ad82ef0c922b4a139c19b06c2159c1b385610ec21d8c02383ef078e4e2c3d2424ba2e21d520fecb5702a61caa0f8cd85057e357209cc36b06ce0c54003836105ca236c0f884f51ace355409c8db283e30dac1b383151ab6352409c8d78838f32d40038ca1194a0d9c1b58ca3062a04e60f8941c80c704e40e3876500ae07241398747000e1d9c1b6836108ca018c30b861304c215ac2b0850b000e1d840fe824b07820fa46a08d37086e327a1e0c56b0ac2142c3b08d670782327a1f4c3e9049e35cc6d2843726090fa65698acf057e10dc6bb424b83fa001c6528ca107d250e465941fd800e07f465282031941018e3b2876708ca018c2f7866280c700543b2876708ca49d43a08761201a17ec320852f064613ec191836d06ce1904142856b0ace14c43b2876708ca1d8c1258063204e4b0417781fd15be2b3456c86a7083507f60038205041e34d2031c64106da0d9c142824b0eca1d9c2328b3d03fa1aa4031452f86da0d9c93a82850e8e001c3b18eb10342359469f8dab260a35d2232c0152c8211921e0cd5b086e3292139c00706c20dac13941c78272072402b800706c20dac0e382738e8e0b920e3c057039204e4297874706c215842b581c70c2e011c93e84030a1e520c90241c78e8201a43a381c70ad61584285853f0c4e09cc6b383c11a4d189e6698d5a84e713d45fe842122c209cc6ae453f8ad61584285836706c20f1c5f9836706c20f1c5f785670ad64584298853f17e91826021806901e204cc908811e838f0ae43a382c100860d842b0856b0e82071c0789205023e520c93e850a838f1d843a3836706c20f1c2b385610ec60dac2b583170a6a228c3d285c309f215ac2b3853506d60d9c18b8361078e001c0e386091a1e33ec699925f07823c6c61141c78ad6159c29a836b06ce0c5c67f80e1038d18262b585670a6a0afc6938d091aaa36cc1e082f10a42308a160c0070c1234d46a082c119c518268d782bf0586339a27dc6130d2d13e632082212a5d119632c926e8613001c6a182bd19ed071e1b68367050635a466a8d470a4209bca2441398392015c82884f906120d9c02185670272071c6b88d611a3e0f041b38361078e001c69d836d0ada15846c58f3101ba331412f849d049a11cc5af41399ac2347c1e0836706c20f1c0038d3b06d60c8c43582e5169604e4127846489f3001c69d8d61061213e4af7822d00d60ae415e84fb19dd04e668f83610ac205c490281391a0913ee02183610ace0d9c2b0817d01e248143fb817089f30c240038d3b1ac2080c2b3836709f235c427d860915da0af444d8cee8c130c2400383610ace0d9c1b5889b05c513e60038d3b1ac2080c1b0836b0c125a1c27c4609800e34ec15f82bd1b3a21ac67744fb89f610846bf44fb8612001c69d8d6104060d841b3836b0c1213ec15e8cef033634148a88d1f078e353c1898af88c1301b4003836106d649c417144fb800e34ec6b0820309f2454427d873b1ae215842b58d9d0a1613d457744fb9a9e35841b3836b1b3e0c54a0e44f9800e34ec1918acf049e093427c43099a2232b217ac09302fd073685f91b71fb9072602b82f50612072448681cd0e86367c8a88d7f000e34ec1028031236507366a787490e8636746cf86d70c6e07340038d3b0c1e353c02c807b045e08140c5836d06ce0a146cd8271243a2b8c47f87ed086e45944368d71257e199c27cccc508cb492c6cc41cd8ace0d9c3b186088393119421f80570e92)) (q (ReplayFast.packedGroup 6 0x4ccc4ac8103129a17d42f785e70efe1a9c49086b70b12231a4a6c9c9030623b249fc9cf030623ca49cc97d03062322490c9211267233c99989278532230a490c5f50bce195c08191d32bfa135435288c78d2a26c433e8f02904f041c6c8451d8f32273c18f87430e920cfc4cb969b054a26f4afd89b70a3a231c413489b8b5a4cc435180250026046443b889b11223b5a44dc9b711b626223c5c5f50bde1e2a351c01b004a16b4351478b8f1a226c3c548ff8bea179c34b818f119223fc45f81991ffd24364be95f5136124266eb8dd91ebe07cc7a748e19eae07bc7b3427b8faa228413d90e51e910c8619088e091ff23b433f88be91ef52ec4ca48e58b0e4f12470d5032b65236e50c88dd0cae287a469c7991111231e2f7801b22d922760c88195076a04c4396831c91370eec35c4897a766438c0e74891820a041c464488f916e4e12442c79d26e5220e37f90d890ef1e742c5949690db0df40c195f090b714c42998713024a4e52426c5af2c0d20c6192832912f91fd61d7836e8f7f004c0128195031e0b94171870702351eb63b0839922011e9e33f89928ef324ac08188be8eb71a5c3a2c251049a3d4239ec993065a272239ac9850dd227c2399c191031e3d240f78f5885f30a9417c472f89864dc2395c1d122e91c86144827305051c6e7048cc90e33360c70c4715845a22f447c4705875e5a6237cc2192a5d1bd699d871089ef16b427b46ef881212e2339c2430ce51b9e1dc80d702f11b862d4879d0b890c9e1c5858d26160c9c0b746df82fe551c16c46dd868e271a36dc4e9025614d21f4c01f00320fa235fc7330e5e06d2193c3270bca5272292c23b0a491ac611d91470a4b0a0c87f852504bd1aae1bb8cdd11ad19ee3ea88a12bf119de28794310a15199e2dd86e108f5195e1d1864983060dcc2c295f08c7f1f5445094e721da1db2319c3072999096612a825906dd0b6e31c82db285d18c62d586ba8c571de42ad878d22020b02313c1f9243917f601c928c8bf700cc2198059282d179604980490029171e0bf856d86b605c22a8c58b0b5a0e640b7930b280647e40be8093002914fe393949084cf099c33486f90d3914ee02a807e8a5f01cc20a451f8dba4574388451d8b52105a27bc58909aa171a232c66b012a11aa00ac01521b5106e00a865687df0054af043eb802a599a1f4c0152ca90f7600a950687830054a6f436b802a53e2191c0150de90c6e00a957e83bf00540ef4313802a1ac2188c0152b750c2600a885a85ff0054a7642f5802a3f12178c0152a290bbe00a873485b30054a4a42c1802a4922139c0152859099e00a947c84c300543904253802a5002125c015229107c600a93a883b3005474341c9802a473a0e3c015237906d600a85fa80530054014419fa2b617a4235400980121bba0a7c06d1fdd04e602792aa80c7011416c4057808e0ffa000c00100c607240038211040e34d2000c13922a2005402b81b50272064403186510392001c3b3856d0eca159c2b0856b0002484c316814f033e071c32585fb0db617f4160920100a221cc8d38085081633ec02f91e901e253b466841c7802a15ac2b680070ace1584909814f03221d9c3b287630a622c4c63a87550c4246f42fd8d3f03aa51fa0cfc139000215ac2b680070ace1584909814f0392018c02b81b50ca20d841b5819f0e2614c45ff96850ea9067e00a8139000215ac2b680070ace1584909814f00c618b41ea81c900ae06d40c881bf0ece1d941b087610ec60dac6a1864b0bf61b6c2fe861d05ca480469e897f180630145ff88730b4e14cc396812523d22f9cab083a7169a0bfc33d82a90f4d053e00385170a3a147c6a1831119f5000600a81c900c604e402b81b50322001c3b3876506c2159c3b1836b0ad618140a7862110d617ec17186290c961954298887522ca00045768c0517fe067c0ec803b17ce1c5c67b4001802a018c30281c9027206d43b287670322015c0a786210bf618a432a8877109a21cc8d3887522ca1d84003836b06c221ac171871109de15ac2b3864b0a621b943b181c703e248c428e8001162631d4639855110e207542bb9683177e07f61ee889e83e3357415e8cea838f0c246b4414f802a018c0e4813900ae064432887670eca053c30e86770bf5053e0e480630c0a04e40da8651029e358c6c08da50c5a480415f887510e645948d38755033e02140008d070816145c188414f802a001c1b5836103920b9403186050272015c0da81910ace0d9c0a781f1058218b4900805110ea21cc8b291a7033a02140e38cbf19fe01d48f641c7802a064415f8ccb1a1201d407885e4829f001c1b5836103920b940da814f11c22d320a7c1b50ec219fc6014057802a06d409c819100c6072402b856706ce071c0fe8605029e356c6b6820b0c5a480443a887322ca469c7e7808502aa33a46808ca7008601d4078802925b60bd4660414f829e3574103862d0c0a49149009219194a21d44398ce70462469c3ad414f8c0a082c44e824b04a649146c28261007e18143b28761226245940a7913928c6067c27782b90e22186c3408d8084a718143b285670ec215ac6548cb31fe6480415c8875226245940a7913928c613bc388861b0e7632bc2988cb50d0a1474639424b8416227430282531b0a092c130c87528461cec6c3424ba59e092c67542538416) (q (ReplayFast.packedGroup 6 0x179c1cc877d29061a62414c89706a657ea3d3c2a52bf51de60c88195076e578a3adc5772a391d2eab883c28e2b0ddcab1955e8d3b0ed40c881950262515a34bc19103260ee447945ff8b421e12279c763077a44021e6c89111b62622161c83112f60cb44cb427b870639320b2c16512520a7c4ac416585260a644974119875e04641b083cd05860cf41a3831f02ca04643b1874d04f6240c49288f9120a5a6c48c8293004623f2161c11906c20f1a13dc191031e17fc2798d3a82cb04641b08e668287135c90141198326065408c838d06dd04660c8818f02ca050c13d82c322020e1c1c583c502321d2c1a3811f0d2e1d6a08cc191031e0d1c08f875b02321a5e46391a48233006c0098347011a04640c788dd08a21a743d385111122236a161c193032a0b0c1c3836e858709ec0c9819505860dba08cc013004a0462161c3c50716004c0128347023e04643bc88c71dad09ee0b283c706e20e1c1c582c3129224ac34b83cf117e06440ca818f0f461e6c3a08943129e0c5449683a7105216842c2827b1162217c3c287118d8616ea34bc191031e1c52161c3c7053a05941b8838707160f3c33f8993124657bc4768159032206543d1879b0e8228d451f95e30b420b0c152880d2b1225c2161c67f134d050e0b282c30d2e0f3c1c58387068e050c08f87110eb623e2388c191031e1c443a58e0111351d6e01280130232063c45d8903123a040c3ad869c8287239c3bc818f0285239e3728013004a063c08f811911ce24ac4148fb691cf063c1278ee28287093c7ab81431bf11a761278ec48d2f0f34161c165032606541b783c507160e1c0c8818f05861dd4009802502321fd2161c3c52c82248c33f88f882cb44041c3838b058605941e296410d3a17d42f38191031e1a5c6f947118e2233ca0b2c387023e239c0b248f381ae0a0a473c3cf068e0e1c1c588c68eb7061445d42c3a20205941c5838705860f143ad822911bb047c463c829118e0a7448e48c7830a23fc45d482991ba22fa3add101070e0e2c0b282c3078a1d6c41488c7117e047c46ec1851285231e0c88013004a063c08f8119118e2474473819902063b640fd8ede918f061445d8199113706440c78eb290530e2c1c388c9023e06144c6475ba2020e1c1c58165068e0b0a27dcfd3049a39a2161c3cf0bea179c0098025031e054c27d95ef0d2e1d1c08c90591fa63b9c3bc82c3049a2324734818501ba52744c644fb8eb613ec45d475b8bea179c0c8818f0d2e3f4c0f7900a89f713ec1e7469d917613ee491944b113e22b408f879b123a24942d094a12b1223f20b2c16509f617d42f3819103de1a5c7b044fb831e17d42f386971ea105961c5838702ca13ec47c8923120622ec0098025031e047c48e81190d3a040c7628ecf049a59342a2954d0b1e56f448c44fb870e0d1c2fa81910326063caf783cf10521d1c27d80dd1ee23d447b08fab05063a4415f826f12a905961c58387002600940b2892b11f222fc8e6875a82cb06440c78165068e08aa3adc5f50bce040c34b8ece82cb0e2c1b888bb1246336449185850bea179c0c7875b02c920a62fa84fb031e39547b883cf1ea21d143a3892b057e3eaa413c693072e598a3f9c3af071a4402388c20503de381a304c60903120614467460991ce060c4e1411f90ee0af430485e70bf21fcc3888013004a047c36084030d821e8c2f785e70026006c1e783470cc602343a786f51cba064400d8025031e051c0a88dbf1b8e37246e08dc50c22360c0fa88288feb051c0a881531b851fce15e87358b5a4cea37ac14702a204ec6dd46c189ae479a34ec5e70bf21c44491891312061fcc6c84609804a004c15e87350716046436087a310ee17d42f385f90b5a1bd499d85c50b12478434e88c70a0a262446e81030c111cd615e8193032a1cd42b087f48e6b0af43d194968d830af41c488770a3b17d42f38193031e598ca32825e857b21dc00980250a3a0af44be87350b0e4f144e795fd0d4a209c9c18119119e040c3604827939217d42f3892f0d2e19fc7d44735939225f42f38013004a17e4388811f104e26da304cecf1da61ba439a868512750af630489070a3a21dc2f38013004a17e408c82bd0e22226c999829912a9226e44d810711b7040c46e489b9da61ba435188da857b161c9e280250026046448383790a3a57f4360889b127e0af447b810311e60cb486948f7919223dc2c288b10d9e540215ec18f1f420af449c493f8b0e24fa44dc51d113524fe3a687470e8243644999206857b3e9c15e8f4e92731a944ca42bd857a0b0c7b787491f451b062c393c52bfa147443b8ed71da224e43608ecc927314740c78ec50b0e06443a687470e823b1c86c8ed3106224cc15f831912f524ce0c8801b004a0654abc81328d8317d42f386c70d823b2c76784d50d29241e28e8877002600944c98907023223b408189330b0e4f1451f95fd0d4a3b42499c51d004a004c08c88c71243162426a91d2920f21dc48348c790ee179c00985f90e2210142828a188a3b231c304851c920f4e0c14f89488c134e0c14f9333053224a228ec8c70b1a21dc2fa85e7031e25f44e49383125e1a5c33f93c5139e57f435290c11ff606640a9813b02a2051c48390571e7e3904781833f0a3a1822463c8770026009408c893912661a8c463893e8d471e6435148c78306) (ReplayFast.packedGroup 6 0x7743b083970d2e57240f84697872e1d841d9823b22f61ac20efc33903bd096600382588c4f0eb436e4139800e04e2304c42b1b0517e602c8e5e8beb0c94b4d45038ac6140a2f7c0072555179e02c86268aa3164444145438b621b6a29fc7ad0aa10fa600883e88a3b060caaf44f386723462256c21d0fc1122e2ca8708823f0d9408f4465800e39ea1f5c7990a7d0f36245846480c7186403143218d1652d217ac4491fe10bc61c295f885ab169c3db41df8766077a168c5a526850b0e0df8ea2857f0e441f542bb86e62052145c0072a9509b619c82f084bb00dc97b41958b6659220c9c6132a61059600382d0823f0db417a41198f264d12064c3b10f360a2a063c5770af229542b98b27124659ac05e93cf29822c2c6a9948315ea0624089835b00fa2cd41d1961b039d01f691681d925510086272850c80370e5c349936c8027004c08c80210a3a0e3c08f818f03260f3400d86088043064c0ca82c30535006e1c482d50a39004e08c8193032a004c01084ac80271a5c08c8193031e006cb31826321aa0dc41cb839509e6032404e889700fa031c1d080bf00261cf40ac809d0322063c3ae94850fa61f744558edd05760afc404826d1e8d031e03e8897031e031a00dc6970232006c190816504b90c860c9819504ba0a6e3b095b884bb063c0c983cd0a3a0e3c06482990a3a0e3c0c78193079a01f444b80c792e225a4190829b12ad006e33a81190bea179c2a1801b1392031c34a401b84ba064c0ca801a8a8719d408c8193031e097c1cb8395071e2724467897d0b0a512c45487b326ad006e3b0801a89e7063c0c983cd119e598c13190d5072e027405f89c9290a1f74455890c818f02740638ae5119d12b61c4851c804b540440940218ec20e5c00dc16506dd004e009801b004a0084b3d84f30af227ea190c37706410f361ca84ac863b1aa47d94319806e467c8d042c382ca0b5408c831926f218220b2c3cd0a860d6c16a83bd0d2e0ed4351831d05860e741ad8193031e0594413825f013a0a642fc431d8bea17bc34b86b705aa06440c9818f12b20c74b018e9302ca209c12f89b101be130c7cc46a38d2e0b5439586a3119d1cae34b89270d2e0b54351d37902c90b0e16186a30e02385a351c195031e0c7c16182e51c2d1a76b018e9304e23a22161c31f0326065408c937f058517e64af84f38b0659ea1e6c35b268a0c6427982d5002600940ca818f0c12046c76b94530799150e1ad82d50322063c2a184f306321824470454386b617d42f385430bf216649bc94830d321d243be45f98a860b540c8818f06321d3430491a48a870b540c8818f117a1d1c18c85430c121ccc10181f71e8d150e2cc9379106113ce2fa85e712150e6e38087bc86a71f5442f949a863b256435389ce863314ac08f42d58ec21fca169c6a7099a59b215ec579219d0326064897c8537032444b889d0536195c2a28a2e853722741da80c9112e0efc0c881950e4e13cc3bc8315063a0e6c18f81250536204c3ea84ea853715e41bb818f07860d4ca8187cf02061514ad68157040a2462064c0c900fa225c448898d13260a6c2a2889d13150a6e1df897b05860e7c2bc83770e9656c424d967b0dca204c33a809d0faa432c07e829b130a163cace83f30cf626042a1898a85370ddc4ba95b08193225c1bb80c9030e15e414d8a19132614f4514869d2be10a6e0c3829b13120f34865853d0faa262c4098cb9113a25ea14dc1872b6a15e4436839f133e151444e8a0c819301f444b83bf146a263450986092b6901f603e829b077e0af43df835b071e0b4c1df879901910b4e1df828b01910a6e169871300fa225c2fc8183077e0af419c831f00260094351811b05361b9416a874929fa230c39588c685a7225c0c1831900fa225c16985f88e5716a43c542d3877e0af419c831f06ee004c01286a302360a6c37282d50e921d2c6db839d22010a6e1df82bd032a063c175835b05360efc15e834505a51a8e1df82bd0b0a0ddc2c3870721b219ec07e88130d56234cad889a88d3b0e8c1cf8a3f0d3a269a2fcc3bf057a0d142fc431980fa225c1df82bd068a1c9439f831905a617e6150892285a70b4c150892485a70c7c1d188c311ae1c541c782d310265a74450885912750c660c1889685371e64145407d8d4601f2142c3370e5501f61df82bd00fa0c7c3df838f06b603260c8819302ca57f4142407d877e0af444b85ef0bf201f439c83390f7e0e3c0c1829b129e03240508921140d0a6e1df82bd0f7e0e3c44b818f053625240c78897077e0af414d831901931efc1c78013004224840648e50863302844908a0085370e8c1bb8585117d01f644b8183077e0af445d8345004a006c18c8133112e0a6c1c7807d134e28a451f87172a9101f61df82bd118601f451748c38746230a03ec5ad1352249409388c7263601f42a089eb0286287a463c195031e03f408282eb0e0e287a14dc3bf057a22ec1a2802500360c6409985ad077e0af444b933302fa5a241ad88c71186253c14d8924918f252414d892291870ddc0ca818f0b0a1d2ca5b86aa9177009400d83bf057a0c6409987bf06b622ea45fc74b26de1aaa45dc5ad02f90c660c8833912660c6244bc299112d226e2bb90ce912f1a5c46148919192061c4c647458e8a224472a411982321a5c0b2489184a2093c72748318bea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18bc10082fd08de1eec3dc9165234e12341f98497088212442478f911cb2028c042819d1e2620bc7aa4497891a0bf403d802f00623d5416b939321bd1236237836310f20804032841d005e3c647da86011f5911be23781ee88ef03c402883f309221234950446f80ca10742fc8e59005e0bf416b84970069113ea2a803488073c4c2f28e94863300bc312822305fb05547b94223842e2872105c47700c907be0188f5480cb019418f8651005e21ac3aa406580ca00bc4358fb50c023dcc1058f55031e07bc11182171bd23d9421f8fad042b21cc43c86bd06c6465c2fc8e950e663962105cf7300623d94105821d1bd200bc10a8267827e3c4a10ac19100a203c403a8307026600a42d882150a024544298421580a21ea434f9194841700c47b2820b1bd200bc028813f1e2644bc9718075060e177c8b784030b6214043e4420b805e12b40ffc0311ec9019601781ed00ca3dcc0f78f55041a07d46f484ad1ec907be3128a1c80cb07b410a820b03fe37a47aa86b71ec901768a88f6480ab1b347cd403787a23dca017c1ef006e3e94017844f039500be0f780551eaa189476a92c90fd600bc17e814d1ee500be02a8f55259200dc0178e9503de019c02984ff0eaa088c0464055805e3a5401b80550632028c6f48fa500ba3e4421686d300b63e6c97980df1cb101760188f651f4a01743268281247901567d2803b806a50840e5402f80ca00bc6f48445089e11ba017c065083a00bc7aa80311eca00dc7d282071daa00ec02a853b25e6146c3dd8e590146459430e849929a221c4a0382491f6a099c02e451b806e0c663678fa480cb00bc7aa80371f4a01946f480550d9e028c9258e5925e60c64364842d001a3ec47f68f9080cb011c18c80651cb111368a88f908633081c3028091049a0c64367846d231a028a032d24b006b1b3c051402f9daa18940328035005e39646f4851b1f2212ac7cd844f0a290196312805300ca37a42e6821900d6012c22685f68b9b01946f48625006e3e947b291970fda1f0c28d8f9109563e6c22794210fd61454051846d1cb20244770451b806e12967d2814f0c8a0172226cf910c8e11c201bced5006e3e44a3c8de9111a01dc09a8f12806f00dc74a8ed50a363e6c9608e59006a113493e814b1bd111362528f6525823964048844d0c2e11b424780a31dc21f1c3f384b11f6249d40f6821b033a3d52252d2c11cb2113430b863900623d54a2c87eb014611b412887ef03da129228dc03707cd129693a847189623ec2237cf9109563e6a02cc6c5014500de01b8f5500b207be6f4806582963b5202cc22728f23e4422886170eb249d47d840379daa00dc7cd814b01c237a201bced500623d940a58de9044251e474189171f2100c601b8f91006237a402c8f8328f23e940e580311bd200dc7c880591f0651e4032407f85ea017202cc05900fe3e6a02cc0591d2a00c46f480371f221b2c7d892ed08961e2a03fc0591d2a00c46f480371f22420c032c2f51f4a01763648fb080b300c46f480371f2201b402c8f9b0da648ec7d24059806237a402c80e31cb1016602e8611006237a401b8f9103de093498380910fbe0c6435e8473243a3e6c17a8fb0806301947c1843700fe3e940328f830c2200c402c80371f2207bc12e8e5908de3a548418f9b0bce17eca278fb108da11c4124926b014501fe0328f83006e3e4436784a50d92028c13594471f61019602c80371f2207bc0328fa500fe48748cb8fb11d2a4bb423bc44103971b4c7cd407f80621fb435e916500fe4b6c730841d1cb2492c05140658062016401b8f9103de110c03284771d2a09bc29d87bb0f72459435e8e610396028c2e6924b20b6396223bc0371f224bb42f38fb080cb00dc7c880651d2a420c21e8f9a80cb01ec065843d00ca3e6a237c26f03de18442378e6128c6028c1248477094a146c7d244a580b207bc21c84a50d7a01fa28dd26b1f6210dc2f3447788da12542fd8f9a88df1f9c1b184370a75019696080e4806f019401b842b1bd10826368876e80cb01946f480378ef200dc7cd406588de18e4032803104123e6c23b8e5904ba146c30585e704d6028c76d8fb0841300c4237863900ca07bc2548fb1041218ec3dd87b922ca1af473081cb014609ac91e4477806207bc23b87b90a761efa23bc6390d7a4a3c3df446f80ca3e9430287e108de37a4369825d0f6e3e6a237cfa50fc21b240f78d291a561de47cd87cf25b61f7c3f386cf0d7a469c8b380a3232e1baca1085a31f0650fca3b847708de1cbc26e92688fc310a47d247cf9f4a10a43dbce5900ca07bc3db8de900fe1af443d87bf81be3a5203fc0310f7201fa3dbc60503de4a6c3d6c6bd01ba465c74a478b8da63e923bcc4ab1d2a1de406e8e588ef312a47d886d31f4a18ec0f786d101463ee43348747238e3ed43ef92be806f18e40f780e301c2396474a824d006e4a3c3f78e630fda11b47c1916524fa21c47d24759895212c47cd80e11d291d2e29b85391625179e10491bb0bcd1cf60428f12839b07340a48e590bca3b52399c14b027e3b542f28f128e570424adb447d8d0a11f2384c75302ee1d6236ec3992cdd15b60bd81790ab615b236dc011001a04ca35bc0451d810bf61e8822305f91ac6945849e8d470ecc11d828319fa451a34bc3b306ba0ac415981f10d6107761d9823b0506) (ReplayFast.packedGroup 6 0xc60178f8300aa00ec7d286031f5a00dc6f4803b1f4a00c47aa818f042900de02a805b00763e940178f83007e3d940188f55007a3e6c2248f910072225472180371f6900e601e8f9b00763e9401f8f650c5e00bc7c1887300ba1eb401c8e58807f016c01d8fa5007e18b47c88449039500fe02a802f1f0600ec7d28603007e1b243698fb11f360bd4100805d805e3e0c01d8fa50c0621d4898928d09de21cc8d3805500b611247c883ed258a02147da8ed51e2608c407887e91ea900fe0178f8300763e9401c8e59007e3d5410c844e80ab01846f4803b1f4a019402a80a300c63d94035805d1f6207b401d8fa51a5a187c0229301037617dca3d8255042219347b98f9105160c0425894cd04fa3a52031c03b03f63e9202ec1ed00763e94696821303f6081c1088de91eca3d547b9804528f609e202ac1ed00763e940178f83042607ec10382111bd23d947aa8f7300aa39643e686c51d2a3a0c7d8405580b600ec7d28d2d04ae09e47d8805d1f22112402a405d8952038c7cd405b80b637a402e80618076084c7d2405d80ba21e41b188730d7a01847c8802f1f06016c6f4803300763e9429d8e9525da43e47d8864d0c0e3d92030c02f1f06016c6f48033007614247d2405d805e3e0c01d8fa50c06480432a8f9100763e94317805c80b7018c01d8fa500c23e44316805b1eca00bc7c180a7043208747aa8f73259e392c76a887510e608c48d3873c814f018c01d8fa500c23e44316802f1f061d2c0cd92191da9018e01d8fa500c601961038f5480c707b4030805b1eca00ec7d2802f008a08447b983d11d4212b429c85110a0a14dc636406180ba016e01d8fa503f600bc7c1803b1f4a016c74a8603232e1af44398fac80b700f40708f9a807b1e2c01dc03b1eca07bc02d8de900c243ac7c89303031e019401d8f65005e3e0c01e8ed525720b840a48fb50a2e14dc30684f50dd601a4078882b03e244c40ce403d807a18ec7d881371e26016c6f4806121d63e440228ea108a60f6a01ec05b1bd243ac7c8806305724c0c124806500763d940178f831a5234ac09a84531f3604f495c83d11daa3ed4282803d252220744108823234e1f1444586eb0956168c28c84a71d2a037472c8473014e05840af8843115208242e7413d826a04f402d8de900c243ac7c89303031e019401d8f65005e3e0c7b981910a2e14dc375882b2262053476a82e101e23ed40f8860d09ea06762fe8e5883233dcc0a4814d1da905267b9803b00b637a49818063071e34b40a08f1328ea09a47f2413d80b637a42298f9b21d63e4403383e6826b0184975406580b637a40178f83083a108493c8f9080c3016c6f4803b04163d9202dc155039900ee0178f83007608846f48437026a3b540178f830076086c7aa8611044237a4019821f1ee607b40c880651f22016c12e8e59027a1eec898916522720184a31814908da028c1248f9b24d6245a09ec02f1f0600cc29d813d080505260178f830076086c7aa8611044237a40328f9100b6097472c8033043e3dcc0f6806128c6028c124849524d6037c17e4065805e3e0c01d82211bd200cc10f8f7304363d540f681490f7645948618064829304d476a802f1f0600ec1108de90066087c7b9821b1eaa07b40c8853b027a3a5478990830bca3e6c31e8e58826b00ec1108de9043e05247b9405980f217ba01dc0591bd200ec76a8149026a3dcc6f88f1280b300bc7c1803b1daa00f432084651eaa067472c80591d2a07fc74a8e591f3600bc7c18473049a50643e28821085e42fa0ffc4532336028c0ff8f9105ea1b147d841ff805e3e0c21087cc80b301ac3208e831f6207fc7cd8453233601620ffc4a9044d06760718f9b033a07fa113d23b1f2107fe789803b026e3b520cec041005e3e0c2328f5500d600ec76a8df11ee64bf47c8841f005e3e0c10192ce807719040c8802f1a5a00ec28b81ff033a37a4035952f0086228ca0a83b30a7203c4186802903b205fc12085630ab615941b7809b02d217cc16f9194833b0674789813d039b089c7b9419d8076145c3208075033a450c7c8419d80ea04e47aa8df11ee6083c0178f8303fe3e6c219819100b607340ce8e9483ff00ec1338de90586111c0ff42fd88e23a52161c2671bd200ec28b841903ff07fc29c42678076145c22988a3033614e201dc03b044f1d347dc419d819601ec07640659f6a1d1c7dc403b80760bf46f4403b832201ac02194150076066c0788453089600a40688f9b07ce3e4201dc06b282a1904a9783b308ca3d540218f73032200bc7c18f41062e0ac4014803b083a114c2258f9b1f2212ac74a80931cb2080c31e403b8086064403586412a5e0ac4014941508ca3d540178f8301a21a5c2268407084214dc5898bff03322dba017c02f00a201946f4803b1f4a11440ce8f6503ef01ac944419d833a00bc01d8fa500ca37a42288227033614e429b8f1300623d5495c8f7303ee0b0a113c03b1f4a01946f4820b844e07ba01dc065007637a2100d2011f2106760328de928f21292032c02f00ca3e940ce8f5525720bf20ffcdf105f906760ff80651f4a05547b98df104cd01960178065083a06747b2820b1f2218b418c8f191f6a08047aa820d112a055409f88731ee63c4c8d38075060e23c218cc1cb00ca00bc09f84771e2508060ce83191ec90676032841d005e)) (q (ReplayFast.packedGroup 6 0xbdc2228347037e00ec48a4361874e16842bb8379065232e4a86940d102e20dc388434f8ed20d3c1d393f702de266a1a7c4a909c2164c2d085770ed21d741ec83d706c2204440988ad109e22843c1834f0eda1c4c372850f022613842d895f306ce502409a4361a69a05bc4c1856d135905be2d8934d09c2164c2e690d902de14340b6870306b60d841fb851f02fa025409a45cd8b621384086811306ce502409a8029081e0b0a1b3c5b109c2164c0bd817f0b8e04d41b392868adb06240e7453f872a4dd227fc5b108e205ec27f85c68a7706244df4539863226fa28dc15b013a02ec28d81fc86270c4c4fe451b8d0a251228cc1352be514262d882a3075e44849f08505841605f227fc0a9026913d63cd9614899728ac06489ca895b09b441e84ba86c713341b144ab90ba44d41ea83d70b3e12ca254c5b10831129e274812b02163f42252c31911a1125e468815b11d216841ea83d70b620ebc0bf802301962314246c6af26b220fc25d41fd87a60f5c0fe96168903056c2bb858113f911de238856c88e70a444b5430987a60f5c184447181a6033c014446f88ca0ed42c9817902fe04a42b281fb04a6112a232c0d327e50c66264831888a316cc20c444f88664aa2226c29f1279112e0539258862316941d38717024e0c4419282a5100910ce069843288330e2c1d7820084ff0ce413f42e18f6252b425d42d9a45e44849f0820b2551056e17084ef05b2056c225841913bd112e2a082e088930f641eb875f0b4a213a170c2e105b2056c39a841913b10b8616c82e1137e056c2a389ac87cf119c03f439da9ce161495642d98b520b642c685c50f4616a416c858d0b8612f42e2844705c226cc9c189310d020e743ce89ca873b0f4c1eb8581272e21ba1aac5a7109d0b6617082d906aa234c4e843558b52111c16c80c9141223d41aa82fd14810d560ad83e713d90b662d4844705b10bf62c587a10b890b6617e835505b10bf62b882fd0b890d560ac83550626236216cc6a50b4e1d7c1ea83d704da0b6441e839d21fa12ea17ec2e105fa1e84468858313650bf617e88ef0b06280a223c5a92759065695492ed032910ce06780a71aa510c642484ba85c310c4170815b12422824469843288631dfc21891f70efe10c4170815b13aa16b4901854d13e510ce4ea854713ed10c617084bd09aa0c64504441f800215ba18cc5a707aa0f5c18c441b882610542ef800d080110662a68547141d0d8e1e983d706c50b8620c82e108364e3447a83a30625106e20c853f07720ef41ce9383062625dc149895086270f541eb84c30b4e0c4c9c2441987de0b844779383053e252a201c79910a50fbe1e983d70cfa16041bc92f5114e20d4261847a85c3160c0ac933305c24e34999841907dd0b8626182e1080510661d182d98ebe0f641eb85a705b10b861e983d705c10f9e33e83e688070a644b943e787a60f5c265891082b716b418084d723a616b475483270d76135c0ad85710b1a0f9c1f7c29912ed0f9e3af83d907ae169c35294bb116221040ac8d8f098623621edc1830e290d8e1bc858106c50f461fb93fc86d70aaca9243638cfa4e6212ec3f304ba1b94a5390c50cea2c3c8c7415b8d82056a18dc4c326a50c26437868503fb229c41a848082b7135c18d84d70b5a480c4dc933312b60f641eb81590afe056c4e5858b0f2a483c4e889bf0ebe16949a3951882b7056c2d6933312b60c9c4e88301136607f4184432789ae4432191c6e50ede19d4a53431ba3ea234218cd4bb06271a949b1431187b20f5438b8526861b022ca35430985de2342180c58922950bfe46c958111bd0bf62c2858111b10bbe33e944a85c319f448842df8eba0f641eb8843274622dc362878485b3210c44742c38b624dea160c387237d0afe1c9870124190a6e0c8818085170a2c83f8425212d0a2e21c842d20dd09fe1558d2084f34d5ca9d82f884db0f5c1ec884084cf0ecc9f44261870a450212ec58f29fa3b7407e88a92a6e498212bc6af26a509561bc94b32a39094e0fd92b10135064e32c81a321aa064c9a8823f0dee01fa125c48f2c7908c6431856e844f1b6c750421f81ae0a1a10dc90f114d085643e887f115a2284ab5420d8d4a430201fc2190d6d004e009803e8073004c01c4033802600ca0eec01303b901f6009807c8417004c2f2420980261afa100c0130dbd07fe009832683f7004c3fb41f980261fe200ac013002907d6009841a83e7004c1f741f180260afa0f7c01306d5077e009832283b3004c18d41cd8026077a0e5c013062506d60098310833b004c184419180260bfa0c7c01304d9058600982ee82bf004c16c414980260b0209ec01304c104d60098252814f004c12540a3802607c2042c01303b101fe00981b48053004c014406b84b206e2032c55b02f9018e39294c280c33fd4030902503e638ea030c20d03ea380a02ec3912905016e37f958280ab0ee414d403f864600e201ec04f0a2100ee1f8874d1bd607e47b340398b26092c86c40379fd259d201ac1ad07b900ce06d80d900520c6c93f403184660114116402f80763e940178f83006210e46f484311f36108c03f8f90806300ec7d286c91f6200d401d802f006e016c22d80311eca191c03c91431f0637a401980551f4a19a4a239473050209fc2d78e950f1a14ec3dd9131246e51747da846d2501) (q (ReplayFast.packedGroup 6 0x60c1bb83a319720f0c4d1831f06620aac48f870726f909560ad8115138a019c0c18377000a28ec3af815907b20f5c2bf92ad2ab904560ad8255142a0b0c0ad80051476169c3af806702b20f641eb8585022a210c44f88b727a621644d1894505c30e249b542c980ce05641ec83d707390b0eb0e8a3684ab019c0ad857f0a8228940ad800514761d7c033815907aa0f5c1518023019625ac2d386af095904560ad800514761d7c033815907b20f5c1aa400582b604545128005146e48bc09285b3077a05fc06587930b460f641ea83d70af6214c38986a10862149a100c81b247905d61db87310f2104560ad8005146e044e3c988888013056c14f8299054225144b59125123d00160ad81150d4208044e2806702ea168c5128183000a268c09884f3109a263cada8a14800b056c10089c500ce060c2c287690bb6176400285d50ba2175c1cf8329022621b414f871504aa0024b3d417580ce16143ae815907b20f541eb82e110a104560ad94c30e261c9451285a302ea0454354812512d6035c919420182b60324512879b10a615ec350871302eb019c2c2875d02b20f641ea83d70b46214408a87b1024a53ec25d411580ce16143ae815907b20f541eb88468227056c4e283ef146d019e0ad820111d2044c08a89c500ce05b40b5855b072a2514754847280cf056c10088e90226448451b8067142a03f4189835b06ca0ef40b88a3b0ab6157c161898f02160444164854102ea289404d8134862703f40ad820100ce28544748113224228dc2be8361131e0e44085811102e2156c184c47102fd0456100815b11d2044c8908a3700ce28541d792532256156c0bf817d01e2150451280c9147603f42be815b040223a41b0898f02220d42089c15b0402019c50a81130612271408a8311875e16c428282a28613056c100806711d20c2451b82d9147602f40ad8201142a150451293f713460e7c18943098402056c0338a1511d215f405e851b13f90b261a8817a858715f41b0411382b608040338a1511d24f8451b857d022627f42cb94a3131e041c1b041138402056c47493e1146e02740338a15022602ec4a24169865a20a208ac5411449044e2be830880cf056c10088e90b260b2451b806724ca27140b68d5313fa120428d40678402056c47483d50632019c08992a91475019e0b4820b02be01cc0338115027604fc6f041159e1e05446e8411382b608044748319022a263c089810d0586289418889a308de0d462d3815b07aa0f5c0658191091a25aa161c16902260d9c105815f00e60b0a18cc15b040223a42c983192256271218cc15b040223a4089810d0b260c6427f8a248633056c100831913fa23a408a898f065a0f4c1ea854713c60fcc24490c508ce11a40ef80a706a210448178f2b0e7e1484836448989a6463a1a8c15b040223a408a898f065a0efc08983d307aa029c0ec807700d2116c817866106910d3e2d8813503010c660ad820111d20b2451b859306321a143ed8944863308040ad8319144a056c10088e9022604342c984fe804b00940e743198402056c1648a370b461604261834e8593056c10088e90732587408c89c514760e8c189815b0402095eb0e89c50dfe1ef414f8944840308042a288e304ae0b2447a80c90e4a23440c482ffa9861a8416fc4c909510b2610082570a8a238c2a588df0a9e23542d082c909820b7c477961d09490b7e2d0825706a10b263af88df09c20f641eb88d905fe563c37286ff0e0e03f447788cb06fe1db444f88a5109e1ffc1ab82c9065a125a12bc2010a96237c2a288e309c2153c46a85750aee23bc37f82fe8403080412b848905be13f4284831889fb152c2a28a0e86330c642a589b884db09b424ec4c92cf1122612b84890a962882244c20104ae0b6416fc54b1435095e10082df091229043b185930a9e15144f38a2b0996138442687250b5e06242b784c904ae530c23486a1093a280a244c3990232587437f918b13a219d42a78545031227b451895831412167c25a42df8402122416f44b587a60f5c2ba84cd0ccd1226b0e83990b26151424481892806475c27f89be891315141cc918b0dfe58743b085930a72138428584b50b62122225ac31913661304352849d8aea12a21e8c3f309a6431424e42df85be151451542df82de153c4f342578b2604bc09a80a707a1080612b820105be11462a585451442032450742df8402152c4dc836305bd08063b482010a9e151422884b484031da42a78545096a16cc1de8201072a13f44df829f128113f62d9816f0e4a13840ca8530896b27b40b78a3089570de42bb8e6f0eb512a625590ce889b0ef403e4445809a47621b0c3d307b21ba49d9884509f90b7e4f990d10899095e12b854505be0d844fb80bd225a14ea1b0c2df0b7216842bb83518cfa0d3e1e983d907ae11ec41a88a706a21dba16fc2df137e16842bb83d507ae4f3c4fb84c12932217442f88ad226a22849ac84b5096621bc4b380cb0d4247944a042df877e16843bf85770ed20b7c0ad87a51a5d0b7e1d182de84af153c1a7854b07ae4fdc4d083a706c206242dc89b90546008c065825712c50d862a593f713420e9c2d8854f13b216842bb875d07a60f641ea83d706c226e41d7817d024a226c42e884f0952346c68b8155088a3272254c3d307b20f541eb8801109e0d5c68d8d131a2e) (ReplayFast.packedGroup 6 0x210440581c50cf21a0c00242df81460992019c7610b6200cc118c5992242500c3d780a909fe04d411884e9079a1b7439d853480674fdc2d881130ec206145528a9b14e6118c2cf85d70d5e4d6416f88b501961ec40bf84b306b6101c2a58a9d09c216448c585310ade503c33580328f73032c3c147b798ba146c5fd40c188e20302088c391022205aa3d7c5b10ec24f1c2cc912128060f3411884fe8f5b19f45c5453b82fe0d9429d85c68f531d0c92a473782621cdcaf947a78d4a3aaa3d0c3851c991e56b4781e88f1b13242f6478b903e594a3c0c7810d71081610982051ff11e0e2cf93708c37186c1754781847e53d23bcc7631b591dc630995be8eb7156c91340fb86d203ec0e445fba47a17ea3acc23d01351d2e8c6886b0ef9143602380430a1917ee2fd86b88a6747a4299473f8aba156c3e4473da36a14c2399d20b1b7a05346ee47318bbe3a92394cba31d562f5a38fc7e30e2b1b1436790a48e234c641314703834653bc87946f784ca187c12f46eb8aee15d45e646df8bda2bda35fc37f06fa2a8a163c2c70ee11af615281032c251ade21f84351c351ab62708f148d2f1c0434b8d4a8d3f1154023845c8d2f568c8ca469186f239322e6c70f0b991956270853100ee486a273c4e709c2568432a8473081a1f22347c209179d181609a922e8adb044c1cb84e1268a18142b6468b873e21b233dc57904a9199e20384b88cab13842c883970dfe15448c587bd262918f62bb8579154518e62bc8573153918b6af985cf8e52173a308c5a1299d1836a85826280ab08ec02a460b87ee116a303c047231918163d291b90b2219da301c67d2c2d18062cf872e8bfb0994131804f03910ade2ef85e30bc20adc8ce45fb847e09922fcc09908d517de3c6878f2236535a2f9d4ef04bd17be40b883729350dae19c836a8bcf12f42dd45e58d221a2c03f45dd8746073a2edc73b0e860b9a166c007059917661d185d787525a42060c12f026a072404d40af815e03022eac37918350a6e1dc829a8ba30ca41968bec8adb57cc2b6918a85170a2c74045cf89c2077c01985cd87f25ae22b6c68f0d1200ca060c0c10269154e2b585308a77157c04d4539803e13a4990418d86e60632293c5730aea3202207c40f08ad148612f82630c264c5a28fc3a905bd146e19287a687af1ebc1eb4519834643cc131877329dd14162a58c8c89fb007c07992d489971a949a944bb86520cb45f444b5872e4d12256c2c3050512963c988530af6577c25244a98f261bf4429857b094b1c740e5410d89ca043224bc3292cf512362bc85751565120603a835488e71a3c344807e88a3192c39c436387460d8a224c3f5093d0e761d0839c88634f4c5ac44118aee16ec425886e87df29ec54881c114a10fa61d1839f18710f66a5c828c800b001442a43d7800a1772005c00500150f5611e81d887a70eb41c4823b249a3efa1d8c103020a30321cec39f17490d8e1d08bdc86c30e9417c40c38d5a1e0431a84b28163030c1c882ab06724e949db83e903de06440584355a9fe43a40994351853229ea191c37f1c990c663cd934a86270c8c3b642b3a1fe097c29282b304b107969ee81e500ea499a17fc3af07124d82176c3b11d3d0b7e35784c126bd0b262a985570e1a56842888675263d0b0e07b82bd80ea04ca12bc643247a522a12ac2610d8a59b2104c4c90d4a59b20adc67f070604562649140821b0434ac7406791d6526a004c2090a3100160ad811500ce00142bc815907b20f5c15e859f00120954520875d109e2174a4c82c91411095600486ff000a0af40ad859f04ae274412a8a09053e1ef44a84009857a056c0048a20857b019c15e872529861a8416142bd857a13f400242c3822a00142bc82de857b0b0c17682bd04ae272c14c89a512e50af615e8257022a1e4c08c95d703e6219c1b8899d136606344c342ed822a019c00283d507ae130495480cb10750b0e08a8067000a15e40ac83d907ae1d741c282c305fe0bb4189859d109e1f4c42e889f290a548c2dd431384ae00141b189be85ff00142cf82c980ce0e143ae8115000a15e40ac83d907ae213c16487d310ba227c07e94850b763b743b7809d097a1b9433a939c85db095c4d98299134a2582161c11500ce00142bc872505fd0af640b8837022a019c15e800484db167c726425784ae0b0c03380050af205643ae859f022a09b212bd61d04ad0b0e1df815b000a29042a284ca84af056c228800484ab056c08a8005096a1a0433a8951072e462a0fec7072b05056e00280670af204541ec83d727fe5b3208ac067030a0012019c7290e3e01fa004c54b000b056c0028a3b001228542d382548013056c08a89c5000a28ec0fe8a3700ce161400489fd0b1e060c1bb81590066204440984490cf62892019c15b000a28ec0338115138a07f451b8657131e1c1c0c18377074632e41e182c313460c7c19889450556247c14882ed12d647cc019930d048207620fec15b0012095c4fe400982b604544e2806703060ddc0028a3b0746160c436898f001228dc3b081fd07860a7c14c8329128a25ac87489a283fb056c08a8005147627140338583001228dc0c1837702b2204440984490faa28940b180fd0aa100260ad8005147604544e283a300ce160c436898f0cfa07f404e80088587056c0028a3b00ce04544e28657131e)))) (q (q (ReplayFast.packedGroup 6 0x99406f85ed04da0f1cae884e707124b8434d86a90e8a1eb47d4426d8aea17b41a3803b0dbe295c59a837d04d9154e2cf949b0d52217429dd1350c0109c600285b50192136435d8f990a9e06820d9c70f022e06ca132cf9904e23d720e4c54f0a962ef20d8c0a308e60994131823f039206c403f45338a6614c229ac475000914462cf949a8a0701443a543d18b1e0f420c9c345032501ae30f806a89ff1b4438a44e78fea1cca16ec37d0d790b3616e82cc8757159c2a9415b8b3e056a160c3ab0581137e0c485dc894f0dcc35f444384764c3220bc21d0c650a161d9828485a715ac2814231874e216a080c7930c5503fe50b94c880730ca401c407d830a2a62002c4c9000900f611e823f08d500ce3f5803c80170ca446b4005846200cc002800b01fe01f45e78bcd0dd60e8c2d085bb10d21ed40e78cb917220dac5d0407d8b3e040420b85bb0aee01f2080c59f074204042dd885d10be21a445687b526b20a540e78c8b1642302c08881a32a062ae2080cfdf2b5631fa07fc00b046200cc00282d3179a1bac2cf85bb10d21ed465c8ba10e6e152c5e3407d85222dda005c23100660014005807d020203fc2ba859f293221a43da844306f2104465c8b4916720e8c30881cf07860ed409887131d2e2cda221cbe308860e8c0e7836b173103fe1d080fe820301f4002803304620b4c2ba859f2932217443491350f6a13fc22184110201110e5a38ba906ea5482169c299006501f600280330462002c2ba95ab02224fdc03e968901fe0b4c40b88370b761684b2b42d3839e2e3465c8b9881ff4fdc08885750b3e0b4ca4c85d110d21ed40e785d5078501f698e8561072a02ec0b593f702220ef4917807d00c604ac02782b70e21002e00584430aea167ca4c88690f6a03fc53f8a8105520de41d18611039e0f0c1da81310e263a5c53740ff8aea167ca4c88690f6a217c45087d510ba118c28b8159219614749ab80ff094e2f8c5cc88d706520dac5d44443874215d42cf846305a6526442e885f10d21ed422186911595110e0e788a10faa15d428b815906ee432c28e83c301fe0ca422184a78eba585ca8e884f0d06246a221cc1b06d630fa080ccb91671002e2ba859f08c6526442e885f10d244d43ea88a10f6a13fc03186a109661e0c02f82990552432cb32810101fe027c06687cb00160bbc4b742a994fe32e453842318462044c019800505520a6453b85790d1d105e42e8291115a4d645bc42a9822600cc00282a887b314749ab8b92855315d42cf949910be1f5442e88ad05320984865851d01fa1544a5d8bd684c352ec540403986ee56c2019c4a72c720014154803308862eba019c2610552129cb1c8005006600e40e28f9c8553098425382a880674fdc088859f293200cc42e85d7277109862539639000a167c1ec8261082e314c3f28b5e888717b462a44178b3e16c428b841709ce13bc27084df08c62a8c6348b6728221f4c45691350b25105e231859f0b621c9403186a12932217442f91350faa12cc20384170b3e14ec551815b14bd0f662cf8baf176e1e845394261894e58e400286051536314c2a58c4d09c2502c60f826118aa1abc75542618b3e1d8c29a90cf10be1f5445094e726ae3b7407e8bf10dca144438384e10b620ef439280630caa14c41308fed0c8a110c33a83d90ea91816b1c80050a2e152c302862909bf1d74231859f2932217442f88ad0faa22849ac8aa502b2512c76e94e726ae213c34186d901fe137a314c5ed18d11816231859f0b621c9403186a12932217442f9135114212cc203853109c2316c1778a9c8b270ea4357878709661c4c9d7453ba9565044aae8b608a6b02dc055860489ff16c4a8d95690d421ee2253c231094e2a6c2bc8baf000a17b40898c54894f001408984a7177215d43528eab27ee2e72253c1130aea001425385ed1549129e00281130aea129c14985ed16d1129e08985b1000a129a273c54b0bda3172253c59f0aea526442e885f115a1f549ac935717f6139cb49447b820a2fca23bc13502f90fb602180e4846316c43b08230800b062400241c58b6213841b3940901a6037c225403398521edc6344005800a00cc2da81c505521e9201cc5b109c2164c0b780010ade0d9c06780d3033e2ca401c43678b2616c41b380b50b8d0aa608893f70b62018c1de92a9245e1a84aa380cb019e04ac0fd844b054e307c6298bf10a363132153c783107a22842a58c5b2bea2fca0e2d3f7000a00cc0e28c1f18a604445f8851b189a153c0b78c40838b00cc00293f711120a9c2eb82a902de07141abc54f17590aa69fb85d7038a152c5d841c588c616c435793530552032c05a80a903890aa62d884630d5e4d4c065817f02f614ec1ad813502d6010c0a886bb1c8d0a9e9fb8c2918d204445fd851b18ba05bc2a78c4a822316c42538111016a02a423881c5826a05ea088c5b1094e044423b813508e214ea002c0332c72001403192a9245e1a8406580cf026a00ac0c28a9b14e62a8c231859f0e5e19f441e91351066228443e93f908f621bc97a876b0daa027452f83710a9e0a5c1f686290bf500169fb85b1006658e428b8185154a2a6c53988cd151a2a8c231859f0ebe0ea4357878526a622c445988b50196228440187b102f612cc092840702a6152c54e84e10a62216c389834d06ae0aa415382fb0ede) (ReplayFast.packedGroup 6 0xa8459741d781760cdc0d190f3103208f40f7808103ae4e9a1b1c3630a3f035c15944ef831217bc0e742c985322a0214ac44500ce001414a854503122b143ec8b84852b0a542a2857509de062456283e918720ddc19495b107b6204c40b8c8d0faa20cc4508837219603f4164860319210b2626682c9293513be2a283e909dd0a5628f854505560a545ee952701ae1a8a14ac2ab0a96323419c870726fa0a54597451f8a8a06242ba8c15158a09949ab44ef982a21b456244818e020f8cb4b43d596b200e453341eb87aa07aa23ec8ad115d11162b580668863217c450860287c73f9419c866d22ae53ba032d19500c909fe380827e8697076418b4067800a019c1a583e30a8a318a1f1c005038215141a683af071616d45c2868107c6035c75486e70ab64994895916f28ea027403a807701da4fe410f828309b220d43389113114e1ad434c886f0c76111464843e3970a0a4c5ee434b80ce00141a583e30a8a308c2188bb31d52156c9e9931d11622d8c41988a10d0221bc9fc961f18c110c62da829316c656ac26743e38696019c00285450a3e0bdc5d9434b8a8a0014033834b069a13341d7838b0aea16d42ea80d71d521b9c9a091c90ac6156c36d9265225651d48b7809d01da01d403b84d9043e0a0c338911324861ad431d84450c4e0d0c3a491ef0a1613bc1f1843108fa0a7459644318862203c24044458dba111422d45d5869a13342ba85d5116220cc450854b090221bc149862917b512065bd962f2c3a118c04e8b830cfa11fa1a6c3af01764c74929855b2a8e45bc0be434b8382019a17bc0d702d907061c5936a80cf15142ba800500ce318c56283af030a167ca4d87d910be2e143ea838926ae0f1c1a18c1480cf15d400285a103822a7c266818500ce16ec2f68b6310be2ecc3ea83b901ae3aa4373823b26ae159c141848117e907062ba80050696061426684630d4a070454883a727a64d4c45888b3116a032c41988a11006220493381250a96054c55d961d158619f497a93910daa0d346d382f6838300140c2865d1d521b9c2b3812507a6299c340854f0a96054c0a8814715522aec0e0961d0d35197635286bb067a054c0a88147027638547748f2700864c44902434b8b420d2ca4d885d10be22b43ea85d50c5610c4a088633a7a62a42315c0d7075e0e2411d8fbf23ca19743029115222609cc10b95608bab4f4c2ea434b8b4215d4266949b0bda217442f88ad114218ac9c2834b25ea4d9c561462ba936217c3ea857500ce4d5c3158ea90dce4c442b383d316a118ae9888b948c5358745e8461182f6182ea3a80e482db0ed40bf81790ab605b228fc5b50a3e133c065846e8c0b035c300d4d90dcd05b6232846f025207ec87080e5008605b22eed40323de4f822ebc08301d117569ac8ba48ba35b3c27545938af2082217dc80105f515ae2ba818904110b061608277144d14ee07e83e3258500162d88ea9000906c63239193025604bc1cb9115036114d604580ee8a4f1be40724285850a5692159c3b3072a08ec05d82b3228d145e19f81d101165742249c2430d69070619e93111c263b9c7928089240905be42f8510800b0014064816f000a070428b8493030a29dc28481110b624fdc5e68b9108322e8428d8bc68a2f07040b78005030a2ae428481110b624fdc6458c0b083230d428d8c808927001423a816f030a001415183af0b6205f409584710196551c1d485a10382124c0fd86af24a61e140218051116a1ec41d785b52c2a271c077874d097a1364333845a89270ebc1d48ab726b222c4450865b1132298c20383892c42153c2a583c7154e2ac43a680890c1507060b780050382124c0c28a810a1204442d893f717c62e6c20c8bab0a362f5a249c1c102de001415180cb27ee16c42668185092610642d086a50e5e1ec445a93d30a962e8a249d35d14e10706002816f0926145c15183af0b6205f4095841927ee551c08881fb08e21aec929912b22e6010c027855d0d520a4c0a8854f0a961e2c7108e051bea30dc0e092ba892705bc24980048a2f0a8c065851e89270a8c06581850926147c25bc29314d9124e1d78389078e0d1c28f829714ad0fde043822e85b71abc7cc416f82de001424983f7092605bc00282db0aee0324293961d19150b6e249816f000a145c2da80c90d76132435490cf0b3e217489a8801075e16c49fb817d05463e6461a81250256032c07084d908e212e46f3841d00560a5c16d815523660bea249c16f000a12dc24996612c3a1baa249c4c90d4a3aac24944b78b4200141d486af0f0a22d43d8878d0aaa0a8c06584c9096d124e9fb8ba087ef03245e7416f898205ba1a9c40d0e7d09c68f7816a84db2174350853a82df00140b780c927ee15d4136854b17ae1a94394426d84e20014064853502de0ebc2d8817d0546033c09a808927ee15d4270878b04da0f1cae883890d36139c1d783c7071216c40be92e106221d143ba8acc84db0d1c01d8ae90f4e2b82132c59f06a505be1388005019214d42ba826507164dac1d785b1054605bc067817d2c2a271c09a83470e9a02249ee83f10bda3842132c005019209c429a8575075e16c415193f7019e05f409a808904ca17b4149849307120f1c1a1834727ba09b2132c271000a14d406483af0b6205f415180cf026a022435d93f70aea13841fb878b280a)) (q (ReplayFast.packedGroup 6 0xb3c7fe42a7a0e210dc71a4295a2b643e4b1b42919c121c62147c71106d2186a0f7cab70cfe298a04bc26d02c2025c3bd854503ce058404b8393052a09b4033800518622acc627839f06520f6c153409782c20a541368005051e0e443b183bd0b6605bc91795472552005c36d83dd078207bc04b88530bb6530a147c5451fbe079c14a8067000a320c6188ab3189e0de40c28329090656c20f3c161063209b20b0c29504da019c00281e705b21e4c0b08545186212345598c070d16313a0f3c29504da00142d9828f03ce3aa41368067000a13d42a28c4f16e60a445e4428f84da019c15f8189030a269453b8a9b0f3658842e58a63051e293215fc545000a019c14a826d190630c45598c0709d6040c3ea88131972313c3cd92a9245e3b5c042c6db01090a5614a8067000a15140af854b18f50a9e08c8c7a852b09b4033829503120614ab98a9a852b09b4aeb800500ce09b42a28fdf19062acc2e88c07051a056c5b9428d8e4e530c42b864705560edc3b1828c84db019c00282550a8a321212ac067000a095414a82a7031209b2153c067000a151462782a726f20a7c5b942bd82be177437342a7891a082214ac47504a909ee065817884e35684386866d05ca09648ab42578b221c34ad2425580ce001412a818904ae09b62a28c4e84af0954033800504da095c2a28c8318620d341d38b73270a442c32d426d800a019c12a81c104af06142a28ab284ab019c00282550aee1514641425580ce00142a28c8304aa2acc12b8209189d095e0ad8b7303820d3212acc830b42095c62783a304aa195c14c829f0da2301c5e48b730936063c1948c3084af1324867815b0bda217c5b985d3179107ae120802883c712a41de88530af648bc12b9451061e53ca0b0d621054d057e232846f019e057c22580a706ba02d40fd81d9271104061c783b506720aac9d295a305ca53cca8282cd027a07aa033c00500ce058408081e303120b642a285b30aea3aa4136859f0862526a136cb8305222f6a0f1c00500ce0584080818902de4aa439380cb0b3e526c13694c282df0e5415f410180ce05bc0f1810102c2001414f87930312299c2ce949b10ba21a440087b52bae15ec52e871306520e7c09391052a41078e0b7810102c2019c00295d70a8a06243ec818907aa167c2f7416f82020584002816f0a8a062453381e3158505be0808161000a15140c485750a22217c3ea88a12822180c5c14101800a019c0b0816f0a8a04020ebc3bd095a48ca080c57503ae0ef4aeb84a902020e7453d886d1729075e3c984b5072e09ac1de85b32bae214c2bd8101097617dc32181d7247a57547754265877a1d8c11d94ff01ae43a491982bd050505be0b08067000a15140b742538742073a0b7c1890ec60ef4132823b01ae48cc141807506aa05bc0c485750faa2284301825284cb06242cf949b10be228414c8294835f049c1b0416180ce00140b081af030a099413882d903e109c60b081af04ca019c00282710a8a16cc1de9547255215d42da8b6318c2033c342886f114e118c260883508fe133c04e844a84cb15140028067054e06140a984f5134a48bc09285b31586299c437879b2ae6172c242889f15220fbc38982fa835f05840338005035e15145b1827b0fb22a7a0d7c26502c2019c00281af0616151413dcb6305b231840f1c59f04f506be0b0800503c6019c00282a70a8a4aa406589a5035d0a9e2d983bd2a8e48bc9548763071a0f7c9ed8097120106be0d7816e83af0ec4542810715750586002816103ae0a9c138934d2aad0a9e0b081d7000a09c403380052b564de40f392a90196132439394c30d420a9a138c18503e3151454f416182c207c4138838f00ce001415fc0bb245e4aa436d808502d509c60f8826500ce00141de827102030e3c3b187930e02522c37e8689020109c62a28a9f06463182132c31900cd07c60b08067000a075c0f181e781760e5491795ab0db609c20f1c54503e1075e6818066835f22842a9829482c3019c3b1826521d2099415f81d700ce0edc3b1838f05560dbc11e8161067213cc42b82e303ce078c0f7416183ae02ec1db8763071e0aac1b7823d29e606bc0b08339217245d40f381e30c8e07bca7b8790857f0c0c1328067000a151454f8323057e3182191c4cd05de0e142a5867d1152393462b87b30aae539c29d8910860755cc033429594f60bbc5ed4265852a147c18141f18aea09940f8430b89ea019a181c54500ce00141b14295800a0c0c14a95ab2aad0a5614a80668607019c00285450aea0c0c5fa81f10fba22acaeb95f518c10c0e2d983b72c420e243cb92a9245e11941e380cf02520c0c183830b0676076405194f329861ae42ef953f0e2201141f8859f165a0c8c57843638a2215d442f87d503e20a561c4879b26d1094e5619357182507c654f935717e905a62cc876107221202033c295088a019c00281f102d2151461c8b8506520dd4277818907d20f0c40b88371d52166ca4d416982d20e5405d9545263a05ac2ad810b08e218420b4c545031230549bc95ab192205a464641f1852a1114033800508220d8c06b8ea908ca1b9c2ad85650252094c0f8436386c615142778b84882300140338445052a15141b18189170a167c27780d70dce11bc09484c12c1a104464844ef85222f721b1c5450b3e0d8c2778c1503ae) (q (ReplayFast.packedGroup 6 0x15e40b0c185219d03060c380c1053206240b081a114de434416c82a683430a6406081890af2433c42f87d507b2061c43487b500722e3439b85451729061e14c80c1173609540c38a6f21a20a6a0c3c1890b2500261fd83f9001104e61498b54825b16cc3b1811389c245ac233872500c61ae432285308203034c09640c1812e017414c80c10202151453d4101831201741b58101022629fc15485770905040602e81891502040453c8573041104060fe854f14e9030614c80c1020204e4122413d97aa056c5a0413983e6061c0e484d30a8a0f0a080c2450e0e0edc0808339055606843b083932b42122c13f82571fca0b9434393a1027a09a409c875483431c1c1df83b70672061c2bc85b50f4a097438484bd09a60684b368bc4876f061c2bc83b7219d0f0e2a78bbe876f5a241bb81870af221a43da83c3065208245d5425d830e0722122c5450a962f420e4c5450a9e2f6c12e8bbe81830a641db87630b621c9403183b100c61c9408981c90a86134c122823f247a3b6c05f840d0d3e14dc92a80c0876f4fdc1db90cb2d120ddc0c383d5029a0f0a1eac57909050ede0c383538af25b3a100c08701dd048e1c987010f261ddc429812304010916031872509a6150c1d99233025e07e424f83f5026a11a4915824509420d4c35c43b389a6034c23881f908910ec68b581fd0caa0e7e7f6925486f704a494a43678b6a0c763d286bb063908f611e922a86c716c4383862d09c207f42e7873d0e9d0d8638384e5021e49ea1aac5a12a1a17fc0a69566857f15dc2bc8a88854f2e640ad8b3685370a7c59b42678b2a1bc2024d20500920fb2018c1d107660cfc39394c72c5a4fac13395e30396034406a80f70cbe00c4014423fa47a177c88e421987e6463c233849f2b1a0f420edc43306cd06ee24f917907f20f9a0d8c1b10d6e0a9a0d8c42f087610f470e40fb9d8604fc6de40839c6a10a4714406580a2100202ac66f22b9011604480830051006e02a80650736019402a87bd017e1a4c1318623003608f411f839f26f20e5c87f948123161d2437987470e761aecaf6811d036201fc02281bb0116020410c860d01f6193c09a9308836306c40a681551b9506c6774814b1c29015603283970ec206c40ed823b0242035c1dc805529a6149414194ff016e028c32381d300ea11cc14d82bf0ab659c20edc47503b607721a4c0b729950b76156847125510abe1508b3283b706c40328701068a24dc9be8703055a02ec05b811b10ce5684386851926fa028c157808108e6076c9d341dd86aa0fa20d8c47500ca0b7425481dd0476048406b83b900aa0a0c0d882c30dcd077603280d703b90b761bd8bf706c63094152832518a22ed403283611542040c1cf8c670d4e477462f82dd0d76130c1a4856d02390d267748efd0692136404581511b950b765da839f18ce2fdc19282a50d4e477462f875f1542160c081837d02b201940b187d70fba1ffc16e856d18b2169c2788558873f078c032403d807a15ba1bdc36106c653541cf436380ca0d8c1d88bb518a24de41da93f70b4e317c2318aa10b0605641d4875f29420c3c45880cb108205fc0bc84db09ba156c1bd8c5887630d8c1b083a3073f0a641cf8bca86c70d8caeb8c6686c7575c1b1439f94fa2e5c1cec58310d90d869bc80648677482489f80e4857b02840b3424395e60a9457f416989a6590a032c47500ca2d941d8816904862fdc19d80d707723aa401186e70ab6317cb4b854118b20f7c1a2839f110e444c88a82730d6a1c8431d8369046651d46a5424380ca05a461283b118ce0c941528361067505a63b082bd07263f9419d8ea90486156cb4b816907261d8434c870b07c50af603293f7057a31442ca93e306763aa43738563099e0dee37f8676867701941ce42bd96ca2fdc1bd868108c6130c1ea8bb5057a2a8419d81030b064cba1d8c06507610e7e00b86db068a536c09983dd021e352a1ccc4e10ced0d8601195cb18bd09e633b95f2824f022c13c4065824e0a7c534836100ca2d6c4d28b89050b060cb0d803880cb0d84032829f16ea12941db827b81ae0744986962d043e090c88c41698d1a0ce40b4427989a6039a138c4c70ddd05d62f5817482d31c04155813d0509049e0328399053e520c5ba4065853e05a453485830306049c5c483a310da2d4c0328b5b065200e435583db102203f45be88ad0aa24cf45c040658e020e4c236876105563f9413f833907c60ed4ad1827100ca1df2093ca6903061e4caeb81130af62d6c5c08713073e049c13c8b5310ce15045be4169853e0b645c4816916b64f841b080230dce2e04a3a80f10d4a0a842fa843102662b6c5a98b7103a60d14ae84169853e0b645c483a308da0ed40af816927c2500c23184c30d4a47bc13d93528863561441f830a88230da41f8c2af0e410fbe23880e487d32c2414b8bb487bf0a7458443d585262d921e0c7732aed0ede150829f15b50ec64d2839d96ca0a4c5da4375876e58121b0c29f06c10d8e14c8be083c71e4c1cb81e286c30a645a2435585420a64573433b96ca02845504323a10e10d485e420d8efe1aec106431baa8621ba16fd1f923f6496c1b2812f02560b7a187c4630d4a0c6a185c5a308c612fc4b643038b6211da17dce73106a229ca2542e3a63a156c75442cf870a18fa085c3912946042c0fd8170857f) (ReplayFast.packedGroup 6 0x81426280b080d7163c16582d700d64604182851281b30ae40338035002e0ce41dc81f301ae095c06385b508f202043d2834501d203648488e39215210b410980b081b3124414580d9016103a615c806701ae039206dc58f07f6045c36d95990a25031e1f984d308aa115c27c834e8103005c1a283390572019c01a81f300ba11e406b870707721d841c988672b420464245868706c21d0c3a68257082221940f586fb06de01ac03f963b03c203f42cf86e7063e0494a9994eb0102126424a871b016213243ca40b18a8a2c4a040d4eb01d212f424780810b7615e42a2854f1551020642f88610faa1f440ab8e090a8a0aa48658aa8802f0ae4033803503e6017423c80d70e0e0ee42da81b301620754040923303ae005c06380db10a615ec8c3872b0395036e1dc870701ae06cc06d83610051036e9c394db0356072c3c495c2818f0ae403394d906be53bc1cd958706320b9cabb91812a6601d407e8dfb018e0a9c2cf94ab02c61f5442f85bb097a4314ab6408187721c1c06b81b303aa02c40f984790f4a06e40408369055a0a34141818103a6159401481f9013502061dc870701ae06cc0ea81f30102043ca5282e905ce0d7c14182891e2e078a040c0d701024e1c0e64081877248e417382e5059a0904014808101b5075606b82ab06f64edc0e6c1fd005106e6175812106d20d7c0ea40b187721c1c06b81b30ec20e4c43395a10232122c1b0841103720dbc12080290102536c05891548367163c1fd811703660d9c0e6851309c61c820f9c1f3025d078e95a875083ab539419a81e329b907361fd8117287656720cec2b908f2019a06dd4db01621ad2062c3b90506191c3b0839306de0b0c0eb81810d6a156c44396968163075432c8232806b025c15c8067134a0ae4033803506d602c4160827b018a16d415084ce818b16d42a440b185560ee41c880b12472073201ac19d04ce0ae40338035068a1b9c02e825500461b6c8ca8ed7018a03660118ea90dce03647d38df1069d036610982071bd63d5c11393012302134c3ad40c584fe041415340358572019c01a80d7004605a4b4540358572019c0ce8d31006a099c1014035877208ec1c790e729fe083c06c80db032200d4062420f87721802101cf7506220844101820f1f4e3d5c9818dea869f035c1dc821f050618ec2494205840a5542097c0d70772464c097812b069e07f60fc81fc87630a1c141863b023d0e6e1b4835f06690d9e1b4835f2b450d8e2288756866b5974a7242eba56a1d4a0cec2b900ce16d4175818f05560ce49db819d05820cd43d285b32552215c1408374866b0ce415583930dda1a5c8f942c186720aac1dc83872472073419a95a305ca465400382c102f10bae15c8067134a0ae403383b90b6a0bac1a289350f4a0e4c2ca96970d1a035c373805d08221a5a175c2b900ce16d43738ea900ba095401186db0ab646541b183430e921d343d283932d2e4f2417582ad058654cc484854886c7435c3d287012d2e4f2417441b983720f04a7783f086334fb40f583692b450c462a5827e83d707ac9f642f1a8ea20620ebc3690556075a153ca5502b62912146c36909590026270858f0ef2119c004427f964e056c56b425d81ae0ee412bd1fd043e0a0c88a91130c8a047a12ac0d7077208ec1c783cb017e534c29241fd848248aa0f9c4e12b3d078e2f185df0e710726330823483270a4c53341878a962aea0b0c81f0a65048e53f961d14f1030614f8a5880cf048c060816100ce03040918161171e4f3c5378579030a061c5cc815b219e2cdc42e962105c222b43cd8b8d27a62e6a0c3c123018205845c7961d0a962e4a0b0c1871bee05820c3cdf700ba16d45398185030e064c3d2854b176207cc2a28bb2832701745398185030e2edc0c98b3b017e152c5d88707054e0aa20c9c18502b5061e02e8a730af216541cd92d316762ee41c086a50992433c755885f173a1f541e4827e80cf019c5c8416180ce2eba091c123012d04e62308e70824704e40b085b3279e048c3cd95cf0192172c03885450391058609c8123018205840c990d1150606142bc80bf03c62fe41c290cf0a96217c5f987d51142163c3b682f10dca0aa20b0c06717e104e60b083af024604e41c483c7030e0a5c1a38af6830f09b40b093cf26b222dc41b8161024604e41c483af078e0d1c0c38297148d04e609c81a1a79e09b209cc1390526068452d4161824603045fd88af116e20dc45888a104da07f45fc85770cb62d2c8688161150507f609180c104da2fec45788b7106e4f8c0c38a8283932a145788be9030a55520c9c2931695048e0e480c1024648bc1de85b32a8e07f404b828d032604cc1b08319052e0c420fec1230632001415381930a960972091c319024615140fe41238632048c0888005054e095431c81852d9a0954a5581850faa2284aae825718b50c46582853d160d0aa62a2854f07a23112153c5b30ec6018c39283b083270a34038819284bb0a5c58242578a96196c5b041ab8356592a0c9c1a3068a08b42688edb032507f61498b62839303040e48df703f909561498a5e83fb09b402e81f100ba152c2a78a9d03fa2a62122c59724ca0c440b841f38b620d8c3b3846722d5072606081f30af2061404b878d052607220f9cdf7030a0d9a0e4c59507361bc43cf8b6883434d6445b8837030f))))) (q (q (q (ReplayFast.packedGroup 6 0x39c06c8027001209b40598067057215145ee8a8101922f8c13381030b1e1384a7e86e50ced039e23a802681b309c4013c06701ce03a426f88130faa13ac0138009102222b406c40e9804e02cc033805114e5039e01380b300ce00242a28bb917ba2a042bc886d2d1204c42a5872d2be62f5a013c00904da16d435d80270a8a002413680b317ba076c0734027a7c6009a073c0b30012595a059c00901ce019c35d80e9027a02cc089800904da4d6445b8837219e15dc2a785b70366134c16d40b380121aec0738067057204742a280b302061a9c76840b38b424d640c388b5116e0a8c3d888370196132405985ba827b09c4074c00904da039c2d08067027a1514089935901d222dc45c88370f6a137c2648a9f0b7618f42a7811980b62a62074d35911721ed42a584df1539039e07480e700ce04642bb800904da0ae40b9858f0a8a17440c6c3af00122b1425b826709c258841c483c70e9219da0b9c2b9023a05240b940e981ce019c08c8577001203a41d0886d03c103a600485d11549039e074800904da15140ed90d101cd03a62a5800904da43440744149820e040c55f411980ce01440c6811902920024b0e8aca831b052403382b9023a0634081800902e506360a48067057204740048abf020e05ce35d86a91da105261388119801209b40338119027a15140a482531022204c89a87d509d62b1456585b10ec245ac2cf846108ce1384004826d09921aa425984070b9e14c20a4c00900ce0144552413d801209b42da93e3063904660048067023204b427587d51026094cb49412d8012596208cc00904da4f8c004854b191d044e275847d0fa5011605e84d3008903260048203150102ce2aa95da814f056c52d40138a8a079a004c9a500ce025c00980c9001206240c289a50a962a7409681f080130024028c35309d500260898577012e02cc04d80d7014e0dcc009829f023206742a280090b3e1324867914110d219d43da818d00a10026196809709c20022028ca6700a22a4208cc1130a9602cc06b9233024a025c1de80a706e6004c01284c9017e08ec2cf9141050619d40df90ff05760a841ae8a8f0356293a089c0b301ae48cc04b84a500260ae4089858f033a15141cc8ac28227152c55e40b38026025c053854b03aa04b42a28350814f025c00980c9077a029c06b84a5013648cc26484a71546167c0ad854b2282297c54e8675017e0f2c11d819d28de1acc131828300a201d441295eb034e00a40e381490569029e06480130b66025c3b1854b153a15140898a9e80a302cc91980bf03b20fecace804f04c500962a581188027004c0c48097017a004c15c80a70ed215dc2a585b3089e3aa491790d1027a354c8f783a100a2073c01288170cea167c41b85e7093d029e04b844f0026025c15c82d9245e43446a991ef00a215140538d53245e03c42d983bd2a8e4aa48688ea905b2165c05e872500c608fc1d9839f0945029e14f8b8280270ae404b80bd0b2e08642d7872500260b64754922f2552018c8688d53025608fc8b983b30946065492a40138e4a16bc3b184e122d614c423384690caa004c05386452c8a05ca10cc097019216d422784ce821b134c10c4045891211a4ac883f3021a011420780a6801316bc3b1916b001243148a280fd0dca12aa064c9a50191079e06a815b16a10326176806703ce4f3c2a2827f0f36032453d9621032509fe13f84eb0faa217c0c2889a84ff15140f393cf04fe0324561427f8af206142e84271a79e025a133c3af25e109961d685cb26820f3c1af833d0c09095e12b847a84c31054984807302f1095e0818107153909569238415048b01cc07241df89120fcc23381df218906660cc8a6c8483081c75485650ab61b9c04d846526d604a40ec835f03f20fec090911f094508f605f8693072e43fa109c4d3061908469f18096841f16cc1ba4207934a0816170862a8407019c5eb95b517c507f62dc8fb283e71aec3d58bb883d717645dc83a51851078e2c8850f0a06142a0f0c2090591075e32886d483ab0a6453c40fb8dea03ea0e9c5a304e107362be939e83570cfc0d54039830600e20e5c38b048906e60338b96816702cc11e41b58572019a061c5a7018506ceb0e8aac83570eec393951083332a2c0cc8a56833b06740da94c2833b06d47294123824629ca0c7c24f1df506063ea849c82af2d841498bb082330a7c53240db81b62ee208bca9f021f0a7c53340e985262dfa073c2931709036e1498b6881b34d6413040c18532030206ac0d5012d022605c84d30112039a06ac0170572019c0ce8ea90ab6158c011805d0312555c78a854f07e601f2068c65b18c100d604d8034818f196c55140c5874e0c3a037c06f2b1502c62a28504815b134c2eb409b8482034423480ad013500d6269804501da03bc06a81f8802f0ae40338035002e02c400283b9047616d406b826507960a0c323954f031e0ee41c7823b29a6544c23c8707018a201a058c2b900ce095400b408187460d5200bc0970572019c4d2801680d70a4470486091a99005e00b834506720ae4033803503e6035c1dc8257018e01ac1a786411be2198c0c085630b9901ae15c8067006a005c19c83b903e6035c12b80c7068a01ac11386e680d70ae40338035002e0ce41dc81f301ae095c06385b508f202043d2870701b60d1406c84bd00d6) (ReplayFast.packedGroup 6 0x2edc1d4830f01964a0c16f40d9800a4ccc63240d5800a31945b3829326662eda068c00518ca03442d4830118a6001463284d7221a00140688c6509ae483c2618c690d4a15742d4933327ee2edc0b086bb184e408413780c481a300146308c65064e31a400285a50ebe319426b85ad01a2474c999892124062a8c2b88bb718a6316c0ac83a90d4e13749f3878481a300148fa8c64819331242a68c5a818f162c3ce85c081731d943b3807e81670eec97740b186b6460a053c4fb049e094472d40978c320cca040c299037101f60028b5b0e2e2e02039c00517022d14a8c8b8880cf4eec177405b800a2d4c5c393b316f901460028bf718ca30941bf82a5058d011600295f6804f001457f8b3306362c72012d5430ed9004e14f8b38801319fc33e8b5e800b004c0c48005030a004a002c005004e011404b80250ed2002401182050a8a2b14533865b0a96227c55d88ad048218ca012c067004a151400483af06fe09b40288a7b09924fdc2d882a304ce152c53895470196033c095813514f20e9c16a84cb03f2163c1fd813880a300942a2837f001209b40da857726b222c445093b30eda1dbc372867500b6064c13380510cb6299202dc0bf2d52487c1a3928b2a125ae414b8a4e804b002413681b5150215140128a970a362afc2c7818c80a3163c1cc4045804e0114539802303e101160028769004e004c06a8a83094e002455285a1012e15dca5088b11142031c9d9876d14be2a7437280bf07a2153c03e402784e2002413690d1004e00143b4802301ae15146318b6301a2227c45693d302da308a013c271004e002404b80050ed216d43d2804503e6134c1ab404580121aec2da87690f4a1abc0fe80670752025c35785ff116222849d980090d7616d43b487a521a242cc0ab81c50a8a04c2013c09721a2002406d401780e601dc9334005802e002401380051546025c06a8a89008a026c10286e701ae008c5358ac30bea2a54232812903b207e40728087053a2952022c4c901aa2a2404b85a114fe0ea445788b3116a200c3d8854515864fdc2d882a304ce2a54065812505f2576c44c871308c2101c2a583ab22d62af2002c017004e00149e6801700121aec0da80450a96048a022c0130d4e58743cf811d028e3c2a002c017000a009e00481a10422168400485b50f4a025ca41805d21a20dc45fc8b670d4a009c61385f5054a31840118bb70d7636bc40640278b6a4fdc0af84ce802f002400b800904222a9406a800904220ebc1c680970b2a2a2c460961d0f3e1fc408e814927a20664771402580124fdc562401798d209c45654013802e00240138045040a008c02d80250025011605385a1008a016c1c280270a8a020475b8051008a15e40128be509921e9a040c0450af2009404040a7804a009c00480230a8a305202dc0270046009402d85451825016e01393cd00b601142bc8025004e029c75b84c90d4a08247558be4814f016c0228579004a1514040c20917e9016e01380450af2025c0128009183608f45aa8381219e217c3ea955d18220a7cb0e8bfa80a319ec3658080808b011401280511512009c004805b15063aa405385670dce0f4c315405b808a009402882bf001208245454051804a01140138051279a2a0a028c025008a009c04b823d053e296a012c051004a153c2a5805b06fe15dc04b8045004e032405885a1016613240ad82092282298405c8a98816315dc04b8045001202c455740c980b60dfc2bb8097008a009c06485a10992056c104914114ca2a7405cc67501b102ce1bf8577012e02c626983e10625016e04b8045004e15142a5854f15862af455684d307e6016c0ef80b9025d016e2069668804b02c402d80b30b26016c0598545004e025c1b985950b42011419680252a1a1bfc350867301ce138433b862c8167009c04b823d0166016c2d08045000a15e41be8545021a043c0748550821f15e404b8c230a9e31145b1832b09a60c34583410d8af2011412b81630fa622b42a593d3184100162a28004816704342bc805b0b4202ca086c045004e15140028eb7008a025c013823d021d00160028a9e804b009c04b823d008a00942da84cf000b00142a5854f02322a7202dc05100b503a607e818102c5016e02280092cb209b42a2854f158a016c55740e7812e009c11e8045022d036605f91268193011409640b1871a4f2c013404581920114004826d017a09c4013809b0162005c2da821102be1e94a41844b01b24e1c194833115d503260588017004e15142a580231819011613880b1002e0024136804504e202c400b854b17e501162a2854f17ea01145f740b1804e002413680c9077e0cb405885b504221e9406cc0bd0136057ca418d531eea112c9c394128163032406c8027004602c206cd61b09bd02c600480b0819309c4073837f01b21da42d0800904da153c05e8113019204340ad8b5c8193002413680bd004e0324074411381ce0dfc06c85a102260452098c0d116c5044e33a80e70a96002413680270cfe02f45b080e9872a43fa073c545001209b401393e30046318206cc27101b21324013800901ce008c63140e7801209b42ce87e521a22da206cc00904da09c405e912118d1032633a8114804f03242d08067004e15e4059c18109d5009e06480e701b2009c05984c914fe1a940ad85771d5629641708a708193)) (q (ReplayFast.packedGroup 6 0x43c3fe88a110b2512c07386752d52065c6fb82c50219036614f81f0818f031c06ac29903e1031e170829301cd03161498d0301cd0306490803700ce030405793591162228414980c527062d72062cc4918820bbc54c40c18532312a057c299006d019e36082ff0e6a00dc3d185cb052e0a4c569854d15ad00de00987350026009c9998067015e13dcb108037018229e45e38b410b0a0e142618463014211fc41c87dd02ce040c9a58b928183004c38280af09ee588434d933300ce00dc1068013015e588427b8067004e4ccc2a0934b018203144698a7b16864cd45ca40c595022d2499a8b9a81832f3c4698bc8815f1e8c009406780261c14013933317aa29fc2bf81050f464ccc0098705004e29fc27b9621179a2d1c261846307020284340932e802702bc009933301822f5c0338bd1176216b4a5d88b11142151c5de84d71242031c5e394bd17a903062d680c109aa480a060c0c5018202bc033933301aa2f742a38bc481ab030499994bb116222842d680d50a8e2eec06d94bd178503565e480db297a2f6a062c0c100ce4ccc5d98547175902be47280ae818316b40a140b58f324cc2057c06700264ccc5e885470189019e469801327ee4ccc2d6806717622e745dc9211038a13545398baf27a622c445082ef01b60322033c01326664fdcb44892100ce2e8c5d58ba1242213840e2830f09ae036405a80cb073a2ea48fd80d51719019e490933327ee5a24194806709ae02bc5eb8bcf0b0e13840e28a81030600e414f839d0b06204c5a48b9b059e0e3c06a8be2815f4ccc1948067050a02bc53c829f27062d02057c921266616b40e280af01b629fa033d21123ea2f5c53c86a50b4e0ddc0c1950c8027004c03380f70a82041c442933327ee5a24060832907b62a0453f8447015d0306b4480c114e1004e033854101ee041c9fb933327060444099801302d6146c14d416b853e2d1a099c58d0dc1041e9998bdd020e29ec9c1829f1685041e4a3851c81ef1504999832711a615345df4067a666019c9fb813280cf4ccc03385c909ae15345d640678f32041c07b933303d6019c099c5411765019e9998921175e2ee4064811100ce29ca083c52b01ef4ccc5c78107173a0c9407b81cd019103de2a088851765031699985ad0f320c9c9988bbc818314741ed87d3065222b4a5d8baa815f52ec45888a1015e02d6a5d88b1114252f445c87b505324fdc9998039174102bea5e9333053229dc9c1829f167d02a60c485ad0152297c17e8a6b015e4cec3d18a650b8a150428d855d14ce502c52e40af816a297c0c48a5b0a5629ac05788b1114252f45318921031102be05794bb14d902d652d934f031102be0c480af11a61cd4533854114c902be52f80a983124ccc060403b804e056a01bc67f0cfa2cfa013c03b004e0ebc2d8817d0256551c151838b08e207ec054803702e100ee47d80b507160ebc01385b102fa02bc0b8856102d604ac15180cb039614249fb81ff0046044423889c703ca013c3888521056e13d400280c51c0237d40a8803a818b05840ab80c5032902d61d780270b6205f409582a3015211c2030c2910516146c0dc40378aba585475d802703960ebc2d8817d083214249fb81ff07160afc34d834706861d34b18803700c206840ca818d0a36057a054c0430082494a042c29d0341009e0e08027010a499a013c34d279e07fc00d80852ade4aa42ad926501e251d409980751d7658541a3874d06860cec15f869b00c206340d58027033102169e78085015202d41a681ff01ae034c06f81f501ba11c475d961501ee091c2f084050e9a4fd40d882110a820942042c3af071605ac0b8855b2ade02140be40f7875e0e2c16a956f02fa03dc00a836f0ac2499216ac3af0716156c2b3915f24c90b16152810305890b2e0c9829f03310b2614c8138858f1cc48cd42c389fe1c7c36586d3216d0b0633e813c800b0014af64243800a090a0eec00503b90abe00282ae8037001400d42bf800a321a15cc0052bc90ab600294d48553001489d42a7800a2d12148c00517bd0a360028ac6851700145d3427f800a2a4a138c00517d509be0028c3284db00146164267800a309212bc0051875094e0028c3c84a30014637423f800a316211ec00517a508660028b80842300146384209800a2b02101c00518bd07f60028c6483e7001462841f1800a311a0f3c00516a5078e0028c0883c300145fb41df800a305a0edc005183107560028b5a839f00145c341b5800a2dd20d9c00516c906ae0028b2a83430014579419d800a2b9a0ccc00515b506560028afe83270014584418d800a2cc20c4c00514d1061e0028aa0830b00145644181800a2aaa0b9c0051569058e0028a8682c30014599415f800a2c920adc00514a5055e0028b1c8293001458a413d800a2f2a09cc00514f904d60028bd8826300145da412f800a31da096c00518cd048e0028c88823300146494117800a2f8208ac0051711044e0028c78821f0014635410d800a3002074c0051781039e0028b7081b71e7499840d9800a03645468a930b524cea06cc00515264ccc14c8a7081ab1c340f140d181ae110a064c0c9000a31942d693ad18a64ccc5db80d518c2034462485870d520c2c3d888b52a324f1463440d581aa032606880c881ab001463285a90b0e4f6427093ad18a61e6463480d501b2) (q (ReplayFast.packedGroup 6 0xa4414981ce804b00b401383af00de02bc00b80d7040a008c3738049098e010436d804500d202341a383c706be4cfc1419113222a09cc01f807f004a07a4127818f209a05147cb4025805a005c10280230082011406b83af0dce01a436d808d00360d1c1e3835f050600fc27c933f222a444c13992b506e2009c0718025005d01fe0f38115043217d40ea40258eaa1b9403081150152073c8ac8219004a0752030c153014d011600b806f005a035c07684d901ca124401186e7004e01241d78261015e09940308045078d01863a6806a808b0f1427340418dce035c2328129008203b406d80e48083119475485650ab6035c1d7936b04f60d7c046933f050601040239113222a09cc07584a309b100be017874500fa045200bc0af00de00b4022801700fe006c35d8005004e0184062829303ce045405481cf22b20dfc08185a726b2131c45888b50faa22843d881670ede12e404e86750196039407382a3248d03160028027075e006c08b8291054e04e40dc84c70b4e0e0c42c829d0b0a040c44f88a9033a22b489a87b3068e4f4c88484b30972059c1e3828b0e26118c065809d06ba0d7c2328317025204f4072922b010e00a2030c0170036011435d8005005a009c1d7806f015e0e2417083c7063e0d1c3a48743017a045c0dc828b00c2067426385f5047a194c09a84e12be619dc67690a480ff006c01383af080e01fc1c482e1078e0c7c1a387490e8602f40308409047a04d4060c4e123bd02f614b815b0342090c0b08195031a0e149c795cb0b4e58d40af81ab02ae163c270827880ff101c0028027003601fc14981e7022a169c9ac84091162086445093f70b62016c0ea84e1064a0a94118407f8852030200bc01b008a1aec002802d004e0ebc05786510e9a0f1c1c480c1002e02f403f80c4817b3e34052c1532085005e00b916080ff006c02286590cbe02bc0168027000a194403783af0e9a0f1c1c480c106e20d743a087470002029405e807e81830a441538139098e19fc10d8858817b0a4c08a81cf0b4e4d64b1a8409116206d410c88a108ce16c48b5805a814b570c37182b5023a158c0bf8471010e139a022c02d2c42172c06c402d80de006c05787a5005a001435d80f7020e077486884c72166011433a848f01220294a2588a71102075c19140a582720a640c3409183fa0a641484045864202fc868801b0f4a02bc86080b12d521b3c0d390bd1e2e0894815905f02ee1964864807f05e65804138825704ce094c32b827e805b006c3d2806f015e09ac1dc80d7023e1a848899115017a030411d82830e42454401684d9098e424475e90b10d9e42a499480d1008a05cc33e828c808b1e9404881fd0232042c0228377095e5432048c4d9098e42c4090867d03e500b612480af08da02fcb54803f1e2e043c75f90971cf238fc02f8091005a044c052412189b2131c858867d03c6195c09140c180de006c3d280bd023e052400d81432226447406b87a50dce0124097815d0cfe3c2414f810303c102f606b83b9003602bc01182e302da05e40608d53017a182a08fc01b0f4a01bc05783cb0242087c060835f22a2520c10f83cb00361e94099909f0292047c75b81d10596102415082028293061c14f80a8823f050c3d2812f02ba0a7c33f811f0da605220aec1e70cae06ca0a4d0b328964304453848f1102421c21186d480df01bc3508005079611e4099414383fa0a7c0e741338d4a04be08a829f025901be6fb801b015e1e9403786bb020e04bc07b410b83fa060c14640f781ee042a097c05d0d76006c3d281dd034604bc7d9410789b2041a097c01b01ee042c08681fd030e04b40988585070a4d642d39635116207cc45093812d51043614c81830271042e1538299036503de149829f026101be00d87a5015e043406b828722a2427c1dc82891d521b9c011855b00de042c07b80ed01ca391c26c8491084a421a07bd151007e03dc0e8821d05e103de0469271008203da08fc1fd030e04b413383850cfe131c1d382150da9044e95b87c0821f1b3c84e86cf085a3912086d1152226035c1dc8001021a08ec87390e90e425224302410d8dce3aa496e85650ab6444c00d87a5015e44740868069021e4ca404680470082128c26c84c71471043e01191152226035c1dc801b0f4a043c0898283261a08741b14113823e190c1a28756821f08841d8410d8dce3aa496e80d700361e9405780ed01ca13642488274820f131c85940f79f66427c7858e7f02ba102410440e98da242ca073d0990d9e425206dc1f909b1036606282a701ab0a740ce40c5852e0a4c0cc40c1857e1a6c26c84c7216102d62ae91d2815f031403380af018216b405a88d31886150462240af815e0312060c0c510ee0302063c5a30e5d031600d812f018a03a41dc80d7018e039c11d8283037e081c0f882e3030203540899233024a036413684430542052206cc18300720aec4098fe30219035611d8001003604bc06a826d0072060c32b88132a0604340b2935a81ab006c09790e90566043432b8180818f0314074801b025e0e0c063826d1d6e084414f81f1004e26940c093110b0a216408688a90a82040c3d9825102ce0284120810e818f036406280e9003604bc01389a503024f5c08940c5818a060401380d4818b006c063826d025e0e1406a80c50226169c9ac96351162) (ReplayFast.packedGroup 6 0x19f400d802704ce0c9402886e9047e56ac0c382c50ffe22941774027800e000c00b81f32bea227c89a800325524fdc06580c70405005e05f800b000607740208017004e530c38e87230bca00ea013c0bf0b660ef43b180270006002c0ee804103e204c4354803101a6033c065800721a2061c1c285850bd6495c01c86b9038e18ec01d86750ede227c89a81d30406044c181404189a614d201dc0bf245e0ef4001800b03ba009c09886a90062033c065800721a2061c1c296a919ae57ac0cb81e10606076410182670a820b1411f87fb042644d40e981f0807319bc33495eb00520c0c87882030b1e0112013d0d100160434013403181d64aa42698024804f434400582c921a2002c00380270072010400180308073001c00580bf005a19d4001803599ae0772016c58506f21dbc64a802d115603f43da829900720a84145819d066e31f2013c0bf0016000c013402d992a040c040402789a603bc04581dc8017001c013800b134a035c012802d022a52ec45888a1297a06d41508169033100b64d28025004e000c1dc80d7000e0f2c171823b0d42444c88a88f304e6191c50b802d088643a401a82af0cae0a840d040358542056a016c379005a061413f94bb0b4e0ca445882a12a1a228406294bd02d205ca016c23b0b0a00b412986572976060c13888b101fe4d6a016c2b9005a02740c18496805b149c13140278016000c4d283b901ae001c09681b305c608ec0c3802704ce00949e988b111420bbc0f980bf015a049c9f640278006002c0d980d70886064c75b820307960ee411d88f30c8e001c17181870b0a006c4d287a5004a444c88a9155017243a40f0832f0a82040c11f802703e619f403f905d1e1202741118262804f02fc26981ba8017000c4d280d7000e008c3738025053e04b4101800b04ce0bdc0c3803503e6026c04481d88017001c001831b27a617d40f988b103c2228402e8859030d001e00389a50006006c0fe8119297622e43da802d000e0a7c15081cf031a0b8c28b828d0216002c12b400780360244001c0d5004a00ec04580030036001c12b8119075e39b40ef82a5004e0a341be85a702b20d1c33091070392073c86f880d0522008c12e845a8077035400d800302321d7c0038257074e009c1468159075e39b40ef82a506fa4f4c4588359046e063430282970521001e00d80d500060b840e78025000e145c1498290800f006c00182e1039e0a740c6400381aa00ec0018007075e39b4042403b81aa000c0038025004e0a4c09c8517053a00ea001c0d5017a0354013802308f2000c0c28163041217d413f400381aa11e406b8023000e009442c8003113e076c9ea82708007092442c889f115a00d402493d30246134c0b480ed036e000c0b0404984de05a414e8194806b1614050807e800f035401383af000e39b401a80bd040a3aa401186e7022a0754054821903ce166c09286a500fa0a940ac838505a2476c11b81bf11e500d600d83af01aa39b4012802705c20a9c05481e701ae1b9c0248129067a145c01a810303320afc34d832f1dcd001e06a8025004e0ebc00d826b017a4fdc17080730152456407488b1070a0afc45084d30eda1b9419e831300b60e1c1a082ab274a568c17294e50236001c2f084fc81d301ccb6880a881ab03a406a4113834a0fda06ac1130f36588406a819882270a5c4d280d51a060a9a06ac9a505260354074c79b0b9502f61d7875d022e05641c280bd10b2227c456811326b208e41298297267205841a081da817b045c1c283af017a0a9c14581131cda22c40dc87fd11420b14177944b032e04f433a96a8817b1da40748027075e047c05e8114823f045c1c28025075e169c9ac963511622284a258675023e0d041a3866101160f1c11a82330712437c40f81b509a6116208fc025075e0a5c0cc8157017e5aa42698e6d0d61045e3b480e9004e0ebc09c8293015202f61c48e6d078e0c7c3a48743068e02f2074c0272c4203a40548293027103a6b1086bb000a00941c28117022a0a9c2d393592c6a22c40da88a109a603a4a25411790b2227c456829302270a2c9e98116810b216445487b3113e22b401283af0b0a0e1419e936b023e0d749ac91090e260c5c09481130372145c0424113853a048428b808b0226040c0b34121833a00d408182bd02ad047e0128293022e145c14e81608227027405080ef09a604f2087d04f021e415c3669054821f413c08786c720a5043e361904e820f3c8c09f8e0e8107020c21e843b084e38aa041c083087e10ac84440fb9f42379c8758f8c81b7379c09f8f1081b31b5c1eb40d18f221d0c3c740ab8dea02aa062c1930306056a055c0fb029604dc6e6407f8cfa0bea037d2571fd5015635286a91771010614c82ad027219240dc403180820094a54874d077a16cca9f8727041e040402a8f1700de035c01892330cc604a403f82cb05420a740d9407f81461dc2037cedb01ee1e04131835d015602dc1a54055862a09a41ae82b111e603dc05185fa80830094020833f134a0772020c0250b6602bc7548040808b150411f40418e4e1d54080820f1fda0ef42d9876302ea07740208087008a0764af38028808b033c954404180d608d41198621259201540e3403f81c24aa2017c04f089900b6012802f077e0aa4016402f804a4aa400d80d7012100b600d89a52c42)))) (q (q (ReplayFast.packedGroup 6 0x55439892770826456c020807700fd019e03e8731052a019a058c35b0161019e0be806702e105f6084918c80cf01f434d8613058e019c2008105820a048a0bccf4d07fa015c1ff85df28da0142082c74d02a6007202fc05f020905de08080af1c5d039e07386c90d8a424a0b9c0bb0d9242020b8c17300f205c20b9c1730136014c832417382e641c20bad0310176412a0b9c091211105c604e80bb20c501060a08040802b08cc00a8234808304fc02041278e9a04d207fc0ff0d9e1b1484a80a11c79007600e809b024d007681880912079001600e8004816702cc002416fa56600120b6d1530009033e0678004818b0314002405980b20012040c081000900d601a800482d74cb40024169a21a00120b3c8e5000905962018004816b02d40024163924200120b0c6c10009057e318800482bb4c2c002415ba3f200120acd3370009055e9ec800482ab4e0c002414fa4b600120a5d103000905268fa8004828b47ec0024143a3a600120a0c5a9000904fe2c38004827b16ac00241398b5a001209bc799000904d62e480048267171400241318b7e0012097c5bd000904b62c6800482571624002412780a640ba092c1212335048e0918f8701223de2091c09b00a63dda090c0830e6101ce3358072819b4f1400240c381860332024c45b0091035606a80c31355047e3228119a2b601b412240d98316183c06c90c2822f3a141174111acb604260238108819b37340a080d4809f08ac119804f27c9030e0a8807b02aa035205fc089015e41fa04fd1130585017e05c809b00a63862018c38525ea229c4408835113e44d4456867d0eba160c0ac846309861a942d380312212030c9ac872f2722213c36a84b3013e024c291805f019a20b405f4109809a03ba022cad5008a2b5a00ec63b0039029e08884530c760014053801d8cc64ca48c481090039029e088811708a618ec04b82f501c6038411480a7021f054c087411788a618ec11084f90cc6444c08ac3eb0009044e26a800482230bd406880f789ae0012068c0f701a20274833410f9efa02447c5410d8d8a427c0489086814f402c82090351fa63abc0538e6281d303a405780a11eed042e08580a1015e41ba085ce330122389a083c1071c4602447184107814202bc8354105820a386c0509062820b02bc0488e28816716fc20f401d803a02cc92b4013877e0a6400941038092463407f4101a0d2028471040ff81fe02740448e2c81ff38ec050909281fb03f470f80bb1c7503f6057808920f5037606e8e2d0122387a06ec0af0142419a068c0f720f500b601680a880130024064408581ba0212067c0cf0b7e034c06840f78176024484940f386b64942075ce3f0176389a074cde10122377a06dc095090e11aa068c0d11ef5035e923852f01d903566ee813f1e1902c61b295c10161034e05d80791ef103460298f94819f3e1405d8fa6818f3a340488e8a818b161caff40358abe00d205fc41d081502be21b80ae817b10e405740bb886a02ba05cc43d015d02b62a380ae815710b405740a1885602ba04ec429015d026e21380ae813310940574093884602ba048c421015d022621f80ae80f310ec0574071871e17ca01ec36d007901ae03880da80cf02dc100401380260012030c067000900de01b8004803714ac00d40598b1a440c02190e080a710bc057404b80c2041a00ac01522a21104326814f01d900560299151088219340a780890096024400a404b8112014c8a884410096085c312864d029e016403c828104fa09dc16681bd032203cc12c810f00d6018203cc64d00f2014c8a191510882012c10b814f103e024401482b12a49024604980ee8113012c10b864d029e139a042c20b09cd020e43b801a810345f4a99407fab4e02aa03ec79d003501ce1e6846b01320392038c1510276375200cc01100320232037c29900a901ae36886cb02823cfa030c15500c1018e0d8845f015d01860a08dd280bb15a427487590051016e0818105169d014622e8083015d012603580ae808b0f94057404189c24a0a01ac5650b89008e01a8df10046011422e852d00820c1c03a8ea9229901160118df1015e45440414041806a193432585b10a6215742d8803b8b860012011c0350046105a01ad1fd1be200ec22e8035015d00ee20b8039a666001201acdf1060e1074041821d044d00be0308744805b1a040f74027823a139a012c58b0035000e3d18002802f005c56e8b1e802f19fc33e8ad48017002c790813f1c19002e0a081551ba10016001800b000a03da003c38f069206b4147825e800b001c00586bb0006002c003801b0f4a0094002951703ba022c0a88e46800f005c00d8763077a00d4003922f02de0e5405d802f0256044438882b700c5001e003800b002e00b40134035804e005c0058007006a00b4080922f0a7e0e5405d81290bf900b61648183005a0a64160402f805e14fa01ac017003600d41074027802e002c0038003003607cc33e80270e6200e491e820e80730ef400d82670072096430f8feb29861c4c392820302de061ca25889f100200ec0d682dc807704c40d781e0807301c42d983bd03ba00e406884d1045900e600d806e806b1cc4005923c804f000c01380bb030e027400b81f3000e00c62c0807e804f000c00580350006002c09886a9000e000c0f0837f04c6065c00b81f30b02) (ReplayFast.packedGroup 6 0x44c07b800724fa011ca108401000201bc00b400180060014089800724fa508407b812f000200240068153028e04ec00880e7013a3bfc79d800f20a500460048005000e5084089927d01ce000c0028113000e49f4a10800901ee003409d8153000204bc04e86c500ea415479e800f8a0e1ea4015400d81ce027488b4009800e03dc0898005008e10040378002800f001408980f70012001c02d8009000a1d3409780e1000601340ad803f076a00dc3a084f90d3a03040a981470c221aa4774400981ee0024039800302ae001400686130021003607b8009001a0014070800f01261b24843400f80ae42f2006d0970d92427a004c0090006001408980a70242059c8aa4009800a00fc33a80f700e50016026811301ee03940028009001a042c0038070801b000c026811301ee008412a85e90bf20172004c00501ee00242ef86170c3a008407f4009800a000c08980f700ca1004007800d0012067c9f7801a802f005c00c8044803700d4b39874701fd002608980f700ca000c273805d0836002409f81390e9a04ca004c113000a000c09f80f7027204cc0038041004d001600181670131000e07b802f006600140268113001204b40a5815d02da58447ec800301c2088402c80f301ea057c0334003806601a4026816d0296055407b802f000a000c08983fd01ca006c024804e80373a6c14081150d75002607b802f006600140018061009a00f408e95a719ae006c7f68033007e03dc019800300c2044c1fe80dd01ee00bc019800502d6044c00183fd001200b40c180e8807b00cc03480f7005e000c08983fd007a139c024c74d021500f601f8033805e03dc089803d024a000c1fe80070242008408582290442025c070807b009a05ac328803300fe01dc0a980c71cae3d4c7b18ce51efd00f6017803d009200bc32880f70226000c1fe807100f61d3403e807f0d8a3e2c0a9904080ff029407d407d80fa054c08786c501223dfa03ec0770d8a024481a4077812240da024c04901ee044c00183fd00e7043484e809121090126017803d809a43ac84180e4805f012401e802f01ee044c00183fd009a01a400b812f0262000401082550bd214e403980592aea01d43628f9f028e3bfa03acfa1028e3c02039c0fd0d8a41f40578e3c809300f407b811300060ff4024805b807e01d201ec1130242008407b811300060ff40308007005e00f485e402f81ee044c00183fd00b6001c090806100421b2401740618226020c7f5405b81ee016c36780a701f9016e36780f702e5011636490c0802f006485d400380e6444c00180170032177c07b8045217a42ec1258021007b00f484b80e100af12c475f40458d9201cc8898003002e00642ef80f72182092c010802fa10e024c84f40198d9e1b1485e40178006013430986150ee2197c0b7801900c2005a00cc0610c26000c07b865f009a1dc430c861702263ffc8428e7d049a0114150965f16bd000e03991130bbe013408980f7000e008402b80750c321dc432f874d00fa000c00b80dd0032016401795750152565402d8ef501223bc200bc11300120a8400b407581a21b1436780e7012241f2039c07302c9015e7a6805701fd01ce01c925680df059c889403f807200fc35d4069809a03dc08f4021809a03dc08c4011827e04e408980f701c205ec015808100221004010404d81ee038c0268069028204bc0379695021501be034812f00dd01a60348131027e04b402680e301ee01cc0859161236a01fa039c13100df013407180f7017e03aa034c06f00d100f601e909720de02f4719406f82264b5c0718073009a03dc037807181ba1b14044406f806a036c2f4811325ae038c0398095009a03dc0cf841300ee4fc43a080fd01c6021a034c0e301ee01a403a81330e9a01bc8da807080df038c03780cd009a03dc06e86c501ee038c0268089013300e435d408982ee0244080407580d201d402680e301ee0564074874d236a030a03ac069009a038c07b969501d101a60378069009a038c07b80fd009201d49849169010f1b140354075809a038c02480df0a52053a038c15301a900f601e80930156389a037c0f70226001c099406981ee019e0598132809b4b0407b811300ce013407181030d9e038c07b81132582019c96f85150bc2036c0348de5195a051c6e481390a0d01a605081511f11019e28a85e101b64b7c20d805d8282055c27080b280831a8407f403d9c7e026483f40338072214c0378036805751d402183b502520c2200fc6cb20f9001e03e813729c205f4003801f0e9a012498980370d52009e0138fa10112379a013c1471e0202246e5401f80fa17c4033812f000e01cc05980ad003e009c276817d0d36139c28082d301d201243098741058e1a54332802b0066096c1f7402b83da041c115807501460394238802b02a6054401e8e0c804f019c00380ad003e01f40be869b008258f4024874d0e8e009c163403d814202447128ded1c1618d406c402789ce055408d8027016e06a4038400780ce02b400f807d025e1a6c0aa80e301c201a404080412aea00f402e8087000e02c40bf403d80ce0384071807d026204bc34d80b3007a19ac34a81450ded007e097801f01f24fbc05940ad80ce04bc05680e102f502b603e813729c2060409b806b015a00e40e1418180fa05f402085372c7a1d04024417d8d36)) (q (ReplayFast.packedGroup 4 0x26000806302e201b4001812d027e033c0a9814702ea002408e834524e1001e065800101da0044003801700020034776814d001d00360088007002e024400c8147029a00040068f6c803300048758ef2802f001c00880010012051c00b80011ef1005e0008011000e00240a380bb1f29001e00880070002010c00b817100da02340f680191cba03c4014808f003602ec85386371125006e021800102e201b40788029011e02340f6800720e218bc44940198002004400b80191e5a41c409d80d280330004008801701763cdc09d8f94802f00048758019002e3cb40488f32802f000400d40118002014c04d8011002e43ac00c8f2b0037066c114801d02a6048a00cc0010276048a00bc011008601e4029800102e23dec001813b025a04fc8ca8f2e802301e402980111dde051c7bd40118022014c0a9814d1d910046029800f801a3b940a38f68801b0004093400781960004003800d001e014c03c809b202643ac807400f8002003480880bb012240748759016801b003480880af1bfd003602980b91bf9001e0008005000e45440b840099dda02ec77c4007800247fc0fb4005800203b2001c0010076050406b4001800604fc026811301ee001407080010042095499285df0282138490d850d018a100407886ad0b8e56ba000c0050006) (q (ReplayFast.packedGroup 3 0x1c01c800300020024012816102d2002c01b801301920154002829714922c340188b02800b000c000808b000a19840358023068a045c161400b800205a404c40098002050a003c00102910016001808b0cc20004031801500a1000e000800502c605e409f803b027a000c30380470802027c002800302c649f2001c00101da0014000810901de001c001805124da044405a81350e9a1d1c93d820b0016026c0254007827e04ac96f4005800204d4004874d001a0004003800501de021402540078012001c00080530172003402f90af1b7100360008135001204148758009800e00040b8800900a601e475a92ed003d) (ReplayFast.packedGroup 0 0x2c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35033 : (runProg 6 (evenMask 217) (s35033,get4 s35033 0) p35033).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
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
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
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
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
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
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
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
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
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
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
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
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h39 h44 h56 h64 h72 h79 h80 h103 h108 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s35033 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,(R Z7563 u64 64),(R u1 Z3 1)⟩,⟨Z999,Z4614,Z999,Z999⟩,⟨Z1761,Z5612,Z1761,Z1761⟩,⟨(R u49 Z2524 49),Z6812,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u72 Z173 72),Z3829,Z7759,(R u72 Z173 72)⟩,⟨Z1193,Z5114,Z1193,Z1193⟩,⟨Z1949,Z5801,Z1949,Z1949⟩,⟨(R u56 Z2750 56),(R Z7035 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u12 Z470 12),Z4260,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1388,Z5363,Z1388,Z1388⟩,⟨Z2171,Z6256,Z2171,Z2171⟩,⟨(R u124 Z2985 124),Z7279,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4430,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u29 Z1508 29),Z5494,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2337 45),Z6584,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3232 u64 64),(R Z7450 u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3635,Z7608,(R u65 Z29 65)⟩,⟨Z1025,Z4671,Z1025,Z1025⟩,⟨(R u44 Z1820 44),Z5656,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2556 113),Z6844,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z267,Z3874,(R Z7795 u64 64),Z267⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5143,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z1974,Z5976,Z1974,Z1974⟩,⟨Z2787,Z7089,Z2787,Z2787⟩⟩,⟨⟨Z510,Z4296,Z510,Z510⟩,⟨Z1414,Z5389,Z1414,Z1414⟩,⟨(R u44 Z2199 44),(R Z6332 u80 80),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 Z3029 124),Z7344,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z908,Z4487,Z908,Z908⟩,⟨(R u29 Z1555 29),Z5523,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2385 45),(R Z6672 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3306,(R Z7475 u80 80),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3697,Z7700,(R u65 Z62 65)⟩,⟨(R u93 Z1082 93),Z4731,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1845,Z5708,Z1845,Z1845⟩,⟨(R u113 Z2605 113),Z6874,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z290,Z4132,(R Z7845 u64 64),Z290⟩,⟨Z1323,Z5178,Z1323,Z1323⟩,⟨(R u39 Z2032 39),Z6064,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u56 Z2841 56),Z7165,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),Z4347,(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨Z1450,Z5424,Z1450,Z1450⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6392,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨(R u124 Z3083 124),Z7390,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z941,Z4532,Z941,Z941⟩,⟨(R u24 Z1623 24),Z5546,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R Z2482 u108 108),Z6751,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3372,Z7495,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3760,(R Z7731 u64 64),(R u1 Z102 1)⟩,⟨(R Z1143 u88 88),Z5092,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1871,Z5741,Z1871,Z1871⟩,⟨(R u124 Z2674 124),(R Z6958 u64 64),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u72 Z386 72),Z4164,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1353,Z5328,Z1353,Z1353⟩,⟨(R u109 Z2110 109),(R Z6168 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2934 113),Z7210,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z689,Z4387,Z689,Z689⟩,⟨(R u93 Z1488 93),Z5457,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2316 109),Z6512,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7418 u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z981,Z4568,Z981,Z981⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5580,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2507 113),(R Z6784 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3489,Z7533,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3589,Z7582,(R u1 Z14 1)⟩,⟨Z1003,Z4619,Z1003,Z1003⟩,⟨(R u39 Z1770 39),Z5620,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2528 49),(R Z6817 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z180 72),Z3845,Z7770,(R u72 Z180 72)⟩,⟨(R Z1198 u88 88),Z5125,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1956,Z5810,Z1956,Z1956⟩,⟨Z2769,(R Z7069 u80 80),Z2769,Z2769⟩⟩,⟨⟨Z478,Z4274,Z478,Z478⟩,⟨Z1395,Z5368,Z1395,Z1395⟩,⟨Z2182,Z6284,Z2182,Z2182⟩,⟨Z2989,(R Z7286 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R u12 Z796 12),Z4442,(R u12 Z796 12),(R u12 Z796 12)⟩,⟨(R u93 Z1528 93),Z5502,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2357 109),(R Z6600 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3242,(R Z7455 u80 80),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,(R Z7626 u64 64),(R u65 Z34 65)⟩,⟨Z1035,Z4686,Z1035,Z1035⟩,⟨(R u44 Z1826 44),Z5662,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2575,Z6848,Z2575,Z2575⟩⟩,⟨⟨(R u72 Z275 72),Z3878,(R Z7807 u64 64),(R u72 Z275 72)⟩,⟨(R u29 Z1267 29),Z5151,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u39 Z1983 39),Z5996,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z7106 u64 64),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u79 Z550 79),Z4314,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u12 Z1419 12),Z5402,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2230,(R Z6341 u80 80),Z2230,Z2230⟩,⟨(R u124 Z3033 124),(R Z7352 u64 64),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z923,Z4510,Z923,Z923⟩,⟨(R u29 Z1568 29),Z5530,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2409 109),(R Z6688 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3319,(R Z7479 u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3721,(R Z7704 u64 64),(R u65 Z66 65)⟩,⟨Z1095,Z5077,Z1095,Z1095⟩,⟨Z1851,Z5715,Z1851,Z1851⟩,⟨(R u113 Z2615 113),(R Z6882 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z298,Z4138,(R Z7851 u64 64),Z298⟩,⟨Z1330,Z5186,Z1330,Z1330⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6088,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u56 (R u24 Z2847 24) 56),(R Z7192 u80 80),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R u12 Z579 12),Z4362,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R Z1460 u76 76),Z5430,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u44 Z2253 44),Z6412,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u124 Z3091 124),(R Z7400 u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z958,Z4546,Z958,Z958⟩,⟨(R Z1654 u88 88),Z5553,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6758,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3382,(R Z7500 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3764,Z7737,(R u65 Z116 65)⟩,⟨(R Z1147 u88 88),Z5097,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z1906 109),Z5752,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2708 113),Z6987,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4171,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1357,Z5339,Z1357,Z1357⟩,⟨(R u109 Z2122 109),Z6196,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2965,Z7244,Z2965,Z2965⟩⟩,⟨⟨Z714,Z4402,Z714,Z714⟩,⟨(R u93 Z1493 93),Z5463,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2322 109),Z6528,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3158,(R Z7434 u80 80),Z3158,Z3158⟩⟩,⟨⟨Z986,Z4584,Z986,Z986⟩,⟨Z1733,Z5592,Z1733,Z1733⟩,⟨(R u113 Z2511 113),(R Z6791 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3496,Z7540,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,Z7589,(R u65 Z21 65)⟩,⟨(R u24 Z1007 24),Z4652,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1801,Z5637,Z1801,Z1801⟩,⟨(R u49 Z2532 49),Z6833,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3850,(R Z7775 u64 64),(R u1 Z195 1)⟩,⟨(R u24 Z1203 24),Z5132,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1963,Z5862,Z1963,Z1963⟩,⟨Z2779,(R Z7077 u80 80),Z2779,Z2779⟩⟩,⟨⟨Z502,Z4285,Z502,Z502⟩,⟨Z1406,Z5375,Z1406,Z1406⟩,⟨(R Z2186 u108 108),(R Z6300 u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2997,(R Z7303 u80 80),Z2997,Z2997⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4452,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1532 93),Z5512,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2361 109),Z6616,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3263,(R Z7459 u80 80),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3651,Z7689,(R u1 Z38 1)⟩,⟨Z1039,Z4691,Z1039,Z1039⟩,⟨Z1830,Z5674,Z1830,Z1830⟩,⟨(R u49 Z2587 49),Z6853,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z282,Z3882,(R Z7811 u64 64),Z282⟩,⟨(R u93 Z1292 93),Z5158,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1996 39),Z6016,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2828,(R Z7127 u64 64),Z2828,Z2828⟩⟩,⟨⟨(R u79 Z557 79),Z4327,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u12 Z1430 12),Z5410,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R Z2236 u108 108),(R (R Z6348 u64 64) u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3038,(R Z7361 u64 64),Z3038,Z3038⟩⟩,⟨⟨Z928,Z4518,Z928,Z928⟩,⟨(R u93 Z1583 93),Z5535,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R Z6700 u64 64),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3335,(R Z7484 u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3735,(R Z7711 u64 64),(R u65 Z70 65)⟩,⟨(R u24 Z1111 24),Z5082,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1860,Z5720,Z1860,Z1860⟩,⟨Z2628,(R Z6935 u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u72 Z329 72),Z4147,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1344,Z5315,Z1344,Z1344⟩,⟨Z2067,Z6116,Z2067,Z2067⟩,⟨(R u56 (R u24 Z2856 24) 56),(R Z7198 u80 80),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R u44 (R u12 Z583 12) 44),Z4367,(R u44 (R u12 Z583 12) 44),(R u44 (R u12 Z583 12) 44)⟩,⟨(R u29 Z1472 29),Z5437,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R u44 Z2263 44) u60 60),Z6432,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨(R u124 Z3100 124),(R Z7406 u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z967,Z4551,Z967,Z967⟩,⟨(R (R Z1658 u80 80) u88 88),Z5566,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2493 49),Z6770,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3434,Z7516,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3774,Z7742,(R u65 Z126 65)⟩,⟨(R u24 Z1155 24),Z5103,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1936,Z5774,Z1936,Z1936⟩,⟨(R u113 Z2720 113),Z7003,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4184,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1368,Z5346,Z1368,Z1368⟩,⟨(R u44 Z2139 44),Z6216,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R Z2972 u60 60),Z7252,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4414,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨Z1500,Z5468,Z1500,Z1500⟩,⟨Z2329,Z6548,Z2329,Z2329⟩,⟨Z3183,(R Z7439 u80 80),Z3183,Z3183⟩⟩,⟨⟨Z991,Z4594,Z991,Z991⟩,⟨Z1737,Z5599,Z1737,Z1737⟩,⟨(R u113 Z2515 113),Z6798,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3503,Z7544,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,Z7599,(R u65 Z25 65)⟩,⟨Z1018,Z4666,Z1018,Z1018⟩,⟨Z1815,Z5646,Z1815,Z1815⟩,⟨(R u113 Z2552 113),Z6839,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3861,Z7787,(R u65 Z233 65)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5138,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z1969,Z5964,Z1969,Z1969⟩,⟨(R Z2783 u120 120),Z7082,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z506 u76 76),Z4290,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1410,Z5381,Z1410,Z1410⟩,⟨(R u44 Z2191 44),(R Z6312 u80 80),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z3020 u60 60),Z7314,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z894,Z4472,Z894,Z894⟩,⟨(R u93 Z1536 93),Z5519,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2365 109),Z6656,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u124 Z3296 124),(R Z7464 u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3679,Z7694,(R u1 Z42 1)⟩,⟨(R u29 Z1044 29),Z4704,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1834,Z5697,Z1834,Z1834⟩,⟨(R u49 Z2591 49),(R Z6862 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3886,Z7835,(R u72 Z286 72)⟩,⟨Z1307,Z5164,Z1307,Z1307⟩,⟨(R u39 Z2002 39),Z6036,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7144 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u12 Z571 12),Z4336,(R u12 Z571 12),(R u12 Z571 12)⟩,⟨(R u124 Z1443 124),Z5419,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2240 u108 108),Z6368,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3051,(R Z7376 u64 64),Z3051,Z3051⟩⟩,⟨⟨Z932,Z4527,Z932,Z932⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5541,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u44 Z2453 44),Z6738,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3351,(R (R Z7488 u64 64) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3741,Z7724,(R u1 Z91 1)⟩,⟨Z1139,Z5088,Z1139,Z1139⟩,⟨Z1867,Z5733,Z1867,Z1867⟩,⟨(R u124 Z2663 124),(R Z6944 u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u79 Z340 79),Z4155,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1348,Z5321,Z1348,Z1348⟩,⟨(R (R Z2077 u103 103) u120 120),Z6136,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u49 Z2901 49),Z7202,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4378,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1483 29),Z5448,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2312 45),(R Z6448 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R Z7412 u80 80),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z971,Z4563,Z971,Z971⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5572,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2502 49),(R Z6779 u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3455,Z7523,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3799,(R Z7747 u64 64),(R u65 Z130 65)⟩,⟨Z1187,Z5108,Z1187,Z1187⟩,⟨Z1943,Z5782,Z1943,Z1943⟩,⟨Z2742,(R Z7026 u64 64),Z2742,Z2742⟩⟩,⟨⟨(R u65 Z447 65),Z4254,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1383,Z5352,Z1383,Z1383⟩,⟨(R u44 Z2152 44),(R Z6232 u64 64),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2978,Z7266,Z2978,Z2978⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4420,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u29 Z1504 29),Z5480,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2333 45),Z6564,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3207,(R Z7445 u80 80),Z3207,Z3207⟩⟩,⟨⟨(R u24 Z995 24),Z4600,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1755,Z5606,Z1755,Z1755⟩,⟨(R u113 Z2519 113),(R Z6805 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3547,(R Z7556 u64 64),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,(R Z7565 u64 64),(R u1 Z4 1)⟩,⟨(R u24 Z1000 24),Z4615,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1762,Z5615,Z1762,Z1762⟩,⟨(R u49 Z2525 49),Z6813,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u72 Z174 72),Z3830,Z7761,(R u72 Z174 72)⟩,⟨(R Z1195 u88 88),Z5116,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1950,Z5805,Z1950,Z1950⟩,⟨Z2751,Z7054,Z2751,Z2751⟩⟩,⟨⟨(R u12 Z471 12),Z4262,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1389,Z5364,Z1389,Z1389⟩,⟨Z2172,Z6264,Z2172,Z2172⟩,⟨(R u124 Z2986 124),Z7283,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u12 Z789 12),Z4431,(R u12 Z789 12),(R u12 Z789 12)⟩,⟨(R u29 Z1509 29),Z5497,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2338 45),Z6588,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3234 u64 64),(R Z7451 u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3637,(R Z7611 u64 64),(R u65 Z30 65)⟩,⟨Z1029,Z4672,Z1029,Z1029⟩,⟨Z1821,Z5657,Z1821,Z1821⟩,⟨(R u113 Z2557 113),Z6845,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3875,Z7803,(R Z268 u8 8)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5146,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z1975,Z5980,Z1975,Z1975⟩,⟨(R u56 Z2792 56),Z7091,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R Z511 u76 76),Z4306,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1415,Z5397,Z1415,Z1415⟩,⟨Z2203,(R Z6333 u80 80),Z2203,Z2203⟩,⟨(R u124 Z3030 124),Z7345,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z920,Z4495,Z920,Z920⟩,⟨(R u29 Z1557 29),Z5525,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6676,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨(R u124 Z3309 124),(R Z7476 u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3704,Z7701,(R u65 Z63 65)⟩,⟨(R u93 Z1083 93),Z4732,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1847,Z5710,Z1847,Z1847⟩,⟨(R u113 Z2612 113),Z6876,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z291,Z4134,Z7846,Z291⟩,⟨Z1327,Z5181,Z1327,Z1327⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6068,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u56 Z2843 56),(R Z7173 u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u12 Z576 12),Z4350,(R u12 Z576 12),(R u12 Z576 12)⟩,⟨(R u124 Z1452 124),Z5425,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u44 Z2247 44),Z6396,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u124 Z3085 124),(R Z7391 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z945,Z4534,Z945,Z945⟩,⟨(R Z1629 u64 64),Z5549,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6753,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3373,Z7496,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3761,Z7733,(R u1 Z103 1)⟩,⟨(R Z1144 u88 88),Z5093,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5742,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2677 u120 120),(R Z6970 u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u72 Z392 72),Z4167,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1354,Z5330,Z1354,Z1354⟩,⟨(R u109 Z2115 109),Z6180,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2942,(R Z7214 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z694,Z4395,Z694,Z694⟩,⟨(R u93 Z1489 93),Z5458,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2318 109),Z6516,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7419 u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z982,Z4571,Z982,Z982⟩,⟨Z1712,Z5586,Z1712,Z1712⟩,⟨(R u113 Z2508 113),(R Z6785 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3491,Z7536,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,Z7583,(R u1 Z18 1)⟩,⟨Z1004,Z4620,Z1004,Z1004⟩,⟨Z1789,Z5624,Z1789,Z1789⟩,⟨(R u49 Z2529 49),Z6829,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u72 Z186 72),Z3847,Z7771,(R u72 Z186 72)⟩,⟨(R Z1199 u88 88),Z5126,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1960,Z5816,Z1960,Z1960⟩,⟨Z2770,(R Z7072 u80 80),Z2770,Z2770⟩⟩,⟨⟨Z491,Z4276,Z491,Z491⟩,⟨Z1396,Z5371,Z1396,Z1396⟩,⟨(R Z2183 u108 108),Z6288,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2990,(R Z7289 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4446,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1529 93),Z5508,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2358 109),Z6608,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3258,(R Z7456 u80 80),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z35,Z3644,(R Z7629 u64 64),Z35⟩,⟨(R Z1036 u88 88),Z4687,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u44 Z1827 44),Z5666,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2577 49),Z6850,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3879,Z7808,(R u72 Z276 72)⟩,⟨(R u93 Z1281 93),Z5152,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1984 39),Z6000,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u39 Z2801 39),Z7118,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u79 Z551 79),Z4318,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u12 Z1421 12),Z5403,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2232,(R Z6343 u80 80),Z2232,Z2232⟩,⟨(R u124 Z3034 124),Z7353,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z924,Z4513,Z924,Z924⟩,⟨(R u93 Z1580 93),Z5531,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2411 109),Z6692,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3320,(R Z7480 u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3722,Z7706,(R u65 Z67 65)⟩,⟨(R u24 Z1098 24),Z5078,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1854,Z5716,Z1854,Z1854⟩,⟨(R u113 Z2616 113),(R Z6900 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z300,Z4139,Z300,Z300⟩,⟨Z1335,Z5192,Z1335,Z1335⟩,⟨(R u56 Z2042 56),Z6092,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 (R u24 Z2850 24) 56),(R Z7194 u80 80),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4363,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u29 Z1468 29),Z5432,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u44 (R u12 Z2255 12) 44),Z6416,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨(R u124 Z3093 124),(R Z7402 u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z959,Z4547,Z959,Z959⟩,⟨(R Z1655 u80 80),Z5554,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6760,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3384,Z7512,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3765,Z7738,(R u65 Z117 65)⟩,⟨Z1148,Z5100,Z1148,Z1148⟩,⟨(R Z1920 u103 103),Z5756,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2713 113),(R Z6991 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4172,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1358,Z5340,Z1358,Z1358⟩,⟨(R u109 Z2128 109),Z6200,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2967 u60 60),(R Z7247 u64 64),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4403,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1495 93),Z5464,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2323 109),(R Z6532 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3179 u64 64),(R Z7435 u80 80),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z988,Z4586,Z988,Z988⟩,⟨Z1734,Z5593,Z1734,Z1734⟩,⟨(R u113 Z2512 113),(R (R Z6792 u64 64) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3498,Z7541,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,Z7591,(R u65 Z22 65)⟩,⟨(R u24 Z1008 24),Z4654,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1812 u103 103),Z5641,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2549 113),Z6834,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3854,Z7782,(R u65 Z221 65)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5133,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z1964,Z5868,Z1964,Z1964⟩,⟨Z2780,(R Z7078 u80 80),Z2780,Z2780⟩⟩,⟨⟨Z503,Z4286,Z503,Z503⟩,⟨Z1407,Z5376,Z1407,Z1407⟩,⟨Z2187,(R Z6305 u80 80),Z2187,Z2187⟩,⟨Z2999,(R Z7305 u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4462,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1533 93),Z5514,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2362 109),Z6620,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u124 Z3291 124),(R (R Z7460 u64 64) u80 80),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3672,Z7691,(R u1 Z39 1)⟩,⟨(R Z1040 u88 88),Z4692,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1831,Z5675,Z1831,Z1831⟩,⟨(R u49 Z2588 49),(R Z6855 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z283,Z3883,(R Z7814 u64 64),Z283⟩,⟨(R u93 Z1293 93),Z5159,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1998 39),Z6020,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2831,Z7128,Z2831,Z2831⟩⟩,⟨⟨(R Z562 u76 76),Z4328,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1435 u60 60),Z5411,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R Z2237 u108 108),Z6352,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3042,Z7362,Z3042,Z3042⟩⟩,⟨⟨Z929,Z4519,Z929,Z929⟩,⟨(R u93 Z1590 93),Z5536,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u79 Z2424 79) 109),Z6704,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3337,(R (R Z7485 u64 64) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3737,Z7718,(R u65 Z71 65)⟩,⟨Z1114,Z5083,Z1114,Z1114⟩,⟨Z1863,Z5723,Z1863,Z1863⟩,⟨(R u56 Z2647 56),(R Z6936 u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z4148,(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1345,Z5317,Z1345,Z1345⟩,⟨(R u72 Z2069 72),Z6120,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u56 (R u24 Z2859 24) 56),(R Z7199 u80 80),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R u44 (R u12 Z584 12) 44),Z4368,(R u44 (R u12 Z584 12) 44),(R u44 (R u12 Z584 12) 44)⟩,⟨(R u29 Z1473 29),Z5438,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2297 45),Z6436,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R Z7407 u80 80),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z968,Z4552,Z968,Z968⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5567,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2496 49),Z6771,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3451,Z7517,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3793,Z7743,(R u65 Z127 65)⟩,⟨(R u24 Z1158 24),Z5104,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1937,Z5777,Z1937,Z1937⟩,⟨Z2731,(R Z7008 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z440 65),Z4186,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1369,Z5347,Z1369,Z1369⟩,⟨(R u44 Z2147 44),Z6220,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u124 Z2973 124),Z7257,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z722 u77 77),Z4415,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1501 29),Z5475,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2330 45),Z6552,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3195,(R Z7442 u80 80),Z3195,Z3195⟩⟩,⟨⟨Z992,Z4595,Z992,Z992⟩,⟨Z1749,Z5601,Z1749,Z1749⟩,⟨(R u113 Z2516 113),Z6801,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3505,(R Z7545 u64 64),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,(R Z7604 u64 64),(R u65 Z26 65)⟩,⟨Z1019,Z4667,Z1019,Z1019⟩,⟨(R Z1817 u103 103),Z5652,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2553 113),Z6840,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3866,Z7789,(R Z244 u77 77)⟩,⟨(R u24 Z1212 24),Z5139,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1971,Z5968,Z1971,Z1971⟩,⟨(R Z2784 u120 120),Z7084,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z507 u76 76),Z4292,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1411,Z5383,Z1411,Z1411⟩,⟨(R u44 Z2194 44),(R Z6313 u80 80),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R Z3023 u60 60),Z7318,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z905,Z4475,Z905,Z905⟩,⟨Z1552,Z5520,Z1552,Z1552⟩,⟨Z2382,Z6660,Z2382,Z2382⟩,⟨(R u124 Z3297 124),(R Z7466 u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3680,(R Z7696 u64 64),(R u1 Z43 1)⟩,⟨(R u93 Z1070 93),Z4707,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1835 44),Z5700,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2602 113),Z6869,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z287 72),Z4126,(R Z7836 u64 64),(R u72 Z287 72)⟩,⟨Z1311,Z5172,Z1311,Z1311⟩,⟨(R u39 Z2003 39),Z6048,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R (R Z2837 u103 103) u120 120),Z7147,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u44 (R u12 Z572 12) 44),Z4342,(R u44 (R u12 Z572 12) 44),(R u44 (R u12 Z572 12) 44)⟩,⟨Z1444,Z5420,Z1444,Z1444⟩,⟨Z2241,Z6380,Z2241,Z2241⟩,⟨(R u124 Z3079 124),Z7383,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z933,Z4528,Z933,Z933⟩,⟨(R u93 Z1594 93),Z5542,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2459 u64 64),Z6748,(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3352,Z7490,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3756,Z7725,(R u1 Z92 1)⟩,⟨Z1140,Z5089,Z1140,Z1140⟩,⟨(R Z1868 u108 108),Z5736,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2664,Z6948,Z2664,Z2664⟩⟩,⟨⟨(R u79 Z343 79),Z4156,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1349,Z5322,Z1349,Z1349⟩,⟨Z2083,Z6148,Z2083,Z2083⟩,⟨(R u113 Z2921 113),Z7206,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z671,Z4379,Z671,Z671⟩,⟨(R u93 Z1484 93),Z5449,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2313 109),Z6496,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3105,(R Z7413 u80 80),Z3105,Z3105⟩⟩,⟨⟨Z972,Z4564,Z972,Z972⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5575,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2504 49),(R Z6780 u80 80),(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3456,Z7526,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z141,Z3823,Z7754,Z141⟩,⟨Z1190,Z5109,Z1190,Z1190⟩,⟨Z1945,Z5796,Z1945,Z1945⟩,⟨Z2743,Z7029,Z2743,Z2743⟩⟩,⟨⟨(R Z455 u77 77),Z4256,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1384,Z5353,Z1384,Z1384⟩,⟨Z2156,Z6240,Z2156,Z2156⟩,⟨Z2982,Z7267,Z2982,Z2982⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4422,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u29 Z1505 29),Z5488,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2334 45),(R Z6568 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3208,(R Z7447 u80 80),Z3208,Z3208⟩⟩,⟨⟨(R u24 Z996 24),Z4602,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1756,Z5607,Z1756,Z1756⟩,⟨(R u113 Z2521 113),Z6807,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3563,Z7557,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3578,Z7578,(R u1 Z7 1)⟩,⟨(R u24 Z1001 24),Z4616,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1763,Z5616,Z1763,Z1763⟩,⟨(R u49 Z2526 49),Z6814,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z177,Z3842,(R Z7762 u64 64),Z177⟩,⟨(R Z1196 u88 88),Z5121,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1951,Z5806,Z1951,Z1951⟩,⟨Z2754,(R Z7067 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R u12 Z472 12),Z4266,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1391,Z5366,Z1391,Z1391⟩,⟨Z2179,Z6272,Z2179,Z2179⟩,⟨(R u124 Z2987 124),Z7284,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u12 Z790 12),Z4434,(R u12 Z790 12),(R u12 Z790 12)⟩,⟨(R u29 Z1510 29),Z5498,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2339 45),Z6592,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3235 u64 64),(R (R Z7452 u64 64) u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3639,Z7618,(R u65 Z31 65)⟩,⟨Z1030,Z4675,Z1030,Z1030⟩,⟨Z1822,Z5658,Z1822,Z1822⟩,⟨(R u113 Z2558 113),Z6846,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3876,Z7804,(R Z270 u8 8)⟩,⟨(R u29 Z1255 29),Z5147,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1976,Z5988,Z1976,Z1976⟩,⟨(R u56 (R u39 Z2795 39) 56),Z7093,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z512,Z4310,Z512,Z512⟩,⟨(R u12 Z1416 12),Z5398,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2209,(R Z6336 u80 80),Z2209,Z2209⟩,⟨(R u124 Z3031 124),Z7348,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z921,Z4496,Z921,Z921⟩,⟨(R u29 Z1564 29),Z5526,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2394 45),Z6680,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3314 u120 120),(R Z7477 u80 80),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3710,Z7702,(R u65 Z64 65)⟩,⟨(R u93 Z1088 93),Z5073,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1848,Z5711,Z1848,Z1848⟩,⟨(R u113 Z2613 113),(R Z6877 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z292,Z4135,(R Z7847 u64 64),Z292⟩,⟨Z1328,Z5182,Z1328,Z1328⟩,⟨(R u39 Z2035 39),Z6080,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z7188 u80 80),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R u12 Z577 12),Z4351,(R u12 Z577 12),(R u12 Z577 12)⟩,⟨(R u124 Z1454 124),Z5426,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u44 (R u12 Z2249 12) 44),(R Z6400 u64 64),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R u124 Z3087 124),(R Z7396 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z954,Z4535,Z954,Z954⟩,⟨Z1645,Z5550,Z1645,Z1645⟩,⟨(R (R Z2484 u80 80) u108 108),Z6754,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3375,Z7497,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3762,Z7735,(R u1 Z104 1)⟩,⟨(R Z1145 u88 88),Z5095,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5745,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2681,Z6982,Z2681,Z2681⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4168,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1355,Z5331,Z1355,Z1355⟩,⟨(R u109 Z2116 109),Z6184,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2946,Z7238,Z2946,Z2946⟩⟩,⟨⟨Z695,Z4396,Z695,Z695⟩,⟨(R u93 Z1490 93),Z5459,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2319 109),Z6520,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7421 u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z983,Z4572,Z983,Z983⟩,⟨Z1723,Z5587,Z1723,Z1723⟩,⟨(R u113 Z2509 113),(R Z6787 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3493,Z7537,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3596,(R Z7587 u64 64),(R u65 Z19 65)⟩,⟨Z1005,Z4650,Z1005,Z1005⟩,⟨Z1799,Z5632,Z1799,Z1799⟩,⟨(R u49 Z2530 49),Z6830,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3848,Z7773,(R Z191 u76 76)⟩,⟨Z1200,Z5127,Z1200,Z1200⟩,⟨Z1961,Z5842,Z1961,Z1961⟩,⟨Z2777,(R Z7073 u80 80),Z2777,Z2777⟩⟩,⟨⟨Z492,Z4277,Z492,Z492⟩,⟨Z1400,Z5372,Z1400,Z1400⟩,⟨(R Z2184 u108 108),(R Z6292 u64 64),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2991,(R Z7296 u80 80),Z2991,Z2991⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4450,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1530 93),Z5509,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2359 109),Z6612,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3260,(R Z7457 u80 80),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3645,(R Z7631 u64 64),(R u1 Z36 1)⟩,⟨(R Z1037 u88 88),Z4688,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1828,Z5667,Z1828,Z1828⟩,⟨(R u49 Z2578 49),Z6851,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u72 Z277 72),Z3880,Z7809,(R u72 Z277 72)⟩,⟨(R u93 Z1286 93),Z5155,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1987 39),Z6008,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u39 Z2804 39),Z7119,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u79 Z555 79),Z4322,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u12 Z1425 12),Z5406,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2233,(R Z6344 u80 80),Z2233,Z2233⟩,⟨(R u124 Z3035 124),Z7354,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z926,Z4515,Z926,Z926⟩,⟨(R u93 Z1581 93),Z5532,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z6696,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3326,(R Z7481 u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3729,Z7707,(R u65 Z68 65)⟩,⟨(R u24 Z1107 24),Z5079,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1856,Z5718,Z1856,Z1856⟩,⟨(R u113 Z2617 113),(R Z6931 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z4145,(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨Z1341,Z5313,Z1341,Z1341⟩,⟨(R u56 Z2044 56),(R Z6100 u64 64),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 Z2852 56),(R Z7196 u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z4364,(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R u29 Z1469 29),Z5433,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u44 (R u12 Z2257 12) 44),Z6420,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨(R u124 Z3096 124),(R Z7403 u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z960,Z4548,Z960,Z960⟩,⟨(R (R Z1656 u80 80) u88 88),Z5557,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2490 49),(R Z6764 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3385,Z7513,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3767,Z7739,(R u65 Z118 65)⟩,⟨(R u24 Z1149 24),Z5101,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1924,Z5768,Z1924,Z1924⟩,⟨(R u113 Z2714 113),Z6992,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4182,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1359,Z5342,Z1359,Z1359⟩,⟨Z2133,Z6204,Z2133,Z2133⟩,⟨(R Z2969 u60 60),Z7249,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4404,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1497 93),Z5466,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2325 109),Z6536,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3181 u64 64),(R Z7436 u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z989,Z4587,Z989,Z989⟩,⟨Z1735,Z5597,Z1735,Z1735⟩,⟨(R u113 Z2513 113),Z6796,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3500,Z7542,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,(R Z7596 u64 64),(R u65 Z23 65)⟩,⟨Z1009,Z4655,Z1009,Z1009⟩,⟨(R Z1813 u103 103),Z5642,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2550 113),Z6835,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3855,Z7783,(R u65 Z227 65)⟩,⟨(R u24 Z1206 24),Z5136,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1966,Z5890,Z1966,Z1966⟩,⟨(R Z2781 u120 120),(R Z7080 u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z504,Z4287,Z504,Z504⟩,⟨Z1408,Z5377,Z1408,Z1408⟩,⟨(R Z2188 u108 108),(R Z6308 u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3012,Z7311,Z3012,Z3012⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4466,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1534 93),Z5515,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2363 109),Z6624,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3293,(R Z7462 u80 80),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3675,Z7692,(R u1 Z40 1)⟩,⟨(R Z1041 u88 88),Z4702,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u44 Z1832 44),Z5679,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u49 Z2589 49),Z6857,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u72 Z284 72),Z3884,(R Z7816 u64 64),(R u72 Z284 72)⟩,⟨(R u93 Z1299 93),Z5160,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z1999 39),Z6024,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R (R Z2834 u103 103) u120 120),Z7131,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u12 Z567 12),Z4330,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1440,Z5417,Z1440,Z1440⟩,⟨(R Z2238 u108 108),Z6360,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3043,(R Z7369 u64 64),Z3043,Z3043⟩⟩,⟨⟨Z930,Z4520,Z930,Z930⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5537,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨Z2435,(R Z6708 u64 64),Z2435,Z2435⟩,⟨Z3339,(R Z7486 u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3738,Z7719,(R u1 Z89 1)⟩,⟨Z1128,Z5086,Z1128,Z1128⟩,⟨(R Z1865 u108 108),Z5724,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2652 u60 60),(R Z6941 u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u72 Z332 72),Z4151,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1346,Z5318,Z1346,Z1346⟩,⟨(R u72 Z2071 72),Z6128,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7200 u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z4370,(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u29 Z1475 29),Z5442,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2299 45),Z6440,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7409 u80 80),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z969,Z4555,Z969,Z969⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5570,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2497 49),Z6775,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3452,(R Z7521 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3794,Z7745,(R u65 Z128 65)⟩,⟨Z1167,Z5105,Z1167,Z1167⟩,⟨Z1940,Z5778,Z1940,Z1940⟩,⟨Z2734,Z7011,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z441 65),Z4187,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1380,Z5350,Z1380,Z1380⟩,⟨(R u44 Z2150 44),Z6224,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 Z2975 124),Z7260,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u79 Z767 79),Z4416,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u29 Z1502 29),Z5476,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2331 45),Z6556,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3205,(R (R Z7443 u64 64) u80 80),Z3205,Z3205⟩⟩,⟨⟨Z993,Z4596,Z993,Z993⟩,⟨Z1751,Z5602,Z1751,Z1751⟩,⟨(R u113 Z2517 113),Z6802,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3506,Z7552,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3632,Z7606,(R u65 Z27 65)⟩,⟨Z1023,Z4668,Z1023,Z1023⟩,⟨Z1818,Z5653,Z1818,Z1818⟩,⟨(R u113 Z2554 113),Z6842,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z247,Z3868,(R Z7790 u64 64),Z247⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5141,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z1972,(R Z5969 u80 80),Z1972,Z1972⟩,⟨Z2785,Z7086,Z2785,Z2785⟩⟩,⟨⟨(R Z508 u76 76),Z4294,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1412,Z5385,Z1412,Z1412⟩,⟨(R u44 Z2197 44),(R Z6316 u80 80),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 Z3026 124),(R Z7319 u64 64),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z906,Z4479,Z906,Z906⟩,⟨Z1553,Z5521,Z1553,Z1553⟩,⟨(R u45 Z2383 45),Z6664,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u124 Z3302 124),(R (R Z7467 u64 64) u80 80),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3682,Z7697,(R u1 Z44 1)⟩,⟨(R u93 Z1076 93),Z4708,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1836 44),Z5701,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2603 113),Z6870,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u72 Z288 72),Z4128,(R Z7839 u64 64),(R u72 Z288 72)⟩,⟨Z1321,Z5176,Z1321,Z1321⟩,⟨Z2030,Z6052,Z2030,Z2030⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7151 u64 64),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u12 Z573 12),Z4343,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u124 Z1446 124),Z5421,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u44 Z2243 44),Z6384,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u124 Z3080 124),Z7384,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z934,Z4530,Z934,Z934⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5544,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨Z2469,(R Z6749 u80 80),Z2469,Z2469⟩,⟨Z3357,Z7492,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3758,(R Z7726 u64 64),(R u1 Z100 1)⟩,⟨Z1141,Z5090,Z1141,Z1141⟩,⟨(R Z1869 u108 108),Z5737,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u124 Z2668 124),Z6951,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u72 Z380 72),Z4162,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1350,Z5325,Z1350,Z1350⟩,⟨(R u45 Z2084 45),Z6156,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2927 113),Z7207,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z682,Z4384,Z682,Z682⟩,⟨(R u93 Z1485 93),Z5454,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2314 109),Z6500,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7415 u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z979,Z4566,Z979,Z979⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5576,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2505 49),(R Z6782 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3458,(R Z7530 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3826,Z7755,(R u12 Z161 12)⟩,⟨Z1191,Z5110,Z1191,Z1191⟩,⟨Z1947,Z5797,Z1947,Z1947⟩,⟨(R u56 Z2748 56),(R Z7030 u64 64),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z459,Z4258,Z459,Z459⟩,⟨Z1385,Z5357,Z1385,Z1385⟩,⟨Z2161,Z6244,Z2161,Z2161⟩,⟨(R u124 Z2983 124),Z7268,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4426,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u29 Z1506 29),Z5489,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2335 45),Z6572,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3209,(R Z7448 u80 80),Z3209,Z3209⟩⟩,⟨⟨Z997,Z4603,Z997,Z997⟩,⟨Z1759,Z5610,Z1759,Z1759⟩,⟨Z2522,Z6808,Z2522,Z2522⟩,⟨Z3564,Z7559,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3581,Z7579,(R u1 Z11 1)⟩,⟨(R u24 Z1002 24),Z4618,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1765,Z5619,Z1765,Z1765⟩,⟨(R u49 Z2527 49),Z6815,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u72 Z179 72),Z3843,(R Z7765 u64 64),(R u72 Z179 72)⟩,⟨(R Z1197 u88 88),Z5122,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1954,Z5809,Z1954,Z1954⟩,⟨Z2768,(R Z7068 u80 80),Z2768,Z2768⟩⟩,⟨⟨(R u12 Z475 12),Z4270,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1394,Z5367,Z1394,Z1394⟩,⟨Z2180,Z6276,Z2180,Z2180⟩,⟨(R u124 Z2988 124),Z7285,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z793,Z4435,Z793,Z793⟩,⟨(R u93 Z1527 93),Z5501,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2356 109),Z6596,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3237,(R Z7453 u80 80),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,Z7625,(R u65 Z32 65)⟩,⟨Z1031,Z4676,Z1031,Z1031⟩,⟨(R u44 Z1823 44),Z5661,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2574,(R Z6847 u64 64),Z2574,Z2574⟩⟩,⟨⟨(R Z273 u8 8),Z3877,Z7806,(R Z273 u8 8)⟩,⟨(R u29 Z1266 29),Z5148,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u39 Z1978 39),Z5992,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u56 Z2796 56),(R Z7094 u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u12 Z522 12),Z4312,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1418,Z5401,Z1418,Z1418⟩,⟨Z2215,(R Z6340 u80 80),Z2215,Z2215⟩,⟨(R u124 Z3032 124),Z7349,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z922,Z4506,Z922,Z922⟩,⟨(R u29 Z1566 29),Z5527,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6684,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3318,(R (R Z7478 u64 64) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,Z7703,(R u65 Z65 65)⟩,⟨Z1091,Z5075,Z1091,Z1091⟩,⟨Z1850,Z5712,Z1850,Z1850⟩,⟨(R u113 Z2614 113),(R Z6880 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z293,Z4136,(R Z7850 u64 64),Z293⟩,⟨Z1329,Z5185,Z1329,Z1329⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6084,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u56 Z2846 56),(R Z7191 u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u44 (R u12 Z578 12) 44),Z4352,(R u44 (R u12 Z578 12) 44),(R u44 (R u12 Z578 12) 44)⟩,⟨(R u124 Z1457 124),Z5429,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u44 (R u12 Z2251 12) 44),Z6408,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨(R u124 Z3089 124),(R Z7398 u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z957,Z4536,Z957,Z957⟩,⟨(R (R Z1653 u80 80) u88 88),Z5552,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2485 u80 80),Z6755,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3378,Z7498,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3763,Z7736,(R u65 Z115 65)⟩,⟨Z1146,Z5096,Z1146,Z1146⟩,⟨(R u109 Z1905 109),Z5746,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2682 49),Z6983,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4170,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1356,Z5335,Z1356,Z1356⟩,⟨(R u109 Z2121 109),Z6192,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2953,Z7243,Z2953,Z2953⟩⟩,⟨⟨Z696,Z4399,Z696,Z696⟩,⟨(R u93 Z1492 93),Z5462,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2320 109),Z6524,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7422 u64 64) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z985,Z4583,Z985,Z985⟩,⟨Z1730,Z5588,Z1730,Z1730⟩,⟨(R u113 Z2510 113),(R Z6789 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3495,(R Z7538 u64 64),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,Z7588,(R u65 Z20 65)⟩,⟨(R u24 Z1006 24),Z4651,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1800,Z5636,Z1800,Z1800⟩,⟨(R u49 Z2531 49),Z6831,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z194,Z3849,Z7774,Z194⟩,⟨(R u24 Z1202 24),Z5131,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1962,Z5852,Z1962,Z1962⟩,⟨Z2778,(R Z7074 u80 80),Z2778,Z2778⟩⟩,⟨⟨Z495,Z4280,Z495,Z495⟩,⟨Z1402,Z5373,Z1402,Z1402⟩,⟨(R Z2185 u108 108),(R Z6296 u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2992,(R Z7298 u80 80),Z2992,Z2992⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4451,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1531 93),Z5510,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2360 109),Z6613,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3261,(R Z7458 u80 80),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3649,Z7688,(R u1 Z37 1)⟩,⟨(R Z1038 u88 88),Z4690,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u44 Z1829 44),Z5671,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u49 Z2579 49),Z6852,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z281,Z3881,Z7810,Z281⟩,⟨(R u93 Z1287 93),Z5156,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1995 39),Z6012,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u39 Z2807 39),Z7123,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u79 Z556 79),Z4326,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u12 Z1427 12),Z5407,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2235,(R (R Z6345 u64 64) u80 80),Z2235,Z2235⟩,⟨Z3037,Z7356,Z3037,Z3037⟩⟩,⟨⟨Z927,Z4516,Z927,Z927⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5533,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u109 Z2420 109),(R Z6697 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3328,(R (R Z7482 u64 64) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3733,Z7708,(R u65 Z69 65)⟩,⟨(R u24 Z1108 24),Z5081,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1857,Z5719,Z1857,Z1857⟩,⟨Z2626,(R Z6932 u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z4146,(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1342,Z5314,Z1342,Z1342⟩,⟨(R u56 Z2047 56),(R Z6112 u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 (R u24 Z2853 24) 56),(R Z7197 u80 80),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R u12 Z582 12),Z4366,(R u12 Z582 12),(R u12 Z582 12)⟩,⟨(R u29 Z1471 29),Z5436,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u44 (R u12 Z2260 12) 44),Z6428,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z7405 u80 80),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z962,Z4550,Z962,Z962⟩,⟨(R (R Z1657 u80 80) u88 88),Z5558,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2492 49),Z6768,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3433,Z7514,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3773,(R Z7740 u64 64),(R u65 Z125 65)⟩,⟨(R u24 Z1154 24),Z5102,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1931,Z5769,Z1931,Z1931⟩,⟨(R u113 Z2719 113),Z6995,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4183,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1360,Z5345,Z1360,Z1360⟩,⟨Z2136,Z6212,Z2136,Z2136⟩,⟨(R Z2970 u60 60),Z7251,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4413,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5467,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6540,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R Z3182 u64 64),(R Z7438 u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u24 Z990 24),Z4588,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1736,Z5598,Z1736,Z1736⟩,⟨(R u113 Z2514 113),Z6797,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3501,Z7543,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3618,Z7597,(R u65 Z24 65)⟩,⟨Z1017,Z4656,Z1017,Z1017⟩,⟨(R Z1814 u103 103),Z5645,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2551 113),(R Z6838 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3857,(R Z7786 u64 64),(R u65 Z232 65)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5137,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z1967,Z5956,Z1967,Z1967⟩,⟨(R Z2782 u120 120),(R (R Z7081 u64 64) u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z505,Z4288,Z505,Z505⟩,⟨Z1409,Z5380,Z1409,Z1409⟩,⟨Z2189,(R Z6309 u80 80),Z2189,Z2189⟩,⟨Z3018,Z7312,Z3018,Z3018⟩⟩,⟨⟨Z883,Z4470,Z883,Z883⟩,⟨(R u93 Z1535 93),Z5516,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2364 109),(R Z6628 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3294,(R Z7463 u80 80),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3677,Z7693,(R u1 Z41 1)⟩,⟨Z1042,Z4703,Z1042,Z1042⟩,⟨(R u44 Z1833 44),Z5692,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u49 Z2590 49),Z6858,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3885,Z7833,(R u72 Z285 72)⟩,⟨Z1304,Z5163,Z1304,Z1304⟩,⟨(R u39 Z2001 39),(R Z6028 u64 64),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R Z2835 u120 120),Z7139,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4332,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨Z1441,Z5418,Z1441,Z1441⟩,⟨(R Z2239 u108 108),Z6364,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3044,Z7371,Z3044,Z3044⟩⟩,⟨⟨Z931,Z4526,Z931,Z931⟩,⟨(R u93 Z1592 93),Z5540,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u44 Z2446 44),(R Z6712 u64 64),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3341,(R (R Z7487 u64 64) u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3739,Z7723,(R u1 Z90 1)⟩,⟨Z1138,Z5087,Z1138,Z1138⟩,⟨(R Z1866 u108 108),Z5732,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u124 Z2662 124),(R Z6942 u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z4152,(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨Z1347,Z5320,Z1347,Z1347⟩,⟨(R u72 Z2074 72),Z6132,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u49 Z2895 49),(R (R Z7201 u64 64) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z586 12),Z4374,(R u12 Z586 12),(R u12 Z586 12)⟩,⟨(R u29 Z1478 29),Z5443,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2303 45),Z6444,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R (R Z7410 u64 64) u80 80),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z970,Z4556,Z970,Z970⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5571,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2500 49),(R Z6778 u64 64),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3454,Z7522,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3797,Z7746,(R u65 Z129 65)⟩,⟨Z1186,Z5106,Z1186,Z1186⟩,⟨Z1942,Z5781,Z1942,Z1942⟩,⟨(R u56 Z2736 56),(R Z7015 u64 64),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4188,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1381,Z5351,Z1381,Z1381⟩,⟨(R u44 Z2151 44),Z6228,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z2976 124),(R Z7264 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u79 Z768 79),Z4419,(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R u29 Z1503 29),Z5479,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2332 45),Z6560,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3206,(R Z7444 u80 80),Z3206,Z3206⟩⟩,⟨⟨(R u24 Z994 24),Z4599,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1753,Z5603,Z1753,Z1753⟩,⟨(R u113 Z2518 113),Z6803,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3546,Z7553,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3633,Z7607,(R u65 Z28 65)⟩,⟨Z1024,Z4670,Z1024,Z1024⟩,⟨Z1819,Z5654,Z1819,Z1819⟩,⟨(R u113 Z2555 113),Z6843,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z256,Z3873,(R Z7793 u64 64),Z256⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5142,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z1973,(R Z5972 u80 80),Z1973,Z1973⟩,⟨(R Z2786 u120 120),Z7087,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z509 u76 76),Z4295,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1413,Z5388,Z1413,Z1413⟩,⟨(R u44 Z2198 44),(R Z6328 u80 80),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 Z3028 124),(R Z7331 u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z907,Z4486,Z907,Z907⟩,⟨(R u29 Z1554 29),Z5522,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6668,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨(R u124 Z3303 124),(R Z7474 u80 80),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3684,Z7699,(R u1 Z45 1)⟩,⟨(R u93 Z1077 93),Z4730,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1838 44),Z5707,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2604 113),(R Z6873 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z289 72),Z4130,Z7844,(R u72 Z289 72)⟩,⟨Z1322,Z5177,Z1322,Z1322⟩,⟨(R u39 Z2031 39),Z6060,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R Z2839 u103 103),(R Z7162 u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4344,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u124 Z1448 124),Z5422,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u44 Z2244 44),Z6388,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u124 Z3082 124),Z7388,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z936,Z4531,Z936,Z936⟩,⟨Z1606,Z5545,Z1606,Z1606⟩,⟨Z2475,Z6750,Z2475,Z2475⟩,⟨Z3359,Z7493,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3759,(R Z7729 u64 64),(R u1 Z101 1)⟩,⟨(R Z1142 u88 88),Z5091,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1870 u108 108),Z5738,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u124 Z2669 124),Z6954,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u72 Z383 72),Z4163,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1352,Z5326,Z1352,Z1352⟩,⟨Z2107,Z6164,Z2107,Z2107⟩,⟨(R u113 Z2933 113),Z7209,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z688,Z4386,Z688,Z688⟩,⟨(R u93 Z1486 93),Z5455,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2315 109),Z6504,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7417 u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z980,Z4567,Z980,Z980⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5579,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2506 113),(R Z6783 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3488,Z7531,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3827,(R Z7758 u64 64),(R Z164 u8 8)⟩,⟨Z1192,Z5113,Z1192,Z1192⟩,⟨Z1948,Z5800,Z1948,Z1948⟩,⟨(R u56 Z2749 56),(R Z7033 u64 64),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u12 Z460 12),Z4259,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1386,Z5358,Z1386,Z1386⟩,⟨Z2170,Z6252,Z2170,Z2170⟩,⟨(R u124 Z2984 124),Z7278,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4429,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u29 Z1507 29),Z5493,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2336 45),Z6580,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3211,(R Z7449 u80 80),Z3211,Z3211⟩⟩,⟨⟨Z998,Z4604,Z998,Z998⟩,⟨Z1760,Z5611,Z1760,Z1760⟩,⟨(R u49 Z2523 49),Z6810,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3566,(R Z7560 u64 64),Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35033 ok35033)
