import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s29229 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 11275075612) (lf 90117) (lf 90117)) (node (lf 12282405043) (lf 954857684640317484) (lf 12282405043) (lf 12282405043)) (node (lf 6510321741) (lf 891797948303196180) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544902529118) (lf 140751984590896) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 11476770955) (lf 1144031961552699420) (lf 11476770955) (lf 11476770955)) (node (lf 8523341871) (lf 112162401321036) (lf 8523341871) (lf 8523341871)) (node (lf 7047274567) (lf 108862053597232) (lf 7047274567) (lf 7047274567)) (lf 3506479)) (node (node (lf 188437) (lf 112155421147166) (lf 188437) (lf 188437)) (node (lf 1663051) (lf 131953610063968) (lf 1663051) (lf 1663051)) (node (lf 139104396091565) (lf 1130534364192292972) (lf 139104396091565) (lf 139104396091565)) (lf 3375473)) (node (node (lf 8486322024707295297670) (lf 1135017068535447624) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1761367) (lf 137997836746760) (lf 1761367) (lf 1761367)) (node (lf 16577880243) (lf 738671708118220820) (lf 16577880243) (lf 16577880243)) (lf 94563234840611))) (node (node (node (lf 1409359877) (lf 100067235446812) (lf 1409359877) (lf 1409359877)) (node (lf 1098981675319459988) (lf 9372080991117006307372) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6376054863) (lf 85222218137622) (lf 6376054863) (lf 6376054863)) (node (lf 3162371) (lf 1071975465952673872) (lf 3162371) (lf 3162371))) (node (node (lf 918828891447050372) (lf 131952670539806) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 13758963845) (lf 1080976072835465292) (lf 13758963845) (lf 13758963845)) (node (lf 16577781927) (lf 17181138992) (lf 16577781927) (lf 16577781927)) (lf 3293511)) (node (node (lf 10551960965571011592206) (lf 1135023662652096542) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 130305886871693) (lf 9371900864724097204300) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826438324271) (lf 666607517010395144) (lf 69826438324271) (lf 69826438324271)) (lf 3359103)) (node (node (lf 15772000427) (lf 1135024765116842070) (lf 15772000427) (lf 15772000427)) (node (lf 135804653068487) (lf 1130481581190922252) (lf 135804653068487) (lf 135804653068487)) (node (lf 1135041812513849524) (lf 747680006884605974) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 12080234531))) (node (node (node (lf 1006706695) (lf 138550545711132) (lf 1006706695) (lf 1006706695)) (node (lf 516123) (lf 100067235856430) (lf 516123) (lf 516123)) (node (lf 106994141370981130044981282) (lf 972867689868099620) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227913) (lf 9076897092324469669996) (lf 3227913) (lf 3227913))) (node (node (lf 9530605704) (lf 100067235446814) (lf 9530605704) (lf 9530605704)) (node (lf 98531217821732469624815622) (lf 1135024765922148438) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8855486620552901755048) (lf 140750777180230) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3391829)) (node (node (lf 99517413531813) (lf 94569274916908) (lf 99517413531813) (lf 99517413531813)) (node (lf 62127843434569) (lf 131948912312398) (lf 62127843434569) (lf 62127843434569)) (node (lf 1144046262788374702) (lf 972852292208951304) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 6442999836)) (node (node (lf 130303739076749) (lf 100067639132204) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510288981) (lf 1044920335097200652) (lf 6510288981) (lf 6510288981)) (node (lf 1144050111280365750) (lf 9076861016248450646038) (lf 1144050111280365750) (lf 1144050111280365750)) (lf 109962102161480))) (node (node (node (lf 13355835527) (lf 963882476215304220) (lf 13355835527) (lf 13355835527)) (node (lf 1400987) (lf 1080959575597367342) (lf 1400987) (lf 1400987)) (node (lf 7852630117) (lf 1130512369261789222) (lf 7852630117) (lf 7852630117)) (lf 3490079)) (node (node (lf 116560313360530) (lf 131953475846174) (lf 116560313360530) (lf 116560313360530)) (node (lf 48933703852041) (lf 1080976072969683020) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129722662989) (lf 1130531064315183192) (lf 62129722662989) (lf 62129722662989)) (lf 3162467)) (node (node (lf 10847144907794593103878) (lf 12080971854) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16309182611) (lf 1135039055815114848) (lf 16309182611) (lf 16309182611)) (node (lf 13577312605488510795824) (lf 1153012773601722382) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 12080971939)) (node (node (lf 96218744414351) (lf 1135007173199233068) (lf 96218744414351) (lf 96218744414351)) (node (lf 1810643) (lf 137998239137806) (lf 1810643) (lf 1810643)) (node (lf 1040507) (lf 140748628820006) (lf 1040507) (lf 1040507)) (lf 12214059036)))) (node (node (node (node (lf 1138821) (lf 783720896249823260) (lf 1138821) (lf 1138821)) (node (lf 16308953267) (lf 1144008871808450604) (lf 16308953267) (lf 16308953267)) (node (lf 6241820701) (lf 1130531059751780372) (lf 6241820701) (lf 6241820701)) (node (lf 141304358953199) (lf 1071986461069115440) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1155085) (lf 1135039055815114780) (lf 1155085) (lf 1155085)) (node (lf 2089151) (lf 131953610621040) (lf 2089151) (lf 2089151)) (node (lf 7449927719) (lf 118757658394672) (lf 7449927719) (lf 7449927719)) (lf 3244337)) (node (node (lf 172041) (lf 1080976068271767582) (lf 172041) (lf 172041)) (node (lf 13758980235) (lf 1144052856032051324) (lf 13758980235) (lf 13758980235)) (node (lf 130307497500845) (lf 140753327317100) (lf 130307497500845) (lf 130307497500845)) (lf 3252619)) (node (node (lf 128104447385737) (lf 1135019267558703180) (lf 128104447385737) (lf 128104447385737)) (node (lf 65426781003847) (lf 1130531058946473992) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389566579) (lf 1098959680723877908) (lf 8389566579) (lf 8389566579)) (lf 94564442800163))) (node (node (node (lf 2483200005) (lf 954858784151683100) (lf 2483200005) (lf 2483200005)) (node (lf 105015642742935) (lf 98967724081198) (lf 105015642742935) (lf 105015642742935)) (node (lf 6375989279) (lf 1062934734277804054) (lf 6375989279) (lf 6375989279)) (node (lf 3227907) (lf 1062977062656868432) (lf 3227907) (lf 3227907))) (node (node (lf 25840603750407) (lf 98967589584926) (lf 25840603750407) (lf 25840603750407)) (node (lf 14295867525) (lf 117659824472142) (lf 14295867525) (lf 14295867525)) (node (lf 7584161893) (lf 972886381565771846) (lf 7584161893) (lf 7584161893)) (lf 3391821)) (node (node (lf 303139) (lf 1144031961552699422) (lf 303139) (lf 303139)) (node (lf 1062970472097464460) (lf 1080976068271931468) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 110621361578709332567834670) (lf 1153002877594271752) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3506559)) (node (node (lf 8633859947400709554314) (lf 139649252048992) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 9076798002144061571222) (lf 1130485979237498892) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523800691) (lf 1071939182068629526) (lf 8523800691) (lf 8523800691)) (lf 12080930912))) (node (node (node (lf 1543626759) (lf 12214452252) (lf 1543626759) (lf 1543626759)) (node (lf 1564861) (lf 900815588220796974) (lf 1564861) (lf 1564861)) (node (lf 1876131) (lf 1062939682415673380) (lf 1876131) (lf 1876131)) (lf 3195149)) (node (node (lf 10134659219) (lf 963865983540641822) (lf 10134659219) (lf 10134659219)) (node (lf 117661167575174) (lf 139650057355360) (lf 117661167575174) (lf 117661167575174)) (node (lf 1925227) (lf 138003205521488) (lf 1925227) (lf 1925227)) (lf 3539287)) (node (node (lf 125906229469349) (lf 1135001675372658732) (lf 125906229469349) (lf 125906229469349)) (node (lf 62128917192781) (lf 1144046255204073550) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946281) (lf 9076861008551869251592) (lf 62129856946281) (lf 62129856946281)) (lf 11275624478)) (node (node (lf 1062952877763674252) (lf 954862088592457772) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 794713) (lf 1071941932861472780) (lf 794713) (lf 794713)) (node (lf 9372058511608756486326) (lf 140748494602276) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 112156629106755))) (node (node (node (lf 7305658333200028598407) (lf 116553870327836) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1548349) (lf 9298113871936450363438) (lf 1548349) (lf 1548349)) (node (lf 16443580645) (lf 1130522264866586662) (lf 16443580645) (lf 16443580645)) (lf 3227941)) (node (node (lf 2080563207) (lf 112162400469022) (lf 2080563207) (lf 2080563207)) (node (lf 12101532535098593320968) (lf 12214599758) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 68726792429645) (lf 1130538760896692312) (lf 68726792429645) (lf 68726792429645)) (lf 3309923)) (node (node (lf 127005338443943) (lf 109963377967176) (lf 127005338443943) (lf 127005338443943)) (node (lf 102762974726248130400632852) (lf 698136016694919176) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419363565) (lf 140747018469390) (lf 141303419363565) (lf 141303419363565)) (lf 116559508168788)) (node (node (lf 855780147877691534) (lf 7822320301741961707564) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1827027) (lf 137998239399950) (lf 1827027) (lf 1827027)) (node (lf 2056427) (lf 140748629082150) (lf 2056427) (lf 2056427)) (lf 116553869934620)))) (node (node (node (node (lf 1204359) (lf 918828887084204060) (lf 1204359) (lf 1204359)) (node (lf 134702322573461) (lf 8855401020266358947884) (lf 134702322573461) (lf 134702322573461)) (node (lf 14832804045) (lf 1130538756333289492) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099733975230) (lf 1044943972181082182) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 42333143932933) (lf 95668786282526) (lf 42333143932933) (lf 42333143932933)) (node (lf 2105535) (lf 109963243159624) (lf 2105535) (lf 2105535)) (node (lf 16040927463) (lf 129752774836272) (lf 16040927463) (lf 16040927463)) (lf 3359035)) (node (node (lf 237595) (lf 117653516173342) (lf 237595) (lf 237595)) (node (lf 59928551710733) (lf 963880277863219272) (lf 59928551710733) (lf 59928551710733)) (node (lf 8855504637150434525356) (lf 1130538762373087342) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3187075)) (node (node (lf 1044928033423917192) (lf 131952670539854) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 103366625961301253300994070) (lf 1130534357481406472) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664576181) (lf 1071938082557263892) (lf 139104664576181) (lf 139104664576181)) (lf 98967723819043))) (node (node (node (lf 1122437) (lf 1135002771930857500) (lf 1122437) (lf 1122437)) (node (lf 1107989974220161190) (lf 1080962878293278766) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12986944728738600517712) (lf 1107970730551590934) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3416479) (lf 1108015258624950352) (lf 3416479) (lf 3416479))) (node (node (lf 9961593105863866925062) (lf 94563234840606) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 125358017413252) (lf 139650057355342) (lf 125358017413252) (lf 125358017413252)) (node (lf 132506789404841) (lf 1062958374113345606) (lf 132506789404841) (lf 132506789404841)) (lf 3539279)) (node (node (lf 1351843) (lf 1135039055815114782) (lf 1351843) (lf 1351843)) (node (lf 61028197556239) (lf 9372081008709192351820) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203907735783) (lf 8707538817509052563464) (lf 140203907735783) (lf 140203907735783)) (lf 11275624476)) (node (node (lf 59926672416805) (lf 819750801236148268) (lf 59926672416805) (lf 59926672416805)) (node (lf 1777753) (lf 1130494775330652172) (lf 1777753) (lf 1777753)) (node (lf 140204310421719) (lf 1044917583902015510) (lf 140204310421719) (lf 140204310421719)) (lf 139650057355299))) (node (node (node (lf 4764917767) (lf 131953610063900) (lf 4764917767) (lf 4764917767)) (node (lf 2056381) (lf 7896125293534955274286) (lf 2056381) (lf 2056381)) (node (lf 1990891) (lf 1098968479434702884) (lf 1990891) (lf 1990891)) (lf 3391773)) (node (node (lf 1220629) (lf 1144009971319816222) (lf 1220629) (lf 1220629)) (node (lf 1646665) (lf 109963377229896) (lf 1646665) (lf 1646665)) (node (lf 15906726059) (lf 138004547862608) (lf 15906726059) (lf 15906726059)) (lf 3539291)) (node (node (lf 125905692565637) (lf 95668786544686) (lf 125905692565637) (lf 125905692565637)) (node (lf 5839167571) (lf 1080980466318442580) (lf 5839167571) (lf 5839167571)) (node (lf 62129856913457) (lf 972854491232206860) (lf 62129856913457) (lf 62129856913457)) (lf 112155286855710)) (node (node (lf 26941189316623) (lf 1135006073687605292) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311374647496) (lf 1130538755796418572) (lf 119311374647496) (lf 119311374647496)) (node (lf 974953) (lf 1062939679261327396) (lf 974953) (lf 974953)) (lf 117654187327555))) (node (node (node (lf 13490004103) (lf 138546787237916) (lf 13490004103) (lf 13490004103)) (node (lf 1548469) (lf 9298122879135705120814) (lf 1548469) (lf 1548469)) (node (lf 1941733) (lf 1130533259983028262) (lf 1941733) (lf 1941733)) (lf 3227943)) (node (node (lf 118209782145159) (lf 12214599710) (lf 118209782145159) (lf 118209782145159)) (node (lf 128107668906183) (lf 116560447144020) (lf 128107668906183) (lf 128107668906183)) (node (lf 139104396091627) (lf 1130533264412213352) (lf 139104396091627) (lf 139104396091627)) (lf 3309929)) (node (node (lf 100617059360903) (lf 117659959361622) (lf 100617059360903) (lf 100617059360903)) (node (lf 119311307530389) (lf 1130493675550572552) (lf 119311307530389) (lf 119311307530389)) (node (lf 140753663541484) (lf 9076861011850404134926) (lf 140753663541484) (lf 140753663541484)) (lf 138549740724348)) (node (node (lf 1071961176664227982) (lf 9371846803936382615596) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1728715) (lf 1062934733740933134) (lf 1728715) (lf 1728715)) (node (lf 14020088513050675216444) (lf 1153052357631524902) (lf 14020088513050675216444) (lf 14020088513050675216444)) (lf 138546786844700)))) (node (node (node (node (lf 1335443) (lf 1080958476085461020) (lf 1335443) (lf 1335443)) (node (lf 1098981675319574692) (lf 1135001672419639340) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510338135) (lf 85222217875478) (lf 6510338135) (lf 6510338135)) (node (lf 17249067261) (lf 8707908146763358076998) (lf 17249067261) (lf 17249067261))) (node (node (lf 13758472331) (lf 112161460944926) (lf 13758472331) (lf 13758472331)) (node (lf 614467) (lf 112162266267724) (lf 614467) (lf 614467)) (node (lf 16577847527) (lf 134150821412912) (lf 16577847527) (lf 16577847527)) (lf 3350935)) (node (node (lf 10478164980977407000588) (lf 139646433083422) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 100344827939109294114947084) (lf 1080976068271784012) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826572574799) (lf 140754334679156) (lf 69826572574799) (lf 69826572574799)) (lf 3416479)) (node (node (lf 3154485291) (lf 1080980470076670036) (lf 3154485291) (lf 3154485291)) (node (lf 135804653084887) (lf 1130538755527983112) (lf 135804653084887) (lf 135804653084887)) (node (lf 139104664330421) (lf 8781695095570539806740) (lf 139104664330421) (lf 139104664330421)) (lf 95663954616366))) (node (node (node (lf 11074183301) (lf 12080234524) (lf 11074183301) (lf 11074183301)) (node (lf 9076653868811560468630) (lf 918834391219273774) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585320401457315920) (lf 90170355744804) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3547567) (lf 9076861052532334362712) (lf 3547567) (lf 3547567))) (node (node (lf 9597722761) (lf 1080958476085461022) (lf 9597722761) (lf 9597722761)) (node (lf 47834058006599) (lf 1135023666410520660) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108474212521) (lf 1098987171132375110) (lf 128108474212521) (lf 128108474212521)) (lf 3277139)) (node (node (lf 1351717) (lf 98967590600748) (lf 1351717) (lf 1351717)) (node (lf 44535523156041) (lf 117654187327566) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203773452463) (lf 972852292208689160) (lf 140203773452463) (lf 140203773452463)) (lf 12215148572)) (node (node (lf 90673421238059478307651596) (lf 783720899605282860) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6510288983) (lf 1130512367516958732) (lf 6510288983) (lf 6510288983)) (node (lf 140204310323383) (lf 1153040261929697302) (lf 140204310323383) (lf 140204310323383)) (lf 12214599747))) (node (node (node (lf 11208302727) (lf 109957605818396) (lf 11208302727) (lf 11208302727)) (node (lf 2056383) (lf 9371864819434403758126) (lf 2056383) (lf 2056383)) (node (lf 1876069) (lf 140754334023716) (lf 1876069) (lf 1876069)) (lf 3359007)) (node (node (lf 117110136283283) (lf 12080234526) (lf 117110136283283) (lf 117110136283283)) (node (lf 57730333745223) (lf 112162400485452) (lf 57730333745223) (lf 57730333745223)) (node (lf 9224444023324234301610) (lf 138005219033168) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3440993)) (node (node (lf 8412526040113556504708) (lf 1135002774884286510) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16309199059) (lf 1144031961552781398) (lf 16309199059) (lf 16309199059)) (node (lf 62129722499121) (lf 8781316789903305113614) (lf 62129722499121) (lf 62129722499121)) (lf 138546787147806)) (node (node (lf 61026049777679) (lf 954863188104085548) (lf 61026049777679) (lf 61026049777679)) (node (lf 761939) (lf 1130493675953225742) (lf 761939) (lf 761939)) (node (lf 958553) (lf 140748494864420) (lf 958553) (lf 958553)) (lf 11274534940))) (node (node (node (lf 900812293645844612) (lf 1144030862041055260) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16980091061) (lf 1144009971320225838) (lf 16980091061) (lf 16980091061)) (node (lf 1876133) (lf 1107976778201088038) (lf 1876133) (lf 1876133)) (lf 3375405)) (node (node (lf 963870385950048390) (lf 109956397858846) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 14564270217) (lf 117659958771798) (lf 14564270217) (lf 14564270217)) (node (lf 139104396091621) (lf 1108013062084804712) (lf 139104396091621) (lf 139104396091621)) (lf 3211631)) (node (node (lf 6715398561535624495238) (lf 109962437705800) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14564368533) (lf 137997836484616) (lf 14564368533) (lf 14564368533)) (node (lf 7986913395) (lf 7969669061156398088212) (lf 7986913395) (lf 7986913395)) (lf 98967590559788)) (node (node (lf 167133284016174) (lf 918828888426643500) (lf 167133284016174) (lf 167133284016174)) (node (lf 1663131) (lf 140747891392526) (lf 1663131) (lf 1663131)) (node (lf 9445872513900345000124) (lf 130849266335792) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 12080971804))))) (node (node (node (node (node (lf 90119) (lf 131952670539804) (lf 90119) (lf 90119)) (node (lf 12148170899) (lf 963864884029276204) (lf 12148170899) (lf 12148170899)) (node (lf 8389402717) (lf 1130512368053829652) (lf 8389402717) (lf 8389402717)) (node (lf 14093884496544902529086) (lf 1062977062656868400) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 13624254603) (lf 131948912312348) (lf 13624254603) (lf 13624254603)) (node (lf 8523341855) (lf 12215287886) (lf 8523341855) (lf 8523341855)) (node (lf 7047274535) (lf 138001997414448) (lf 7047274535) (lf 7047274535)) (lf 3522863)) (node (node (lf 188425) (lf 954875276826345502) (lf 188425) (lf 188425)) (node (lf 5302231115) (lf 138550679928928) (lf 5302231115) (lf 5302231115)) (node (lf 132507057627309) (lf 1099008061853302892) (lf 132507057627309) (lf 132507057627309)) (lf 3408241)) (node (node (lf 92919941079177) (lf 1144024267790205000) (lf 92919941079177) (lf 92919941079177)) (node (lf 65426915254343) (lf 972862740790706184) (lf 65426915254343) (lf 65426915254343)) (node (lf 16309182643) (lf 747678907372978196) (lf 16309182643) (lf 16309182643)) (lf 94568939372588))) (node (node (node (lf 2483101701) (lf 900815587817930780) (lf 2483101701) (lf 2483101701)) (node (lf 100617327796375) (lf 100067639148590) (lf 100617327796375) (lf 100617327796375)) (node (lf 8523604055) (lf 1130522263792844822) (lf 8523604055) (lf 8523604055)) (node (lf 3187075) (lf 1098997064119550032) (lf 3187075) (lf 3187075))) (node (node (lf 1171471) (lf 138549740404766) (lf 1171471) (lf 1171471)) (node (lf 15369674953) (lf 1135019268364009548) (lf 15369674953) (lf 15369674953)) (node (lf 15503777959) (lf 17181925424) (lf 15503777959) (lf 15503777959)) (lf 3342663)) (node (node (lf 10551960982613777399830) (lf 1144030862041055262) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15906611405) (lf 8855401037858544992332) (lf 15906611405) (lf 15906611405)) (node (lf 69826438291535) (lf 7969660047360073564168) (lf 69826438291535) (lf 69826438291535)) (lf 3383707)) (node (node (lf 11745452171) (lf 1144031964371599446) (lf 11745452171) (lf 11745452171)) (node (lf 135804116066455) (lf 698139315498287116) (lf 135804116066455) (lf 135804116066455)) (node (lf 1103514964915290292) (lf 82468741185558) (lf 1103514964915290292) (lf 1103514964915290292)) (lf 116560312827939))) (node (node (node (lf 1543577607) (lf 139650057355292) (lf 1543577607) (lf 1543577607)) (node (lf 1007679) (lf 1080963977804906542) (lf 1007679) (lf 1007679)) (node (lf 1892581) (lf 1130522264732368932) (lf 1892581) (lf 1892581)) (lf 3293449)) (node (node (lf 1204243) (lf 918829986595848222) (lf 1204243) (lf 1204243)) (node (lf 98531217821735768159698950) (lf 1144031965176905814) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1049465172316979368) (lf 140750776918086) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3359063)) (node (node (lf 95119098552453) (lf 954857690277511212) (lf 95119098552453) (lf 95119098552453)) (node (lf 62128917192783) (lf 138546787385422) (lf 62128917192783) (lf 62128917192783)) (node (lf 1144046262788341934) (lf 1044909887320621064) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 131948912074780)) (node (node (lf 846771849111306380) (lf 900818893063913516) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 729173) (lf 1130531059214909452) (lf 729173) (lf 729173)) (node (lf 1144050111280234678) (lf 1153052356557783062) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 109957605818435))) (node (node (node (lf 11208417415) (lf 1080976068271767580) (lf 11208417415) (lf 11208417415)) (node (lf 2056363) (lf 1135002771931119662) (lf 2056363) (lf 2056363)) (node (lf 7315693605) (lf 91269867634726) (lf 7315693605) (lf 7315693605)) (lf 3522847)) (node (node (lf 116560313360516) (lf 138550545711134) (lf 116560313360516) (lf 116560313360516)) (node (lf 57729796874249) (lf 1135019268498227276) (lf 57729796874249) (lf 57729796874249)) (node (lf 68727060930637) (lf 1062968269717995608) (lf 68727060930637) (lf 68727060930637)) (lf 3195235)) (node (node (lf 1324114368157466630) (lf 12080971872) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1744981) (lf 1144046255204073568) (lf 1744981) (lf 1744981)) (node (lf 13577312605488242360368) (lf 140747018207246) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 109962438402120)) (node (node (lf 131403384971431) (lf 1144014372453990444) (lf 131403384971431) (lf 131403384971431)) (node (lf 1810635) (lf 891797947900542990) (lf 1810635) (lf 1810635)) (node (lf 2072827) (lf 972868784883367974) (lf 2072827) (lf 2072827)) (lf 109955994861596)))) (node (node (node (node (lf 1204357) (lf 98967589584924) (lf 1204357) (lf 1204357)) (node (lf 8929043885775664726162) (lf 954857685445673004) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8389369933) (lf 1062934734143586324) (lf 8389369933) (lf 8389369933)) (node (lf 141304358887647) (lf 1108015258624950320) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 24740957888523) (lf 1144046255204073500) (lf 24740957888523) (lf 24740957888523)) (node (lf 12819292335) (lf 138550680387708) (lf 12819292335) (lf 12819292335)) (node (lf 7986798663) (lf 138003205521456) (lf 7986798663) (lf 7986798663)) (lf 3309873)) (node (node (lf 5972860937) (lf 1135019264605519902) (lf 5972860937) (lf 5972860937)) (node (lf 15772246155) (lf 918844280381472840) (lf 15772246155) (lf 15772246155)) (node (lf 139104127393965) (lf 1099009161364930670) (lf 139104127393965) (lf 139104127393965)) (lf 3408249)) (node (node (lf 92919873962120) (lf 116559507521614) (lf 92919873962120) (lf 92919873962120)) (node (lf 65426781003799) (lf 1062934733338279944) (lf 65426781003799) (lf 65426781003799)) (node (lf 8389566565) (lf 8781541973183208931348) (lf 8389566565) (lf 8389566565)) (lf 94564442988588))) (node (node (node (lf 9463472261) (lf 963865983540641820) (lf 9463472261) (lf 9463472261)) (node (lf 135802505322663) (lf 954862088726675502) (lf 135802505322663) (lf 135802505322663)) (node (lf 8523603999) (lf 1071941933532561430) (lf 8523603999) (lf 8523603999)) (node (lf 3260675) (lf 1071984262045827152) (lf 3260675) (lf 3260675))) (node (node (lf 43432789794823) (lf 100067101212702) (lf 43432789794823) (lf 43432789794823)) (node (lf 15369609349) (lf 12080382030) (lf 15369609349) (lf 15369609349)) (node (lf 7584161865) (lf 1130522267014070342) (lf 7584161865) (lf 7584161865)) (lf 3457357)) (node (node (lf 319523) (lf 131948912312350) (lf 319523) (lf 319523)) (node (lf 61028331806791) (lf 1135019264605683788) (lf 61028331806791) (lf 61028331806791)) (node (lf 110620845065368920025317422) (lf 675614714117668872) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3539327)) (node (node (lf 1417261) (lf 1135039058768003184) (lf 1417261) (lf 1417261)) (node (lf 9076770979996205891734) (lf 738675560435449868) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800679) (lf 1098960780235505686) (lf 8523800679) (lf 8523800679)) (lf 12080382019))) (node (node (node (lf 2617368583) (lf 116560447045660) (lf 2617368583) (lf 2617368583)) (node (lf 1548467) (lf 900815589428756526) (lf 1548467) (lf 1548467)) (node (lf 1925351) (lf 1130533259848810532) (lf 1925351) (lf 1925351)) (lf 3244301)) (node (node (lf 14161191059) (lf 95663954444318) (lf 14161191059) (lf 14161191059)) (node (lf 126457260597382) (lf 1135039059573309552) (lf 126457260597382) (lf 126457260597382)) (node (lf 7449976939) (lf 127553751547984) (lf 7449976939) (lf 7449976939)) (lf 3359067)) (node (node (lf 125905424130181) (lf 1144008874627416108) (lf 125905424130181) (lf 125905424130181)) (node (lf 62128917192777) (lf 1144052852273938510) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946257) (lf 738667310071709708) (lf 62129856946257) (lf 62129856946257)) (lf 94568939094046)) (node (node (lf 8707709974640019669132) (lf 963869287847215148) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 729161) (lf 1130534357749841932) (lf 729161) (lf 729161)) (node (lf 7986913385) (lf 891802891542118436) (lf 7986913385) (lf 7986913385)) (lf 117653516173347))) (node (node (node (lf 1122313) (lf 117653516173340) (lf 1122313) (lf 1122313)) (node (lf 4094009373) (lf 9371900848231422787630) (lf 4094009373) (lf 4094009373)) (node (lf 1908965) (lf 1044926383417786406) (lf 1908965) (lf 1908965)) (lf 3309861)) (node (node (lf 5838725143) (lf 12214452254) (lf 5838725143) (lf 5838725143)) (node (lf 14564270279) (lf 131953610063950) (lf 14564270279) (lf 14564270279)) (node (lf 68726792429613) (lf 140751984877656) (lf 68726792429613) (lf 68726792429613)) (lf 3178857)) (node (node (lf 100616656707719) (lf 112162401222732) (lf 100616656707719) (lf 100616656707719)) (node (lf 12544308436063486623764) (lf 698139315229851656) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 141303419363561) (lf 8560262105793049591822) (lf 141303419363561) (lf 141303419363561)) (lf 11275075619)) (node (node (lf 1071961176664260774) (lf 900814489917128748) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1827019) (lf 972862741193359374) (lf 1827019) (lf 1827019)) (node (lf 2072701) (lf 8781623047872106397734) (lf 2072701) (lf 2072701)) (lf 117653515780124)))) (node (node (node (node (lf 1335431) (lf 94563234840604) (lf 1335431) (lf 1335431)) (node (lf 103915996881045) (lf 9298122878036193493036) (lf 103915996881045) (lf 103915996881045)) (node (lf 16980353237) (lf 140754333892628) (lf 16980353237) (lf 16980353237)) (node (lf 9445881521099197104318) (lf 1071965570347958342) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 42334217805837) (lf 12080971806) (lf 42334217805837) (lf 42334217805837)) (node (lf 2105533) (lf 1080973873812209736) (lf 2105533) (lf 2105533)) (node (lf 16577798375) (lf 138004547862576) (lf 16577798375) (lf 16577798375)) (lf 3391803)) (node (node (lf 253979) (lf 6443089950) (lf 253979) (lf 253979)) (node (lf 59928820162573) (lf 8855401035659521736776) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298240007368015970476) (lf 140754334629998) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3219847)) (node (node (lf 127554691580040) (lf 138549740404814) (lf 127554691580040) (lf 127554691580040)) (node (lf 103367511432038939215151126) (lf 1098963530357309448) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 134706483601589) (lf 1098959680724140052) (lf 134706483601589) (lf 134706483601589)) (lf 100067235446819))) (node (node (node (lf 10000375941) (lf 1144009971319816220) (lf 10000375941) (lf 10000375941)) (node (lf 1107989974220161174) (lf 1135006073821823022) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12986944728738600517712) (lf 1130538756467507222) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3449251) (lf 1099009158747635792) (lf 3449251) (lf 3449251))) (node (node (lf 11745222795) (lf 954857684640038942) (lf 11745222795) (lf 11745222795)) (node (lf 125358554284164) (lf 963886880570130516) (lf 125358554284164) (lf 125358554284164)) (node (lf 128108608430249) (lf 1130533262130511942) (lf 128108608430249) (lf 128108608430249)) (lf 3178833)) (node (node (lf 1368227) (lf 1144046255204073502) (lf 1368227) (lf 1368227)) (node (lf 61028197523471) (lf 116554675683406) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192058031) (lf 8781325793804024987656) (lf 132507192058031) (lf 132507192058031)) (lf 94568939094044)) (node (node (lf 59926672416781) (lf 7527055302971760164908) (lf 59926672416781) (lf 59926672416781)) (node (lf 53332287348821) (lf 85221546786828) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310421687) (lf 1071939182068891670) (lf 140204310421687) (lf 140204310421687)) (lf 139650057658494))) (node (node (node (lf 4765048839) (lf 138550679928860) (lf 4765048839) (lf 4765048839)) (node (lf 1564851) (lf 918829987938271278) (lf 1564851) (lf 1564851)) (node (lf 1925283) (lf 1107975678689460260) (lf 1925283) (lf 1925283)) (lf 3473693)) (node (node (lf 1946329107) (lf 12215287838) (lf 1946329107) (lf 1946329107)) (node (lf 48933703852103) (lf 109963377377352) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040943819) (lf 130852286480464) (lf 16040943819) (lf 16040943819)) (lf 3318163)) (node (node (lf 125906229436549) (lf 963865989043896366) (lf 125906229436549) (lf 125906229436549)) (node (lf 7718232147) (lf 1144030862041153620) (lf 7718232147) (lf 7718232147)) (node (lf 62129856716849) (lf 1071933684510752780) (lf 62129856716849) (lf 62129856716849)) (lf 5235040286)) (node (node (lf 61026184060967) (lf 1144013272942362668) (lf 61026184060967) (lf 61026184060967)) (node (lf 14564376776) (lf 698140415144149006) (lf 14564376776) (lf 14564376776)) (node (lf 974937) (lf 1071946878650286116) (lf 974937) (lf 974937)) (lf 131948912312387))) (node (node (node (lf 110512261111943) (lf 139646433083420) (lf 110512261111943) (lf 110512261111943)) (node (lf 1548461) (lf 9371909855430677545006) (lf 1548461) (lf 1548461)) (node (lf 15906676901) (lf 1071947981182058534) (lf 15906676901) (lf 15906676901)) (lf 3309863)) (node (node (lf 100065692762246) (lf 131953610063902) (lf 100065692762246) (lf 100065692762246)) (node (lf 119310502125705) (lf 1080980471016194132) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104127639757) (lf 1071984265065775208) (lf 139104127639757) (lf 139104127639757)) (lf 3342697)) (node (node (lf 127005875364007) (lf 12215189600) (lf 127005875364007) (lf 127005875364007)) (node (lf 134705007239381) (lf 747682759421771784) (lf 134705007239381) (lf 134705007239381)) (node (lf 140753663541480) (lf 1153052356020912142) (lf 140753663541480) (lf 140753663541480)) (lf 139649252352126)) (node (node (lf 8781505959233624260750) (lf 918828887218683948) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 2056403) (lf 1071941932995690510) (lf 2056403) (lf 2056403)) (node (lf 14020088513050138345532) (lf 118753162035248) (lf 14020088513050138345532) (lf 14020088513050138345532)) (lf 139646432690204)))) (node (node (node (node (lf 729663413244969092) (lf 1135001672419213340) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 1098981675319574676) (lf 1144008871808598060) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6510338127) (lf 137998776008726) (lf 6510338127) (lf 6510338127)) (node (lf 17249067249) (lf 9076861042636729712710) (lf 17249067249) (lf 17249067249))) (node (node (lf 11610988677) (lf 116559507521566) (lf 11610988677) (lf 11610988677)) (node (lf 680003) (lf 954875283268862028) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 138005084799024) (lf 16040911047) (lf 16040911047)) (lf 3547567)) (node (node (lf 10478164998020038606868) (lf 963886874261880862) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12249124504285802504204) (lf 1135019264605536332) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 69826572574767) (lf 140754334695542) (lf 69826572574767) (lf 69826572574767)) (lf 3473789)) (node (node (lf 90068884478223274941366282) (lf 1135023665605214292) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 135804250415303) (lf 140747891343368) (lf 135804250415303) (lf 135804250415303)) (node (lf 134705544077493) (lf 9003056024455457079316) (lf 134705544077493) (lf 134705544077493)) (lf 1135002771930857507))) (node (node (node (lf 1220741) (lf 117659824472092) (lf 1220741) (lf 1220741)) (node (lf 516157) (lf 100067235708974) (lf 516157) (lf 516157)) (node (lf 1585320401323098192) (lf 137999715532836) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3383707) (lf 8781713156148537688168) (lf 3383707) (lf 3383707))) (node (node (lf 1171597) (lf 1135001672419213342) (lf 1171597) (lf 1171597)) (node (lf 56630687948871) (lf 1144030865665278036) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506789159081) (lf 1130537660177088582) (lf 132506789159081) (lf 132506789159081)) (lf 3293523)) (node (node (lf 1315075282931302404) (lf 100067102228524) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 53331750412365) (lf 1080981565829988430) (lf 53331750412365) (lf 53331750412365)) (node (lf 1144046262788374758) (lf 891787498379329544) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 112155286855708)) (node (node (lf 130303739125925) (lf 8855220876281263800364) (lf 130303739125925) (lf 130303739125925)) (node (lf 729175) (lf 85221547048972) (lf 729175) (lf 729175)) (node (lf 140204310192311) (lf 8781695096670051434518) (lf 140204310192311) (lf 140204310192311)) (lf 138550679928867))) (node (node (node (lf 13355786375) (lf 1135017065582231580) (lf 13355786375) (lf 13355786375)) (node (lf 1466539) (lf 954858784151945262) (lf 1466539) (lf 1466539)) (node (lf 7315726437) (lf 91269867372582) (lf 7315726437) (lf 7315726437)) (lf 3408159)) (node (node (lf 117110136283269) (lf 116560312827934) (lf 117110136283269) (lf 117110136283269)) (node (lf 48933166964745) (lf 954875283403079756) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941613) (lf 17181139024) (lf 1941613) (lf 1941613)) (lf 3473761)) (node (node (lf 1368103) (lf 1144009974139043886) (lf 1368103) (lf 1368103)) (node (lf 14295916691) (lf 9298239994716249522262) (lf 14295916691) (lf 14295916691)) (node (lf 62129454063665) (lf 675618014800035854) (lf 62129454063665) (lf 62129454063665)) (lf 139646432993310)) (node (node (lf 91277957943850287122169894) (lf 963870387358842924) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 761931) (lf 747682759824424974) (lf 761931) (lf 761931)) (node (lf 860249) (lf 9076861023945032040484) (lf 860249) (lf 860249)) (lf 94560953024540))) (node (node (node (lf 1006739467) (lf 117654187327516) (lf 1006739467) (lf 1006739467)) (node (lf 16980091053) (lf 9298239972726016966702) (lf 16980091053) (lf 16980091053)) (node (lf 1892455) (lf 1130538757541249062) (lf 1892455) (lf 1892455)) (lf 3391789)) (node (node (lf 117659959222406) (lf 109957605818398) (lf 117659959222406) (lf 117659959222406)) (node (lf 15638012041) (lf 1080981570527821910) (lf 15638012041) (lf 15638012041)) (node (lf 132507057823949) (lf 1130538761970434152) (lf 132507057823949) (lf 132507057823949)) (lf 3285391)) (node (node (lf 8486322024707362447522) (lf 963880282695057480) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 134704738771093) (lf 891797947497889800) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986896979) (lf 8707538824106122330132) (lf 7986896979) (lf 7986896979)) (lf 98967589773356)) (node (node (lf 167133284016172) (lf 8855355984270085161004) (lf 167133284016172) (lf 167133284016172)) (node (lf 9224371956932425629850) (lf 140754333843470) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445872513899808129212) (lf 17180524592) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 12215189532))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 138549740404764) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16308936883) (lf 94564443078700) (lf 16308936883) (lf 16308936883)) (node (lf 6510321693) (lf 85222083919892) (lf 6510321693) (lf 6510321693)) (node (lf 14093884496544902398014) (lf 1071984262045827120) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11476787339) (lf 138546787385372) (lf 11476787339) (lf 11476787339)) (node (lf 1564855) (lf 117659959459926) (lf 1564855) (lf 1564855)) (node (lf 7986864231) (lf 10402529328) (lf 7986864231) (lf 7986864231)) (lf 3178801)) (node (node (lf 5972877321) (lf 963882476215304222) (lf 5972877321) (lf 5972877321)) (node (lf 99740291179273090748661770) (lf 139650191573088) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139104127590605) (lf 1130537662727225452) (lf 139104127590605) (lf 139104127590605)) (lf 3457393)) (node (node (lf 128104447402149) (lf 963882481718313036) (lf 128104447402149) (lf 128104447402149)) (node (lf 48934106488855) (lf 1130522262853320712) (lf 48934106488855) (lf 48934106488855)) (node (lf 9224480056519836713138) (lf 81369229557780) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 954857689941966892))) (node (node (node (lf 1409392645) (lf 918829986595848220) (lf 1409392645) (lf 1409392645)) (node (lf 135801968418983) (lf 900818893198131246) (lf 135801968418983) (lf 135801968418983)) (node (lf 6376054815) (lf 1044920335768289302) (lf 6376054815) (lf 6376054815)) (node (lf 3195139) (lf 1108004263508508752) (lf 3195139) (lf 3195139))) (node (node (lf 25840603750411) (lf 139649252048926) (lf 25840603750411) (lf 25840603750411)) (node (lf 14295834757) (lf 1144026467618766924) (lf 14295834757) (lf 14295834757)) (node (lf 9076870068535266164902) (lf 108862053679174) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457353)) (node (node (lf 10551960982613777399822) (lf 1080981565829988382) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 14832738445) (lf 9298122895628379537484) (lf 14832738445) (lf 14832738445)) (node (lf 69826438291503) (lf 8707529810309797806088) (lf 69826438291503) (lf 69826438291503)) (lf 3408255)) (node (node (lf 15772016811) (lf 131952670539872) (lf 15772016811) (lf 15772016811)) (node (lf 9076798002144061571270) (lf 1130484879725854732) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135041811574325428) (lf 972859988790083606) (lf 1135041811574325428) (lf 1135041811574325428)) (lf 117659824472099))) (node (node (node (lf 2617319431) (lf 109963377180700) (lf 2617319431) (lf 2617319431)) (node (lf 417835) (lf 1135007173333450798) (lf 417835) (lf 417835)) (node (lf 1925349) (lf 1044925283906158628) (lf 1925349) (lf 1925349)) (lf 3326217)) (node (node (lf 1543675923) (lf 95662746484766) (lf 1543675923) (lf 1543675923)) (node (lf 118210990497927) (lf 131953475846240) (lf 118210990497927) (lf 118210990497927)) (node (lf 1080992019110232232) (lf 140754334302278) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3408215)) (node (node (lf 125905692598437) (lf 94569275064364) (lf 125905692598437) (lf 125905692598437)) (node (lf 53331750395977) (lf 139646433230926) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144045712696983726) (lf 1071931485487497224) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 138546787147804)) (node (node (lf 1062952877763674276) (lf 918833291573428268) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 6510288969) (lf 1062934733606715404) (lf 6510288969) (lf 6510288969)) (node (lf 1112522164304265398) (lf 747687703466000420) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 1080973872671359048))) (node (node (node (lf 13355901063) (lf 1135019264605519900) (lf 13355901063) (lf 13355901063)) (node (lf 2056347) (lf 1144009971320078382) (lf 2056347) (lf 2056347)) (node (lf 7852564517) (lf 137999850012710) (lf 7852564517) (lf 7852564517)) (lf 3178789)) (node (node (lf 1237015) (lf 139650057355294) (lf 1237015) (lf 1237015)) (node (lf 57730333745161) (lf 1144026467752984652) (lf 57730333745161) (lf 57730333745161)) (node (lf 68727060930605) (lf 1071975468972752984) (lf 68727060930605) (lf 68727060930605)) (lf 3228003)) (node (node (lf 100617059377319) (lf 138550546071676) (lf 100617059377319) (lf 100617059377319)) (node (lf 64327403610133) (lf 1144052852273938528) (lf 64327403610133) (lf 64327403610133)) (node (lf 13577312604388730732592) (lf 972855590743834638) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 112161461657676)) (node (node (lf 131403384971407) (lf 7527172396562072010796) (lf 131403384971407) (lf 131403384971407)) (node (lf 2056413) (lf 1130512367651176462) (lf 2056413) (lf 2056413)) (node (lf 2089211) (lf 1044926379995037734) (lf 2089211) (lf 2089211)) (lf 112155286552604)))) (node (node (node (node (lf 1335429) (lf 100067101212700) (lf 1335429) (lf 1335429)) (node (lf 99517816152213) (lf 9298113870836938735660) (lf 99517816152213) (lf 99517816152213)) (node (lf 6241755165) (lf 1071941933398343700) (lf 6241755165) (lf 6241755165)) (node (lf 9445881521099734106334) (lf 140753461166128) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 42333143932939) (lf 1144052852273938460) (lf 42333143932939) (lf 42333143932939)) (node (lf 17114325175) (lf 139650192015486) (lf 17114325175) (lf 17114325175)) (node (lf 7986798631) (lf 127553751547952) (lf 7986798631) (lf 7986798631)) (lf 3277107)) (node (node (lf 729109) (lf 1144026463994478622) (lf 729109) (lf 729109)) (node (lf 128656552321162) (lf 109957605867592) (lf 128656552321162) (lf 128656552321162)) (node (lf 9298240007368016167116) (lf 1130537662861443182) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3424633)) (node (node (lf 127554691580068) (lf 117659019165774) (lf 127554691580068) (lf 127554691580068)) (node (lf 65426780905495) (lf 1130533257969762312) (lf 65426780905495) (lf 65426780905495)) (node (lf 8389566549) (lf 972858889278717972) (lf 8389566549) (lf 8389566549)) (lf 1080958479508570156))) (node (node (node (lf 10000343173) (lf 95663954444316) (lf 10000343173) (lf 10000343173)) (node (lf 135801968320663) (lf 963869287981432878) (lf 135801968320663) (lf 135801968320663)) (node (lf 17114587351) (lf 1130534358420930582) (lf 17114587351) (lf 17114587351)) (node (lf 3293443) (lf 1108013059601662032) (lf 3293443) (lf 3293443))) (node (node (lf 43433863667727) (lf 900814488306286622) (lf 43433863667727) (lf 43433863667727)) (node (lf 125358554317000) (lf 131953475846222) (lf 125358554317000) (lf 125358554317000)) (node (lf 13282160193960349040712) (lf 1044943975603830854) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3359055)) (node (node (lf 352291) (lf 138546787385374) (lf 352291) (lf 352291)) (node (lf 44535523106831) (lf 9298239989218691383372) (lf 44535523106831) (lf 44535523106831)) (node (lf 140203907735787) (lf 675614716265152520) (lf 140203907735787) (lf 140203907735787)) (lf 12080930883)) (node (node (lf 59926403964941) (lf 1144046258022760560) (lf 59926403964941) (lf 59926403964941)) (node (lf 9076798002144061472918) (lf 1130493675819008012) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523800663) (lf 140747555078166) (lf 8523800663) (lf 8523800663)) (lf 131953475846179))) (node (node (node (lf 4764852231) (lf 117659958689820) (lf 4764852231) (lf 4764852231)) (node (lf 1548459) (lf 9298059828740921819182) (lf 1548459) (lf 1548459)) (node (lf 1990887) (lf 1071946881670430756) (lf 1990887) (lf 1990887)) (lf 3244303)) (node (node (lf 12013723795) (lf 1080959575597105182) (lf 12013723795) (lf 12013723795)) (node (lf 1035945575462789254) (lf 1144046258828066928) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16040960235) (lf 138004279394384) (lf 16040960235) (lf 16040960235)) (lf 3391835)) (node (node (lf 99517413499013) (lf 100067236446254) (lf 99517413499013) (lf 99517413499013)) (node (lf 12396716465226540220488) (lf 963886874932985940) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129856946225) (lf 1153011673955860492) (lf 62129856946225) (lf 62129856946225)) (lf 12080930846)) (node (node (lf 1062952877763625100) (lf 98967590010924) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 119311441764553) (lf 1130537656284774412) (lf 119311441764553) (lf 119311441764553)) (node (lf 7986913369) (lf 972867685371740196) (lf 7986913369) (lf 7986913369)) (lf 6443089987))) (node (node (node (lf 1188989884648439812) (lf 6443089948) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8389107757) (lf 963865984212058158) (lf 8389107757) (lf 8389107757)) (node (lf 15638241445) (lf 1130531060959739942) (lf 15638241445) (lf 15638241445)) (lf 3162407)) (node (node (lf 47830836371463) (lf 116560447045662) (lf 47830836371463) (lf 47830836371463)) (node (lf 15638012103) (lf 138550679928910) (lf 15638012103) (lf 15638012103)) (node (lf 68726792233005) (lf 140754334449752) (lf 68726792233005) (lf 68726792233005)) (lf 3211625)) (node (node (lf 127005875314855) (lf 12215189582) (lf 127005875314855) (lf 127005875314855)) (node (lf 12544308438262711230484) (lf 698140414741495816) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 141303419347177) (lf 8781623034677966864398) (lf 141303419347177) (lf 141303419347177)) (lf 11275624544)) (node (node (lf 1071952929991475342) (lf 8855337969871575646252) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 2056415) (lf 1044920335231418382) (lf 2056415) (lf 2056415)) (node (lf 14020088513050675347548) (lf 1153040263003439142) (lf 14020088513050675347548) (lf 14020088513050675347548)) (lf 6442696732)))) (node (node (node (node (lf 1204363) (lf 963864884028997660) (lf 1204363) (lf 1204363)) (node (lf 134702322458773) (lf 9371909854331165917228) (lf 134702322458773) (lf 134702322458773)) (node (lf 16980353229) (lf 738675561106538518) (lf 16980353229) (lf 16980353229)) (node (lf 9408965512754617893054) (lf 8560262136579375169606) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 9887797121270128132100) (lf 12215189534) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 17181425852) (lf 1135017069340753992) (lf 17181425852) (lf 17181425852)) (node (lf 15638257863) (lf 130852286480432) (lf 15638257863) (lf 15638257863)) (lf 3506491)) (node (node (lf 1269907) (lf 131948912164894) (lf 1269907) (lf 1269907)) (node (lf 12249124504285802504266) (lf 1135017065582428232) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 9298240007367613317292) (lf 1130538762775740532) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3375485)) (node (node (lf 127554691563656) (lf 139649252048974) (lf 127554691563656) (lf 127554691563656)) (node (lf 103367511432038939215052822) (lf 1130537656016338952) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104664461525) (lf 9002983966861419020308) (lf 139104664461525) (lf 139104664461525)) (lf 95662746484771))) (node (node (node (lf 11074117765) (lf 12215287836) (lf 11074117765) (lf 11074117765)) (node (lf 1107986125593821334) (lf 1144013273076580398) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1585320401457348696) (lf 140754333909014) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3482023) (lf 140753461166160) (lf 3482023) (lf 3482023))) (node (node (lf 11745222791) (lf 963864884028997662) (lf 11745222791) (lf 11745222791)) (node (lf 125358554316932) (lf 116560312926292) (lf 125358554316932) (lf 125358554316932)) (node (lf 132506789388489) (lf 1071965573368102982) (lf 132506789388489) (lf 132506789388489)) (lf 3244369)) (node (node (lf 1400995) (lf 1144052852273938462) (lf 1400995) (lf 1400995)) (node (lf 100949364644900102929465414) (lf 1080980466318344270) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203907735727) (lf 1153003977105915912) (lf 140203907735727) (lf 140203907735727)) (lf 12079882268)) (node (node (lf 59926403915789) (lf 783720898397323308) (lf 59926403915789) (lf 59926403915789)) (node (lf 5973401685) (lf 137998104920076) (lf 5973401685) (lf 5973401685)) (node (lf 135805995245751) (lf 8781623039076013375510) (lf 135805995245751) (lf 135805995245751)) (lf 112162400469027))) (node (node (node (lf 9597689991) (lf 139650191573020) (lf 9597689991) (lf 9597689991)) (node (lf 1564843) (lf 8855355985369596788782) (lf 1564843) (lf 1564843)) (node (lf 1990819) (lf 1130538757407031332) (lf 1990819) (lf 1990819)) (lf 3490077)) (node (node (lf 1946329093) (lf 109963242962974) (lf 1946329093) (lf 1946329093)) (node (lf 57729796874311) (lf 1080973873946427464) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943787) (lf 138004682096720) (lf 16040943787) (lf 16040943787)) (lf 3375457)) (node (node (lf 8412490009117514285188) (lf 95668786692142) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 102158438002440724053245970) (lf 9372026969911710318676) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129722695761) (lf 9076861010750892507148) (lf 62129722695761) (lf 62129722695761)) (lf 116553870237726)) (node (node (lf 61026184060943) (lf 918834391085056044) (lf 61026184060943) (lf 61026184060943)) (node (lf 14564360392) (lf 1130485979371716622) (lf 14564360392) (lf 14564360392)) (node (lf 7852597337) (lf 1098968476817162276) (lf 7852597337) (lf 7852597337)) (lf 138546787385411))) (node (node (node (lf 11342520453) (lf 1080980466318344220) (lf 11342520453) (lf 11342520453)) (node (lf 2072765) (lf 1080959575597514798) (lf 2072765) (lf 2072765)) (node (lf 2007269) (lf 1130534359494672422) (lf 2007269) (lf 2007269)) (lf 3326247)) (node (node (lf 117657878806662) (lf 138550679928862) (lf 117657878806662) (lf 117657878806662)) (node (lf 128106595147913) (lf 1135023666544738388) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127639725) (lf 1130534363923857512) (lf 139104127639725) (lf 139104127639725)) (lf 3244397)) (node (node (lf 127005338427527) (lf 138550680289404) (lf 127005338427527) (lf 127005338427527)) (node (lf 121510599237781) (lf 1130494775062216712) (lf 121510599237781) (lf 121510599237781)) (node (lf 140753663525096) (lf 675621311187435540) (lf 140753663525096) (lf 140753663525096)) (lf 783720904101576748)) (node (node (lf 62125695688749) (lf 7822338316140471222316) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728667) (lf 1130534357884059662) (lf 1728667) (lf 1728667)) (node (lf 141304224719085) (lf 127550328799280) (lf 141304224719085) (lf 141304224719085)) (lf 94569274638364)))) (node (node (node (node (lf 1089541) (lf 1144008871808172060) (lf 1089541) (lf 1089541)) (node (lf 1098977826827436180) (lf 9298239971626505338924) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8523620447) (lf 891797948437413910) (lf 8523620447) (lf 8523620447)) (node (lf 17249050865) (lf 1044953867785797712) (lf 17249050865) (lf 17249050865))) (node (node (lf 13758472325) (lf 117659019165726) (lf 13758472325) (lf 13758472325)) (node (lf 14295867593) (lf 963882482523619404) (lf 14295867593) (lf 14295867593)) (node (lf 16040911015) (lf 135250333057072) (lf 16040911015) (lf 16040911015)) (lf 3162439)) (node (node (lf 10478164998020038606860) (lf 116554675683358) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 15906480331) (lf 1144026463994495052) (lf 15906480331) (lf 15906480331)) (node (lf 62129856700463) (lf 8781289765007005958152) (lf 62129856700463) (lf 62129856700463)) (lf 3506557)) (node (node (lf 11745468587) (lf 117659019247702) (lf 11745468587) (lf 11745468587)) (node (lf 119311441649815) (lf 140754333794312) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135041812513980628) (lf 9076861015148939018260) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 12215287971))) (node (node (node (lf 1351813) (lf 12080381980) (lf 1351813) (lf 1351813)) (node (lf 1007677) (lf 954863188238303278) (lf 1007677) (lf 1007677)) (node (lf 843877) (lf 891802896575283236) (lf 843877) (lf 843877)) (node (lf 3178761) (lf 9076861061328427384936) (lf 3178761) (lf 3178761))) (node (node (lf 1171593) (lf 1144008871808172062) (lf 1171593) (lf 1171593)) (node (lf 98530627489893313900199942) (lf 117659824554070) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1080992019110461640) (lf 1107994370387132486) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3342675)) (node (node (lf 10773348923200854310916) (lf 900814494748966956) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 62127843434573) (lf 1135024762163740750) (lf 62127843434573) (lf 62127843434573)) (node (lf 9372026984762366017710) (lf 7969885227341442498568) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 5235040284)) (node (node (lf 130303739125901) (lf 9297942734051098345516) (lf 130303739125901) (lf 130303739125901)) (node (lf 53332287332425) (lf 137998105182220) (lf 53332287332425) (lf 53332287332425)) (node (lf 135805189939383) (lf 9003056025554968707094) (lf 135805189939383) (lf 135805189939383)) (lf 138550680248444))) (node (node (node (lf 10134610055) (lf 1144024264971190300) (lf 10134610055) (lf 10134610055)) (node (lf 1466523) (lf 963865983540903982) (lf 1466523) (lf 1466523)) (node (lf 7852597349) (lf 137999849750566) (lf 7852597349) (lf 7852597349)) (lf 3440927)) (node (node (lf 98966046916740) (lf 117659824472094) (lf 98966046916740) (lf 98966046916740)) (node (lf 57729259986953) (lf 963882482657837132) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792478797) (lf 17181925456) (lf 68726792478797) (lf 68726792478797)) (lf 3490145)) (node (node (lf 1324083581831888902) (lf 12215287976) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 16309215443) (lf 9372026971011221946454) (lf 16309215443) (lf 16309215443)) (node (lf 13577312605488510992464) (lf 738668409583337486) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 94569275613228)) (node (node (lf 91277957943850287122169870) (lf 100067101638700) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 104576584825608356753915930) (lf 1130494775464869902) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1693418338862825560) (lf 91264834207782) (lf 1693418338862825560) (lf 1693418338862825560)) (lf 95660598870044))) (node (node (node (lf 5033287691) (lf 1080981565829988380) (lf 5033287691) (lf 5033287691)) (node (lf 1564735) (lf 9372026949020989390894) (lf 1564735) (lf 1564735)) (node (lf 7449944167) (lf 140748629696550) (lf 7449944167) (lf 7449944167)) (lf 3457325)) (node (node (lf 963870385950048390) (lf 1080973869248479262) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 128107668906121) (lf 1135024766056366166) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507057823917) (lf 140754334580840) (lf 132507057823917) (lf 132507057823917)) (lf 3309935)) (node (node (lf 8486285992611741450374) (lf 109962437853256) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16443416725) (lf 1130512367248523272) (lf 16443416725) (lf 16443416725)) (node (lf 16577896691) (lf 8781325800401094754324) (lf 16577896691) (lf 16577896691)) (lf 900814494413422636)) (node (node (lf 1466419) (lf 9298077842039919706156) (lf 1466419) (lf 1466419)) (node (lf 1810525) (lf 738675560972320788) (lf 1810525) (lf 1810525)) (node (lf 9335178535360133824700) (lf 1044953867785797680) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 11274928156))))) (node (node (node (node (node (lf 1106053) (lf 139649252048924) (lf 1106053) (lf 1106053)) (node (lf 12282388627) (lf 1080958476085739564) (lf 12282388627) (lf 12282388627)) (node (lf 8389369941) (lf 1044920335634071572) (lf 8389369941) (lf 8389369941)) (node (lf 14093884496544365527102) (lf 140753058463792) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 7453250302387237781643) (lf 139646433230876) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1564847) (lf 12215287904) (lf 1564847) (lf 1564847)) (node (lf 7449927751) (lf 16844980272) (lf 7449927751) (lf 7449927751)) (lf 3211569)) (node (node (lf 729111) (lf 112156629106718) (lf 729111) (lf 729111)) (node (lf 15772262603) (lf 1135039059707527280) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590573) (lf 1108015261108060268) (lf 139104127590573) (lf 139104127590573)) (lf 3482023)) (node (node (lf 128104447402121) (lf 112161461108812) (lf 128104447402121) (lf 128104447402121)) (node (lf 65426915254295) (lf 1044920334828765192) (lf 65426915254295) (lf 65426915254295)) (node (lf 2007157) (lf 1071938082557001748) (lf 2007157) (lf 2007157)) (lf 963864884028997667))) (node (node (node (lf 2483134469) (lf 95662746484764) (lf 2483134469) (lf 2483134469)) (node (lf 135801968418967) (lf 918833291707645998) (lf 135801968418967) (lf 135801968418967)) (node (lf 8523604047) (lf 1130531059885998102) (lf 8523604047) (lf 8523604047)) (node (lf 3219847) (lf 140751984590928) (lf 3219847) (lf 3219847))) (node (node (lf 43432789794827) (lf 783720896249823262) (lf 43432789794827) (lf 43432789794827)) (node (lf 15369674957) (lf 116560312827982) (lf 15369674957) (lf 15369674957)) (node (lf 1908841) (lf 138001997496390) (lf 1908841) (lf 1908841)) (lf 3244363)) (node (node (lf 1335331) (lf 1135024762163740702) (lf 1335331) (lf 1335331)) (node (lf 15906480269) (lf 9371909871923351961676) (lf 15906480269) (lf 15906480269)) (node (lf 69826438094895) (lf 9002677715489687502856) (lf 69826438094895) (lf 69826438094895)) (lf 3473791)) (node (node (lf 15771984011) (lf 138549740404832) (lf 15771984011) (lf 15771984011)) (node (lf 8191327264458147414166) (lf 698140415009931276) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023543) (lf 1044917583901753366) (lf 2023543) (lf 2023543)) (lf 12080381987))) (node (node (node (lf 4764803079) (lf 112162400469020) (lf 4764803079) (lf 4764803079)) (node (lf 94905178124558540946620442) (lf 1144014372588208174) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1990885) (lf 1130531060825522212) (lf 1990885) (lf 1990885)) (lf 3178765)) (node (node (lf 3422740499) (lf 954858784151683102) (lf 3422740499) (lf 3422740499)) (node (lf 126458200129735) (lf 138550545711200) (lf 126458200129735) (lf 126458200129735)) (node (lf 1080992018976014504) (lf 118757658394704) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3424599)) (node (node (lf 99517145063557) (lf 1080958479844114476) (lf 99517145063557) (lf 99517145063557)) (node (lf 62127843418185) (lf 1135039055815114830) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974385) (lf 8560262102494514708488) (lf 1974385) (lf 1974385)) (lf 139646432993308)) (node (node (lf 1062944631225090188) (lf 98967589863468) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6510288969) (lf 1130533258238197772) (lf 6510288969) (lf 6510288969)) (node (lf 1144050110474928310) (lf 90165322580004) (lf 1144050110474928310) (lf 1144050110474928310)) (lf 112155421147171))) (node (node (node (lf 13356032135) (lf 1144026463994478620) (lf 13356032135) (lf 13356032135)) (node (lf 9224227824150015983770) (lf 954858784957300782) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15906709733) (lf 972868789379727398) (lf 15906709733) (lf 15906709733)) (lf 3195173)) (node (node (lf 2080563219) (lf 109963377180702) (lf 2080563219) (lf 2080563219)) (node (lf 12101532535098593321030) (lf 116560447045710) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 62129722466349) (lf 1130534362850115672) (lf 62129722466349) (lf 62129722466349)) (lf 3260771)) (node (node (lf 96218610196615) (lf 139650057699454) (lf 96218610196615) (lf 96218610196615)) (node (lf 12544200349672429731860) (lf 698134917183275016) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 132507192107241) (lf 1071934784022380558) (lf 132507192107241) (lf 132507192107241)) (lf 11275624526)) (node (node (lf 131403384938639) (lf 900814488709169196) (lf 131403384938639) (lf 131403384938639)) (node (lf 1810587) (lf 85221681266702) (lf 1810587) (lf 1810587)) (node (lf 2056435) (lf 1071947978161913894) (lf 2056435) (lf 2056435)) (lf 5234737180)))) (node (node (node (node (lf 1138823) (lf 900814488306286620) (lf 1138823) (lf 1138823)) (node (lf 134702322573477) (lf 9371900847131911159852) (lf 134702322573477) (lf 134702322573477)) (node (lf 8389369885) (lf 1130537656821645332) (lf 8389369885) (lf 8389369885)) (node (lf 9445881521099734106302) (lf 972886377069412422) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 24740957888517) (lf 94569274638366) (lf 24740957888517) (lf 24740957888517)) (node (lf 17114325167) (lf 109963243012168) (lf 17114325167) (lf 17114325167)) (node (lf 6912794663) (lf 138004279394352) (lf 6912794663) (lf 6912794663)) (lf 3326259)) (node (node (lf 729097) (lf 116553870327838) (lf 729097) (lf 729097)) (node (lf 1679437) (lf 1080973869248528456) (lf 1679437) (lf 1679437)) (node (lf 9298240007368016167084) (lf 1108016360619688046) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3449251)) (node (node (lf 1044928033423917192) (lf 11275075662) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 103367511432038939215151174) (lf 1071941932593037320) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664576213) (lf 1044916484390387732) (lf 139104664576213) (lf 139104664576213)) (lf 1135001675037114412))) (node (node (node (lf 11074084997) (lf 1080959575597105180) (lf 11074084997) (lf 11074084997)) (node (lf 855784546461073558) (lf 98967724228654) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 17047478486) (lf 1130537656955863062) (lf 17047478486) (lf 17047478486)) (node (lf 3326211) (lf 1071986461069115472) (lf 3326211) (lf 3326211))) (node (node (lf 9961448981879698046982) (lf 918828887084204062) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 116561924391044) (lf 138550545711182) (lf 116561924391044) (lf 116561924391044)) (node (lf 132506789404873) (lf 1130531063107223622) (lf 132506789404873) (lf 132506789404873)) (lf 3457359)) (node (node (lf 417827) (lf 139646433230878) (lf 417827) (lf 417827)) (node (lf 61028331806735) (lf 9372026965513663807564) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507192090799) (lf 7969669054559328321544) (lf 132507192090799) (lf 132507192090799)) (lf 4496539676)) (node (node (lf 26941055082509) (lf 810743601981407276) (lf 26941055082509) (lf 26941055082509)) (node (lf 9076798001593970114710) (lf 747682759690207244) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975260759) (lf 972859988790345750) (lf 69826975260759) (lf 69826975260759)) (lf 138550546030716))) (node (node (node (lf 2617434119) (lf 12214599708) (lf 2617434119) (lf 2617434119)) (node (lf 1548443) (lf 918829986730311726) (lf 1548443) (lf 1548443)) (node (lf 1892515) (lf 1130534359360454692) (lf 1892515) (lf 1892515)) (lf 3375389)) (node (node (lf 7748434236364146507923) (lf 1135002771930857502) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 126458200121478) (lf 1144052855897833596) (lf 126458200121478) (lf 126458200121478)) (node (lf 15906726091) (lf 129752774836304) (lf 15906726091) (lf 15906726091)) (lf 3440987)) (node (node (lf 125906229502117) (lf 900815594260594734) (lf 125906229502117) (lf 125906229502117)) (node (lf 12396716473473078771784) (lf 8855401042256591503444) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 62129856913489) (lf 140746883989516) (lf 62129856913489) (lf 62129856913489)) (lf 12214099998)) (node (node (lf 1433647) (lf 1080962878159061036) (lf 1433647) (lf 1433647)) (node (lf 14564376788) (lf 1107970729880502284) (lf 14564376788) (lf 14564376788)) (node (lf 974965) (lf 1044925280483409956) (lf 974965) (lf 974965)) (lf 116554675683395))) (node (node (node (lf 11342520455) (lf 131948912164892) (lf 11342520455) (lf 11342520455)) (node (lf 8389107741) (lf 8855401021365870575662) (lf 8389107741) (lf 8389107741)) (node (lf 16443613413) (lf 1062940781927301158) (lf 16443613413) (lf 16443613413)) (lf 3211559)) (node (node (lf 118209782145171) (lf 117659958689822) (lf 118209782145171) (lf 118209782145171)) (node (lf 13490512009) (lf 139650191573070) (lf 13490512009) (lf 13490512009)) (node (lf 110016382146554406048989228) (lf 1062977065811017832) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3228009)) (node (node (lf 127004935774343) (lf 116560447733844) (lf 127004935774343) (lf 127004935774343)) (node (lf 134704738771155) (lf 738675560167014408) (lf 134704738771155) (lf 134704738771155)) (node (lf 132507124990184) (lf 1153040261392826382) (lf 132507124990184) (lf 132507124990184)) (lf 131952670957680)) (node (node (lf 1071961176664260750) (lf 9298059827641410191404) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1826971) (lf 1130531059349127182) (lf 1826971) (lf 1826971)) (node (lf 14020088513050675347516) (lf 9076861025044543668262) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 131948911771676)))) (node (node (node (node (lf 1335435) (lf 94564442800156) (lf 1335435) (lf 1335435)) (node (lf 846776247694688404) (lf 1080958476085887020) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1826911) (lf 747682760361295894) (lf 1826911) (lf 1826911)) (node (lf 141304359002353) (lf 8781623065464292442182) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 11610988683) (lf 109962437656606) (lf 11610988683) (lf 11610988683)) (node (lf 581699) (lf 1144024268595511368) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 138004682096688) (lf 15638257831) (lf 15638257831)) (lf 3522875)) (node (node (lf 1269899) (lf 138546787237918) (lf 1269899) (lf 1269899)) (node (lf 12249124497688531386380) (lf 112156629123148) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1957999) (lf 140753864188020) (lf 1957999) (lf 1957999)) (lf 3391869)) (node (node (lf 1400875) (lf 116559507619924) (lf 1400875) (lf 1400875)) (node (lf 103367511432038389123694614) (lf 1107970729612066824) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104664461493) (lf 1153040261795479572) (lf 139104664461493) (lf 139104664461493)) (lf 95668451000366))) (node (node (node (lf 1155205) (lf 112162266251292) (lf 1155205) (lf 1155205)) (node (lf 1107989974220062870) (lf 900819992709759022) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1585320401457348688) (lf 747687708499165220) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3514795) (lf 8781695132953935151192) (lf 3514795) (lf 3514795))) (node (node (lf 95667109314694) (lf 94564442800158) (lf 95667109314694) (lf 95667109314694)) (node (lf 1630279) (lf 1080980470881976404) (lf 1630279) (lf 1630279)) (node (lf 132506789388457) (lf 1130534361642156102) (lf 132506789388457) (lf 132506789388457)) (lf 3227987)) (node (node (lf 1466531) (lf 783720904437121068) (lf 1466531) (lf 1466531)) (node (lf 100949364644900102929465358) (lf 1144030862041055310) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203773485231) (lf 738665111048454152) (lf 140203773485231) (lf 140203773485231)) (lf 12080930844)) (node (node (lf 90673421238059478307651620) (lf 7895990184446622285868) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6510288983) (lf 891797947766325260) (lf 6510288983) (lf 6510288983)) (node (lf 140204310323415) (lf 9076770944255903072278) (lf 140204310323415) (lf 140204310323415)) (lf 12214452259))) (node (node (node (lf 10134560903) (lf 109956397858844) (lf 10134560903) (lf 10134560903)) (node (lf 1564827) (lf 9298077843139431333934) (lf 1564827) (lf 1564827)) (node (lf 1089999768121016482) (lf 140748495478820) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3522845)) (node (node (lf 5704491029) (lf 112162266251294) (lf 5704491029) (lf 5704491029)) (node (lf 44535120453641) (lf 1144024268729729096) (lf 44535120453641) (lf 44535120453641)) (node (lf 15772246187) (lf 138005084799056) (lf 15772246187) (lf 15772246187)) (lf 3408225)) (node (node (lf 8412526037914533249156) (lf 1080959579355742254) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14430150867) (lf 9372081013107238862932) (lf 14430150867) (lf 14430150867)) (node (lf 62129722695729) (lf 666610815545278478) (lf 62129722695729) (lf 62129722695729)) (lf 6442999838)) (node (node (lf 61026049810447) (lf 100067101491244) (lf 61026049810447) (lf 61026049810447)) (node (lf 778333) (lf 738675560569667598) (lf 778333) (lf 778333)) (node (lf 958569) (lf 1107975676206120996) (lf 958569) (lf 958569)) (lf 139646433230915))) (node (node (node (lf 13490266249) (lf 1135023662652096540) (lf 13490266249) (lf 13490266249)) (node (lf 12685058221) (lf 1135002771931267118) (lf 12685058221) (lf 12685058221)) (node (lf 16443547813) (lf 1130537658029604902) (lf 16443547813) (lf 16443547813)) (lf 3244331)) (node (node (lf 117659959222418) (lf 139650191573022) (lf 117659959222418) (lf 117659959222418)) (node (lf 15638143177) (lf 1144030865799495764) (lf 15638143177) (lf 15638143177)) (node (lf 130307900154029) (lf 1099005862830047336) (lf 130307900154029) (lf 130307900154029)) (lf 3162479)) (node (node (lf 127005875298439) (lf 139650191917182) (lf 127005875298439) (lf 127005875298439)) (node (lf 16443449557) (lf 85221278351368) (lf 16443449557) (lf 16443449557)) (node (lf 1990771) (lf 675621313334919188) (lf 1990771) (lf 1990771)) (lf 98967589584931)) (node (node (lf 1369155862660497452) (lf 7896125292435443646508) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 2056395) (lf 1107970730014720014) (lf 2056395) (lf 2056395)) (node (lf 9445872513900345131196) (lf 129749620490288) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 95668786282524)))) (node (node (node (node (lf 872488965) (lf 98967723819036) (lf 872488965) (lf 872488965)) (node (lf 9002857884217955877012) (lf 9372026947921477763116) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510338079) (lf 1130512368188047382) (lf 6510338079) (lf 6510338079)) (node (lf 141304291885296) (lf 1062968266563715152) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 13758734477) (lf 11275075614) (lf 13758734477) (lf 13758734477)) (node (lf 15369609417) (lf 112162266415180) (lf 15369609417) (lf 15369609417)) (node (lf 16577781959) (lf 138005219033136) (lf 16577781959) (lf 16577781959)) (lf 3227975)) (node (node (lf 10551816850382935736334) (lf 1080980466318344222) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 13758980237) (lf 954875277631717452) (lf 13758980237) (lf 13758980237)) (node (lf 69826438324303) (lf 5534689829625983565832) (lf 69826438324303) (lf 69826438324303)) (lf 3539325)) (node (node (lf 11611234443) (lf 1080981569588297814) (lf 11611234443) (lf 11611234443)) (node (lf 135804250415255) (lf 698136016963354636) (lf 135804250415255) (lf 135804250415255)) (node (lf 1135041812513980596) (lf 738672807629848598) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 109963243708488))) (node (node (node (lf 1105927) (lf 131953475846172) (lf 1105927) (lf 1105927)) (node (lf 516147) (lf 963870387493060654) (lf 516147) (lf 516147)) (node (lf 876645) (lf 1130512369127571492) (lf 876645) (lf 876645)) (node (lf 3211529) (lf 9076870070726705397868) (lf 3211529) (lf 3211529))) (node (node (lf 1155209) (lf 98967723819038) (lf 1155209) (lf 1155209)) (node (lf 98531217785703672605851654) (lf 1080981570393604182) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1080992019110461608) (lf 1130538759688732742) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3375445)) (node (node (lf 1315106069256880132) (lf 918828893258481708) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 53331750412361) (lf 1144031961552699470) (lf 53331750412361) (lf 53331750412361)) (node (lf 1080995317913796782) (lf 8560181037701221892104) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 117653516083228)) (node (node (lf 130304812884133) (lf 9371729710346070769708) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510288981) (lf 972862741059141644) (lf 6510288981) (lf 6510288981)) (node (lf 1144050111280365782) (lf 9076843001849941131286) (lf 1144050111280365782) (lf 1144050111280365782)) (lf 139650191573027))) (node (node (node (lf 11208351879) (lf 112155421147164) (lf 11208351879) (lf 11208351879)) (node (lf 2056371) (lf 95663954706478) (lf 2056371) (lf 2056371)) (node (lf 7047258149) (lf 891803996086911014) (lf 7047258149) (lf 7047258149)) (lf 3473695)) (node (node (lf 116558232961156) (lf 12080381982) (lf 116558232961156) (lf 116558232961156)) (node (lf 57730333810761) (lf 112162400632908) (lf 57730333810761) (lf 57730333810761)) (node (lf 68726792478765) (lf 1044953871208480856) (lf 68726792478765) (lf 68726792478765)) (lf 3514795)) (node (node (lf 1324114368627269666) (lf 109963243749448) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 14430134419) (lf 9372081014206750490710) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488510992432) (lf 8781388847497343172622) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 95668787241006)) (node (node (lf 91277957943849737030778894) (lf 1080963977670688812) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1827037) (lf 85221681004558) (lf 1827037) (lf 1827037)) (node (lf 1024123) (lf 972868784883105830) (lf 1024123) (lf 1024123)) (lf 12079841308))) (node (node (node (lf 9597722763) (lf 1135024762163740700) (lf 9597722763) (lf 9597722763)) (node (lf 4228243487) (lf 9372080992216517935150) (lf 4228243487) (lf 4228243487)) (node (lf 7986815079) (lf 140754334040102) (lf 7986815079) (lf 7986815079)) (lf 3359023)) (node (node (lf 1543675913) (lf 1135017065582231582) (lf 1543675913) (lf 1543675913)) (node (lf 1044953874296258696) (lf 1144031965311123542) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 139104396091597) (lf 1071986464089030764) (lf 139104396091597) (lf 139104396091597)) (lf 3342703)) (node (node (lf 8486322021408760414342) (lf 1080973873006903368) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 9003002018649834406036) (lf 85221278613512) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577880275) (lf 1153003977911222292) (lf 16577880275) (lf 16577880275)) (lf 918828892922937388)) (node (node (lf 1378164161560985618) (lf 9371864818334892130348) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 6510321749) (lf 85222083657748) (lf 6510321749) (lf 6510321749)) (node (lf 2089087) (lf 1071975465952673840) (lf 2089087) (lf 2089087)) (lf 117659019165724))))))
set_option maxRecDepth 524288 in
private def p29229 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f46e38d5d03a225a44a78df70516096c0f44f67817a3572778cef10cd93d9612681e89eb3125c0c382fb1eb10c9601b83249e6b3cd47848f4489df132c2774f13892a0bc47894f63889e006a7b0c2971e423cf4784cf090d413d7e233803705da0c9619382b0863f0c9418f83fa8457011c79a4225844a08ac1334f5d826605fa7adc49505da3d6623584c28dfb1a8429586d30df93ce60828dcc8303373c79c81809eaf133429f4f558ace124429f4f43808e3d1a0c0cdcf03023d0c6e54f538ace14fa7a1c047021e37347a1806d0c861b4c3398f531e7a37127a9c10f1b9a125c2338dd91dc93bae775850c9ea315f42fa859c9bb315b46ec41819b9e3ce40c04f4f8ca2196a7a6c1a504cd3ce679c83e89e8b04ac24681629e73125417882ca830337446e78dcb03020fa237fc03b1e8906060238f4300da191434c86a3052e06046eb848b05820e040848d8106f20f3a0c0c0471e8601b432286990dfe3ce46e281811e5914a638c86d70865060624b8133045a0e7c0c085c3039e17fc6e38dd90c12374c265854d090e14a27a5cf431e8f01b432186d30ce63cf27a1c01d00423d1a79cc48f0256011c7a18d9f1e923ce43214f4980da03fc00e8f479b020de42358f4585ee0aca7a1c48f0256011c0b1866d0e2218f40368109003a36047a0c3791da13cfe0e881609e7b04ac24781629e77073c05b4f398da619cc0b14f3780663b4279ac29709160e0c1604f3386ee0aca798c37901bd3cbe0328f2d8206367a784c6d30ce5114624c86091e12114429e4f2b88a21512794cedf0dd53c9e0e981609dd711442ce43e9821e37321d6c2ef1dd50eae1d583e907593a760338e9c9e4b15f423a84569e4711d41bb8eec9e43122c1c682c09e3f1b4c3214f1d80ae01e211bc49f00b60b3211ac23504a608da76ac1291da93c6e2ce82050a29088609582209e33073c2a040af825607440b080af1e2f19c478ac7090c993c4e1ce82cc9d0b002c00380f28b4b001c07a42218906013c0b1421d8442092c10e42c780ce3a1207dc39b058d03de07d801101ed168606480dc8a2b169422385a08a27145422285129e231c6c33ec7070cf93c3e23c81589e1b15f42cf4df7851608ba379c0c901e9171e34c86f2827b04a401381b50279170e2e1844d0b8d37d66fb8df90a9237d238bc2470e2e1c52785c13309420602395c2871d291a5e39582470d361a5a784c4990c121702783c5c10b7e08b41d34f0586b21612781c135033e006a779c0471de53c0600984569dff123c15fc297057d3bf614b805305813bee10082669df300ec06f4ef78266127422b4ef58a8618f2773c2d71dcd199e03686670e2618fa344c7090d113bc638886849dcf3b9c778806c8d673b7c3594ef3852e0afc34ec06d0d3a3bc6388863c9ddf0b8c16a8b7c9c9f177c7274eed85f23bae01882b29dd3115c2f3857f07f53b9e095866d02c53b9617b84bc8e2f1c8c34846318e2e18c4386c6d7086918ce319870c9dc7100c2f64ee18cca3b7e388869c9dbb04a409e45ef8bbe17ba76dc1e90a7d3b6624884bc9daf192c3344ed588be00a409f4ed38b3217e2768c0c901bd3b3e2f2842d0b761842766c11304fe02b40924ecb8b2a163c22b4ec98bc216b43004ec784da13b42f9431b899a038a18bc31707b60c6a762c2890c253b0e1c98e7d0cb917ee20a85fa81c7178c2fc85fb0afa11bc22b40e181c2002c0714ec180760aba313c0050c4e189275fc4370c0e3af672386d49d770a3c30a4eb988d60ab275bc45f02793ad610482669d6710441944eb1840208c2716ceb11c3a174c7164eb18bb617447124eaf802a03d207cc0c901f118562f286149d5b04c401e801a9d570d5c1fd4ea985da39fa37bc7110ded2fce5fa8bf307f53a9e75186ec9d4b11e401e82b09d471c4c3334e7f892a0b2a043c117010d196673f86589d2f3a5c32c4e538a2e07ba32fc6350cbd18ee31d86588bdb177c2f646af9ca61aba750c4cd0a753a7e2f28181093a128430a4e9d89460b2a74dc1330301033606680f29d33032407946ad8d5a3a5e39186d49d2b06740f74e939d0210da748c4a3059d3a3e09984a303013a360ce85010391192e384864a9d171c8c35646f58e121bd2744c57d0b393a1e2f185fa9d0b128c0bf46c38e461b0a741c6510dad18d631a86ae8cf71c6433d463b8c761b5421b4e819c9a1b5a73fc7230e2939f631986c69cf709cc731460f8bca183a73cc4cd0a1d1c8639085609cef06740f54e75892612f2263c4430b8113162628443098d39ce22684510a7539c622184450a7539be31b871c9cdb022426d8e628e431c8439187008e0b18d43824e5b84d6396a735ce470e2939a62f084270a321802733c23904b607ca732c135026e099a731c19d0391398612681ea9cbf178c13d850b0bf91b862ef86e08ca31c643284e5d828209dc0e14369876a0d441b447038e06159272dc40f09ca17ca72cc2011caf067413b82669cab0444207811a8dc3103c2f8468388ea0aca2a1c7110cd915062a0844b0a8518e631c86828c47188c37084409ca71c1c393467f8e4619fa728c0c90035393e2b085f30e071c0c726c7190e2d392e39186589c931ca4330c6df0cc1391e39187209c8b02240e4465584ee071231bc6370ca910ee1a1841b086d10e621d83d70871390e26c826107f5) (q (ReplayFast.packedGroup 6 0x1ace359834c9e7303640674f2f8afa374a784c1631e120b02794c37905653c5e1a684ad061e3c5a314c97b01d6225a058c62901613c9e018846b05613c860e887129e3b1a8407582c29e2f11641584f158ad612f2783c4931e9518a678a86289dcf0314012807b0c4d1a0e1be86829dcb016c1644ed38612021a764cc3d187e0fea733c28b1ccd3b1e2a18f049b3f012c6cf4eb7890605821a7c4810ab60afc359834e8ceb19d47674e9f88e20ac272dcf13091e074433a4e439ce616fa6afce731ba51c8e196832b1abd19d6351867502c11c6624e817c8e273c5c0b042cd89460b32388c49505991c262468ee68e0f128478346fb85ee352a312c0530c491ba60998e9e8dcf17a472146e58082367a36fc0451e7d1b760298f608da70a5c79046d182523ada366c5df1d8d1b2e2f18ed28d7b108c76446bb88d63b9208dc1110235047e089811e824b044c092413b825204ea09fc129027d0476088811c8233044408c41238226048a090c11302410576095815c85830a5c1604161825605820afc12b02bd180e2f086028c0b178430246018bc2180234dc5df1cb517c62ef85f0857b0a5c15e42c3852e0b0a2f9c5df0be5181e2f086068cc71a6c33146578d36195a34cc6df0db907fe34c81fe8c5f1a6431746458d321912347c6d30d1d18b6369862c8d431b4c35046ab8e0e1aaa352c7070d491a5638c86948cef1c6433b46a98e321aa2353c7230d4d1a3637d868c8c571bec31543058e120c120cdc70903351ad638486b48c931c4c32446218e221882220c6e908811ae637384408d6f1b9422043dd8da20f72353c6cb07b91a5636683dc86ab1af41aa46938d6e0d52347c6bb06a91a3635c8354860b1a9c18242478d2a091a33bc693048d07fe34781fe8c571a340ff419b8cee066a002c62b000918a631480048c431884002462d8c5a0012317c62f00093c4e2478053065a0afa787c04d1ee53c160298f3c84570b6c1154eff82623c3a778c5e71e0904f6231813c9d9f014c77f45fb8bc617ea766c4291d993b162f28ec4819f045406745858bce16120d4c135035118362f2860c8c23179430846138bca184a0bec13302f905ee099817a82b304c40ac41578262055a0aac13102a905e6099817889b317a426c45f98bc617e22fbc5e30bed082e09b820a8bfb178c2fe46e184de1b82348c49f0d213afe1468ece9d1f019c7474e5f882a397a0e6c25b04aa08c20e3c1c7049a0732748c2ef059537561798dcd80b61c3e24d82ca846f0bcc1cd8236815f02bc38785db0bae37546e6432588e20c9272cc28b1cb137567918dd48ceb1a6433a4dd38932374a6ecc03105f23c726ebcf29095903ee24f80fa8d831c643604d37852e34da0b1c12b02c5374e30485be9ba311bc7a84d818076006a69bc38505811c3e69b810f1b011b3e0958f268d8f0f74363870f0d9d373e17582ca9b3f120c79f4d819b023732294c5290d81360669b81031b3e04246c0837900763b426e5c4cd0c1214ea6e3c29d079d190e369864300d937160338e908b8f19142e384ac8df3171c322468b8c8607dc369868a8dc70194789437186e20fea348c06507460b320bfc52b08821be438986e2815f05fc6e78495015e0b443488d5d80b60b2a348cd3702fe3cbc0bf80af05a239fc6e74181883a3afa0bfc6911a6e05fc0c08dcc82ff05fc02b81071b3d06060bf86911a6e015c6cf8dcf07d20602348c0af1b960b6c3488dcc9a9700c403c46ff9de207da342c0b7039e07da336c015016d05fe6e5817f1b9e02bc6e6846b05a20b6c69b803105663db41be85d91ba905fe0bf8dca8c9b00b403c43e988d60fa20bfcdcf08d605fc3488d371b8a371c2478053025602bc1688dcf0dfe35740e881610cda19c438887090d0a19346e884bd0922374c19980b100f6352a6e8c5471b9e37640fb8dd10366352a37fc691017a34da348c0af05a20f541bc81091b0105fe348817f1b991a460578dcf05b63d6469b417f9b9e1bfc0bf8dd70d2211a42e78dd48dff367c6e780af05a2040c69b81871ee201e2348cdcf092e02bc16884c3030e34dc0848d8107d30de437f43d18e461a44123417f9b9e125c09980af05a20e7c116817f030e34dc08483d106f23602057cdcf015e0fa40308d5d00b634dc0328d9f00ce371401f8f391b8e0bc424a8f490c861b4c3398f3f091a03ec6eb43e9815e0fa46e74d4b817e352a79fc12b1e7d3d2e2be85be9e5b0ccc7b38f7287d30fa402b8d9f1ed6016402b82fd00de3da2312c3850c490fa669b8dcb07d200fc79680631e9637127bac467099a159c2884f73890e0ccc15f4625852e123c3124f6d9eda37327b8c02d030304046c040af830234dc6e780af1edf125417a82ca858f04cc1634f179e2e02c279ac0531e693db60868d809ed7041c6e640c384e6070a057c1811a6e373c6e580af1ed60bf46e681071b3e02fc6a580bd1b8e35740618133092e05fc11685d31bad3dae03c802d005636046a581011b3e02f46e38d5d1eb2030e0618dc4815f061c6e280af1b8d189679e8f09058102be0578d9f017e18946a540af891e014c14b8f3d0cea02fc05e86991a963574351807b015e03ac1604f6781623c5434f46259ece030e247805302560a5c0e8807b02c219bc33a87130d32189435182c107021bcc07a8d81018600940024f699b8a) (ReplayFast.packedGroup 6 0x181a7e6c171016a07a27e5c5190c0d3f262d686049f8f070c23981569f8b09bc20784db0be53f0e0a08fbf1f8317d40e24fbf828208627dcc58704353ede18183369f63017c00d47218a361c827d7c71d0d3210c27d5c5031f3f027c0e447218e42181a7acc65f066d3c46272869b1e2206da784c2830c0a3a7e72481248d5f1abc19a4e7f8a4e181a728c6070d5e0cda720c25b038938f612a81c49c73101c2c685f09c37163437046b1850e07ba1b7c36f07f518e631c86b08d571aac3294def893e35726edc1c31b9b06842864dc180763a7a6cec0e50b4e08ca6aac8b901261fba6a4c16503d11ace5038b19012621ba164c065059110fe6e68d491f3e10fc6e68faf1a91199e02e8e508a57123c0b044598cce3e6221fcdcd1a921164023843e88b3116421fc43f1c3511666e68d490a5600740108d9d003e355422c8ddb08f238f42eb8e408a5737346a48e3d05ba1204295863d0a863b7c35982c08cdb017433680fc8d670e046e68d490d663d646e081090de63672359c6b300be3c146f747198046199c7dd44599b9a04e40ca8458887f1acc0308719087d1bde030870e88b310fc6e68d490dee1164168870f1cfe386a22cc6f7087e116470d871989360b3c38c8fb888b337346a48f9f087e1bdc35983751bde1164064848f1b9a352402280f507023c226b8c6430ce51bde359805d08b10dd602f83748d673edc6e68d491ae201047d58e3907d238f43598ddb00463e4c37b806c9f27117c0118f7e8d671acc6f78fb700763eac71c83791ae211e470582b31c360b447c94e419f6239027decec70c793ede6e68f9f1a913ea601a81549f1711e47db46b38d663ea471e4f29806a0302718c03908ee08540ab4719873a11621c7c6c5071d1ace21f849d0d66386c03385db0e31382e1758f288d67382c6b88fab1c723e2c6e68d490082171c6ed848105ba3ef41878e31065a1aca7decdcd1a923e341bc8e311b3a0cb40108ef29f77117c7cc4f8d88f200f415a4f7f8c7e3df6751813e9c7f1a240fb45c789020b74011845f0b8d373e26a81a888b33d646e0443f9c7e3ea471e843f1aaa373c22c8ddb1c163cce22f847d0aa23dfc7cc46ef803e010403644599c7e3ea471e86ef1f5638e47998f1f0de2373c21f8d551c7e3ea471e847d1b9a3524256845908ba38c401e8e411f1a0ddc70d82eb05653cce7998dc11b9a35247be803f008a011c6f78e1b1f663ee67d58e389f670e7417582cc9f5737340878d489efb373c6e68d49087e3eca799cf7d1bb637346a480431b9e10fc6aa8e3f1f5238f423e8e311f1a3eac70d845908ba390401e85db1c720bac7994fb7807a0aca7dac01f00d93eae00f847d0a9e171e2e3806c9efb3ea471e845f1b9a35240218dcf087e355400f806d0c7e3a8c7cc8e0a9b9f3ea471e8dcd0dee352221fcfa91c7a37346a4843f0def0b8c71846ef8aa2382a295cdcd00da352221fc6ef1b9a352405d8d71008201b405d8d711c7e3ea471e847d0c7a3c7c37b86f11c161544256843f1f5614aa38ccdcf1c711bbe71f8e310dde0cbc05d8d708ddf3ea471e801d1b9a35240118ddb004236747da8e4108ba1c6470d8e3f08fa153c25686ef0d6a0d341878ea505d63df27dac4791f630df410a82b5013e056238cce3f1f5238f423e8dcd1a920adc0238fb1057e3bcc34f801d0046008435a8ddb1b3a11e4718854f1bae0d3438c845d061e0bfc720837b0569375e23e854f0656375a7d9c06d003e3552341c03b0d053ec61958e309f1306147c446cf89121b3a7d7c3e91ef93eb623484bc83f3154c0fc4fab865e38c27d4cdcd1a92043c0848e3907d236727cec489003e3e727d3c465027d3e962438f8d803e3e327d1c30709b13e8610082329f3f04246ce4f9d83b23e6e0368ef502c13e3e2438f8d86563bca7bec10f1c713d666e681031a913c86251817c9cff0b5c7184dd98ab60b542564dd58c42191e32380949b9b37346ea8e7f07d237646e081011b3937366ea81871bde3e347188e7f1baa0bf46e68e0b1efa012c790807b1f1d375e6eb82be9bab38f473f85d71e4639026e6ce7f1b9a38f423e84811c7e375470d4dcd9cfe0bf47ac8def091e122470d8dcd1c7d3e6601381af1db9013e02781629f2f00bc03c4f9584ee398a7c9ce0b1cb638c27c8c46d02a93e3605e8d709eff3a8c37684ac9cff02f47188f911b8235c471c83c900ae39fc025804d1bde386c2518e909cff015c7c98e7f065a0cbc7bf8e1a9cff3e4c02b8e391c163e5471e8e7f1c360b4c72d8f8d12f13e562ed8e389efb0cb47be4f939c160b4417782fb1c3638f41a7c32d069d3e460838e389f1f02fc6aa4f1589223c527c6c1871bdd3e2e2ad8e309f13125c2368f879eba05f40ab8e5902a93e1623c81569f0709540e44f8188f205527bfc70f1c7d3df670d805b1cfd25c611a89709abf18246af4675891e014c0e9832b0ce93c5e281856e8e33120416a82bf0d3e3b7c35a86eb1e2d0dd60f3871886e30dd41b84d3780a234da7bdc6d5086906f60de84d101013de614282949eef10d434a86d69ecf013478781d51ecd3dce10082169ee312840be4f6d834a115a359c6b3057d14ae0ea852a810302040d44e438932390a7b5c49108ce159c25f4f69851a099a7b0c0570de53d4624d82ce9e931a9c3274e5b8096396a79ec4cd1e49))) (q (q (ReplayFast.packedGroup 6 0x254001806c9d7300f401d82f71766324461c81b5049e09840e483f907ce09741948c851d720c4c1bb821f138927d637180ff183115de0188b7700762ffc0858c888253052c094803100762e2c0848c0a88c7118c4fa4129829600c4094446381ae2042094c463029615dc0949015209d40c603d8094a02b2e0c0d9824f04c207241fc83e706522dfc18980c1202a204401d8b6b054a035c4fa501593ca1bdc1698b7a88c7093c13081c9029615dc094904f03660fe41f3803106522dfc2ac831313f60304825846313ca1bdc5bd82d5170e3a9e2b58b9a88c7118c17b82eb170e2dec2408dd91d4e04f2094c115022e3ab40948bbb0ab201ac0a5801d20622eac231901520623b745d55051808e045c05b81e7175e19962479034825304a40d9806b029619941898ccb007a155c0578fbb202b19a434481f7039e40f406046658cca0fe41f38329025201ac2bb814b003a093c13081c9022e030480a8ccb194a1bdc16880b703ce318c0228483206940560d99015209b0b4417186f71959405601d803d1022045c4f282a513ea336c05b81e7207624fa66dc0d7180119961fc83e7065204a40d9806b0aee052c127826103920adc3328811115e03040518cdb0ab20b5c4fd89e5054a0bfc4fa83b113f2102420f901504fe0a0c4d9853513fd336e0238115022e332c2ab85c71d5a02ba332c0470626332c01e85570b8e02ba094c1b30aee052c00e824f04c207241fc83e704ba413409c812908c63e643328cdb0652414414b804708b20b5c01d821f180a202c4e2808d01a61882828ccdb092201ac00e905505a2030437b90510ad6330282ac4631f3219ac78f86690c9606cc22c86ef000602541898be7194a0bb437b5051849e06cc13081c90d7632e409c824f07ce09741fa8ca90076087c600837f06ca272266dc4631f3219a432581b3003a414404a800308b20b44234806b01821bdc78a8cdb05ae3302829d053194a0b84654505385ae0b6c663505188c60074189803b20a20b441768459008e3292828c313061e3ae41bb8c050216331a826c115022e41348288ead00d6062a828c1b30aee093c13081c9207e315c2b589470ab202ba826c577181a412608b81e7016d303603580c08aef15dc0e7814b181a4124826904f80622d9a826c54d036607dc3438ea3027a412e01e803116dd41260188b8e981b15dc0e7814b003a40fc818862308c63b74334868903ee15342ac8cd28ef704246004577a07e41242bb8b6f0c46052a373c41f2029188e084803b17f915de2bb814b207e3034818854d027a07ee334868903f515de824824f04c207240a5903f181a40c41f383ef07f20fd4373801d17562d9c2318edd0cca150c2bb8baf008a1b3a2bbc4cb0a9a2eac231801d1dba3a8c376866520962f0424b8e9b175604a4006824f04ba00ec235821708ae15dc3bd89af0c4612142928bcf0b66274a825c47d095a0b741728bb7177e00ec7d98ba301fe2e9a824c0310295411e0ea81f6981b00c401d8b8f02123032822c49702f940c68229031178941160d781b31891410e82181d503a231ca821c3f907de0f9c1fa8bdb2083074c5f9503d822e02da3a5c0b717bd052e12782610392045408b814b19222ecc81f8c39036a006c099844f0e96316c3ae903d027a3204332848f00a6150c0b081cf016e1e0c0568bdea07f045408b8eac8eff045408b877e829740fc08a8117029606c40d990399d5a2eaa81ac117016e073c7cd477f8262006a270c115022e1dfc00d414ba07e093c13081c920720fe408a83e7022e3ab400d844f0f064104194877f0eba40f403b875d05a21ccc229844f08aa045408b814b0f1a138419e8bbb16fe02bc65280912069410608b8115003611241fc83e7208140fe1278261039240e41fc811507ce045c5e2801b0262112462481af0eba1e0c81f904186520ac281fc24f04c207241fc83e7207e0ca43bf503f88a6113c22a8115022e01dc0a5878d067a333a81ec2cb20770bbc176818ea073045408b8133003540de0878bbea06b011c22c5033822a045c3ba801aa06306c45d5502f81d60482365c41304f21b2a816c16702d20b3a815c0930239052e25d818f0262006c0a58456a0530cec2008093023a1aac80f44d38bd2134c1fd5027826a04cc0f45025883a178408884050d29408e1d583af06ae0f52810c1a303dd407e2008318a03b13e42788456a03716442cb8456a0333a0c21a50179d2e10e280ac12520273a5c21a41f1885a18420f6c1f104aa07b2366c4011f5e1b32808c1650469402629a9008a01f0a2c0b2900d839a07aa805c46d02b140261478612a00f04e40db5005894205ea801c35f019d400613a8e869fff017c0bc41dd833202b40ee4ffd8a363fee141842b0c0d3fe62168ec48c7302b40ee8639066d3ee60688fb89fef102c2f9472183ea1c82729c0a31ca53fd60ee86818cc21a027f9c16503d53fc61268249049605940f5860904613fbe1ff83bf086106e60cc81f503713fb620586cc86330c0c18c4feb86a20ed41c94fc982e237da211c4231f913f2e2138fca9fd31c7c70d4fe78282080c10b4fdd81363f727f2c42905063f2a7f1c141042d3f8624b84bc9fbf146c3034fdd812e006a7edc14103153f66100821a9faf0fac1944fd588e20aca7e9c3f106510c5618183149fa312740bd4fcf9c8e) (ReplayFast.packedGroup 6 0xfbc1f383f5022e0a9416882d7176e3ab476481af0d3a1bbc65a880f8ace3b62377c1170aa6411c0fb8f3b17c51a7600f846398a61a1a152c0950086042c32482a508c62eda270c32b1791118e08a81172072011c0018467012a098412781390046070c036863d0c823b7c35a87191792159c7ba8bff175e3c4c2479035173d0a9634e86ef049e098409c81c3182a042c40784e113ca00ec152846319ca3002407c24f04c204e40e180950006010c085864908ce045408b880f003604cc229877d0976143c672801f18be330402285f508b227a62328cb8901f093c13081390386042c01d82a10552203c4f48cdb19cb007c023806d0c7e314e751813a982b045408b875d127e314c49e46ef812a010c085864900060fe4130824f07de0f9c1fa903f03863b24023801f08ce3e940368c4d0c7a159c7ba8edf17fe1bba603c3ef04ae15b42b386131a163c1c68747198aa60cac1a646ef808e301a34ec6ef0c7a3b7c04a81af0356007c001804302161924233869d0e323e9481f8c4d0ace3dd45ff8c07986e3c4c247903517ad2ffe2488115022e04cc00d877b854212f238cc1af022a045c7568c3c8d3b042c34e46ef812a06bc0858fb50d3b011c61e877f00721dea342cc1d01fe3002324c115022e2f043778bc1170e332c6568115022e1a74342804705ae007c08b8fa500da1164679863f087a19248188bed206a02dc0f38c6a8d0b011c16b801f022a045c7568c45035e01b422c8641087a1a24779832d067a1a145f6410b80861c647548b87022e0454099801b0076301c07f8c251f66042a5d5c24f04ba085c4e789ed8ada2e6a3e2c06d1dea1b3a3c6c10918091c6675482b70086025408a811717822e1c6658c6b003e011438c8cf31d5a3114060904d08b210f481a4719808a045408b855303a61b3c338868903ee1bbe0d7869d9d5a3112085c10b19bd188e5d78c7318be3b545ed45c793ea12f21bac18b098908ae011801f175507ee023869d0455052e248853a8087052c02182d103f62dfc16a871916f507ee021814b05a20b8c16e87191949052e08a81171d5a010c04a814b16ce2e3c5b78551035e07ec7dd414b822a045c17282e305ba331c5dd8cd3015e32942a881af1f7619a434481f703a6318c0998fb30036308401d80ff1809010e04a878d0bb6010c5df8bbb0ab63d8c7be8bab08be008c7b78f1f0de212b423d847f13da2ffa021c115022e3ab404a878d0bb6171c1ba814b1f763ccc377866b1f263c7c2ad804319a5052e04a878d0b8e0dd40a585db022a045c62080af0ab60bac3e2862300351c6637b80c08b8f007c08b8481008e3bcc38c80af1f4a30520a5c0950f1a176c08b85471efe007c0a5903f06ea120402385c71de602bc1958c15865a31345eb9035016e079c61b4375894e0fe41f783e707ea3b2438c8f33008a010465a8c5f17c606541ba414b8f1a02542ed8f7f022a045c0a586ef1d5a3102377c7191e6601140208ce518ce41245f5414b812a176c3c68f7f0a8e3e4c81f814b02063052021c01f0dde01b402280430296305c8248bd29f2706bc7dd87190cd20104021868903ee073c0a5903d17a53dfe2a38bbf1ec63df45d5845f00463dfc7b7c06d00863dba7becf63022a045c098801b00722e8c07f8f6f82962e9a7b1c115022e3ab45d58bb70b8f011c2e34ed580f60ccc7b34eb98ad212646e549ed87360b3a3c6cb67012a000c1308115049e045c75681c316de06bc7998b8f099a1e342b48b9a8f1b11c408a81170a222dfc2ad89ed0f1a314e150801a97ff2f3c62987191e6601140208d0f18f241245fb47638ec6127424c8c788ec7343c2508c728e5b011c1604127822a00e406f40fd899a3bda04ac095191a176c04a8c8d024e03f40188b7705c632120a5c115073a03d207ec127006202546468127003a32245bb80fd029601b2161c14d0385052e31f8ea3007a00ec61c8ed517fd03f608a8047008a010c6408c5b18320e7407e822d0ba23272093c127191104a608a80de824f02546468bb3022a045c642801b026204cc61c8c5b004e117c2418127025212b47be86ec8253112416882e305aa0acc5bb8c8106ee08dc64c85cb1939049e04a8c8d022e045400d84ab191a04c461c813318b62ecc013812716ee01147c9806c824f04c409982f9031a1d8a04ac115022e052c00d80951912093c13081310386052c0018467176632140988c39004e093c12e83e905ee2ffc15983771932087c23287370ef2022c39687370266316c0988c39024e0b0c09f8b770cd602f45ef80d3009618b204acbb3026230e40138133029627d40018129012a0b4481d82fb19022ddc0238eb90c7a01b204ac467012904a60948b771ec63dbc6404f639ec60b4c6424f6382522ddc17d87629d7304cc7638c5a82532ecc0988c39004e04cc62d814b13ea000c035804502520b4406082ed0cca32024fac115022e3d8a2bbc1eb016d052e0018467006200ec2bb82f70296025604a84bc8e97159c25e42c3808a27d4640848f05ae3bcc196903517bd052e5ff8b7704c2095c08b847b0922125c24a8c9518b607ac640804501fe30640a583811e0a19cc35082c306661d2a0a5c11501e904a623384c1012b15b46504003829604a46488bb30aee00f461c81b500622ddc00e813d0cd219ac3258f1f1d723234642831305c6)) (q (ReplayFast.packedGroup 6 0x13845f8804101fe01b431e854300062f14130803704ae27d463781e90316367c0e8894f05da33ba4fac115022e04cc033801a8dc7045408b8ead0dc630a45cd8c908dc727d465886e3172631bc07284e117e22e5c6484b9b93ea32c43718b9318de017472d8bf0972f098412b80a3065a074403481e900e229224fac06500b627d2371cb97171603fe17182e10dc633bc6718c2907d203fa5cbd03f05a2000c5e2803500b632c416a8cef03123e4404f8f26972740fc02c806313eb30a40818b8a81ff03fc60544e1800602ec5e2400393ea2e2c5c98bf10112000c02e84e093eb2e4c5f8808913e92e4e0448b9317162e5c1968cb100b6000a5cbcb9718de028c1fc83e701120ca4130824f04ae072464881e903a2209c527809313692e5e5c98b8b011201640014b938146022460646e385ae0b8c1708cb119de1b8c671471383b21224197871296cf02d402149fb885604924fac055000527b6030903c93d30b5c826477f80721dfa4f2c05f016d25066428cd3127f1b3c6314937881e09bc2f9480f990a0cac64047c192f2253c05688968f2f2fb416a8be28f1b1dd43c2c32f065a32d23c1c0671e411df620785f28eeb0fe41f783e707ea2f9c5f9832b17c51d9e1968950869f0b541a74723822a3cc237fc11b0cae1c7c2f9464985ae3e92270c103185113060218b7709822da402f84e1049e098432481c9007e2e2c5b381b30dfe3a9c5b38b8b03660fe41f38b7f0652156418989fa8dff2dcc5bb8b8f0d671534345464996ee1acc3248b8f0aa62dfa377cdcb01c51ace270804309822da402f805d04ae0974117864916e62ddc1308257171e07ac0e989ed14851926270869d05a21922345c1d30dfe1b3a324cb7f09c2010c2608b6900ba2db402f8b7300c22dec5bb86dd0cea2e5c5c784930ace133405a853e89c3010c2608b6900c22dec02f8b73091e01745b68b6716ee004c5c384e103a62e3c5bf82d50dba2e5c24c8649099a3c945c9845d1bb21a1e76386ea8c93010c2608b6916fe2ddc02f8b6707f2098412783e703922e2c19481b30626064c49f44e196d2017c5b98b77170e01845bd848f00ba00fc00981610ce2150c34486eb09c22e2c05a86490d0e2dfc2478dd90cea11745c78b93099a1264792468796f60b545bf464996da2dec1f7825704ba0fd45cb82390aef0ebc1c68a3e89c306cc2ab81f68983028c060446386f2086c0ac445988ce130204ac3a91dc9010e02180950266118a1b2cfbb1c7e19a204ac45901290b2e17786f6854b0fe41f783e707ea2edc0d78ec8812b0d941278261207e070c02180950006095c0f482cb09c2410c2bb8649004e06bc3328fbb0cd2192c2388031054a01dc158830f20622f8c01889f51d2119965f681d118d5192661b81d117ad15de2668f5489c30254165825704c207a41b2824f207e070c02184e1089e1dd40d78e91187913860218463822a045c018801a8597095c13081e906ca010c04a8bb7175e2e7c0e88115022e00c44fa801b09c20b2a1b2c36500860254130811504ae045c22c81e908c62ebc5cf832d03a225443cb80750035118e1308459049e40fc0e1836500860254001825704c207a42318115022e00c400d864900ee1df42bb87c08c931d743b38577835e0cb45eb44e180ee1d7a231c115022e00c44fa801b08a6118c7a990430eea1e5c0d7872288c7093c12e82d105aa0b4c7ea8c4519be0ddc1bc81af043e1de222cc0bd00850d960218115022e0d94098802f00350d966318bbb00860254130824f04ae070c05781af017a07a45f381d1126e01d481942a5822a045c3ae801a845702f40f4404384c2095c08b80430aee0a945bf8115022e04cc6c0878c8217301407f8c2080870d9400184cd012a010c08586490ace124429f82a516fe3294023822b04c2095c22c81e90cca318a22cc003099a0254021810b0c92159c248853f03ce03021b2c10b012a010c324800305a21a7219cc48f1de50a9615283650456116419e8339012a0c3c021810b0c92000c1fc8261022a093c1f783e707ea045c75681c31eea13843438ec9196a06bc23186ee8d0f0fe41f783e707ea045c023832b065a31345f981af016e01b40e7868a89c313845db422b822a045c756822a88b30d940858459176e0b5c779848717924144060445986ca007c04a82a5061e010c08586490006098408a824f022e3ab40e18f750d0e1acc2a98347189a32d40238ef3087a1162343c30f1eea045c08a8ead08ce0fe41f783e707ea1e147648cb5035e1bbc4a087830d0e12ec8298ea3055a3e641bb89e88f0b15b408b81151d5a0b5c3c181af18ad1e0e4f384bb12810d96152830f012a010c08586490006098408a824f022e2d9c5bd8ead03862dbc7ba81af171e154c19589ed140d0a9608a8117054a0d947568b6e86cb093c130813903860a945b38095035e000c021810b0c92119c08a836516d61e0c2b384911eea2ffc01d880f053a037a3c1cb7b022a045c5c7832b0f0636021b2c24f04c204e40e18b67012a06bc08580430c92000c0688365171e154c5d545778aee03021b2c24f04c204e40e18b67012a06bc0018043021619242338115022e13342b384911eea143c5ff880f053a0bdc1508b8300361e141b28b9b0bea2e4a407c18b09811a76233880e854b000c04a80430216192423383f9022a) (ReplayFast.packedGroup 6 0x3d1465e4105807e32d42a986cf069a317c02f878c80030074082801f004200045d183e9206d0006001801d00820414011800100c2119c15f80af064e02ec5d78e5b065a3d9c61b8c4d0266125c266856701c714ec28680e308ad0afe0018041022e27a2082c487020a011c15b80610082007400186230c7e02ec036863d1dbe0afc3ba878d1e1e334a15fc04700da000c08b82bf03561c8a31fc1851715188e05d843d056e3bcc3ba878d0da2318a243c1050006007423384cd0ace121c286809f0a1d121e00e84910006159c266810508ce098412b82c10a7e119605d8ef703d10b062488567099a115436f40e3899a093c1f38bf90c12038a082c0430006007408281fb00ba017c24884cd0ace011c036863d1dbe150c29f853b039e14ac60b86d318f2182463e41fb892213342b3826104ae3b6c7b584910ace13346058042820b011c036863d0a86010c030810503f6018c16084870f890b061fc83ef07ce0fd477982c117e60cb466942c186560ccc5f34105808e01b431e85430086017c08282c1065624fa160c04700da18f4021805f058110f6243848f18e50b062a18f0518e507ee15b8623208614aa082c3391de6121c6394061800600742338061192a12440fd874a80c3000c1608061190204142438b668583007c5d38bb283f7007417b8c85000601846408105003a32241608bb3003e3e940fd8c95193a159c2488dcb19410b06001804100c232040828047003a119c0358117174e0c9c05081ab038230e403681fb0c7e18f464e8ea31dbe124c76e843d08ca3bcc1608c99101e0e042be8c95180e12fc2668ef70315041616b8c8480c3041416886ef00c22f7c02089f518b6011400e80030d3a32547af8bb300f61c4c64241058dde01845ef804113ea316c022801d0006041464482f10d3a32547ce8bc5176619cc5d38642820b1bbc03281048ddf00740018f5f008504160828c18857f18fc31e8ea31dbe0afc21e84871dba3132372c0bb00851b7e12783e70a761bbc5fc46d1808a056c036863d0a863b7c36789411e2632d2020c007006e010a00ec0030de200741688324803b1bc400e8041191919ae0988035003501060018115022e11c401b8327064a0ad405081ab03823114011804118d604cc4fa801b195a00fc02f806300da2fb4612863f0c7a3a8c76f8edd1e1e1b4c2328cf319f21d8c6004041804601ac022806d0c7e18f475185431dba10f423286df02c233dc5f681cf06ee27b417f401d8de200dc3788003064e2f044fa801d0de2045c05081ab0dca1b443358f1f00da011402080bb17b51b960018117014207044fa8c39186e0114036863d0a861b945e78eb6803b2f043788003022e0074011802108e20c9c19282b501420bac0e08c4117fa0df45eb4bcf975e073c4f64bc18de201ac0018bcf178200740118021064e045c05081c117fa11c419282b506f20bfa5ebc5d518a12f065eb80370006045c652804700da18fc7518327014206ac3688bc097af00dc5eb863f00da011c02080bb17c52f5e751806b00060fe41f783e707ea045c2388327064a0ad405082ff06ee06ac0e086d11d923144023848108ba01b437c8dd8827f117c09f4bcf8006045c6408047174e01b431f8ea3179e0c9c01b80a0979f000c0d581c10da230e25d3c117174d2f263688ee1057d2f061938117014207040574bbf87f20fbc1f383f5022e27a47644baf822e27a45eb4ba7803a008c61c89e9864e07040504723864e0282378c0431792303402f86f117e21c8c5d78c5f18e63e9463147238086303402f86f117922fc4391805d17ee120c021803f00da18f42a18eb713d2074c6408b67901e3bca4f4c04300ba1f160818c2a8e47010c01f8c8d178231ac679801f0f891bc63788003099a010c606805d00be2f244f48b670e4632b46358c250dba03fc67c4723979230344f4804300ba00fc0038bcf0ce63c7c350806d003e00845db8ba717461c8c2408d37177d2f3e5e48c0d0de22d9c00184cd0086017402f80ff179e317c1108c1c979f010c606805d00be00fc5e749e993d2332c16e8ca48de3000c2668043181a017402f8bc9007e2ffc60a80b50de130560218013000611c422b4bff89322f3c6568bb718be3074652801f05c635c41104bcf979e007c0818c1718421c246184bcf97822e9c5d78bcf05ba1b72378c043181a01743788bf7803e2fda378c043007e2f24606805f000615a466086f117fe3d1c63546f1889a000c2b48547099a010c01f83ef04ae0b74240806d1e3e1bc42a284ad0c2211742be8d1697f30fbc12b825d07ea16142fa861097ef040c5d3453d97ee12645fc84cd0c1215a429e4c0b82ce14fa600cf3d19ed2fc65f882dd17ff0b5c6654bf1995a0b8c6524bc9808601ac5d54bc589121b3c0b081d917bd2eae03080c0973f3a4c2f94b9b98c607445f346238c46316a5c5c03517152e5e01d8722972712747ab4b8b88e607040aa478580e20e3205cc0b900851b8e0ec833314751386003802b00850e3605f8042857b0fbc07283f5075e095c13081e9190a2f7c6408c5b192a32743c281d9071a297207fc4990a7d000e66780ff000602fc5e240ff89c22fc45c580410dc6312401180ff00da18fc31e8ea31dbe3e9c6818b9319620cb47798f0f057a122c67f83811a0e3cbc6844b938dc631245c580231922)))) (q (q (q (ReplayFast.packedGroup 6 0x6da5d9c5870d192ebe0fe83d0975704541018e56974f103c137811b174739bc3704b9b8cfa194a5c9c5870be12e3e031817c970f167410d4b8384b607aa5bfc4cd03892dee13b825b041a070a5bbc25b049a09844f64b7384b6093410c4b6f95f203ac4784b6d840a16125b5c219043600e40aa49f989ca27e25b4c20300352d9e13b8e571cca081422b4b119d9a09fc7fa47758b721dd2018c00700620b3c17f49e983d627a40f749f5851e17942dc85b313db39947b6826693d3017c7ae4953840a099a0e5c1cb043d25061338e650342115a49fc0630dd1203e0a781c68f8b00dc15a457f8afe115a3e0c05902f11e5e04281a88f1b05340e347858a72115a3bac5b308ad1d9e0d08fa28ec714dc7d1474b89c63fda391c1490329072e12d81ca8e4305040ca453384ee053c0ce81c48a5f14bc29984568e270a0439046fb84de3c420c0c5e103010d36143834c8de309ac81446ef809a3cb236fc2d51bad1b4e2408dd88da30a047ef469d8676407a349c425205d1a3e2158f088d1b09dc7df468580963cfa335c29b0d1d199614d86928c870a6c346435585360d520ffc12f03fd18ae097862a833704b40cd430585320c12320c26b09c1130621584c0857b09bc15e452b80a614aa31fc03b1c1518a602886d28c4700f47c042cd85f63c9a033c0670599181601e8efe8b8f3f9475e843a8a7b10041a4843689c3103481544c185061812243c26f081e1944726811b1f721b82203c40701ae09bc08d446382ca37da22cc61b1d8910f620c840508690fd67618122870b10940758122869b398414a4323886a3af4302431d8516352203fc1eb03de01fc7d842c184ee390410c42bf84ee05047208fbe857b103c08e42a58a0607220fdc05f1e1507de28585fa82570a3c29a860e82170c7419183fa820b01640c386fa81f3015c07c40e387960f241dd8b108173045408b866a80c30e6c2e1401d88de3baa001c05d016d0006001800101721304082801d1ebe2dea00ec105017200045bf806116d200745c18b770982000c08a83ef07ea045c15b832d05a6396c5b98133006e0c9400d806316da0e9c1c2898d097605ac0b380e31475041605c8001003a1304001810505fe0c92082c00101722dfc5c38b770ab601845b484c10006045c08289f516e607446cf8671064e1a2405081ab03ed041601b84c081c7073c0ea81d1171e2e4c5b940618002018405cc0e300aa02e2071c25704c200741c6805903d201bc02d80e3195232245f58c6703a21d9c66340e381c60e3402c806f00ae016c1f783f5003a0e9c12b826103d20b440018325020a32940858c21070a254a082c03f05a2000c16982df17c62edc62f8cad00f61a743898cb481c700741c6826107de095c1fa805b00e2016402b806f03d20e9c4a786291832305c0e88bd2803b038c00e805b0719038e08282eb003900a611c8a3a803b0074000802901c500761c684e1003a00a4001824f04ba016402a82bd0256317c6528be31b3e07442ad86710d1207dc2388f231dda0c940d58463054904ae014801d057a095c02c826100aa07a41f783f900ae000c1f383f502562f9c5ed8bd305aa19d436e853d17e504ae014801d057a095c02c826100aa07a402b803f03f60a5c00182d518c630842388eed064a04ac6cf8379177619bc7738c04857b095c02c826100aa07a46408c8517be0b540fdc06f0f81007600e8cad00022e1c646826104ae332c1c6805900aa07ec3cb81e90cca0cb4037895080531e1401441fb80b201546358e5b17d900a6168801d000213045bb8b7b16fe00a45b98e5b01762da2085cb9b190900a65c38b7b090204cc1688003022a045c5bf8471006e0c9c00d82b5014200fc02f8379035607045b48b6b16de0cb40148bc8803b0bdc00e40618176130200ec00308ce00747f080030d3a0182032c0bf0315018600e800308ce0004130825704ba07ac0308065020a0154821806f08b2124c118894c820b0004071c003064a1302032c06500050186130825703d62ddc6408c5b087a0184021802b0b8d01866408053192a015402b8bdf178a306419981d90ce63c74462401d8002000c130825704ba159c00e8497092612c40f580610086130402a80570472253482182bd18310076001801d00cb0c94021401d80060c9400184670002130403784c28003000403290530006000403282d1003a01ac19283e90086030402e810b05ae1a12032c06b00ca2eac021406580020b44030c325000501061978a3a800300040308041003a000c03280e3194a041431f8c3d004607ec65a85530266000c08a8117064e006c050803f00be06ac0368be30c82075471f41fb800600740328105092e04cc23384cd0ace0c9c22b82c10a19041600080e300ca0104001810502722efa082c0e30002317c022806100ca000c00e8c3d004601b431e85430d9e32d42668567092202ec13082571db5038e032801d1ebe000a032c06b00862eac030800100860194082803f0026000c00e846700d62edc00f806d0c7a150c060805f18be1b3c65a84cd0ace12440714065994a01940818c20820b0c3c021806b03f62eac021803f0002018400e8003176e1a7400f806d0c7a19042a186b5020907ee1878043007e0004030801d00060bb45db801f00da18f432085430d6a04142b3849103f6017c62f8cc11b96) (ReplayFast.packedGroup 6 0x10d2588c0ad16213db602f9044999f0a04191434f809a0d3a3b1c1a50ec52f7e1408bde849f098400084db049e072203fcccf00fd3dae13b8fc292e303944b8470980a61c225cfc403173d3cb660c8922858311a41604ead883a3cb421a4deb84321a0c10b4ddf9bd63ab46ef4f6984da17c27b3c26b02393d8e20e841f11493d7e007800701413d761df87e89eab107420f841912513d4e32884069e9b0ddc10d4f479cde3fb279fc0630de53cf632882bd011209dc0e4825b090d391624382bd04b6391279dc2050b2616123e2cee109850fc636b8436864f128c22b42af864e1f120d3c1a709b100de01b82ae86ff0fc41f1837e9e7309ac08d4f3184f217f2796cfcf0da93cae12982490431032e06580de9e3f04c478f485b8806101442d4f2784b608044f44f259d1e064a775c00b0406036465c435b86b63baa1b9c20506e53c8624386d69e3f04d40e24f1d89b60002760cea5055a3b0423a821c9e2711a423682189e233a042f84037807a00da626c27718993c2e13c901b0bf90c8e20e83229e1309fc7654eff826204cc0c84ee182623b8231dc41f0c76048277acd0f01413bce04e801a9dd7080c79c4ee9883e404c0904ee78b360862772c403080a100443243738b263bc21b7c37306dd31ae2c98c6a928309dc4a04877880610141ff88769dc304cc0c54edd8ca2190276dce0f1c3a0b746a04ed988e20ab23e2c4710f89395614685b31ca93a5e74b81229d97107c8098122839717941008f68806f09dc01b803b03953b1e2c68ee29d87017402f8c369d6f100c200890a96d339945b482669bd707540e88dea9d5b07646ff444d889a110c2ce4eab886e3a5c0924ea9843615f45c3cc85170d319e34c8438979f391c725819d05162f3a1a3c34718cd06e604984e703713a9e13f83849d3f018c1d3477d88263b2c2fc458384de194472682bd0efa02242c14e6b9cd617ca749c16d03253a462338e789cdb39b4563457f8afe0fea73fc11102261fb26e7c28b1b9d39b62c68ab49bc307646f04e67893e3ba2730c44308e631ca637c44d1e55302e1418c6f08452ca60518c0a93f327e45958a1909ce2d824fccb2909c627e2594cb29142d07de13d81f69cb709ec1334c2b896e30aa2c1c4db038d082e2c1835f0415372e14382731b95395610482309ca705941458e769ca3392c7238bce981b3c1c0c94245826204cc0c641db848a07f40ed44e1981a138453c4c0d981a29d4720c51914bd303628d8c0c981703942d385171ccd07ce28b81f28297064c0a581ec97e70a345f94b9b892a115a270cc0b16c506e60dc8b9b09c138fe0b2831d03da32b612d8cac99330a2c0b28c990cc21ca42608ffb0b4e145c8064c99850610ac4fd81230146039464c831c97070484072901108c618245c14c9984b6118a0f2c1e51931076e118815b03b538f60b881e89c17088c0f44dd9840e099a6ebc03508da055a6e7ce4b1c8e2f5c12d8bce9b9706746c087250cb62f3a6cec54b0be53606137840f0ca239346c04bcf85062f3a6c0c2bd1cda17ca6b8c6510235352601e8f849a6f11a42cf4d17850e0a52687c0350066085a57ccaf916091e1629b87849a17001c06f4d0984f231f42fe4d079da232e2681c279203633fe10d8039043133e6016818a99ef10ac141812299e709e42cc8cef882617f24fdc28313f5339665c802f042d2ca62768b2899c711b4234821c99bf145c66dc0a303d9334e237850e82a7054c10e45c589421712656c6091959333e09a813303d5332e0b88fc900ba07b2660c42d0c2932f67fd828308563a7a65cc217190a055265ac5e91e9932c63048267195b078c1184ca98896143a652cca100c607a24a9c5e712a532860f781e9093a3d7264ec4111d5532660428dce969b0f0c5a644c78afa131c2ce4c9586ae0dfc1e683249923161c0688368991b39ac60a4c89990a3ea410b4be78b0e2f9a5ebc42b0506392c7238bd6990b085c23b821a9903066458841b78432099c09c8197036d31f610c847316d531e61368e3898e706340ca80591d3531be3948661070931ae06c821a98cf12ac2b24c1981ae3062631c49f0b812c4628e8b1098bf0a2430d829498b709fc140892e9853124461443f5884a0fd2629c40918a5315e2138e5098a7035c08d4c2182723082628c05500b207a2626c25b041e0712624ce3d0529311606b8368805709dc0a6802a9883125c25f4c3d84de395261cc49703292f6e141842b17b63fea57cc5ad15f12d9e1418b66986f08041174bc984de103c5e44ba397460af2618c05701e530ae25884569853124c30a4c2584b6070a610c0d1042d307624985c0983309bc72a86571fd1305e2558562982b0a042114c0d8a4e2d02605c51d1689301e1068266980b18dc203402b8056070a5b3c19d03d239dc051851716ce27ea160c14f058130060f781e9093a2ffe02c8f5c97fb06540c68bf980b23c2a5b3ce491ff514ce1478b6689fb13f4299440b88160c4c2f94bf78406032410b4bf38b7618525f8c5a709812fb60a081c696cf14e429b8b6697d7136c2fa81b717cf04e410c4be38bea087227fc4ff0bf52f7e2138e7e87570b1c1d54bdb9c92048a5ebc4c11b3a048a5e9c13716d12f3e7fd8e5313f52f262f98e6f05792f161ef8fd69783094c10b4bbf8bd206841334bbb8a2e15ba5dbc4e50332)) (q (ReplayFast.packedGroup 6 0xc9e2f485e7064d010601086cf030a01042f485e702622e245be84a308ae11dc2eb8b9480431b3c0c2804100422e247fa84a10c8b17445cc462986f23d32010c6cf030a30b401081f985ae3332010c6cf030a30b46478047056e17a42f384791dee33d4314869f0d461ad432281f90042302436e8379199a3e3418787188c5330b436781851fea128467d85e90bce11e477b8cf502da05a423d872d1e1e18a41c08bef0cda309a0fcc6cf030a07e2616c6cf1fea12842eb85db0ba233a42a48d149847156c2a78c9698230e7c60745c98bce1794250822d0b91303e2f385e5094216fa5eac5e70bca318a5d2c55b17011be65c082df17091b1e25686f90d8d2e6e7fa849b19ea06ac0228c8f0d16154c66646cf80821b3c0c941f9995e01b416882db02123e2c0fc8ce08dbb043c67046cf84a209647fa84b100a60a52344c39f0b7d19c62f485e7173518fe00f80211749152623c85e70bc60ac224ac5e50bb6170c1cf8caa873b3fd423c85e907ee09941f683e50262399c24d85d11a22152421f42cb892a064a164cf4d1f150ac61bb859c83f30de4604409584c609640f585e51906318465b81d3147e16b452340538bc6179430f404d8bce179460e404183060134168804100a602546f781f904be096411783ed0bca0fcc110c3a70b8507e61688f8b06f23c8c2eb8c0f020230ba0b1c37b0b3902560298041009a0b4404a81f91f160de42e88c330202304204ac053009a0b441f683f3012a014c02d802f04c60fdc12f83f3026202fc05e80870036033c23c863e82b3174468d4053809a0b440298159073a0b220acc04d05a2014c34880411fbe014c02682d10d2201040c482df1c59014e020804d0306058c16880531f160e7c1bc82d1005e098c128825f08f20ac4791821b02b23eac11082d5046f174466c422184a2097c10d82590462320c653855b151107e60fc8cab05be329a0fcc2d91fbd014e029816382c60b6416a8cc882c7176c655405385a20f4a020c183031201040298c6d195e3c143388689191e096412f82311fea126467a81d303f23332029ccaf191e31b41318259199a02f40f48bef03a20cb451d40418312323c0c18c6d009a0b44029804103a6074467a86f717dd010605e825f04b208bc13181e9008205862f485e50db9014e0c48183009a0b442f4826304b2179412f86910462014c05e81e90dba01066668bef008233d2029c189191e060c63681d303a233d464d8bee809b0624026816100a632ba0b0c04d031205842a181831e0a31b2029c04d031205842a1818318da323c0298bef03a2012c0ae40538312060c0268c8f02c2150c6368c9b19ea1224027c1d302bd01360b085430306096412f8237009a08bc7a284831b3e058c02785e707da17941f98bd500aa088461982cb183e0e9c02985c90d9e1264616422198460fb41f985a71e6a0ea40af8c1f03a63d4461641639b3e120c1108bd51e0a057c60f81d305e61bdc616404d809a11ec7fa404d82c2150c02681631e8b060c0b082371e8a3f547fb822b8bd2098c12c85e5093208ac2a24fd59faa3f5a7fbc1831fc13d160c18fe10597127c7fa404d8596013403b8690809b060c0b082370a86013405e8f44809b060c630804d1faf02f45ee42cb8306058411b8543059602f47a28c61009a2f727a2cd9f00a62f9277ec58709b617b264dc0770ded0b2e12f8259030608c40b082370a8617a413185e5059607a477e8c9b1b3e074c36e8bf4993717a42f28bdd03aa1b7463a42cb84be09640c1823104c6326c77e82cb03d53bf603b8a369937060c0b082370bd217940e785d118f6074c68886dd8936151211bc543046e3172240c5d1193d08de2e88c9f0bb6322c11b8f05190505860c48161191e175c64d85db1e46322a0b0c6eb0306062412c825f090231b47eb8caf00a605842d386dd1e8a08c461386730d423bf41c080f682c306240c186eb090231b47eb8caf091e014c67d8ff702c219cc3508efd0702405424c9012a02b31b467a86751999404e2f385e50b7d3fde0c48cfb030631b42f485e5039e074c67a84990a893fd62f485e7026211e422b4fd78312060c63685e904c60fdc2f3826507da09641f2825f026211e41778e6708ae08c424d81eb19ea074c51b44818bd20fdc13283ed07ca04c424084791cce3f5a7f4c5d11a21120624085e90bce04c423c845709323f5a7f0c5d118f53f5e2ed85d71fae3f7e2e88ce89faf3c8c65dc5d11a29120624085d70bb632ec7918caa890312042eb8d0d1e46176c673448189021544256845d18ef31dc33a85db19923c8c66b4c7798ee176c7918c689fab3b7c2a18d9f18ea3c3c6304fcf86923f0e2718b9e9c17096c7054fbf8a360602640c0ad19013ee613684e5173d14ce2f285329f6b107c2018eaa9f6709cc6c04fa581ae30f47418fa49f6309dc72b8bbf0a7d3ea62a9868a8d8f011403643978d8e0e5a77ec48f1df914ae0e7852a9f4b0ecc21e4f9d883e10dc75e84c09a1700446854c4984e631227ccc09f038d3e4e08c8e8308653cae1388f2b052914a613a85f686d30ffc20c852906d13e4620784311d021b827a7cc3d1e9e048a7c2c5610e0a1b6a7c0c3c9087113fe13a861d09fd3dfe75e84389efb13cc7d14f758a0a16542fe4f59815a3d627b7c6191d7d1a5e2f081990d2e1b421dbc419076e) (ReplayFast.packedGroup 6 0x1754686426588f20114776803d1fea1264023cfdf0bb600f6022803d05f6323c17c8ce1008e32bc7fa802904ca31b425085d319f500f6022804700d63fd40108623007a00a412c825f1d4a0a946598caf1906140c2488493092e32dc118855315a90a96131825100f201547d586e3065a25e2132cf350cea33ec24c8cf4808f0bbc3514045808e3fd423c80210bd20fdc13283ed04b20f9412f8131008a2df41938e67093601b6118866c808b011c7fa8045092e128c2508caf0ba232fa022c0470042188c0d58ff500da1b746578c8318c212440228fa9196d01b6023806b1fea11ec014802100da2e2c1528bb91906318400f872d0ba2074c65f8499196d0a967fa80210c4606ac23c85e907ee09941f683e50262399c24d8c231fc201142e88c9f0d163442036c0210c4606ac7fa8cb3192631c424d839d008a1a2c6804047856e3fd423c85e90bce01b424b8ef7054a011c17f80210c463a9478b802905ba308c4bf4047854a3fd403684a10bd2179c23c8ef7092e0b747f482dd184600a4010832b008e3e3c4c88e3106ee18fc157856e85bb01ac0108cf119ea2e2c3248bc2808f011c03586490dbe11742e542a5856e17a42f3847900da3bdc7fa849700d600846a4862304a2097c5c68b891722308c19589910a063a947c6862905fd01b67fa82a500da2de45d28553171212445c8406d854a151c0358ff500520084036855b0aa60b7467a8d01098631d216ecff508f600a401085e5092233c46368b8b1786007c78c872c80db011c152854700d63fd401080290bca324c62e8b8b176a007c16e8c8f184601b431e85430a56150216ec49108b50a960358ff50052008415282dd087e324c6478b8b09222ed422dc649192d10fe0148ff5054a0b740358021087e124424c8cf118da33ec5c5845b0e1110fe21f806b1fea008401486751a0233d4261cb8b0926130c688801f0e110b76131825916f22dd45c4849103d62e4419581d3149212bc53042a580520a9416e8b7916ea19d45c842dd80d600840148047087e3ef4036801f09862e2c16e8c9289872ed433a8bca887f01ac0108c7118ea2e2c3248bb0854b3fd424c82a51fc23fd424c806b087e00a47a1443f894e008422d8b8b0ba210fa22dc01f0d650a967fa84990c8901ae7fa8479004204c426d806b054a130c5c485550d0e116c5be468796f2098c12c832709362dd42b78b9103d61c6222dc0291fea01ac15284c31712155422d847b0d3e2dd434384ac8d3f0a9403584c31712155401084db08f217a42f38ef70ade2e4419589908987008431184db04c6094426142a58042188c26d826304a207240358ff508f600a4253869f0922125c60182a5013e0b32196c32d06562fd2152cb7d16f22e445ba84cb0656074c37e8ece80d7136c363806b05491ace5e185d117a101ae7fa806b0d3e126c2b7406b8042188c131825103923fd403584af0d6501ae010862304c609440e4806b05fe1ace04f8ea4854b1b1c03580210c4606ac7fa8b810dba300c15282ff17350a961f683f30922124c24b83a5183e0a943598c8b1906327c195838316750a961f683f3074a3184634832b054a2cea359c0450d65307e1f683f3074a32dc6888ce70706267a601c5590a96323c2488c9697031b1c03580211fea11e409884a70aaa2e6c17f83270936098c12c85e503d626b44c889570a4e2e025cdc029004225fa363cb9b0d8e371c0108d4904a2097c3148f8c979b0de410d4b9b89b6008431183f707ca2e6c75246c789b6008431183f707ca1b1c5cdc09f06511b1e75283cd1f19120e241855b0d8d2e6605f8bb882c3073c0b04b9584b2097c249849703f12e0624f8fe88e5b01147cd46e38bd2098c12c85e50a76150424e81e88d9f12742a246b58bce178c2ce45cb804234145c58bcc898702fc0e442dd8cea3402152c38318f507e6118896880530b4475282d11f1600a40fc8021007211b40aa809f03f2008416882a50989025616e8b7d194e0b84655402983f20b44010825104be13141528dd7043607e4168802108da130c2488493092e00a42e583ed04b2097c1f9837704620e9416e8095197d0b7616e8b8105a62e1216ec2d705b63322152c0210c46098c12882a483f30b7401485cb171207e465742dd8b9600a411cceef17020b7465340298d6a172c16880210c463fd475281ab04b2098c02a805903d2015c12885e51f5615040148ca717ca31846418cb7065e08e2014c25904c607a42f285410d9e00a211cc55303a22982014c25904c607a42f2854104be00a46478be118ba325c24982390dc500a62f28541005231945ee8c75065a154c0ea8a60805317942a0802917d22fd42a981d306562982014c5e50a82096412f81d10e5a33d466a8493065a00a2396c1d106662542367c2d5190e2fa4632804b19a91ad616886b48b970b4436786a30b951c660e989568d47008435146cf8d9e1b7634f813108f20c9c63680211736188a367c2e30ba20fb409883e50bd20fdc13284791cce33622e5c13108f20fb41f285e907ee09947338b990d3e2e245c082d11f160b7c5c283770b962e52336cb9116ea098c12c81eb0cda2de235ac0211f2d012e2a8804b0d151a8e02d8f968d3f04c423686708cdb074c4a640418bae335a010c04100421b3c098803d08f20c9c0818c1f021e04246558f411805))) (q (q (ReplayFast.packedGroup 6 0x16c61d8bb5036a324a09dc13b004d0b3624b818717fd04ee05f846b07ee098c1288021038600f42f483e50bc60b3419480478ada143a013c02104a2097c2bb8325031a009c10b80bf181200846238c8f04c609442f185e51786070c0d789d113a6202c0868101081e33846138c11139a33ec20e84350dae39342e786e0804f15dc6478021188e02f405f8bef178633340238027035e33c409d86690c9640c41878dc0864b0084128825f064915de010825104be0654192c5770432323c0108c4701f224e40d881af064915de01085e704a2178c12f868308ea085c2cf432597860c9467842b18bce178c23a82b0898f1be417182e51991123e6478c8705aa320a246cbc3177a0b545dc438797de08ae5f482d517c905866368c6105aa31920afc3f707da0f941f981d1208105660108b7103622e3209fcba519a1016e010813f00b6312a09fc1b1035e2f1a082c1d3003e1cb207cc02104c609440e183251615016e0d98bac809f225c4c1894f191a25e2026c04d009e29bc28c8a72809f149c28e8b5c809b2cfc52e851b167500f6027803d009a346c2e785d31a32058c676403d8042179c12885e30bca097c67e803d0bae05646768d190b82131c221815e809f03e409985e90bce013c67e849708d6115a027c04f173a016c07c822d02b103e60108c59009e2e7401182590bca097c63f8231045e1a446628f050cde3a8c7d3810f1a3233b41cf8f07027e33f202dc1031869013e13183ed04b2097c1f98ca3009e015402c805b00ae2fec0f48c7f198a30d411781d1045615dc68d404f809e03e40b081050bce09642f2825f046208bc249868882c700842f382510bc6097c0b1416181f2013c01082510bce178c12f816102c711a40b18d3682c3013468d85cf1a31057e786837b042d03e60278f2319fa175c68c404f809e31fc74e85e707da17941f980f90e0e0e9207ccced02be172407c415f99da041c61a404f99da013c61a815f198a1234312415f84b2097c0ad822f17aa30d40ad8ced00420fb41f98d1b07520e1c388818d12e1013e676804f0d2203e62e98d1a809f328c676804f0ce61a8466280f902c2344c2468f0f02bd12361698cdc845700842f385e5129a30745fe40f982b633b41f6825904be0fcc11883a501f20434609416182b608aa027c04f198a123c342815f817a2fea027c6911a361234027815f02c2344a0fcc5a703f132fe06b8118995f0a2c0ce82011cb22eac08b824f1a1e006c7618e3c99570a246604ca784b6093410b4365835e0d9264fc0991de5326e23980fc8b4b002c2d24b0f9caa1e12022c30f068a0cec0228b0e991b2f7c7248ecc98f708045eb4c77880a318a638c2851f411b4620e86d098c70a047df4c339ac637847064c2f850e39da616cf830529308e068811a983f18647624c0385060e125fac4031ed11a5e140869697a30a243074bcd84d6406408e4bc184d6314a5d8c6310be52e9601080af0362321a585c2631615058e0b18216973709c47bc4b91836235325c5c41d0c01150e1e085429713194436b8326970339ac7fd4b7d8c3207da5bacf8508712c2e01081c495ab0a0c7564a4981a226b60448118933f09ac0d9811c837309ac0dc46ef8c3209d4377499d81ae365a4c2c3431f0125fe11d8c528de3139c378497b821235e2371c2890dc5255e1dc80eb1d95254676e86d68e330cec21b47099d06314a37ec3c91c4d1a7e144869f049a317a37dc6d508711bbe14482948dc709c414a46dd8512186c13982948da72f0414a46cd80423e1a363c27b0a0217da18cc33d06311ace20986a38c3a1404800469f8a6a07ba345c2870d0f09d414a4675833207d437d466d8c3a1b2a324c28f1ced19161388fd88c7f080431ec285045d18a619d86cc8bab3a0c21c45cb814604822a4c2811d59150e06b8f928a573af421844c3815a35ca256c18902ad12961468e3e8947319c38e43fb885a0fea24fc27118bd0c4e1898c3c892b080413b8fe288f73d1c320445d9c9a24dc26d8f3c88b704b40978676887f09c4205c201090d0fa60518692876b3d4c36b439d8ca21b5c7c04383821a30f2196c26f06571944726840b05790c9e1e48434862739bc49b42f98b0e03445d342ef81122f2216ec4cd09a207ba164c44308961442132c45f095904f603d86ee80d709b427284030be5011e0d78027062604f476b9030808b0d241a18b0a8083117c3694029934a12ac4be4021804200a46648ff50ba6176c66c8493199900f62ed8cfc80430084014803d199900860108d4904a2097c17b83e9059100f60148549008100a60108d4904a2097c022826500523c8c5e64029804200a4132804705ba0bbc01e80210bca3fd424c89950bc6264c250806b04c609640f587fd12a2323449b403d9fea011c2508499093e00f402280210c4606ac05e832d17ca318465b804b19050bbe4bd898d053a261419d899c85bb3fd402384a10932127c01e804500520fb41f983a70b7a176c2eb8495191631dc67342a58ba2176c6744047808e00f2132c03d094e011401086231fea11e42f485e707da0fcc1d68f8d1dda099477b84a118463c5c1d289991322267c152832b076a32aa152ccb71a220e0c67342659f1a11e40228eed075a00f42538ff50042188c131825904ca308c0f584a51e2e178c2f289ad1322255c2938ce71d12) (ReplayFast.packedGroup 6 0x5c77082950432085c023858701a202fc02d878f174e1cca050c245002f004c12885e3026e04c43b88219042e0be43984013801a04d40098137002e0df413a826707ce000402184db014217f427f82b119e60e1c1c68013008602240998131031e1cc43a487690eda1d7420f83bf08122f321c3c44f089212fc7d680771dc10ac61be800d002e004c09a813704ea099c02180a109fe0f9c00084db0bfa113c22484550b460ac414e8fac856304d409b837d04ea099c0098043017e0ac21bec387071a0df4138877886fb0e1c1be838d826a004c09b838d04cd0df6149838706fa02fc09883e31722353c1f1c131036a06cc6e44387870e0a5409a81370526099c009804301123b843a487310ee20af43b6841f081e2e221bec0011cca0e1c1be82710e6e1ebc03b840f0f3e1d343d483c7083e18c449b4387826604c40c5837d84e21d821b2c135026e09cc78f8f1d04cd0c6e285827b1e3d0ac677f8760854b043c6ca4265826604dc31e4259974e1ce211cc41f085610a45a2423789e208dc30983df07d63a1c12684d8846f092412a8e8707c61362110c33d1f6d08362dd842d1de21e1475d41f982ca3ac201ac115022e006c3729026806707e41438271033a00cc01a825d049e085c0988141017232bc628809f017607a403180fd12e625ac19d896c81fb03f469681091aed03f608081031a4101fe0f780fd03d100d61068033050e09c414a807f006a07045f14035850e01fc10681f91cae067432a8c4d19e6053c01a8e5f056901fe0ce82370caa053c10681f9050e2eac01a807f0a6609c4110861f052908de106809f006608340e0821d08de0884143850d01760b72115cc0b161108861068287033a09c44a981f91cca13f429780bb0e5508360fc8e59050e395c0ce82711cba070c0a6820d17a602cc650420d84e206741438953041a02d40b0420d8e56017c6174033833a07e4138828700662dec12782668067027c143819d0442195413881f9041a099c05c8c5102823c7c657814f00662eac03f8295017607a41638b971d4a0bfc2b58c40844300cc0fc82871756067403f827109b61334000895308e211920fcc27104be008410b821906fa09c40fc825f00421ad410c41f984be008423a821883e706947be41bf810618420d8c41900c106be2db85b108ad06461dc843c82c306740b04163833a3a540b0c1e91cc6326c0e1415f9c963b320accf591d9904fe0dd81bf04cd03e6249858108ad02be2cc8c9519e5020e24c831b1d0d01b630280ae80c30ffc21a4055886a106c48c404f883e3a5c2194041899e020c186403d84e21b4a013c02f0959008e12f85e504b2008c020805500c200f40278027017a08e2030c691045e018202ac03d009e009c02080bd04721bdc02a82e3046d015601084a7031a097c12c806c807b013c0208023004e129c01e802104c6179c12c818d03d2015407c813f18ba2f740ea8c751ba60e6c0b0413f894e179c09f8be103b2325c6e9839b091d04fe2f381d102be374c1cd822a81f3009c2f189590bca256c2d380230762175c4aa8403083a0c8c21a823b1e2101561588158809f010401384a7004206344be804104b2097c0fc85e50082260c20e80230762178c4c08403086a1b54723804f04c60964667860103e6253a027c5e5004e01042538021009e06444c185e31302008c1d8826304a202ec0e1893d00b609b426d897d00a3100c20e8bb0809f009c02084a70042094412f8055031a193410b895e8083009c25380210082065407c81630bca013a020c0f902c6009c0118e9d027e06bc05f8021008230ec64b8c83190e088460d40418042014465b8c4f179633540d8804080a3008402880af1e662ef2028c02107ee0fb41f283f300a23b245d68ed5017a2f62028c45f1e662ee40288ba88443117c028c0510dbd06be0b18220827f08846088e9d017a04fc24081af1fd106c63768ea31f7506be010855103621bb40d78ea3187e3eec5cc41b1804209942e88c54835f008437686eb1d463b7c7878bd91f7602fc5d041598bae32ea07cc163004e008c0d88e9d094e00841fb825107da0f9412f83f3091e3c8c07c8219017e123405e8387054a06bc0ac42a5935e271c05688a8844317a42f286ce8363009c74e823882c7009c74e81630472009c01184a70042058c0ca81330bd2179c128825f12d205cc22b895f1dce0f520b1c03d004e008c0b1805307620084131825104b2178c2f280bf038602f40f785170ad2016c4f589ef13e222b42018ad482c7014c2a381cf1d3a129c01083f707da0f941f9848f017e12341b281599d920b54057413f88fe11f4688413b9ee208cc0bc40238046009c74e85e707da17941f987070549008e013813b098e009c09d80210bb62e146458c4318d2117c0118483199104ee0108027094e063409d80571a9504ee12c825f045e0a941f685e507e62f541104095812a04ec4e284e3139d04ee27684e51541025655189d109ce2b2a013c027007a00842f482630bce094409d809500a615b40e2837502c60564010826304a207144af8939027e0b5c25881b11eb630fa258cf5b1965058e5bc8163190d0dd67708c2a82c7257c16b8f5b190505660ac8938812b00842f485e704a2097c10c8f1302c6143c3388457092e0dd404a84b11729143e22787c4864b119c023405b8042)) (q (ReplayFast.packedGroup 6 0xe44173840502220a6c14c842107ba0a5c2048613082e3dda14bc3dd08420d9c1ee861908420e44173840502220a6c14b829905d63dda1b3c23d05ce109c21c86d70d821d5417383670721109e20b8163047a18343a843dd847a0f743ad439b847a1d62121c5bb18e108f6173841f07221014210839b086a090c11e86d71d96194423f42eb99d6330c17583d488430f241734409882618641cb837719d50f76173841d0722101414d82990bc204441e48f76863709d418d43bf896a15d21b3c0d70c510b9e17387d70bc20e44088829b05321f3421383670f9210341df83dd0c9e198c3ab8ecd0c821e643d580330f150d9e1b387cf05ce1f5c3e684270bc20e44088829b05321024068829d0f561f0c13884210faa103c1df83dd0c9e198c3ab82bd13f61704766808901461f4c3cc87b9037e32641008ce5018110861b387cf053a1f0c17387d709fe1f4c2e0875688130b9c3eb87cd084e178421087d509fe10243e944218722044414d82990ba910263e682e70fae1464204842706ce1f3c14b82991f961c9c31a833506820a743e1440985ce1f5c141875686cf0e4406b840905360efc35f83c306cd0efe17387d70ba21d5a173c2e70dde1f521cbc2750c3217e21c7c35d16d904de296813683bb147413f81dc85cf0e4420785df02220b9c3e883bb0f721f342108397071e03942d38c710f550e5e1c8840f05320a6c2ef81110d4e1c5413783970b9217342f843978722103c2ef811105360a5c14c839685cf0efc2c387ab07220b9c61e80d10c8a1ee2173c42d0c7a1f3c1c8826f081e193c32986571c961a9438f864b0be61f4c27187c9053a1f0c3e683cb05cd0efe3ab8391081e09bc2f8871505320a6c2ef8111077d192e30d90090f9a1e6476687568c7b30641c8c3910e811746089829b053217842e840838c12020a1c8c3c9072118c61a18f7f1fc918a614d83ff06cd181e30e8b9a8b3f106c31443bf8d4e10a43e6439b85360a64089841f1eed0e46397839105061d041cd84030e8a100439d839109fe1d0c3a0841d052e0a642cf86070e4e18d439e834306690e6e3a08391083a178414d82990c621cba1c8c3910e7e1d0414d829705321d1c216872f0226107c14483bf0c7a1d1430c86111eee330c1cd8cea8c7b1d1c1c8873f085a0efc3a0872f083e18f21dfc74107fa100c1df87448c7b177c14d82990c63044c7bb4391872203ac39746258b0e397a1c8c74107221cba309c413077d0e4614b829b08320e4473e86d90d92198c08981230486172420084030e761d1427f8743130a1cf2306c75706761d4a1c7c29b052e0e3a302c0d10c8917f67fd832f13f51706215829705320d042e045db860e04c22eacc3d081e3d222e4c29b052e17222e9cc2909790b9e14b84ab06820b9a299c5991cbd0e3e299838e8ba310ac35345c98a661b141c845c19fca1464357459f8a321cf22bfc4db1cf515de27189368adb035c1b3456984e23bea1b5c36b07b20db22b3c593026109967258e4704c914ce14c829b0d2914be1378b9e8a1f0bac1d74407880e0f042ea41bf8a0639ea0b1c28904ea10540df40138026058a241c013090506fe00981be877f004c1df43e380260f8a1f2c01307c90fae00983ea841b004c10641af802606ba041c013010513f60098cae89db004c64f44d980262c3a266c0130ccd12260098f0a88af004c2bf431b80261df212cc0130f0909460098774848b004c29741c58026407209ac013203504ce0098fdc8263004c22b401b8026006a082c13f02a9030e244810480cb136c5dd4013802604cc09880650185004e09a85e300260964122831b04a209f4144875f0eca1dbc3b9876d08020d247df41358ee204d40988013018609cc04481c509b62f2439840c3826a04c40618012898f139426344c38a3a130a263c3430806393a258c25707de184a256cfd1200a1832114c573099a15d202cc059005e11dc36642238452088c13340b1809201ec058448f840e400a246c58717450de61bc82ae890704547ee824e8903106c20c898c88ff040408d4163851606740f481710bc609ec0b18fdd022a37620b1c27b0bc60a2c0ce824f1d6a058a23ec28b04b6082403f44658a16397c71881c688bf0a34656413f804204fa057c413015d11562048cbe84a7094c705445383ea32021f9c1f507e508de0108f88826f185c11b40f9826e03e2227c5671d2111261428eb0864310547ba426384aa098a020c3210081009e2368026847f13dc3b341db847e076a01bced9006d10ce1298f2687ef119c730400d801a340a1f9c26d176d0fb61028c6a8583119c160426384c62dda1f5c42d1d7607cc0d743e5885a06bc30843e3885a0efe13a8289037f18640df8c1e871b100c202880482bf057c36a438784f6142c7cf425184f609421bec0471ae607446f843658bc6396a158c28f04cd09964fd81d51ff509661b2801284a3140478f4245850e0d920ecc4ab057238520c7c9fb19be3fea050c41f0792100c21a405b83b207546ee401987820182009c05b00260a1412481370262086410b80a10b32003400c80de814303442c382590f79016e00982850f39011e28b8c3303aa074c6b0401783321c5a009c0170026178c3d78013002e17943d487b30e9a100c1e482831d961e740728264802f028400982510bc6114c22481370262) (ReplayFast.packedGroup 6 0x4f46a8405f85e21e2a00fc40108721b547258e470e823a2c2a086fd014602f405d87530d3a007c02f8e8f02f23a6c259875c8d3b10e436b865105e228ec3ce8519067308ec4198c5314d50bc6631869c803f0b446f38d531a8a1e3c376801f05e20ce470947539a82040c0848daf055a363237ec40108721b547258e470e82150437e82108e832bac5218ecd17be24ca37ec7530dfa3a3c0bc875d09663a6c008800700c61d0237ec6fd129a0bdc0c9478b94761464523475380ee1f044a686fd98c6074434ec51d15dd07466fc8de703a2359a108c4390dae1aa432884011c4237cc6b281d51486153410885298182350404481090d3a0464413421180ee253201ec03d1ede07c41a2833b15a107c62168613007a18641ea86fc807b10b430c82890c2216c476284990ea610b430c82890c2216c41f183e71d8a126430982750bc607c47ab844509aa14a42d18267041e084401e47538a5a07141df4473867a1ee2162c0730589041623981048e33100438c452d8c3614b2376c33b0f1515a62ac87528427084c37643b384ee3f9a0d8c3b303610f7620d83dc83070a142b44059830601621b4c27b1d1907e614581f884af0ee41b4403584ae00d227ec27709f922460688cb88bf31f5452c45f78c2e04dc13c85f9026a0f842fb84f9038a06bc5b6480f820e048a0afc15f01411f5e13f87d5815a1f4e1e486e686570284137832b0dad1f461e48eac8bf309e409a85f88f9f1b842bc8091857a24dc048808d09ba13a435747cd9d7e2b623e4cfcf08362312186c19f03420c323e2c41f080210dc36b86510daa392c22a8c53012208ec396812301ce02c23e1c1411d6205b43d447bd9ad237a40e88dfa8f7314742b046f58cd611022b0c4e70ac114ae2958bde8ac307d42b0430b965e01ac59841a78616069a0bece4d02f91a2613982010ad22efc78180f10dea3e82015c02f005a329c015417b84de3f3a0bcc7831ffe1f040bc800700c605ea0becfc50d11055e139842d0dbe2fcc2dd849d171e05f43d4853f18e2001c0ab47b381ca090a3d7c51b0a911eae29f8caa8f531de429f479f83a237923aec75d079a0bfa3becd5b1b4607446d0404b9b0a355c6c78d8300963642296c52d0ef91d964d5876510050df61be8c328f3b1cb4460479984e61404616478f92d625b43c5c41b1f6d1e1678181c28efb0a241f2477983422dfa3bad023074a03941d8804e83e3150407f81f08ee710b430483ae8ee30174066476f8b7611221fdc5e507f51db62d385171715150e2028542856b3d5c15a476988d631023b3c42d17e51d9660c899881bb037407e42cb8596408c0fd819309261cc215ac2b50a7d1d86216893f032630a439842f382821b3a165ce8f05950bc617882f28ebf3a7416542f385e63c923aecf8d0329123e0808d56858b0b140b58068841703bc24740cf838e07240a0814504b63c0c10580ce8eb73a6c39842cb85961cc60c9873103151ba621686e91d1e3a7a0abc44502ad1d6623787508eaf06741398fc71cf51d563aa8df485bb0a1c0ce82731cf61d1c16e850c8eab1d4c71485511c5d1d4e2a685571c551d466ed81c68e9b05045b98e5c845315cc11485448e9322944488c6311411d1e0e4847303851d1633986f684170d741058bbf02610ed61da80188e87057c21d474181be03f239fc42d20110ab67428ed0806f0ab423a80368e73182439c473d8dee203a39dc41509111ce611f81ae8e6f09641f547338b7608d2398c46d09791cbe13f872c856b06840e442b18bca0674158417b80d205ec22182b48e5b107c7554717977e0c32388c0f101de006a383c41b08411be628c82208def142427b81308deb16f42da8f008ddb008460344d389a608fa2c2c35d0b091bae10383648dbf3f448028caa8da7106c19d8fee88cf070c0e384671b991b3e6538fc104391b360a08e5d038e17d45b946c984a204aa362cbd70da91afe1e08b4e8d730f245a646ad8d5a0882338c4050802218227ac50709ea04c22e2c3c9079e380211ec23d1055160611285810b8913be230867109dd1ade43e806b1029105e20b8f550d6b186c8044685883e1a12357c62d08811a8620184371d023fb2344c6511c89196632c8ecc8d0b106c488468389c613944fb46738bce3ad2338c6f50cd108f64408bdf10d502c611e80b0800b08f4002462f847a18ba310c23d0c4119a611e86b6888308f42204667847a1ae2316c23d0c59189e11e86268cc7059418e80bd0325197e70e8e1f08ce174a300c5870bd9122e291860109160cd2329c29d07a5131e13684c68c9b181461e437f853a0f4c1bf464b880a21fa0bfc23d04da1b5436b8e471c9a3fec2608f690be615e4242846109be05fa31ec3c91ef518d62148b388c53059425280a31705183607285a718e228b22eacdcf0da917466388f3f089117367238bf08b9310a428e80ad1d9a197c11045c18696305a23fc2f90431109e0ce8e53063a145c051822080cb100c02880651d59108671c8e81003110261008f2087bb0d0c7dc439b809202941b3c6511c9a0d9a1c8c27f068602b47da4367847a09bc2078c3d023a1d2c06280251ba90bae1388201090e0a6a173c9510a790a6e32d8725098233dc14cc5a701ca31c214bc28518f508f621082e70722101414d8299052e0e6c2ef81111eee106c11e8752852f))))) (q (q (q (ReplayFast.packedGroup 6 0xb0616582c0868f1d9c21c86d70ca201bc18d804685831d6c0608f5f0e420b0473a42f185e237ca0e9c75f00de37bc3878caa80bf100413f86e708721b6c38286d70ca20bd42b081d300be270a18dc14102662fb43ac874c85e310b43b38e21148615342a8865e83f710e436d87050dae19440e285611151033e12781c70286033a0eac4390db61c1436b865103aa07140fd856503ea22aa0fdc4e309ce22ea0eac4390db61c1436b8651080209fc37382f503a615740ea856483a7138c27389e0808f208432089b0808b207c5198577146100de00f8037098a0f5421c86d71c9a38746f987650aae12ac2eb8ee3130100de1ea801f0c3e0a240228273006e011c28a8e23012a18242e78e24812b37cc21687670c2a388437e81d303f6378a023c141008e1de43d48443089a143415f4047885a1d9c30a86fd17fa02ec233403787aa00dc070881f1b1a035c515404587aa007c7608513012a387a01ec641135d007e1e480450c3a007c01e82f1068a0cec1a3861d008e2b5c5cd8a96808f1874200841d050210d475686d50dae145c32885710ae61404278852907aa0c6c24b804701461b9c45686410fc514a6700826511f10d1e51b8b9b14490bc61788045003e00f421c86d70ca21b54725861d1c4e0f5435983470976141e766872e868f10e436b86510daa391c5ef8315062f09946fd4315916219043f342f1808a007c21c86d70d52194430e827508020c5c20986b31d0e0bc426d8314809f10e436a8e8b1c8e107424585e102260a0c7fd84c1009e3ddc28f857b01ce1bd218bc3d51c4d01161e4804485eb214432089de85a309d417e88c1117e0a1467985990402084610c84db000204fa0a8c13309ea07240e381a11e06054409840af84fe1dd2042c8550c82278a02fc4ab068e07542ae4045803e00f42008045015e02142a080c300be05e621c86d51c8e392c4668a4319ee130414c8a3080bf05e4108828500bd084621c86d502f2146402f82110f1505e621c86d51c8e2b545c588bf0b9e166471940c388721b547238bdf18c62bac1428178810b01141ea8e270522021417a40af803e00f4294804508721b54725863b0a8202bc71a87410a3a1cba057c04508721b5c32886db0e0a1b54725863b015e020425d82d10b92158450440af808a09d42f180af148e0a1451a8cf30b32080426d85070c8a33fc00080d90d1102be21c86d51c9618ec200813d015e030a09ec8731d9a1fca057c08908721b5c32886d51c96046406880af15623b3447240c3827a030a042c04508721b5c35485411c420a446f980850a9a022418b4529808a10e436b86510daa392c2a0840107aa389c71082910c76021404485290d3912ee45e86410fe512be25788c1173622fa257cc6311e62e6c47042fd8802107421b86d70ca2071463188a705ce1f720e2c8b90c821fba040ca7d11a226fc419841f05cd007e200803d003e0cec19c861d0e5e151420e8275079210d436b865105e20a0475685170ae615c425d84af09b613c40e280010b460bf44b682850ce61e5c04080c08d4704d45b645a39c0207540e98d6f1eda37b22a2c61d04ea1acc35186c70a020f241f385710aea145c63784af096a3ab42a285a304fa31345df433986920cec2008b4914c224541e482811d962bac66780e50b4e08a66388aac803f00f400f8339079200f420084391c4e1b5436b83cd1c8e194411487530a2e0bdc2b947539d5a3fec11d82810fba314c463422988721b5c32886d51d16392c7138dfb0e5e1d04114851703a607542b98de91ad212ec7b64741948e2e6c51a472f95de2e6c55842299c6a1bb476680a30fe6248c3de8455093a022411482fd01810ce61e4827508721b547238e4b06721d0414282f48c771d4c53e43398a8238d42008f7900bd0bd621c86d51c8e392c17a874085e3209c32089b485a3147428d8873037228220bcc4390daa391c725875c810b187404284390daa04f43c5817914ca08465eb8201145105e628c8178827b147428d8873037204f20bcc8330de226fc51a86cd12b5030e30e84390db61c142008c630ac2030c2e4813d94122ac436689948187318c45e88e50d9a1d22042c4390daa391c7258401010a017c3a0408588721b547258401010a290c2a48752810b10040428a3b18c62bba042c4390daa391c0428a471fca2302042c4390daa391c7258bdf1d9a23da00fc3c9007a18742a082d104ea178c00f83cd198e38841488df3027a02f405d8d411aa2040c08480c31b5e36346f1805d1d3227940428222827b10e436b86a90ca21b542a08211027a1bf4178401f807a187400f828508721b5c32886d51d16392c30e854108020bd40bc80a3017a18ec397878b13f60ce4396478b918a1464468472f98c6147439789188c7710043768d45020618ec48c8c6311890bd621c86d51c8e392c17a875d8ea62f7c48a8bd704022ab23a9c9331d9a2d2237ece211be607546b242f58daa0bc64668a7d17ae0804518417988721b5c35486510a82100409e817905e20304044852905ea1a765358455106514a6631851d166e115443942f1880201dc178895b05eb146452d88c5104e1e543e242f198c614744ca417982f203046a28103021236cc79b8d9082f30bf43aa8e2b0bea175c719413d880238846f98d650a9a15440ea8e1d0a520b4417a80bf1c1e) (q (ReplayFast.packedGroup 6 0x107c20084370daa392c13f812301ca1cb476687670b76145c6388065138e16ec3b380a3051209cc11a8233093a055c10382b5058a04ca032c6db0e0a1b5c7268fed0ac22d1a023c41f080210dc36a8e4b1d9a187c02340278046007c03283c901ba009c21c86d71c9a233c46888bf1fda10b422c852d114e1f740a7858281bb009c200841d086e091c36b40658792007c011802700ca10e436b8e4d01ba09c407d8e27079a317c49a87f31c36248a06ec0270619019600f802308721b547238bdf0dae009c07988d8804f0f2406e841f004e016c30d8ebf03f5016e20084370dae29fc35089bf04e6016a013c0dd04d2100420f84370daa391c26085a71c9633dc07289fb01460a0c06e86d718e2194440f8a3304de0af401e858300ca022401380c081bb037420f8401086e1b54725827f101d0376200827f0e5a028c06e842d0c36116429687bd1d7e12d425683f70ae9037609e840101ba07540e940dd883e10dc36a8e4b1d9a1b5c55880dd173504f620f8401086e1b54725827f024603943968ecd1c8e069c2608ffb050a169c0eb8c71027905e6200841f086e1b5c7268179146615dc40f42478ca21f744678641117e117445340db968e3fb450340c384de20fa011c3c901b6008c00f80c3059623040fdc1fb04e229141238c5f0e8107ee17a81fb117d0bd640f86dd007907ee0fd8a468597030c06d8023003e0b2c17a831504e2317c47b431781761ef218ac2cb05ea0c3621c86d71c9a239436e82fd91c63fb445442cb858209c462f81d3834e10e436a8e4b0a0d030e21c86d701b6007c5cd80c317363afc21c86d51c8e0b2c0e988e485973afc21c86d51c963b343978439062e1b5206dc3c901b6008c00f82cb1182007c01180db05fa0b2c18680fb84e210e436b86510c3603ea186c61b11c90bf616582f588721b547238bdf11d50b2e30d81d5148e0754134ca45048f10e436a8e4b19ee27ec024840105063ab419184850dae393432880e70f261f3c41041fb88721b547258cf713f6012420082831d5a0c8c24286d71c9a194440f879101ce1f3c51941d588721b5c30d81a705262a3458488550ca205f404241a7880209fc39680a908721b547258ecd1e121b5c7268651199e3ab42428aed01ce1edc2d480911091036e1e480db08721b5c32886d51c8e008c30d801f034e075413880fb01e709c407941d58c36239421c86d51c8e074e5ef88d883a309bc3ef41a781b610e436b86d51c96008c30d801f08023b3406e8ab108721b5436b80dd04fe1cb47258ecd1c8e0a147fd81d70279054e7f689c6827b178408986990daa2f5c0fe8247155e09bc41c40dd9c963b34142861b04e2037207dc4bb0fe605f449a40f38ca22f7c18a891702fa1f9a06ec20117ae04f42438b4a81b7008c30d84390dae007c06e80db00bd037621c86d700b609c451a40db88721b5c36a8285003e2f5c10080c3903e00f45198ea50b05017e3ee88bf087e233a01ec4390dae194401e405b9c9a29fc4198fed137e05f451a40478802030c39740238792011c21680231d8a145c144805b003e0a5421c86d71c9a09c4139804500be07ea023c01f0046033402d84390daa392c0238ecd1bf60994577404788721b5c7268651008a09c4023882102fa2912066c4390dae393420084af015f1fcc49a85771265025603180f280b710e436b8e4d0ca21b5400f8401050a3afc7bc8b9b049609a41398045006e3c245eb81010236210a01bc2fd0975008e1e4802300b600dc00f8357012a10e44a686d71c9a1b54725802b1d9a1ff44c985771321025630f86090a2e10e436b8e4d00f2011404a842d0802055c3c180af03f5025621c86d71c9a100411a80e51e1200aa03cc2890ede3e84025c49d171d00ae45187d90aee2282011c01f0c3e016c3b3895d019a007c30f8289085a18542db85b100b61d9c36f84c5006e10e436b8e4d004609c404a80fb073e037405e80bf0efa00ac03c800f01b606ac0a981010095054e1278b7b0e2e0dc206dc4390dae1944289875505e900ae01580da81bb0d6c01180db01ba02ec127815304b60c344a083711909054e12781c3042603f206ec0c100d204ca06dc5130eaa251c7f689aa819f166c06d8152819b007c30f805b0ece253202dc03706ae007c30f80230596016c06680cf0c3e1824216840103a602bc46940cf8046007c30f803700b60334304851705960d5c216840103a61dcc05780f101de07ec1398133056a110c225849d0a1a07340e440cd8c120d5c144842d04e2074c066405b834e007c30f8289085a18541658095073e16dc3b38037004603740378bf9052602f405f81d10efa010c0ea80cf07ee1434267837100b6123a067c0430392033c1868370858310e436a8e4b1d9a2a0a0eac51308721b5c32886d51c9607542538755038a3b3455640dd8eb6004400380dc834f007c30f8289085a18541658095073e16dc3b3803704e20d6c160806f00ea0c6c00d8513034e06bc0a48bfd094e0752165c03706ae10e436b8e4d003e187c144842d0046011413881d305961824066c773074a0d1c3b0806f017e30c474c80cd008600541d9821b04ce0dbc26b81a8868f09c414487c301e21dbc100816d0a7e13540e582f1822e3bd402142cb803e187c14484390dae39340228271006e10b43b386150b6e0bc41cf835b068e) (ReplayFast.packedGroup 6 0x18740f884bb0ca21b5c02a43c5883a0c4411086d70ca219041d988bb0c3a2e6c45543b38c8222a2188c31106d300cc4694311862200cc4714347803e066c013841f068e0da411086d70ca202141b7c641008e181c5104369803e009c0cd8347083e0a1c1b78e5106d2093420083270dae194432089e106e3187468b436f883e100431e43699b9e007a1a3c41f050e067411086d51ca20ce619c834580662a3219cc31100662b3a188c01301760da2110c401064d011e32089d2804f007c023822107920c4418b83390fde1f6c1a480268673179414380a10dae39347f68819101a202c2718ebf0ece0804138800119610c5e1e4847b062a22e41a484a30aed0c56137847b083e02847e786d7139e10fc4ef431184e60c5c36b8d8106560c5c13986d71b0200cc20f83170daa392c1438835052a18a43fc42218bd6011c30f801f039e0e041e482210daa1b5c3288e4d06223fb418a81ff0fb50c5615e8577011a3552188c2731b020c6c3ef8b9b0fc108862008435087210741104047803e011c0cdc42d0d69011e00f83810792011c0cd41ff81421b5436b8e4d1fda07fc40e42cb8792100423d808d117a22a420e8f210869023623d80a1011a1b5436b89d30eee392c72386511c9a33dc7fd84c101d2039c24287ce83370f242f58401039e066c165841d086a1b5436b8e4d1fda1f6c0ffcdcf1019066e1e4847b04de306418a8271011a22f445588b1083a08047908718811b3064137847b02220f242ef8401083e028436a86d70ca2393415e811b0dc224dc046831101a2034c2c3858909ba3ddc33283550c8a066c0ff89e305060f42023c273008e1b5436b8d8106360cae01987de863706741438e510066210a18bc3c9080210d421c80a108360d2448a43158802274c4e3877711520144181833b09d2013a023c401086a10e420e8046861b14740fa84c685eb07d40cc827f0606147431c42cb911a21cc2cf881c85830f1421841f18d661fcc491891908360cec2a180890f3101e63288bc0804f128c03540239d062f0200fc027003e0b040118a5914720a2452a8a4f1ede16ec3b38a5707ba289c4d982710f8601e2011c2c1004e007c01183fd080607c420183d707fa0f6c16583430a3a056448683e31d6d07c659683e3165d008e00f80270582008c17a82c1004e007c48582c503e2243217ac901121210ec1ee86d7115e235c44c81410b061f92165cb1b163a3dbc56c402384fe1f5458e83c91d962b6407285bb00450b16484834312010b06013801f0582293c52a83431f021b547238fe511850b06160840510be2f7c64687290d323e041a1890885830a04079828116320a8e28d87d084d3091c1e4890d083e2b9421a86d704d208a45cd8aa484d32a941388201090e219a0fdcae318e22a8a0afc2710402121c3f24027803e009c160801f02be07ec123c3fd0546101443342298c3a186c59841fb803e009c0af81fb04d210b422c85310fae242c2fb88d682bf009c00f8281048e187402f8c8d0a4e1f4420287e480bf08a456c4027803e017c0138403003e07ec13481d502be23a2160ca570c3a28e45cd8a2685470f8c7724269921a09fc2fc424796363234485422997362a6202fca4f0836017c52c861b1d7e28e202fc4030bd60f2421a86d50dae28e47258e4700be33dc26080e50b4e31c451341fb963a186c3e64027803e009a0e9c527067e0602013c2810806009c48080f38a4e1f42013c281080632341e48ccf1d962b642d380e5004731c454c401f80460d2419d802714c2009c011801f03a60cec0798a6283a7009c011801f0676298c20e8401079210d436b832d104d009e013802303a607ea110c34912660cac44541fb86920cec2008b49122a0f2478480e515d616ec11441d3804e17fc19c8022804f008c00f833b0802009c0e98b4b15da075630d8ebe83a7245c1e48aed1e12333c14c8aae804f009c079c3c9008f0cec1a280470fce246447c842d08b2306429682a3121d011e19d8401083e10d436b832d10e6127c41c40278792107419d8401086a1b5c1968401083a10d436b86d51c8e009c07987de804f333c2d38f0901ca212463888388047008c0238027003e233446787dd04de1f220bcc41b083a246209ec5271229048e4988fed1171008e1e48022819b1b5474586ec8047048c02380270046007c21c86d71c9a04f420d80cc827b1f9c48a8577122d033606684390dae39340ab8271051210b436d87050daa3a2c09e8357079a1ba40bc8931122e11cc181851d044222ec19a8ddf056e0e942db8609062e0ad20bcc4390dae39340bc85770fc105e621c86d71c9a055c13886510fde05f40e2413d88721b5c72688f5027a15dc2718ec70fd104f63f78407123d033630f80cc8247011c013801f027a0f240238027003e10e436b8e4d02ae1d9c2dd812318e1055e47181d10e96238209ec61f0792033206eca7f1fda26fa023c3c9008e100420f84370dae3934013801f01ba03ee5228a430aee208206ec01f004e011c06e8401083e10dc36b8e4d01f616ec3b3804502470d1c03c40fb8b7631c402240dd883e187c02d8b9b02f1011e1e4804680cb2bb47f689d6808f100420f84370daa392c76680270046007c02380dd04e2100420f84370dae39345768fed00ca275a06ec01f0046009c02382c080cb05f44244047808e))) (q (q (ReplayFast.packedGroup 6 0x333c78485a701ca31c441d405b803e3d54200805f00b624d41e4843504e623940fdc17d0dad016e00f8f5500be100402d83c9086a1b5c1968b5f14fe060613f895680b7007c7aa805f08023d5421b86d704e6016c13f8957158605f45af405f8802017c19386d50dae391c0488c15119e117445f4091924e117446e405f88020a0c4ab83c90fa210d41918ecb090a1b5c2d385a901ca039c07486511c9a31c456087a50121013e0508e8100d5007e02f8181009e009c00f8ad906862b8200fc04f0792009c12382c5083e10d436b801f03f60d0c42f8269153107ee1e48247086a1b5c43182691541060602f801f009e009c0c08909121a1f947c086d711ae09c40fd86ef121507ee726869b1b0222ba0c0c027009e007c20f8247086e1b5c328818115ca2b644238ae1085a2a0413881fb13aa0f745e08ae30c262b6a0fdc6ef1b022b8a0c0c18103f600cc134885f10ce20447b783dd10c909a60198b9b0ca2091c134861913fe09ac5e0811b02be2c82134c033173609c4328861f095a1d9c1218f6708be03c40448043039507ee41b8e4d154a3dbc551869b1f6627120c0cb2f10c62a847b782710402121c596417f915e2f04135826880bf007c027802700be0b140bf818115b105fe1a1817f080a218a0c0c3c9083a217c202846680bf007c02780270302017c46b8b9b11d106062ff861f00be242446b87e512023e0420285190dae23a40fd81810ca222bc11d8bc104d3046c481815f81a21664322405f85060f2421c86d51c96391c67b84c101ca017c2d38c7115c23f2c56c405f95323f94550404f804e013c00f819b04d1013e197815f009e009c02f848f080a211a247c17f11d10cbe0af8b9b009e009c02f832f02be1a2c00f432f91ae3b940bfc28307921f4419786e682bf1874027801f0a8e009c0af8ee511d2123c4ea8ae30506073c1e487d101421b9c3da832f02fd123e0ce8ee5083a0a1c728863c82bf1874772841d091e057c193448f91ae1874772841d08e70f24233c5d5086907ee20e84730c79013e013801f0336119c134868b095e151c0e783811dca3e0436a86d71c96391c3288e4d03f623a44ea89fb1ff62b8c3da884702fe3da45e083c90b160cc402741fb883a3e0436b8e4d0daa391c72582871dca12bc2f08547039e0e045cd848f0946235c08982831ca233dc4fd8ffb0982065c07280e70a46147c19885a70d2a07ec2bd826d0be60f44275812f0cce38e432144af850e06747c086d51ca211cc47444ad93fa204420589c489472c6c48087c713e6100c0bf80a088cf009c00f819b04d2107430e83811dca10dc36a86d71c96391c7268467094623a44fd8ffb15c61ed44238331080e1b841e4858b009d128e20e861d1dca10dc36a84a302bf1b5c36a8dcf02be242a251cdcf11ad123e36a8dcf115d11ce0198bcf11ad119e013801f15b2373c480442788ce109c20d86a1160e1bc4429446793c2275c4ef841b1f8510c60a38194884f2bb423d884887fb01dc06043f782ca0c740f681a5039a16f429d425382ca404411880e50b96094a1d5ce471c9633dc0c780e507550f6e1458efa87af02cc05a801a878b02d40b381ec873b0d247c043458fce245c23d88b0819b1b5c32886411381021632089d080ab1b5c3288084804f009c00f8055019a0d143f787f106ca1bbc3f9436587920d24200841d08621f8436a8e471d160d943ec8165063a07b43b681cc86cb028c37c87e6868b0d141b2839d078a0f5c1a48f810dae194437784ba87af07144998651085a184c36b891f0da62baa1cec345073a1bbc01988e4873b0d1447a836586ca0f147b7893309760d241ce43c5926222ec378891686cb088c20d89171ede24621a2c41d068a0da447982e711550d1620e840104460f2421a86d50dae391c3288641038a0ecc44781f90b4e39a445842f192620b9c45d4223850e1004139819d0066238c00980a3016a120c1b28673040e05440b98c2f0a2e0f2421a88e10d5a2362066c055004e007c066822305e2107c1a28f6f111614f436a8e8b100e05941a3825b034606940e68df70b7a210c006c0f101de00321a3c165050e0c740f580a310e6145c3764345883e0a1c44688891d7e14f436a8e4b0c522012178c8530dde2152111c0cd00aa007c20083470daa373c42885c71091033620f8055004e007c20083c5019a088c17883c9086a1b5c32886ef01090bc620f89e105ce2c1a111c41f0802088c2f182751ede0f2421a86d70ca21904023820105e2060c08b8ef5008603c47e442f184023dbc0d181a51296118c0fc80f101de16f4006c00d0035088e20f8401079210d436b86510c8228844e885e50ece090c3b782710402018c0f182f10445033600f80cd07ae1bbc1a243d7803e03340198a8a819b06741398287080200cc1eb8f6f0026028c05a848306ca19cc103815102e607ac28b8ab1159a033421d43d78792107c20084350daa3a2c5578acb084e25921e2c28708020d1c36a86d71c96391c728865119ee13040ce864101ca169c1e28c7113be171c4eb43c58802273c2e389c6868f107c1104055804e01541a387f104ea18747bc87e0868f015400f819b004e0d1c44682750c3a3de442a4347883e01540138401064e007c14386d51ca209341a3837110a50d1e2ea801e80ab007c0cd802708020d1c1e289350792) (ReplayFast.packedGroup 6 0x10041dc8419086a1b5c726818101f505ee20f82c4805705ec019802a82330d242bb871d0d323e02048c277081500ae0bd809108020ee420c84350dae393410080370dde127c08c802b0fde1fc427185ed17661f62015c4010772106421a86d71c9a1b04328820104ee05f40d389210056050434682170b3603444d68750823310041dc8419086a1b5c4ab818104760464120c8311f9e20ba08cc651040209dc0be811b01a2085c0a08958812305ec01b801f0dde127c0488221083e09f2048c401003e1b5c72682410792046478480910fd5046600f86d71c9a08042008101023221f443f87ff09c6180434641198ca209dc0be8119134202240a0868d0eb22fb2120ca6f105615dc538417b808a00dc00f817b006e1bbc20083b9083210d436b8e4d0daa392c0ce827318be0a340ab8693014607a416e81710266120c10382b082f71a141398c5f157e05ec3778ac0808b09042008419077210d436b8e4d006e1bbc139840118be01140c081568483007c1208685044109f61ce892484831b5472588dd145a3b34554417b82f620ea111c2010282085c648868c83e3096c126821a838b18ac33340af8a7a1c6459d40818bc613f202dcc710892169403186f3197101560b98c2e806f016c0e28036808f05043a68a49043900de200801f1eaa07c41dc84350daa392c74586c3006e222c3f9895701d60604349885504fa08ec41980a31f9e223413a8013100e3de40b28253068e07b42d38dd3034a3cbc7f5844710f21444677403788023d540f883b9086a00dc0238a8d00660152023c40103e2291c0c088f6806f10047aa81f1077210d436b86510c82393401b81cf010215dc1888275015e011c25d89570476314c08d82cb141d02be20083b9086a1b54725801307d2088a040cacd0066287a01bc4011eaa07c41dc84350dae19441208349015e02040c08036815f10047aa81f1077210d436b8e4d048215dc328864104e602bc4688a350622255c11d8c53023629ac165c0d10b323f62057c273080209041a48f55077210d436b8e4d03022394057820117360b2c2d287490d1a0bcc2cc8ed085970804142863f046612842df85910d1a1d22120c933030229f20f8cf55080224a45ae88810a7a0b9c36b8a151c9a15dc57f8ac316be0a14019820114e609fc1e48ecb01ca18fc11984a10b7e164434689a2838b016c00f841d08020b2c1dc80a9086a1b5c32881c503e223cc320834918c622ac1b488c0838b100405481c50fde0d2463183650fb90716200841d077210d436b8e4d0ca21b547458e47015219040e28349048215dc168822311610b46200841d077210d436b8e4d01521b547238651038a15dc1a48c63119e0b44211897f118d071632881c511c200cc60a88cc8597107420082cb10fa1fac1a4853d18c61b544158dcf10990b2e20e831b07920b2a18dc41d06360cac29e82e70baa22d401988dc86571074200847312490c6e20e840106360d2429e8c630daa23247258f9d0c1a33da18dc401124a29bc1e48f09199e03942d38c71157d09062f083030a3239a47e583350712090434a4311959e29fc0198a20859723bc20084350daa391c14186e71ff62bec42680a30a2e0d2463182e7147e1cac4ed42c595fa2bec0bd884c84d32d6c43e847b142109962bb88f483ff01c4060408d9fda272a02dc05b003e0234200826911021fcc16281ff04ca2232162c3b706361b52134cf55080209a416283b9015210d43ed86d71c9a3fb413287f0858b1fac0ff887f109a18745cd883a84d30a1c200819d04d202a419542698fd621ac72886d50e31023602d808d032209a413286d70ca219041628047144210fc02a42c584e6360419c426983221b5c3288641080202a413488ab076608041388b9b090e187445d426984e63604188408d803e3d540e78401011a0f2421a8aff15861b5c100803304e21944165836e811b007c046826584ea0dc2046cf55039e100413283c9086a1b5c3288641116a02345094265850e3d54200819d04ca0f2421a86d51ca223ba132c2731eaa00cc11086d50dae2f3c6c088e2847b214c350880c83e31f84054c28312ad016e200801f00b609a41e48f55086a1b5472380a9181630543ee40a99eaa10d436a8e470479016e02d801f0151069e1a8856c815310047aa80a9079210d436a86d70ca2069c5238aff030212ec30e81f0834f391c0d38a3f11de099454240a99eaa10041e484350dae194432082c5015217ac200861d06de2e6c0f88181146902a60548a14858b3d541e484350daa391c1628c0b182a181c45f42c5815222d44e589b704cb19b4132861d0b8902a630e86b317360f3c55980e11339017e142861d0d0d016e200801f00b6017c7aa83c9086a1b54723885510423054426405f803e016c05484011eaa017c1e48435148e1b5c57f818111ca117449a405f88020f2421a86d50dae391c02f81a79816037660a88c080bf28fc57e88ef065a069a02dc401003e016c02f80a988023d5405483c9086a1b5436b8e4b0ca2393425d864101ba3a9c50a40a988020f2421a86d50dae391c3288e4d0c8202a46058c15114d02a632083c9080222d450989b70f0e0a0c3738ecb098202a407385ab0f9d016e200801f00b6017e02f8269910220cc0c087f280bf017c3f587dd048f0eec2d68cce80bf0a0c4ab882b0792)) (q (ReplayFast.packedGroup 6 0xbe62cc8cf30432136c803427d8dde09f45648c9912c50bd628d8e40845329e42298b44825f04bc11442f3882a07e414c80831e610bc606d8a8685cf0aa45b44229920e08a4529427d84fa237a041c279051e165c04142dd86520aa4184801a85a30b4427985050e6e06bc2c8838e85a3105479887630e76165c29c83ea8107164404182591d6207cc0b981348597109431a4083882a020c0f98250859320b4229886c858b299c2298b32853313cc282825084fb28bc2298aaa82bf141439d412f825e057a134c8cb07b6237a132c0830c2109060e381c9028a09541f2407f84b6081403f423d991a2812114c453162d089e2fa8c7c844317341d5421f94ea32345a041bb8166006a0afc82d102e057c436404b851a3ac47d0804b0c2906e60ce828f04f6004c05d80b50dca398c3a3867309ea09640b98648825f04bc0dc809314bd04be50285c9137104b6096812f07a1069e3158004833712ac2ae417f8a362e020bdc51b06060cf40568c5682bf0cf421482f4819733fc0654157828239743a682f9194d054e0cd81a68127103427380930c821aac18c4137834204d2095c201043d010602080c081f7067414586ea811b05040b68fdb031a02fc24981cd1cb9001e00380b6808b06ec653403d844e27d2015c12300560234022402b803e00ac022803d15ba03dc07d8ee5076e1b5c726865115c623a4423893703020af426d8a39011239ec4ea804f03662b8430d8dac824700f40158a8081f703ac47440858b4e076a01ec085007a011430c8b9a807b00ac01e883681b709d430c8f78807b10140428045051a1794015801f0c3209d401e8a9d076e1b5436b8e4b0ca2235c4ab81810d2608ec51380a318a62a6c309841307de0e5c800858f0b2a004c23e82c913d900f62028085008a00ac00f803d11ae2a740c08a26810b3b9400f802b008a02141db86d71c9a036c10080fb024621943f2806b0302204401988248247080413883b70dae1b547258419008a00ac243890b0302295c032898881f709c477283b70dae03ec24388630fca186c68b8181104903ee596890b0c36345c0c08a5681b73b9400f802b008a02141db86d71c9a194436a8e4b11ae255c0c086930476289c051869f1542036c08e8aa3011201ac2f9857f1389036e0158836810b2c944308905153a09c410084870dae0282022c02b008a2b9400f802b008a02144868b2710ce10140c889570dae08ec3288c5302362c840af8aa4810b007c0158045164e02145988403076e1b5c726830b13fe24341398403076e1b5c0c08a591b02219a048c4130b323422022c02b003e011456e802b181623a2022c091010a00ac022812301b6101407d40db81b602a41db86d50dae391c32886d111ae230c019817e8247242443180ff880a02a2022c02b003e19c402240919dca021401580ff01b602a41db890912161b5c72688d70d3623a404888ae81ff3b94015801f10c22c944828b2304de03fc1c18119883a193c32886571c8e1b5c38f8ffb1b3a10da07fc26f15aa014428d86831b962942066c24d06390216042802b019a101443380fb98161f92066c0fb010a00ac066861d173603fa07dc08500563b9407d80ff95ca02a447440fb80563b9406680db173608041db86d704e2121c11480a91215036e43380a90fc903361db86d51c96235c6018aa4810b007c0158b270ce2007c0158045920a0a0c1e483231d962b7414c8a9c807b09d435a83df026e185c36484f91d0d00de07f853f093a1122015c037007a00ac042808d008902be1388f7901ed019614486291a2d011601b80af08020ee420c84350dae39340228119062e0bc2022c4010772106421a86d71c9a255c11d8045019a019419d8426819b10041dc8419086a1b5c72686510daa392c1448b9b0c52033432080db1fda0cec43840db8d422012066c40112ae08ec20c80cd1f9e2522066c819062a2872022c40112ae08ec0c083b9083210d436b8651008a09047e78641137902be24f8036810b00f40158037010a023630c86e2810b00dc00f849f0d0a02bc36b86511c9a021404686411fda21fa046c815062a284a042c7eb0c8222d2022c40108320ee421a86d71c9a048c06d8181067629ec35089ba807b00ac01b86ef003e00dc01e80450802055c4ab823b0772106421a86d70ca2021441f8fcf1081021618a8084808b011430c804504ea3de4542404591ba09a420f853d0dae194472680450aee1ada01ec08d0dde100420c83b9086a1b5c726803d019a03ec03241198fb63fb43f840fb867608f201ec61b080210641dc84350dae393432886d50d86392c01e85350256169c07d82fd01d61a4c1ca80a3066607b41168dc281f7054c0428870807b100420c83b9086a1b5c72680fb06760bf40c0803d103d03ee2008419077210d436b8e4d068a054c0c08a62811b1bbc34282210dae1944726808d008b021443f402b8056011401980370dde046420083b9083210d436b8e4d02f603ec47982650fc105ee13e8036823300dc00f827d0dde05ec49287eb0232249a13ec27718bd0116015804504fa00dc3778037003e069c2008419077210d436b86510daa392c0ab89570d2608ec05182dd011204744288fcf10a509f600f8a84834f067413982890bca14d430d86490962183c2c082b082af10041dc8419086a1b5c726815681f7) (ReplayFast.packedGroup 6 0x107c1e481b5050a080411b8405086a1b5436b8bd70ca226fc5e08a6a846f107c41488330d8a01820dac41f0792208420284351362008c51e40af805608541e482710bca02bc0da80a10dae08dc04f824f057605f416e831710550b7605086d71c9a100c4ab823b0be6136c5f687f6857709c40be8820846f028436b82710622080418c41b5805608541e480af083e0c3c4188405086a291436a86d71c9619440da81ab013e093c202879b0bca298c13c876714e2255c349823b0156029c08d811d03b3034c06a86210c8d06d61e4802b042a107c0578831080a10d436c86330dae194436a86c31c9629140da89bd04d63d9c08d8089011e022c06880d30c8a161c1008271190a3dcc057879b14f60a24531809b14e203ac34980a3015618b415d84491f42371403185a5197229c481f823707fa29341e981d88577169c12883950726177426482bb06a612a4220409b8822090c3b3820b01e2026c16e41b5883e0f241388315086a1b5c181831b065605f40da823b12ae3b2c3d9882a865728f460c88208637107c18a84350dae19444188a69148a314c11d89571d961ecc53843038792107c18a84350dae1944138831104020c0c18cc487105e013c4044303906229a45e089bc815f09c420a861907c61b2c2fd80af079e36e40758a3f053231c210ac3c9042a0c0c21c4215919a1f7410a88cf0632229c13881fa86330f7446242158fba101446683c9082a0854468841d086a230436b86510632231c2998599114e19141358c22863323443ee840518a608ec3c587d0842b18641cb83e30d960c0c2c388c9042a231a18bc2790ecd0c5620183ff14d10c4652289b1009e290a09dc13b0c7d0c2e2de816d08910c0e466834311890bf6100821e836b1084414406d836a01b217cc28105450bd608481031afd0bc669a81011a510b6616286d685930d0c28e81f516e90b1620886511c9a30f415e86e1126e0344044858709b60dfc19440198e120062160c1491dcd09f62ee858d109509e601b84d5030509a65ef86d110dd099620d833f0581095e5e08a2081e70a04079423d85020a8c503422987820f1c1148a008473107420284350dae393475685e1022209bc02885f108b613ba114c29d13cd085606b8256842314fc24d83a484070f1c21a41b990ea0d0c434416f89f615d20a8c6d110a104de39e813081f7100c202884081bf186c29a834c816f2ebc5eb409b9eae110c73c408d9d660a9c2ed405d80ba3abc001405f9a863b6c16c8d3a800f0024003401180be09ec008809f0a16397c7318b7d09fe3e642a084e108ee02346798215013602f47c58eed05f60eb405b810d1b0e362c6cc8d91069e356205bce171bfe38dc6b6834f1c41026e02f827b00220e1c12a850b011a027c5f6819f1cc6030405b8ec312e5023602f801104f6027c2858e6316fa2aac51788df191a2b22009c09b0f19004602f801301be02340088972811b09ec0a082951e56312412a85911cba023427a40df80be00440098973010309ec0a086cd0d9e026c06f82030101037e36681410d1a3dac2c88597034204c4046c0bf18723f6a040c0df19e61664366868d0266081403784f502de3f6a008c01300be2e6c377808d113e004c02f827b01022e6c0468201050a03ec00885871002261c20689a9132e0a6c1e180d70d820db207dc27b0b32084467940118402191467f8ed101be18fc63880111ee10236100808d1ed604dc346408587ce0fbc13284b080272a1c042828700be06740e7827b0bc6004c0dc80b5090603ec339815102e609a45b38ac8810b2a1c02f827b050a021430e8294810b0bc45178ac51592237c62d8084836f0eec35c417b82620dd47494085953e05ec555405f810a13fc02f8085036e18745cd89dc836f08a402f80850cda187417e864f173609e40db88f08453017c042861d1736213a10fc27917d506ee059902080bf273404284ff00be2b7c47882750c3a213c320864f036f345c7258a411d9a2ba202fc05f0109066e27682dc810b02145808085033606dc3778b63142e08040488b5104020a14441892b17822f5c327419b810a066c58041b7810a2b120cdc0850dde2d8c4958c99043d04be1008f13097e3104249844881270d5c1fd40858dde021445b8a1b13ba024c64c8944812708f44dc4085812623c404986ef125e021409787ed113e08040fc816508c6169c48980c91cd2247403c8724810b04bc3778093125e232c28d8c5b03ea39fc3f688f104d6066413a828504020214327867917820be448e40858bc2391c33f83d1010a180a097c8df012706dc09781bb0126213c57485191fca1c9439386510e0a2f045788cf3053a136c0cd8ad283771bbc0978b04836f04bc543409395be213c0498ae8825f09f4100812f036e32646e780910c9e20045e08996836f09f409786ef036d03265cd820104ea1664679864519fe3ae40648ccb037607b20dbcb9b040209d42f181b716a6166467980910c8a33fc26d81f901b200040c181a300363ae466541b7910e2f043278e4b0d8626a411c820103f2118c2d380e51fd604845ac80a307ed04be13e8229025e0a14100829b17ae194433d8701036e07d44168bc114ce33cc14e84db05ea297c525819b8682066a0dbc2750bc60b241358bc1058a166467984db000206da17ecbc10c822c7a114c6ef0451)))) (q (q (q (ReplayFast.packedGroup 6 0x49608c811a816f100c13f841f0dce10d405686d50dae0844040c271050a08045eb848710e5004e1e4801f016e04940568229003e027c127827f083e178c0fb8e5f0a66142c1c3808108ca165c62683030026095421a8ecb0daa039472390030d122bbc7fe8aea816f0f240fd80ad016e08a65a38b4b063621c205bc01f083e08a414e8cf309b602dc2028857102621cc437834b0e2502de11486cb19e6107c21a86d70cf61b5413f8113046e21bc5a48a0715d617840cc826b050a02da11bc7af10e62824577819904d607d417e4229883e0c0c21a86d50dae391c3288303045209a47fe823d178208da114cb3710e62f0450441fb803e0f24092c41f04fe049433087291c961b543738439080a0c0c134829d10ba0d2c44541af803e08a404f824f035e07ec05683c9080609fc76580e50486084657587b7009221220fdc1fb035f007c216816304fe0c541ab841109a606bc1d88317015a21c420282b6835f0d5c21682a7035e08446554317883e049472586d50dce10e42028889068621c218ac01f085a058c13f887706290ade76580e5056d08a600f827f062e0c6419580ad1026281c3c0822900910cae20187d286330c5c13f81fb015a0f24201841f1d9610d407286d7048639340358aea83f7100c0fd4317803e10b40b18317080a2224438845310350c5e00f842d02c609fc18ac3c91d961b9c07280ad056f090c57641fb84fe1f4a063c26d018d026e0fd87ee808f01ec023849f013506f61368f690842161c3f4864d11d904f679687f28137011c1e4801f09fe0ba404d81790a8e10d436a86d71c8e04f40de8281199e15245ef85ab0b52148411c87e6837b22f43f985031e7904f60bc84350dae393432886d51c8e3da42c380f317be1f9c32688ea81e71fcc61e80d10c8a23da04dc93501e6245a023c01f027a026c02388b912621fbc04f81571141011e09e809b062e007c1748047063205e40be829d079206f43d7852f117a136c04f8bed114905f61e48314808f04f404d8317003e0cac023829d079206f421c86d704e205f472686e10b0e194461e80d10c8a22aa023c357085a0a242f282e904e222ec48b809f049e106c28e83430876327436a86d70602228c7458651066a05045f68e5d056e011c14a8ca70a121ce41bd83a4865704f404d8317003e0cac60c88b3013e055c44d432b85d222ec48b809f08761b5c451865117da011c28484f7089a3a243d54317803e0ba43ed87f104cb027c3f3843b0fb21b5c5f68e4d1dfa1d3204dc13d003e0c5c49887ef1832247c14e88fd079206ac174891508360cfc132852b0dae24cc3288c3d1ece0344044809b11e50c661e483150f5e3cb218bc2e9003e0c5c0118319122e01ac14e83c90e3a06f4633431983ea06ac28e834308761b5c36d8e4d0e0a08562b184ab053a0852011c023122e3064487402387ba10ec0118920862f1fc418687e6827b007c20a83e3027a0c6418b431b880a1eba18bc01f082a0f8c18b829d0a6606f43ed8c7711790c5e1e48317080a1ebc45e81f70102229218cc01f082a0f8c18c813d92661fbc1e48281080a04f47564319803e05e418c829d19e60f240de84db05921c4c48c431982f20f2418b840504d61ebc21a870912450c5e0bc87e70fe61fa41a183ff0a550c5649887af12690c46210891e818f06642ef827f083e044c21a8ecb06463ab402886d50b5616a429084eb07a2199c063862a860710141ff8879191a21a2174c403080a1fc216ec40507fe1fa215dc4030c9508de59a8c8d16a90856456869b11fd07ee3ed806b0fe105fe20183ff12410296272826d02fd0126202827f083e3b2c37384350092029436b8e4d0d360d9a0eccecd0686405a0dec343069623e2091c3bd080601ac1a58fae81b707ec21a40af89fe00aa03dc07b024622fc20f80af09fe28cc20180a10dae036c51689570476108451582c5103d036e03d88bf024602bc27f8a3301421b5c32886d51c960f242018a230bbe107c08987910702075451a82830fa20c8c67b89fb0b5203a40738a29014e0cc47bb881f076a30f41aa80d50c5d02be03d83c902460c3c45f8791146202bc51680eb01b628cc20180a1009e3ba436b8651103e28a461e82bd015606d605381d881b701ec45f8a231816036c51a40af80f628c41e48123117e107c0578a3301421b5c36d86510d4a207c1da8c3d14560a74512834b0956042417440af80f628c409188bf082a0f8c51a881f080a171c514407b815e0f2401584ff04e2127c0da8405037a107c21a86d50dae392c72386511c9a01ec1428201090e2f5c53f407b948e29143c989fb19ee3fec26082bd187a1b8449b807b01d2039c26585a90b5600942c586ae837b10141e48271119e234420e8435081223020dac7dd104220c4419828504021b1405040af8056085405781b50c3e2e6c20f83c910420b742028435148a0aec36b41b5883e0f2401581b503ee14cc2858e5f070e02046268255037a08dc20284350daa2f5c4ad41bd9042101451d8a430b8e291a0dac5e3083e0f240da859919e6136c27982dd050a0804322809101a200040c18797037a0ff41818405086a1b5436b8bd70ca23ce44df4303905e20cc4118bd706961bea16ec41f0792208420284351362290c3c98a470dae09ac14185c70ca2046c08e8ecb0dce034c06a80b0836b) (ReplayFast.packedGroup 6 0x9c4029812900ee088c05c81f3091204d409884db040a1614000839908ae16d42d38041014601e603c88ed0d1e2bda03cc17f083e1a3c03086d710aa01e44f1417f82f2018436a817f1c8e23dc73488f2817301dc1118e731d4214ec131830706521aec15080bb0132065403980b916d104a61ea861f082a09c40298013061a0804113812903e612240b985bd089104a610082710542341c65c863f18e204a40f1822482bf110c222815e861b0f54134c01304e20a1c30f84151ec625bc03086d50dae1b0444a826904b634242c382a111220daa181ce851a0e096c3b88ca485fb096465542f5851e080425281cb02ca07e461b81a3099a3aa2013c3cf004e040c69c42699ca225da039c16700e609a40c942f184020f6c010821880d301bc0b3806885af35c436b4297852e006a161c2d71c290aee1f08fd2856f098c4f442998326063403b8f8a852f13b4042427980ea10c2134c1ed03d21244131426585ea0bc210acf1316d5062610a898a81b70b340c480da84af3d9c15e8a0c805f00bc794424784b60b04131423d86e604c211cc26b080a046a11bc1f902ca390c0f641379b8a04dc0f6422999fe033c2b341b984b20d6411441b1836210f40dc84388107105410080831a11051e0a38cf9194d08ae12d820504b207aa114cd5f1e760962111c1690966064a10fc80510061ff41ee87f4842b266c4cc83dd128506be06c801a8353083c798417f8dae194457388491782275a0a8c7fb02a2035c4b741518ff6046c135893a826f07a47398e710936098a06ec19d04ee0b0a06dcb7303d102160d18ed2810325ec6974013802601ec01583b904e2036c13f83850302198420184050e52037414280811fb202142cc81371816223209bc49f11120764438408587fe101443b84ff010a305443c40dd8772036c075818107fe100c015838101ee037427f8af50456186c3298db881bb0604202840301ba214c365861904fe0e143308729030210140a8885481bb06041ff840301d60ee41c083cf1b722bd430c8c0b15ed036e06d8201005604dc27f8271093e0ba41db81af0dae121c12387f281b70e04015813709fe036c24f82e9076e06bc36a86d7058a391c06e87f2826f036c015813702fe06a42998210835305fc09b80db00560e040d482118c3e2e6a0d4c201082209c42f18cf30b320c8468484db09e6191467f821901b21744108863f0de6003c0d48001030508460b5816d003640fc184842f08ad05fe09b88f3077223dc3d784050fc104de06d813708060edc0bf820104e21b5c243817d1c9a026c3f7802b040209c436b8487080609920bfc17f0056027c3f08157112905fe4558403076e1b5c726806b11e504de06d817d051200ac138838111ea08040bf809f049e2efc09b85d11ee6050445141378b7216cc09b417f82fa24c445d81f50fe2064436b86db1c9a1c1448b83430a3a08520bec6190d95036e01580db09fe05fc1db86d51c8e05f40d78c15027906be123893482fb127c06dc27101b60844100817d08060edc36b8487035d05f606d802b05ba0edc0d7817d0daa1b5c72386510d8230544918bc1188a189445e421191da06c436a8e4701ba23da06dc2710832036c20183b70dae1b047268211043e080424387db0fd2088c3ec421f91da3e943f0421180d609b418840db805609c406d808502fe24841db86d70d82084411188a2842305fc1db86d70ca207ee49088bb17821fc2042c2890bca09c420a8619010a400413c829917a1036e01588f5077210545be86192002136c47988ab059223aa040c27f0702060407583d907ea169c7d08f3f1d61009e1e483cf1b49004e009807b004e127c7aa80af01b6020401540db815e013615d89270fd600ac1da804c8103151c1878080809b246c1e482c50e19009e03d801303f60134013821116b621f41e48403083e09c406d4211809a009c15d874310d60f2459e87cb00910136013802b16fa14cc1e4804d060608442a48b5c842300ac5be853307920c0c0ec87af167d07ee03d8013004e00ac0fd8405042208a4138821f046e1afc1e3829d162508de2028743167a09ac0cc827f0226177c34d87150e361c741e8867d0c6e07f41f98c210235087e202827f0dce087c2028743080a107c21a86d71c9a01ac59e421183f61014108822994221d0c501421183f6101413f821107921b9c10fc0ad167508460fa821103ea09ac0cc840504fe107c08982290da21ebc34b87250d7207f433d86cb043e33ca114c405083e0f2421a8ecb0dae039457f8651050a08041178c71023612847a586048423186436585c483f721f440a845310d5009e0158925004e249c0fd88b5013e1fac0ab889c83f7009c493830d1221009e13887eb080a0f243d7802712522df445a40278fd610143d789290c3217ec48884db0591004e009830f004d031e51080c7103906be3f987ef1eba1eba063c3b5141d011e5ab82571119004e03d8047003e004c24f84ff0a8e02061e4827f083e06bc20186e7086a02b436a86d71c9a02044248aef0f6e031c3708549199e15e42908525047106be0d7840510e2323444641af84fe107c3738435015a1b5457682971695004e009807a8247107c09183b5126e27642728af28247212c40688510246211205bc41f10ee10d436b865115ea27845e08852802706bc00983c9016d)) (q (ReplayFast.packedGroup 6 0x112431f80bd0b7a16940bd8cb8804f3f2400d4023880609bc092400d8056004c1438271052a003402980130046009c0348201050e09c402d816503f230dc25282c1007a01e605a86e480b70804143827100c23bac02d86090b6616e466584ed0086006c06789ec80d3004c006802304020a1c30f809102ca07e40648c36804f0804143827100c2009c3b38243008214dc114871080470f240114061834602cc1848099010d00c605a807e804700340098271050e00c407b835b0046018403481b9019e01e40b381e7052d01a60dd83c50552006a030c00d054e00340098271050e00c407b802302fa06e40dd806116d60aa4115843302ea2f4a030c5870902087c1c684350dae3934370897480470d6c029861f19e6166401184db012233fc10d82190002084c0d1801b016a04dc0344031801a004c14382710822014c1ab8027008200c40308083088e033c1608079048e09740b38b6906120fea041c041053a12f2030c041050e09c413c8221017a01bc05f8035010a2da400d83ed048d00c6009800d04e20a1c01382a7008205fc1b982fc804f014c30f8cf30b32136c27980010046024467f821b04ce03640d1801b016a01bc0b3814a804733cc26d80010642096c03f80b3016a0b9a006c3c9001a004c030828f0046080401382f302ca07e461b8d5f0b4a3fc4665803505e9009e006802710ee032c36b86510902062410f83b517822522013c0230026020c030402380260184147800d00621864138887701961b5c3288e4d004e052403c8167004609e439180bf08ea02f40428bd30431008e25c8ce301a2008c091809a804721dc61e80b7004501e60a4818d031611a405e80da804f004c006806100621864138828f00a6009c0b3816900f2010c05c80b303c22da43bd827880f3004c0b3887701961b5c72683cf0112027404c80bf00f22f4c07782b3002640b417f81850432161c07840b982d20ff425e8128804f0034009806101ee00c430c887701961b6431986d70ca209c41478053045602e405180b5017a02ec372819304ce32d4253832503ca2f1475d85a71d520344013810b0dce08ec08d827d10a5042e3288079044a06cc0fd88b50fb63e9445940b98026018414780310456003407b861910ee032c36b8e4d04e2014c0f681e90c1614e412c82610346051c14c84bd07fa02e404482cf00f2342c10d858701de03c643b80b71ed22032077c65108aa095a065c1b10d0a10d205cc3fd00d2006c1b0831e8063004c030828f001a0f3c30c8031058e032c3b480b8819702f46008bff0c4611345b940b985fe06a2018c00d00c218641388031053e06a2018c013051e0f3c1158b6b0b0e113425f80b903520bfc01882cf1a1632e205cc10b19c9018630f841500260a1c0068061017205940fc8c37046e169476880bd181a191205cc20104e234242c8805b0b7e05cc31f85a51a0d016e100827100b501ce2d28cb880c3187c0af801300c202e403980bd00ee0b3478a81ec80e702e4030800d0b86187c0af8013050e09c40298073097a05a47c5818a80e7057c20a8073044607cc0988135040a1a8c065821a8173018400685c30c3e057c20a8013050e09c40298279017201dc15940b984f206540c9816702d200d405c81bb01dd01860068f5512de0ffc03086d70ca20542077c2790326006c5e98b6902d232d413183610d4501e6726865110ee026c15e8022801b014c009800d04e204543b3824308be03bc078807907b50456009800d0082014c08a812707aa089c134c46b0979089e0208271085a0b4413c8221017a01bc05f8d5d010a2f4c00d835f074a0e9c1568ea8824f0454009800d05a2010443b828f00a601dc11084b9024e096c1028f1b0456096409881850d623e8c10e80a309b60344112841f0dce10d411d86d70ca2393408d85f310a5089643b8225004609bc37f40239262008c45d4127822a004c029800d05a201dc11084b9008209c4216828f024e16c41ae822705da0e92113c1150026014c006807705ee0882112c7f10fb61fbc1ee87e6824f16744f68b87024e0862110c271051e09e4391819302ce00d4110820517a609640dd422180820a3c4f682670b62078c6554115802600341688115035321dc10f81a9083e10d436b8e4d0247048c05b4115853e04520d4c8a10046223a08ac013001a09c41478303008210b40bf8cab04b20d741d4811507a905fe14786090b620ada08ac01304e20a3c181842d195609641ae850f0751042e10f80d1174e02dc45140418a7216dc655400d8c3e057c00980530082003408583f70616059405e84bd03250036100815f082a0a1c138810b00e60c2c0b28c37037607cc006410b8402057c20a828704e2089c6848591021616f44f6811507f20ca477c8c88821708041438271089231c40b9817101de27b403cc4ed00850106020861f02be004c1438079021605fc25e8f15092e07ac0a382b282ff010403c810b0c3e057c094c2790565042e0098f6312de018436a86d70ca2225411088071782252a03cc0410c3e057c20a8013050e09c4029826900ee088c03981f3091204d409884db071e08141ae80010b4e0864085818519b601e2085c2ff0742042a039c077044639cc750853b04c60c1c19482a101760264039803516d102e67398ea1035227b2020c3d50c3e057c20a8013050e) (ReplayFast.packedGroup 6 0x14023802b1f021b5c726869b0be617c44e489cb09b6161c0208763054e270409882090419016e137800508320ee41db8fb90daa1b5c45489c70eee392c328808500b61a4c0da82bc8107001400f88e1107e273c06180a10dae19447268f6700da17ca032c01f0056001407d8acb1082238c4e8826b07923e0404286d70db6035c54586510e0a2ae40328ac10ece0a7428b8a95007f12ac01f85c080cb3e0436a8e4b008e238c545841f0d26028c4b280cd00c901260ce82731cf6093c3a24047803e011c13a861900f600ac009816303ee17ec21684db0092237455f80cf139501261dc804901060ee40c081d9080a20e2041cabf107e10140c0404991c2236416488a8808f007c009807b008e20fc3ef8841072220e2023c0fb003e011c00f802b0106031c04e83c91832036c46c87a10091036e216826f08360d0c1ee843b0a3a1d0c5cf8f9111521b5436d88db1126136c2c38273013e3a2c3828411053a0d5c7cc81c9049e2354269814504b60fec25585c104821ce42c2830119560cdc77b8f150f3d031e06d88dc813b23841e4827f018e1b9a041c38103023e940c882d911b5011e07d8acb11c61d0c557401f800a02bc30d801f0e7e054c015800d13962b0446e883b04d6028416c8082803f03ec023861b001a237400f8892808f00ac006807b0c36036c7fc801f0a5a027402340db84fe1f5455440d9892e08d202bc05701e902ce18080b2803f3fe400f852d096e05ba067c4531551032e28b81da819323841a188d88163027c285827b1cc500361dc84190192100c21a86d71c9a0e0400680050162255c0c0823b00f617cc29a84db0c3615c2058c0af00561f7c0e882c50161032600680af000a238c42080eb077210140c08ee900f6028c34f400d877210640658403086a1b5c72685df000a00ac1c0830f01920b141da826f0dc224dc46d8abb0b160032065c005015e238c42080ff159d03263ef8c0b1085031e0568aac81632364471870711b5029e05883310156029c353862f071615ec1aa40b98822066a05bc28b201902d6138812e816710a40ac4091981e024204ec4fb077d026e20f82ca813301ec517409184b61602043c9cf13a2271c4e585c707c6274a023c95f00f6011c4b04085883e0b5c21a408391ba107c5608421156501fe4e78343138d01a6327865100d20fc203ec28103a501a67258e470bf900f620f8405086a1ebc01e405b815603b4774403d8daa392c67b86d70ca2101413582391ece023c0628e4b02261784141812d0079011e13f80ad067e1cb2021c2511f4100fe4cf855c807b171c67b80b113f500c62f2828f175609dc04f8031049e0ac2018c277033a027c03080dd03921d1c018801a800b004c01980050055009e75683230dce2ca4765400d822610d436a8e4b0dae0a0c756832313f633dc22d84cb090a16bc1c586691eee0cc403e8304800b0f24013841f007a100c006801304e210d436a86d71c9a010c0028201093e2e6c6e7848700c220747b485870c8a33fc06c801b02e23f2466580570ad6064c4034005801a09c462f8013001a0a1c01e8027008e010c1b1841f080610d436b8e4d0ca2044c2ef827110aa278c3df8c3d057a24dc37080d301aa022404584db0b12018415482c51d660e041808f770c86121c002803f17a501362428e4d0dc215e40264047883e100c21a86d51c8e13047fd84851c9633dc0738e51032e0a0c36b8e4d0226177c2d4804d1092203428f826d17ea162c023404d9c9a177c13789370dc2116c1e8846109960712021c41f080610d436b8e4d0daa13fc13880430402127c6e78487018e31e443c4043883e100c21a86d71c9a194436a85df09fe0a1c021826f076a0af449b86e113b2022426d84eb09be16240238af7178a1ad2023ce471c96044c1418e5119ee3fec260819701ce121422d81c507a1010e20f8403086a1b5c726884b0b1a03c2013c3c9007a100c00684ff002609c402180470402127c0308027082e10d402686d50dae391c72684870fb61fcc5fa86bd0b0e145c3228cff199606ba013c013001a018424f8201080609c40bc84350dae393424387db17ea161c3228cff01b21c440134047801a09c462f800d007a010c2018013008e105c21a86d7058a1f82023c03d0086100c0bc84350daa1b5c7238e8b1c9a19440bc803d008e1fcc370858701e5011e726865107020d8c3f088ab0e9e23ac14e8c3d057a24dc37088e701a6022426d84eb09be162419f8eb30602409424586f4808700340218201093e100c138813d083a10d436b86511c9a121c0de87da80871f8460c88ec807b00341388c5f007a003427f8013050e016c10080470792010c202888d17ae1b5421c8871067e0a7442d40438402107c1438271086a1b5436b8dcf0ca2223451082391ece03440448fd91ee632142c98021048a332c02189ed02e618fc0f680e501463ba2023c41f10ee0c9c36a86d71b9e1944023405b807a003427f89e1002613fc4298405050e0f2420f8113086a214c5848aed0f761b5436b826b1ca217841418651032e3b2c37383230472034c1e880e9014e16a406a81a6807b003427f800d04e200f462f8934807b22ec3f8826b05d2003400983c9050e09c420e843511ea1b5c100865103f608e408e80d101123f647b98c850b2600841228ccb008632d44f6817303da))) (q (q (ReplayFast.packedGroup 6 0x3214754903f0b2627b2053c63f02e60804231828b04e202a40538c1909ca02ac000835b196a08a400d40ff800a031a06bc0d701fd023604f808c836b146c7fe8bdb197a0e6c39240478856011a0d9c1b105aa351a0d8c05f035e0b7c1698d3e835f0b8c17082c283530944118405f80be3b6c17282db1c21052e0028055029606a2095c2770255052e050814b0b92054a0d4c00502a1069e00280ec81a711bc10c408f881e10ac34d8bc906261c5404780d301ae011a0cdc703126d06462218ca8821f043c6bd81091a61043e08181011a490206040810f021a347a0c6c25f0042085a0c4c58d01d90606019801882ff046c056814682fb317c138813c82f711ac238857482f315a43aa85530ab638ea0bac24b18490276646808a80f701ec766809c801b0034766804880230a3412c8ff2800b0014008416f800a39b2014c005005105a60028b6e82cf001473f4163800a27e20afc0050f11057600289b882b300144654153800a29da0a8c00516c1052e0028b2a829300144424147800a29020a2c005109d04f60028a86826f001456f4135800a2b4a097c005160504b60028b04825300145784127800a299a092c00510f5048e00288fa823b00143f6411b800a23c208cc0051255045600287a6822300144e6410b800a2a7a07fc005156903ee0028abc81eb001456240f3800a2b1a078c005159103be00289dc81db001450c40e9800a22da073c005140903760028a0a81b700143b540d5800a258a067c00512a90336002889e819300144b940c7800a269a061c005102d02e60028886816f001442c40b1800a20f2057c005135102ae00289968153001440040a7800a2692050c005168502760028b40811700144364087800a2ba2042c005131d020e0028a5280ff0014416407d800a29b203dc00514e901b60028a5e80d700144414069800a2c02032c0051225016e0028aaa80ab00144964051800a2c52027c005125d01360028b648093001453c403f800a286a01ec005161900c60028a908057001452540278bce17a409840238e62131200fc491016d006600288de8027001457c400d968a001600280130056008c02a8049080a0064137801f083a003414e802711b222a446a83c7067e10d402886d70ca201b415e40278026012400f841d00320ed413784050222073c013806902360af406a80d3008e1b540504027803e0a0c024803100560064006829d002609bc2028a8f078e01440428a8309b60344105802702e202e2006c013004600ac024801f083a00641da8055001a101446d8aa713921e8c02d40318092007c00c80130056008c02a800d080a23743d289cb00b62aa200fc0490032004c015802300aa101400f88e513a6107c1da8ab115760a7454b83c7067e10d436b86511c9a0af403689368033004c015802300aa13fc02484050222073c00f88e3159e274420f826b155e00640348ab902363d9c06a80d3053a011c0278a948047012401580130062107401188e1007a238c1da88db007e14bc1a5829d11a900fe26d84e5008222a201ec02311c200c40098049080a00ac05888a904d62364064851908761b5c36d86510e0a314c46d829d007e2352011c0310092101400980a9007a372c01187ad139e016c5564023809210741da826f080a04440158013039e008c08c80d501a60af402386d50e2a10d403583c713920a744e1403d806210740248405022200ac00981cf007a2b2c05889cf04d62ab4034823918a6047406a80d3008e18f201ec031009210142e38aaf005610541e48031009a012420280a9007a021a026c049080a171c015801301622aba018c049080a007c56688e50062013436b843b156101360248013003e194472682bd00d624dc044857f13a500c61e48049003e004c0158acf0162274c1358275083e2b343d88287080a073c21a80850daa1b5c54680d501a6035c725865115760474190829d01162a5c558834b095600c4313866f12ce05740b282531cea3792024c7df00260124015800d1072013442080fb0e6a007c42180551016016e1368283022610742f083c901421f4421083231d961b9c02886d50a46147c2d480e7066213ac220866b0d4d015604f81be8093012441f404d8056012427f883e80930f243ef801f108618c441c40479c8e392c2f0828313f633dc7fd84c1025a029a020c09f1cf5004e03d8041002600ac023804900aa100c14e804c80ab011c02080130fbe238c20280af05f22382026c8d500fa2362024c0470082004c02484030502236c1e08ead0a4e2362024c0470082004c01582dd11c6236c1e087af09fe2382023c041003e004c472404180f6107c0898013005609fc0248403008e3234020826f076a015414e8a8f078e02147568435199e1b9c06986d50dae075c0264055991a004c553404f8daa080a024c013005601040238c8d009213fc557404980263234202827f05462ab2023c041080a09fc00987d5003e2ac2020c041191a004c41c40418026007c421403181d202ac090401f803e011c015804104e6027c0188b7d009203ec5448a8b009e360441a404f8dae10ec54140498512012429c805480831bbc002802b003e0104064807f00b609b4027841f155a108419f8ab7053a2a4a02dcacb06862aba020c02b000a03ec187806501063e0436b8e4d00d6202c02d840704de) (ReplayFast.packedGroup 6 0x992011c0230279013e00280f2804700ec023818b028200340168023007b1394077402380c6003460c804703160504002803d0a260644011829d025100f600680630626034460c80470316050408780f7085a03ac094829d0079011e00680b501a9004e006802d01de07d40a3400d801a05f4009402580d6046a009c00d025a003408d800d027a018c1418113001a00ec137840f009e03bc04e87250cb601947fd84c113f633dc0e7818f050e145c2d38013014607bc12d81a50142136c1898bc9126e031401287150e3a301402340a18076103c137827101620b3424b80c101123c4c15e81310cae161438f8b92813b09bc13885df0ca2393415e8937035a19dc0fe848680cb196c07a89fa809f003401d804f0a06027c15d8bc517da1174392865b1ff6130467b85170b4e004c0728f171eb60eba027c03d1b9603740a3404d857e136c08c400d800a0274005804d0142018c138809d0402002c2438725001a0a6c032400d814208041388063013a121c32d800b001a013a050c00b0132027400c810701e102760ea80b900c6127c0058099013a028408e827f01f60e1432d81110ca21904162810a823b127c00c40a18dba0474005806301421174392806500c6117432d800b05d60032050c005009b01540268153191a028208ec0f10032002c04c8107991a016a06ec0dd023500e60c581930072402a06cc10301b212f2081c46b1ce903ae23585d281bb021c646812c8197030415780b080f301e470a40c382de0f3c061409d817217ac04e83cf093e05bc061c1b7020d02e6002849f01e50276216861b08b205ec296406780ce0272008c379002102c62b78035005902a60818d16813b18fc34884488117080416080dc80ff0284646804c80c705140028063001601fa031c0a9016202e406182731ef202740a0861f00c6065c0e58f1d0ca9018e05c80c304e63de408e8149013a0804346861f0b0e09fc016808b00c6169c2dd812501d63a9c1dd865b0cba0fd4726863307b217742ab85ec80c717941008495050a3e8422485d100c605b43b384831f61022e08e809d005a2c4404540b9823a09fc0a4809d005a177c0b3828504da07d40cc80b104e2080408f8e4b0cfe2f5c1e88385017204942dd80cb0ecd047e27286790e2a0fcc5f385ee813b0474005807f013a02e424f80b08203046c0808145000a04bc09e831309ca03bc26d84e3026e027c61e864f1c963e54035c06b028d04661778156812b2fdc04a41078a2a01cc0708d94820709247b240b5816a032207fc0a3023e1a040ef40f582fe021a06fc377002100fe33a815f007e06d407440dd84a208f2015c3410055035e1e5802a818f12ac015408d8dee023205bc28d035102ae1388216814f07d40ee409184ba024203ac0271281005e13785df002e1a6a037c11d005a03a402a869b003209c438d867d001608040ac83f3027211fc030403582f21d5401a87550a9e1554704401b80ea01bc00d408182661e1203dc07b010102966d28daf0aa636d203dc101020e040c691405180a2069a03cc2b900550146050845302a500f6077847b026d004617f8011005500c6148829304cd00ae09a80b702460014028800b005600c41388201090e196c766803c80e7035c058406b9d9a021a034c201050a04ea032c06502b22f7c027406184e23dca02fc40f014a06d201dc005025d00b6034800501ea0464035800b040209c40a884870cb601ea008c05f036206bc0d98d3c801700b406a802d0032002c0168c9901e1002e0b2800b050e395406f85b900223de42528609017a07ac0c9818b08da098a008c1651caa093418e80110cc602f425c8022806b380c2a58e048017002c016900f01a9002e145802d00160a54125823102ca0352005c073006a0a4c005403585163f32005c00500e600b401a800b00c200ec02c407383c6073201dc03b063a00b406a403b806a145c01681e7046a039415584d90075018628b828b005a067424181330ce6398c0e1874702c2326c26c80a3030232f40784035805a00d412d820700360f5c030831d00e604cc3ab4073800a01660798111016211ec0854035806a145c145802d046208cc0f180e504ce179401dc01917b603c2016c271000a0164068802d089207e4039802d089205cc01d8c70805b01640688005040209c4019828b005a05c411680790376029c07680c3174e161c67f801b03120d6c06e4079805a059402c80d1000a09c4039c1e300e6161c063407382e2080410c877f05e100b602c8005173608041388033051630dc03980790c1200b47978f610b4a086430f86090ad616fc0c9844702a900b6304828b186e001410085b507460e7c30f82450ad602ac05e802d03d2068c38840ab85fe11e46f540798402016401d8073893216f466586f280b309c4019828b00b201e424c84a103da02f4249807280f309c41008059043615f4642818d000a0a2c4f68263015601e471e4073840216f42508c37032601ca02cc2711ee606342248c7102e205cc81f818303c600ee0028201199609c4019803b031a3dcc10d80ab207e1124807818300b232240f080c080770804665828b03761bcc01d8710818f031c5d380a8814f00141008ccb04e200cc14581bb0c7e31c4231817301fe029c05580a901a20c4c5d384db0b0e08542b740ab84020a2c0c68f730436)) (q (ReplayFast.packedGroup 6 0x3a9c32d8e4d0aee0b1400140098002013a003c00f0016001c00280010132018c079801900b6002432c8936800f0004003800d005a0014070851502de01cc6cd8d890ab6364a007c00102790026000800d0032004c01684db09c6000c04f8041053a1044127809900b6024c28e802b0165000e0858001800200340028211002a018a000c0090192003c0048289002e001c5cd80110ece169405882010006004c13b800d000a136c02e80010a1a041406940118c161824025400f80120a24006802d0026005c003800f017602fc0648b9b1f4218fc3048783006a032c06f8011038204aa007c013049e0024144800f029a006c08282010191006e009800f029e002414482770392068402180c8801f000c0098277001a00140e3817501a61d42004c0030012004c13b8007001a00140a08721017e006c3a68bed17ee0d6c00e40038012005c0098277000e001404f80031cba05045f682550e420a5400d874d17ee0d6c6e88c71089a31ca001c013013e093c004801704ee001c0068005001e000c0648b9b04020a14029861f00622efc01b8767003e00a4071806707a6385471b8d6b0666021200fc013013e001c006802d03fe00d43798044802b005c009803b08ba196c012400f8026003c0d08255002e003400280c9173601a431f8fa10c3e05dc2d982510dee053c7cc400f8026027c1278009002e09dc003800d005a07240e18021029a060c007828916d2084c09f8101052a083c011801f002a11440138dbd0b9e36fa013c00d005a00a42ad807101f9008e0038da70bae36aa00fc007001a00b42a985511b610056003800d005a36a46dd855b1b65003e00b8063004600ea004c00f002a004c13b80090102008408b819f0306025c72e80c8802f00cc009c0130016001409780130016021c009800b00c6003400b89370e2a392c38d8705062603445e48089003e00b40808007000a10a409080c9027a028c1fe80c70056157428b83330d6207b40d281f11d3a334c70c401f8026002c08d4017800a004c00b800b025d005e006802d09ca004c00580ee8027005c006802d02b2007c002815309ca018c60c812708f6020c14e80c7005e035c34d871b0e0a009c0248099000e01b401580130aba145c3b383d300fa019c03c402f802e007c0318159019e00140a9800d1832049c0138049005a139404c8271000e380c0c8814700ba022a00bc00d005a007c0fa8063000e00e433a8139005e005c06680770329005e0068063005a139418980d10d361c5433f80a702ce005c02d402f803e0034031802d0d361c6c38284e5000e001406380d71bfa381c701819b0abe0f4c30f81910056145c3b38c730109009e136800d005a1394089808e803f057407380e9000a03b4766865b0ca2393403186e1187a04442c380d10c8a03ba00bc00d005a09fc00b867503fa04e40554007800e007c09e4007803e011c00380630076055c02680890919001e013800701a20034016801f00c600bc01e8312805f007c01d4007800e011c0c2801f04e202540c3846b092e003400280ab043a01ec78d83cd1f59009e0038047030a007c1388095030e05a401380fd005e35d40848d2a805f001c0238187001a00b400285530ab2043c2278d33021235f2013c063003e0014068802f0b0e009a017c007008e061400f8271012a03440318219003e05a40038091005e00fc2e785d91b6d00be00f8005004f2e9c097401f800a007c0238063000e061403080d1040209c410c8587174e05940178005008e001c0b2801f00c600340c2806101a2080413882190b0e2e9c0a9805504fe2e6c30f84971f5a0a140b5846b004e056c241818300ea065c2c985b31f4217440728f370ece145c07f83fc803f011c0038165030a018c04c804f003e00642c1865b1d9a016a00fc01f007f003400384970d75007e002800d000e125c1348047030e007c070807302de14541528d26803f001414e8058800f001c02b800700ee11ac0068005097a124401f861f00be007c5cd8099017a0df201fc46b001a001c03b84bd0922112c0818cab07a6038c0328051007e02da032c00d005a05a407b80a480bf0034002861f017a02a41be814680af003417d84c480a30034235807701b1007e003800d08d601dc25e8103003d00fe103805680730014017c05100a9008e006802d019a036c067805f015d001e003828705120a1401d80c9031604e40118fdb0279008e031800d005a00fc0a340078046011c0038c3701ca00140c5800d028201bc01c876f0016018c016809b005e03440288f4f062609fc272815c80a30034016800500a1017626d84d10002072a017c023000e1124002800d08d639d4100827104363aa42c3829d0046001c22485a7001a011c0c5820104e205040058063094e00140b1814b0626121c385810d0bb9001e0118047031600e472a800b001a001c1398143005e168402e87670e22124404b82b480bb00140618099001a0064016805b00ba172428e80ad00ca1244046810a80cb35640848d1c805f001c13982950046002c04c800d0032011c0c580391caa11ac016822f046a1ccc07c8dd3047e016c2e4810a800f008c00580470316402c003802e8073002c006802d000a187c14a8b9b04e6006404c900b00b6150400384c28047011c0c5800d000a008c30f829504e609c480580391d0a) (ReplayFast.packedGroup 2 0xc6000400c8001000a03cc00380030002004c6e580f0800f000404c8007000a0154001807e800f001c0008018800f018c0018001002606ac006802d022a06d40784003801e0004006802d000a018c0058099000e030c00c800901f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29229 : (runProg 6 (evenMask 217) (s29229,get4 s29229 0) p29229).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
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
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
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
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h28 h60 h64 h72 h76 h80 h88 h96 h98 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u72 Z811 72) 80) 96)
  have u78 := (R u96 (R u80 (R u72 Z817 72) 80) 96)
  have u112 := (R u96 (R u80 (R u72 Z823 72) 80) 96)
  have u92 := (R u28 Z1413 28)
  have u27 := (R u60 (R u28 (R u12 Z1423 12) 28) 60)
  have u26 := (R u60 (R u28 (R u12 Z1429 12) 28) 60)
  have u32 := (R u60 (R u28 (R u12 Z1432 12) 28) 60)
  have u20 := (R u60 (R u28 (R u12 Z1433 12) 28) 60)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s29229 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5083 u20 20) u78 78) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1281 93),(R Z5481 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2331 45),Z6198,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3232 u64 64),(R (R Z7672 u64 64) u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z226 65),(R Z5182 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1568 29),(R (R Z5589 u26 26) u27 27),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2578 49),(R Z6458 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3542⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R (R Z5277 u79 79) u103 103),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨Z1871,(R (R Z5698 u27 27) u112 112),Z1871,Z1871⟩,⟨Z2775,Z6676,Z2775,Z2775⟩,Z3826⟩,⟨⟨Z988,(R Z5380 u20 20),Z988,Z988⟩,⟨Z2189,(R Z6000 u104 104),Z2189,Z2189⟩,⟨(R u113 Z2934 113),(R Z7207 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4337 u103 103)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5103 u27 27) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1359 u92 92),Z5508,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2393 45),(R Z6262 u104 104),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3317,(R Z7799 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z5204 u20 20) u79 79),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u98 Z1751 98),(R Z5621 u26 26),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u113 Z2616 113),(R (R Z6490 u64 64) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3649⟩,⟨⟨(R Z746 u16 16),(R Z5296 u79 79),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1960,Z5801,Z1960,Z1960⟩,⟨Z2802,(R Z6756 u104 104),Z2802,Z2802⟩,Z3880⟩,⟨⟨(R u93 Z1077 93),(R Z5406 u20 20),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2232,Z6032,Z2232,Z2232⟩,⟨(R Z2995 u124 124),(R Z7324 u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩,(R (R Z4437 u26 26) u103 103)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5125 u26 26) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1475 29),(R (R Z5527 u27 27) u112 112),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2505 49),Z6374,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3353,Z7846,Z3353,Z3353⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R Z5223 u27 27) u79 79),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1789,(R Z5641 u26 26),Z1789,Z1789⟩,⟨Z2677,(R Z6598 u64 64),Z2677,Z2677⟩,Z3708⟩,⟨⟨Z920,(R (R Z5319 u20 20) u103 103),Z920,Z920⟩,⟨Z2036,(R (R Z5828 u103 103) u112 112),Z2036,Z2036⟩,⟨(R Z2837 u103 103),(R Z6856 u104 104),(R Z2837 u103 103),(R Z2837 u103 103)⟩,(R (R Z4171 u78 78) u112 112)⟩,⟨⟨Z1140,(R (R Z5431 u26 26) u27 27),Z1140,Z1140⟩,⟨(R u12 Z2255 12),Z6078,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z3047 u124 124),Z7390,(R Z3047 u124 124),(R Z3047 u124 124)⟩,(R Z4558 u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5159 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1496 93),(R Z5562 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2527 49),Z6416,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3465⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z5243 u26 26) u79 79),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1836,(R Z5676 u27 27),Z1836,Z1836⟩,⟨Z2746,Z6632,Z2746,Z2746⟩,Z3765⟩,⟨⟨(R Z959 u20 20),(R (R (R Z5344 u20 20) u26 26) u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u109 Z2128 109),(R Z5864 u112 112),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2864 u64 64),(R Z7106 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩,(R (R Z4262 u20 20) u26 26)⟩,⟨⟨Z1186,(R Z5452 u27 27),Z1186,Z1186⟩,⟨(R u109 Z2314 109),(R Z6124 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7577 u64 64) u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩,(R (R (R Z5061 u27 27) u78 78) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5088 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1293 93),(R Z5487 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2336 45),Z6212,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3242,(R Z7678 u88 88),Z3242,Z3242⟩⟩,⟨⟨Z247,(R Z5188 u78 78),Z247,Z247⟩,⟨(R u96 (R u93 Z1583 93) 96),(R (R Z5594 u26 26) u27 27),(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u49 Z2588 49),(R Z6466 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3547⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R Z5281 u79 79),(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u109 Z1906 109),(R Z5707 u27 27),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2779,(R Z6686 u64 64),Z2779,Z2779⟩,Z3854⟩,⟨⟨Z1031,(R Z5388 u20 20),Z1031,Z1031⟩,⟨Z2203,Z6008,Z2203,Z2203⟩,⟨(R u60 Z2947 60),(R Z7235 u88 88),(R u60 Z2947 60),(R u60 Z2947 60)⟩,(R Z4349 u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5108 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1403,(R (R Z5513 u26 26) u103 103),Z1403,Z1403⟩,⟨(R u45 Z2397 45),Z6274,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3321,(R Z7803 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z317,(R (R Z5209 u26 26) u79 79),Z317,Z317⟩,⟨(R u98 Z1756 98),(R (R Z5626 u26 26) u103 103),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u60 Z2639 60),Z6574,(R u60 Z2639 60),(R u60 Z2639 60)⟩,Z3672⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5302 u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1974 u104 104),(R Z5807 u112 112),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2809,(R Z6763 u64 64),Z2809,Z2809⟩,Z3885⟩,⟨⟨Z1091,(R (R Z5411 u20 20) u112 112),Z1091,Z1091⟩,⟨Z2238,Z6040,Z2238,Z2238⟩,⟨(R u60 Z3000 60),(R Z7339 u88 88),(R u60 Z3000 60),(R u60 Z3000 60)⟩,(R (R Z4450 u26 26) u112 112)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z5130 u27 27) u78 78) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1484 93),(R Z5543 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2510 113),Z6382,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3373⟩,⟨⟨(R u65 Z434 65),(R Z5229 u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z5646 u26 26) u112 112),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2681,(R Z6604 u104 104),Z2681,Z2681⟩,Z3724⟩,⟨⟨Z924,(R Z5325 u20 20),Z924,Z924⟩,⟨Z2044,(R Z5834 u103 103),Z2044,Z2044⟩,⟨Z2841,Z6876,Z2841,Z2841⟩,(R (R Z4190 u20 20) u79 79)⟩,⟨⟨(R Z1145 u88 88),(R Z5436 u26 26),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6086,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨Z3051,(R (R Z7511 u64 64) u88 88),Z3051,Z3051⟩,(R Z4603 u112 112)⟩⟩,⟨⟨⟨Z139,(R (R Z5165 u78 78) u103 103),Z139,Z139⟩,⟨Z1500,Z5570,Z1500,Z1500⟩,⟨(R u113 Z2550 113),Z6424,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3491⟩,⟨⟨(R u12 Z517 12),(R (R Z5249 u27 27) u79 79),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R Z1844 u34 34),(R (R (R Z5682 u27 27) u103 103) u112 112),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2751,Z6648,Z2751,Z2751⟩,Z3773⟩,⟨⟨Z969,(R (R Z5353 u20 20) u27 27),Z969,Z969⟩,⟨Z2159,Z5958,Z2159,Z2159⟩,⟨Z2868,(R (R Z7151 u64 64) u104 104),Z2868,Z2868⟩,(R Z4286 u20 20)⟩,⟨⟨(R Z1195 u88 88),Z5466,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2318 109),(R Z6140 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7611 u64 64) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,(R (R Z5066 u78 78) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5093 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1343,Z5495,Z1343,Z1343⟩,⟨(R u109 Z2360 109),Z6228,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3260,(R Z7770 u104 104),Z3260,Z3260⟩⟩,⟨⟨Z265,(R (R Z5194 u20 20) u79 79),Z265,Z265⟩,⟨(R u96 (R u80 Z1642 80) 96),(R (R Z5612 u26 26) u112 112),(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,⟨(R u113 Z2602 113),(R Z6474 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3589⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5286 u79 79) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1934,(R Z5774 u112 112),Z1934,Z1934⟩,⟨Z2783,Z6696,Z2783,Z2783⟩,Z3866⟩,⟨⟨(R Z1039 u92 92),(R (R Z5393 u20 20) u103 103),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2211,Z6016,Z2211,Z2211⟩,⟨Z2979,(R Z7268 u104 104),Z2979,Z2979⟩,(R Z4369 u26 26)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z5113 u78 78),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1408 u92 92),(R Z5517 u26 26),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R Z2456 u64 64),Z6286,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3331,(R Z7810 u104 104),Z3331,Z3331⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z5214 u79 79) u103 103),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R (R Z5631 u26 26) u103 103),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨Z2661,Z6582,Z2661,Z2661⟩,Z3688⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5308 u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1993,Z5816,Z1993,Z1993⟩,⟨Z2818,Z6774,Z2818,Z2818⟩,(R (R Z4126 u20 20) u78 78)⟩,⟨⟨Z1108,(R Z5419 u27 27),Z1108,Z1108⟩,⟨Z2242,Z6052,Z2242,Z2242⟩,⟨Z3037,(R Z7371 u104 104),Z3037,Z3037⟩,(R Z4465 u26 26)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5134 u27 27) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1488 93),Z5553,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2515 113),Z6390,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3452⟩,⟨⟨Z459,(R Z5234 u79 79),Z459,Z459⟩,⟨Z1818,(R (R Z5664 u27 27) u103 103),Z1818,Z1818⟩,⟨(R u113 Z2714 113),(R Z6612 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3741⟩,⟨⟨Z928,(R (R Z5332 u20 20) u103 103),Z928,Z928⟩,⟨(R u45 Z2084 45),(R Z5843 u112 112),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2847,(R Z7009 u104 104),Z2847,Z2847⟩,(R Z4219 u79 79)⟩,⟨⟨Z1154,(R Z5441 u26 26),Z1154,Z1154⟩,⟨(R (R Z2292 u76 76) u124 124),Z6096,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R u60 (R u28 Z3061 28) 60),(R Z7541 u104 104),(R u60 (R u28 Z3061 28) 60),(R u60 (R u28 Z3061 28) 60)⟩,(R Z4675 u112 112)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z5170 u78 78) u103 103),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u96 (R u93 Z1527 93) 96),Z5575,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6432,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,Z3501⟩,⟨⟨Z558,(R (R (R Z5253 u27 27) u79 79) u112 112),Z558,Z558⟩,⟨Z1852,(R (R Z5688 u27 27) u112 112),Z1852,Z1852⟩,⟨Z2762,Z6656,Z2762,Z2762⟩,Z3799⟩,⟨⟨Z979,(R (R Z5357 u20 20) u27 27),Z979,Z979⟩,⟨Z2166,Z5976,Z2166,Z2166⟩,⟨(R (R Z2890 u88 88) u104 104),Z7165,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩,(R Z4306 u20 20)⟩,⟨⟨(R Z1199 u88 88),Z5472,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2322 109),Z6150,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3181 u64 64),(R Z7629 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩,(R (R Z5071 u78 78) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5098 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1355 u92 92),(R Z5501 u112 112),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2383 45),(R Z6246 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u96 Z3294 96),Z7782,(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z5199 u20 20) u79 79),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5617 u26 26) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2612 113),(R Z6482 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3613⟩,⟨⟨(R Z693 u16 16),(R (R Z5291 u79 79) u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1948,(R Z5792 u103 103),Z1948,Z1948⟩,⟨Z2795,(R Z6708 u64 64),Z2795,Z2795⟩,Z3875⟩,⟨⟨(R u29 Z1044 29),(R Z5399 u20 20),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2221,Z6024,Z2221,Z2221⟩,⟨Z2991,Z7279,Z2991,Z2991⟩,(R Z4403 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5119 u26 26) u78 78) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1412,(R Z5523 u27 27),Z1412,Z1412⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6354 u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3339,Z7825,Z3339,Z3339⟩⟩,⟨⟨(R u72 Z380 72),(R Z5218 u79 79),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1770,(R Z5636 u26 26),Z1770,Z1770⟩,⟨Z2670,Z6590,Z2670,Z2670⟩,Z3703⟩,⟨⟨Z883,(R (R Z5314 u20 20) u26 26),Z883,Z883⟩,⟨Z2031,(R (R Z5823 u103 103) u112 112),Z2031,Z2031⟩,⟨Z2831,(R Z6822 u88 88),Z2831,Z2831⟩,(R (R Z4142 u27 27) u78 78)⟩,⟨⟨Z1119,(R Z5426 u112 112),Z1119,Z1119⟩,⟨(R u12 Z2249 12),Z6068,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3043,(R Z7382 u64 64),Z3043,Z3043⟩,(R (R Z4495 u27 27) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5152 u78 78) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1492 93),Z5558,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2522,(R Z6400 u64 64),Z2522,Z2522⟩,Z3460⟩,⟨⟨Z495,(R (R (R Z5239 u26 26) u79 79) u103 103),Z495,Z495⟩,⟨Z1826,(R (R Z5672 u27 27) u103 103),Z1826,Z1826⟩,⟨Z2731,(R Z6624 u104 104),Z2731,Z2731⟩,Z3760⟩,⟨⟨Z934,(R Z5338 u20 20),Z934,Z934⟩,⟨(R u109 Z2115 109),(R Z5856 u112 112),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2856,Z7049,Z2856,Z2856⟩,(R Z4247 u79 79)⟩,⟨⟨Z1167,(R Z5447 u27 27),Z1167,Z1167⟩,⟨(R u45 Z2298 45),Z6116,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 (R u28 Z3068 28) 60),(R (R Z7545 u64 64) u104 104),(R u60 (R u28 Z3068 28) 60),(R u60 (R u28 Z3068 28) 60)⟩,(R (R (R Z5057 u20 20) u78 78) u79 79)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z5177 u78 78),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u93 Z1533 93),(R Z5580 u112 112),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6442,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3527⟩,⟨⟨(R Z562 u76 76),(R (R Z5269 u79 79) u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u98 Z1859 98),(R (R Z5693 u27 27) u112 112),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2771,Z6666,Z2771,Z2771⟩,Z3820⟩,⟨⟨Z983,(R (R Z5374 u20 20) u103 103),Z983,Z983⟩,⟨(R u98 Z2177 98),(R Z5984 u88 88),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u49 Z2895 49),Z7181,(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z4318 u26 26)⟩,⟨⟨(R (R (R Z1226 u8 8) u20 20) u32 32),(R Z5476 u112 112),(R (R (R Z1226 u8 8) u20 20) u32 32),(R (R (R Z1226 u8 8) u20 20) u32 32)⟩,⟨(R u109 Z2326 109),(R Z6166 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3207,(R (R Z7663 u88 88) u104 104),Z3207,Z3207⟩,(R (R (R Z5075 u20 20) u26 26) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5084 u20 20) u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1286 93),(R Z5482 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2332 45),Z6200,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3233 u64 64),(R Z7673 u88 88),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z5183 u78 78) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1569 29),(R (R (R Z5590 u26 26) u27 27) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2579 49),(R Z6460 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3543⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R Z5278 u79 79),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u45 Z1873 45),(R (R Z5700 u27 27) u112 112),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2776,Z6678,Z2776,Z2776⟩,Z3827⟩,⟨⟨Z1018,(R Z5381 u20 20),Z1018,Z1018⟩,⟨Z2197,Z6002,Z2197,Z2197⟩,⟨(R u113 Z2939 113),(R Z7219 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R Z4338 u103 103)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5105 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1400,(R (R Z5509 u26 26) u27 27),Z1400,Z1400⟩,⟨(R u45 Z2394 45),Z6268,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3318,(R Z7800 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z300,(R (R Z5206 u20 20) u79 79),Z300,Z300⟩,⟨(R u98 Z1752 98),(R Z5623 u26 26),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u113 Z2617 113),(R (R Z6492 u64 64) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3651⟩,⟨⟨(R Z747 u16 16),(R Z5297 u79 79),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u98 Z1967 98),Z5803,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2804,Z6757,Z2804,Z2804⟩,Z3881⟩,⟨⟨(R u93 Z1082 93),(R Z5407 u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2235,Z6034,Z2235,Z2235⟩,⟨(R Z2996 u124 124),(R (R Z7335 u88 88) u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩,(R Z4441 u26 26)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5126 u26 26) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1476 29),(R Z5528 u27 27),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2506 113),Z6376,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3357⟩,⟨⟨Z406,(R Z5226 u79 79),Z406,Z406⟩,⟨Z1791,(R Z5642 u26 26),Z1791,Z1791⟩,⟨(R Z2678 u124 124),(R Z6599 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3716⟩,⟨⟨Z921,(R Z5320 u20 20),Z921,Z921⟩,⟨Z2038,(R (R Z5830 u103 103) u112 112),Z2038,Z2038⟩,⟨(R Z2838 u103 103),(R Z6857 u104 104),(R Z2838 u103 103),(R Z2838 u103 103)⟩,(R Z4175 u78 78)⟩,⟨⟨(R Z1142 u88 88),(R Z5433 u26 26),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6080,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R Z3048 u124 124),(R Z7394 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩,(R Z4571 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5161 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1497 93),(R Z5564 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2529 49),(R Z6418 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3467⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z5245 u26 26) u79 79),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1837,(R Z5678 u27 27),Z1837,Z1837⟩,⟨Z2748,Z6634,Z2748,Z2748⟩,Z3767⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R (R (R Z5347 u20 20) u26 26) u112 112),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z2136,(R Z5865 u112 112),Z2136,Z2136⟩,⟨(R Z2865 u64 64),(R (R Z7117 u64 64) u88 88),(R Z2865 u64 64),(R Z2865 u64 64)⟩,(R Z4274 u20 20)⟩,⟨⟨Z1187,(R Z5453 u27 27),Z1187,Z1187⟩,⟨(R u109 Z2315 109),Z6134,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7605 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,(R (R Z5063 u78 78) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5089 u26 26) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1304,(R Z5489 u112 112),Z1304,Z1304⟩,⟨(R u45 Z2337 45),Z6214,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3245,(R Z7680 u88 88),Z3245,Z3245⟩⟩,⟨⟨Z255,(R Z5189 u78 78),Z255,Z255⟩,⟨(R u93 Z1590 93),(R (R Z5596 u26 26) u27 27),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2589 49),(R Z6468 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3550⟩,⟨⟨(R u12 Z580 12),(R Z5283 u79 79),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u109 Z1917 109),(R Z5753 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2780,Z6690,Z2780,Z2780⟩,Z3859⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R (R Z5390 u20 20) u103 103),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2205,Z6010,Z2205,Z2205⟩,⟨(R u60 Z2957 60),Z7261,(R u60 Z2957 60),(R u60 Z2957 60)⟩,(R Z4351 u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5109 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1404,(R Z5514 u26 26),Z1404,Z1404⟩,⟨(R u45 Z2398 45),Z6278,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3323,(R Z7804 u104 104),Z3323,Z3323⟩⟩,⟨⟨Z318,(R (R Z5210 u27 27) u79 79),Z318,Z318⟩,⟨(R u98 Z1757 98),(R (R (R Z5627 u26 26) u103 103) u112 112),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u60 Z2645 60),Z6576,(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3675⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5303 u79 79) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1983,(R Z5809 u112 112),Z1983,Z1983⟩,⟨Z2810,(R Z6767 u88 88),Z2810,Z2810⟩,Z3886⟩,⟨⟨Z1095,(R Z5413 u20 20),Z1095,Z1095⟩,⟨Z2239,Z6046,Z2239,Z2239⟩,⟨(R u60 Z3004 60),(R Z7340 u88 88),(R u60 Z3004 60),(R u60 Z3004 60)⟩,(R (R Z4451 u26 26) u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5131 u27 27) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1485 93),(R Z5546 u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2511 113),Z6384,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3375⟩,⟨⟨(R u65 Z441 65),(R (R Z5230 u79 79) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z5648 u26 26),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u49 Z2682 49),(R Z6606 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3733⟩,⟨⟨Z925,(R Z5326 u20 20),Z925,Z925⟩,⟨Z2047,(R Z5837 u103 103),Z2047,Z2047⟩,⟨Z2843,(R Z6951 u104 104),Z2843,Z2843⟩,(R Z4194 u79 79)⟩,⟨⟨Z1146,(R Z5437 u26 26),Z1146,Z1146⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6088,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R u60 Z3054 60),(R Z7531 u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩,(R Z4625 u103 103)⟩⟩,⟨⟨⟨Z141,(R (R Z5166 u78 78) u103 103),Z141,Z141⟩,⟨(R u29 Z1508 29),Z5571,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6426,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3495⟩,⟨⟨(R u12 Z519 12),(R (R (R Z5250 u27 27) u79 79) u103 103),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u98 Z1846 98),(R (R Z5683 u27 27) u103 103),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2752,(R Z6651 u64 64),Z2752,Z2752⟩,Z3793⟩,⟨⟨Z970,(R (R Z5354 u20 20) u27 27),Z970,Z970⟩,⟨(R Z2160 u34 34),Z5962,(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨Z2871,Z7152,Z2871,Z2871⟩,(R (R Z4293 u20 20) u112 112)⟩,⟨⟨(R Z1196 u88 88),(R Z5468 u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2319 109),Z6142,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3158,Z7614,Z3158,Z3158⟩,(R (R Z5067 u78 78) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5094 u78 78) u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1350,Z5497,Z1350,Z1350⟩,⟨(R u109 Z2361 109),(R Z6232 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3261,(R Z7772 u104 104),Z3261,Z3261⟩⟩,⟨⟨Z267,(R (R (R Z5195 u20 20) u26 26) u79 79),Z267,Z267⟩,⟨(R u96 (R u80 Z1648 80) 96),(R Z5613 u26 26),(R u96 (R u80 Z1648 80) 96),(R u96 (R u80 Z1648 80) 96)⟩,⟨(R u113 Z2603 113),(R Z6476 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3591⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z5287 u79 79) u103 103) u112 112),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1940,Z5775,Z1940,Z1940⟩,⟨Z2784,(R Z6700 u64 64),Z2784,Z2784⟩,Z3868⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R (R Z5395 u20 20) u103 103),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2212,Z6018,Z2212,Z2212⟩,⟨Z2982,(R Z7269 u104 104),Z2982,Z2982⟩,(R Z4373 u27 27)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5114 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1409 u92 92),(R Z5519 u26 26),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R Z2457 u16 16),Z6288,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3333,(R Z7812 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u72 Z329 72),(R Z5215 u79 79),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z5632 u26 26),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2664,Z6584,Z2664,Z2664⟩,Z3689⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5309 u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1996,(R (R Z5818 u103 103) u112 112),Z1996,Z1996⟩,⟨Z2820,Z6775,Z2820,Z2820⟩,(R Z4130 u78 78)⟩,⟨⟨Z1111,Z5422,Z1111,Z1111⟩,⟨Z2243,(R Z6054 u88 88),Z2243,Z2243⟩,⟨Z3038,(R Z7373 u104 104),Z3038,Z3038⟩,(R Z4466 u26 26)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5136 u27 27) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1489 93),(R Z5554 u112 112),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2517 113),Z6394,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3455⟩,⟨⟨(R u12 Z460 12),(R (R (R Z5235 u26 26) u27 27) u79 79),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1823,(R (R Z5667 u27 27) u112 112),Z1823,Z1823⟩,⟨(R u113 Z2719 113),(R Z6614 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3756⟩,⟨⟨Z929,(R Z5334 u20 20),Z929,Z929⟩,⟨(R u45 Z2095 45),(R Z5846 u112 112),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2850,(R Z7012 u104 104),Z2850,Z2850⟩,(R (R Z4223 u79 79) u103 103)⟩,⟨⟨Z1155,(R Z5442 u26 26),Z1155,Z1155⟩,⟨(R (R (R Z2293 u76 76) u112 112) u124 124),Z6106,(R (R (R Z2293 u76 76) u112 112) u124 124),(R (R (R Z2293 u76 76) u112 112) u124 124)⟩,⟨(R u60 (R u28 Z3062 28) 60),(R Z7542 u104 104),(R u60 (R u28 Z3062 28) 60),(R u60 (R u28 Z3062 28) 60)⟩,(R Z4695 u112 112)⟩⟩,⟨⟨⟨Z177,(R (R Z5171 u78 78) u103 103),Z177,Z177⟩,⟨(R u96 (R u93 Z1528 93) 96),Z5576,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u113 Z2555 113),Z6434,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3505⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z5254 u27 27) u79 79),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1853,(R Z5689 u27 27),Z1853,Z1853⟩,⟨Z2768,Z6658,Z2768,Z2768⟩,Z3800⟩,⟨⟨Z980,(R (R (R Z5358 u20 20) u27 27) u112 112),Z980,Z980⟩,⟨Z2174,Z5978,Z2174,Z2174⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7169 u64 64),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩,(R Z4310 u20 20)⟩,⟨⟨Z1200,(R Z5473 u103 103),Z1200,Z1200⟩,⟨(R u109 Z2323 109),Z6154,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3182 u64 64),(R (R Z7660 u88 88) u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩,(R (R Z5072 u78 78) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z5100 u78 78),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z1356 u92 92),(R Z5502 u112 112),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2384 45),(R Z6248 u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u96 Z3299 96),Z7789,(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z5201 u20 20) u79 79),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5618 u26 26),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2613 113),(R Z6484 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3620⟩,⟨⟨(R Z694 u16 16),(R Z5292 u79 79),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1950 u34 34),(R Z5794 u103 103),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2796,(R Z6712 u64 64),Z2796,Z2796⟩,Z3877⟩,⟨⟨Z1065,(R Z5401 u20 20),Z1065,Z1065⟩,⟨Z2223,(R Z6026 u64 64),Z2223,Z2223⟩,⟨Z2992,Z7280,Z2992,Z2992⟩,Z4413⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z5121 u26 26) u78 78),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u29 Z1468 29),(R (R Z5524 u27 27) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6356 u88 88),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3341,Z7833,Z3341,Z3341⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z5220 u79 79),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1782,(R Z5637 u26 26),Z1782,Z1782⟩,⟨Z2673,Z6592,Z2673,Z2673⟩,Z3704⟩,⟨⟨(R (R Z904 u20 20) u26 26),(R (R Z5315 u20 20) u27 27),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨Z2032,(R Z5824 u103 103),Z2032,Z2032⟩,⟨(R Z2834 u103 103),(R Z6848 u104 104),(R Z2834 u103 103),(R Z2834 u103 103)⟩,(R Z4155 u78 78)⟩,⟨⟨Z1128,Z5427,Z1128,Z1128⟩,⟨(R u60 (R u12 Z2252 12) 60),(R Z6070 u104 104),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z3044,Z7384,Z3044,Z3044⟩,(R Z4505 u27 27)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5155 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1493 93),(R Z5559 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2523 49),(R Z6402 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3462⟩,⟨⟨Z505,(R (R Z5240 u26 26) u79 79),Z505,Z505⟩,⟨Z1827,(R Z5673 u27 27),Z1827,Z1827⟩,⟨Z2734,(R (R Z6626 u64 64) u104 104),Z2734,Z2734⟩,Z3761⟩,⟨⟨Z936,(R Z5339 u20 20),Z936,Z936⟩,⟨(R u109 Z2116 109),Z5858,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2859,(R Z7060 u104 104),Z2859,Z2859⟩,(R Z4251 u79 79)⟩,⟨⟨Z1170,(R Z5448 u27 27),Z1170,Z1170⟩,⟨(R u45 Z2299 45),Z6118,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 (R u28 Z3072 28) 60),Z7559,(R u60 (R u28 Z3072 28) 60),(R u60 (R u28 Z3072 28) 60)⟩,(R (R Z5058 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5178 u78 78) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1535 93),Z5582,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2575,Z6444,Z2575,Z2575⟩,Z3528⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R (R Z5272 u79 79) u112 112),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u98 Z1860 98),(R Z5694 u27 27),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2772,Z6668,Z2772,Z2772⟩,Z3823⟩,⟨⟨Z984,(R Z5376 u20 20),Z984,Z984⟩,⟨Z2178,Z5994,Z2178,Z2178⟩,⟨(R u49 Z2907 49),Z7183,(R u49 Z2907 49),(R u49 Z2907 49)⟩,(R Z4319 u26 26)⟩,⟨⟨(R (R (R Z1227 u8 8) u20 20) u32 32),Z5477,(R (R (R Z1227 u8 8) u20 20) u32 32),(R (R (R Z1227 u8 8) u20 20) u32 32)⟩,⟨(R u109 Z2328 109),(R Z6168 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3208,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3208,Z3208⟩,(R (R (R Z5076 u20 20) u27 27) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5086 u20 20) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1287 93),(R (R Z5483 u103 103) u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2333 45),(R Z6202 u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3234 u64 64),(R Z7674 u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z5185 u78 78) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u96 (R u93 Z1580 93) 96),(R (R Z5592 u26 26) u27 27),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u49 Z2586 49),(R (R Z6462 u88 88) u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3545⟩,⟨⟨(R u12 Z574 12),(R Z5279 u79 79),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1894,(R (R Z5701 u27 27) u112 112),Z1894,Z1894⟩,⟨Z2777,Z6680,Z2777,Z2777⟩,Z3829⟩,⟨⟨Z1019,(R Z5384 u20 20),Z1019,Z1019⟩,⟨Z2198,Z6004,Z2198,Z2198⟩,⟨Z2942,(R (R Z7230 u88 88) u104 104),Z2942,Z2942⟩,Z4342⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5106 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1401,(R Z5511 u26 26),Z1401,Z1401⟩,⟨(R u45 Z2395 45),Z6270,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3319,(R Z7801 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z314,(R (R Z5207 u20 20) u79 79),Z314,Z314⟩,⟨(R u98 Z1753 98),(R Z5624 u26 26),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2626,(R Z6570 u104 104),Z2626,Z2626⟩,Z3656⟩,⟨⟨(R Z748 u16 16),(R Z5299 u79 79),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u98 Z1968 98),Z5805,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2805,Z6759,Z2805,Z2805⟩,Z3882⟩,⟨⟨(R u93 Z1083 93),(R (R Z5408 u20 20) u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2236,Z6036,Z2236,Z2236⟩,⟨(R Z2998 u124 124),(R Z7336 u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩,(R Z4445 u26 26)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5128 u27 27) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1477 29),(R Z5530 u27 27),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2507 113),Z6378,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3359⟩,⟨⟨(R u1 Z408 1),(R (R Z5227 u79 79) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1800,(R (R Z5643 u26 26) u112 112),Z1800,Z1800⟩,⟨(R Z2679 u124 124),(R Z6600 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3718⟩,⟨⟨Z922,(R (R Z5322 u20 20) u112 112),Z922,Z922⟩,⟨Z2041,(R (R Z5831 u103 103) u112 112),Z2041,Z2041⟩,⟨(R Z2839 u103 103),(R Z6859 u104 104),(R Z2839 u103 103),(R Z2839 u103 103)⟩,(R Z4183 u78 78)⟩,⟨⟨(R Z1143 u88 88),(R Z5434 u26 26),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u60 Z2259 60),Z6082,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z3049 u124 124),(R Z7493 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩,Z4574⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5163 u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1498 93),(R Z5565 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2531 49),(R Z6420 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3488⟩,⟨⟨Z512,(R (R Z5246 u26 26) u79 79),Z512,Z512⟩,⟨Z1838,(R Z5679 u27 27),Z1838,Z1838⟩,⟨Z2749,Z6638,Z2749,Z2749⟩,Z3769⟩,⟨⟨Z967,(R (R Z5350 u20 20) u26 26),Z967,Z967⟩,⟨Z2152,(R Z5868 u112 112),Z2152,Z2152⟩,⟨(R Z2866 u64 64),(R Z7145 u104 104),(R Z2866 u64 64),(R Z2866 u64 64)⟩,(R Z4278 u20 20)⟩,⟨⟨Z1190,Z5464,Z1190,Z1190⟩,⟨(R u109 Z2316 109),Z6136,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7606 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,(R (R Z5064 u78 78) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5090 u27 27) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1341,Z5492,Z1341,Z1341⟩,⟨(R u45 Z2338 45),Z6218,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3258,(R (R Z7684 u64 64) u88 88),Z3258,Z3258⟩⟩,⟨⟨Z256,(R Z5192 u78 78),Z256,Z256⟩,⟨(R u93 Z1592 93),(R (R Z5597 u26 26) u27 27),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2590 49),(R Z6470 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3559⟩,⟨⟨(R u28 (R u12 Z581 12) 28),(R Z5284 u79 79),(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z5763 u103 103) u112 112),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2781,Z6692,Z2781,Z2781⟩,Z3860⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R (R Z5391 u20 20) u103 103),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2209,Z6012,Z2209,Z2209⟩,⟨(R u60 Z2958 60),(R Z7265 u104 104),(R u60 Z2958 60),(R u60 Z2958 60)⟩,Z4354⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5110 u78 78) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1406,(R Z5515 u26 26),Z1406,Z1406⟩,⟨(R u109 Z2420 109),Z6280,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3325,(R Z7806 u104 104),Z3325,Z3325⟩⟩,⟨⟨Z320,(R Z5212 u79 79),Z320,Z320⟩,⟨(R u98 (R Z1759 u97 97) 98),(R (R Z5628 u26 26) u103 103),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R Z2651 u20 20),Z6578,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3680⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5305 u79 79) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1984,Z5812,Z1984,Z1984⟩,⟨Z2815,(R Z6771 u104 104),Z2815,Z2815⟩,(R Z3923 u26 26)⟩,⟨⟨Z1105,(R Z5414 u20 20),Z1105,Z1105⟩,⟨Z2240,Z6048,Z2240,Z2240⟩,⟨(R u60 Z3005 60),(R (R Z7342 u64 64) u88 88),(R u60 Z3005 60),(R u60 Z3005 60)⟩,(R Z4453 u26 26)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5132 u27 27) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1486 93),Z5549,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2512 113),Z6386,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3385⟩,⟨⟨(R u65 Z446 65),(R Z5231 u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1815 u97 97),(R Z5649 u26 26),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2708 113),(R Z6608 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3735⟩,⟨⟨Z926,(R (R Z5328 u20 20) u27 27),Z926,Z926⟩,⟨(R Z2053 u8 8),(R Z5838 u112 112),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2844,(R Z6958 u64 64),Z2844,Z2844⟩,(R (R Z4202 u26 26) u79 79)⟩,⟨⟨(R Z1147 u88 88),(R (R Z5438 u26 26) u112 112),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2270,Z6092,Z2270,Z2270⟩,⟨(R u60 Z3055 60),(R Z7539 u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩,(R (R Z4631 u103 103) u112 112)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R (R Z5167 u78 78) u103 103) u112 112),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u29 Z1509 29),(R Z5572 u112 112),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2552 113),Z6428,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3498⟩,⟨⟨Z530,(R (R Z5251 u27 27) u79 79),Z530,Z530⟩,⟨(R u98 Z1847 98),(R (R Z5685 u27 27) u103 103),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2754,(R Z6652 u64 64),Z2754,Z2754⟩,Z3794⟩,⟨⟨Z971,(R (R (R Z5355 u20 20) u27 27) u103 103),Z971,Z971⟩,⟨(R Z2162 u34 34),Z5966,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z2877,Z7154,Z2877,Z2877⟩,(R (R Z4294 u20 20) u112 112)⟩,⟨⟨(R Z1197 u88 88),Z5469,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2320 109),Z6146,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3179 u64 64),(R Z7617 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩,(R (R (R Z5068 u78 78) u79 79) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5096 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1353,Z5498,Z1353,Z1353⟩,⟨(R u109 Z2363 109),Z6238,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3263,Z7776,Z3263,Z3263⟩⟩,⟨⟨(R Z270 u8 8),(R (R (R Z5196 u20 20) u27 27) u79 79),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u96 (R (R Z1654 u88 88) u92 92) 96),(R Z5615 u26 26),(R u96 (R (R Z1654 u88 88) u92 92) 96),(R u96 (R (R Z1654 u88 88) u92 92) 96)⟩,⟨(R u113 Z2604 113),(R Z6478 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3595⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5288 u79 79) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1945 u34 34),(R Z5781 u112 112),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2786,Z6704,Z2786,Z2786⟩,Z3873⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R (R Z5396 u20 20) u103 103),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2214,Z6020,Z2214,Z2214⟩,⟨Z2989,Z7275,Z2989,Z2989⟩,(R Z4389 u103 103)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5115 u26 26) u27 27) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1410 u92 92),(R Z5520 u26 26),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6292 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3335,(R (R Z7814 u64 64) u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u72 Z332 72),(R Z5216 u79 79),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u98 (R Z1763 u97 97) 98),(R (R Z5633 u26 26) u112 112),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨Z2666,Z6586,Z2666,Z2666⟩,Z3691⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5312 u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1998,(R Z5819 u103 103),Z1998,Z1998⟩,⟨Z2822,(R Z6778 u64 64),Z2822,Z2822⟩,(R (R Z4137 u26 26) u78 78)⟩,⟨⟨Z1114,(R Z5423 u103 103),Z1114,Z1114⟩,⟨(R u60 Z2245 60),(R Z6056 u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3041,Z7379,Z3041,Z3041⟩,(R Z4477 u27 27)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5137 u27 27) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1490 93),Z5555,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2519 113),Z6396,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3456⟩,⟨⟨(R u12 Z470 12),(R (R Z5237 u26 26) u79 79),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1824,(R Z5668 u27 27),Z1824,Z1824⟩,⟨(R u113 Z2720 113),(R Z6616 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3758⟩,⟨⟨Z932,(R (R Z5335 u20 20) u112 112),Z932,Z932⟩,⟨Z2107,Z5849,Z2107,Z2107⟩,⟨Z2852,Z7029,Z2852,Z2852⟩,(R Z4227 u79 79)⟩,⟨⟨Z1158,(R Z5445 u27 27),Z1158,Z1158⟩,⟨(R (R (R Z2294 u76 76) u112 112) u124 124),Z6108,(R (R (R Z2294 u76 76) u112 112) u124 124),(R (R (R Z2294 u76 76) u112 112) u124 124)⟩,⟨(R u60 Z3066 60),(R Z7543 u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩,(R Z4703 u112 112)⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z5174 u78 78),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u96 (R u93 Z1530 93) 96),(R Z5577 u112 112),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6436,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3506⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R Z5256 u27 27) u79 79),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨Z1854,(R Z5691 u27 27),Z1854,Z1854⟩,⟨Z2769,Z6660,Z2769,Z2769⟩,Z3813⟩,⟨⟨Z981,(R (R Z5361 u20 20) u27 27),Z981,Z981⟩,⟨Z2175,Z5980,Z2175,Z2175⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7176 u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩,Z4314⟩,⟨⟨Z1205,Z5474,Z1205,Z1205⟩,⟨(R u109 Z2324 109),Z6156,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3195,(R (R Z7661 u88 88) u104 104),Z3195,Z3195⟩,(R (R Z5073 u20 20) u78 78)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5101 u78 78),Z35,Z35⟩,⟨(R Z1357 u92 92),Z5504,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2385 45),Z6258,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u96 Z3305 96),(R Z7797 u104 104),(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z5202 u20 20) u79 79),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u98 Z1749 98),(R Z5619 u26 26),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2614 113),(R Z6486 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3642⟩,⟨⟨(R Z695 u16 16),(R (R Z5293 u79 79) u112 112),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u98 Z1956 98),(R Z5795 u103 103),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2797,Z6744,Z2797,Z2797⟩,Z3878⟩,⟨⟨(R u93 Z1070 93),(R (R Z5403 u20 20) u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2224,(R Z6028 u64 64),Z2224,Z2224⟩,⟨(R Z2993 u124 124),Z7285,(R Z2993 u124 124),(R Z2993 u124 124)⟩,(R (R Z4422 u26 26) u27 27)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R (R Z5122 u26 26) u78 78) u112 112),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u29 Z1472 29),(R Z5525 u27 27),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2490 49),Z6366,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3351,Z7835,Z3351,Z3351⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z5221 u79 79),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1787,(R (R Z5638 u26 26) u112 112),Z1787,Z1787⟩,⟨(R Z2675 u124 124),Z6594,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3706⟩,⟨⟨(R Z906 u20 20),(R Z5317 u20 20),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z2033,(R Z5826 u103 103),Z2033,Z2033⟩,⟨Z2835,Z6849,Z2835,Z2835⟩,(R (R Z4159 u78 78) u103 103)⟩,⟨⟨Z1131,Z5429,Z1131,Z1131⟩,⟨Z2253,(R Z6072 u104 104),Z2253,Z2253⟩,⟨Z3045,Z7385,Z3045,Z3045⟩,(R Z4506 u27 27)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5156 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1494 93),(R Z5560 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2524 49),(R Z6404 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3463⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z5241 u26 26) u79 79),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1828,(R Z5674 u27 27),Z1828,Z1828⟩,⟨Z2742,(R (R Z6628 u64 64) u104 104),Z2742,Z2742⟩,Z3762⟩,⟨⟨(R (R Z957 u20 20) u27 27),(R (R (R Z5340 u20 20) u26 26) u27 27),(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,⟨(R u109 Z2121 109),Z5859,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2861 u64 64),(R Z7087 u104 104),(R Z2861 u64 64),(R Z2861 u64 64)⟩,(R Z4254 u20 20)⟩,⟨⟨Z1172,(R (R Z5449 u27 27) u112 112),Z1172,Z1172⟩,⟨(R u45 Z2312 45),Z6120,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7570 u88 88) u104 104),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩,(R (R Z5059 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z5179 u78 78),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1553,Z5583,Z1553,Z1553⟩,⟨(R u49 Z2576 49),(R Z6446 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3531⟩,⟨⟨(R Z564 u79 79),(R Z5273 u79 79),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1864,(R Z5696 u27 27),Z1864,Z1864⟩,⟨Z2773,(R Z6672 u64 64),Z2773,Z2773⟩,Z3824⟩,⟨⟨Z985,(R (R Z5377 u20 20) u112 112),Z985,Z985⟩,⟨(R u98 Z2182 98),Z5996,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R u113 Z2921 113),Z7184,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4330⟩,⟨⟨Z1254,Z5479,Z1254,Z1254⟩,⟨Z2329,Z6178,Z2329,Z2329⟩,⟨Z3209,(R Z7667 u88 88),Z3209,Z3209⟩,(R (R (R Z5080 u20 20) u78 78) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5087 u20 20) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1292 93),(R Z5484 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2335 45),Z6210,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3235 u64 64),(R (R Z7677 u64 64) u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z244,(R (R Z5186 u78 78) u112 112),Z244,Z244⟩,⟨(R u96 (R u93 Z1581 93) 96),(R (R (R Z5593 u26 26) u27 27) u112 112),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u49 Z2587 49),(R (R Z6464 u88 88) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3546⟩,⟨⟨(R u28 (R u12 Z575 12) 28),(R (R Z5280 u79 79) u112 112),(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨(R u109 Z1905 109),(R Z5703 u27 27),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2778,Z6682,Z2778,Z2778⟩,Z3830⟩,⟨⟨Z1025,(R (R Z5385 u20 20) u112 112),Z1025,Z1025⟩,⟨Z2199,Z6006,Z2199,Z2199⟩,⟨Z2946,(R Z7234 u88 88),Z2946,Z2946⟩,Z4345⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5107 u78 78) u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1402,(R Z5512 u26 26),Z1402,Z1402⟩,⟨(R u45 Z2396 45),Z6272,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3320,(R (R Z7802 u64 64) u104 104),Z3320,Z3320⟩⟩,⟨⟨Z315,(R Z5208 u79 79),Z315,Z315⟩,⟨(R u98 Z1755 98),(R (R Z5625 u26 26) u103 103),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2628,(R Z6572 u104 104),Z2628,Z2628⟩,Z3665⟩,⟨⟨Z830,(R Z5301 u79 79),Z830,Z830⟩,⟨(R u98 Z1969 98),Z5806,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2807,Z6761,Z2807,Z2807⟩,Z3884⟩,⟨⟨(R u93 Z1088 93),(R (R Z5410 u20 20) u112 112),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2237,Z6038,Z2237,Z2237⟩,⟨Z2999,(R Z7337 u88 88),Z2999,Z2999⟩,(R (R Z4449 u26 26) u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5129 u27 27) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1483 29),(R Z5531 u27 27),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2508 113),Z6380,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3372⟩,⟨⟨(R u1 Z420 1),(R Z5228 u79 79),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z5645 u26 26) u112 112),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R Z2680 u124 124),(R Z6602 u104 104),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3719⟩,⟨⟨Z923,(R Z5323 u20 20),Z923,Z923⟩,⟨Z2042,(R Z5833 u103 103),Z2042,Z2042⟩,⟨Z2840,Z6863,Z2840,Z2840⟩,(R Z4187 u78 78)⟩,⟨⟨(R Z1144 u88 88),(R (R Z5435 u26 26) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u12 Z2260 12),Z6084,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z3050 u124 124),(R (R Z7504 u88 88) u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩,(R Z4589 u103 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5164 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1499 93),(R Z5567 u112 112),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2549 113),Z6422,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3489⟩,⟨⟨(R u12 Z513 12),(R (R Z5248 u27 27) u79 79),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R Z1839 u34 34),(R (R Z5680 u27 27) u103 103),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2750,Z6640,Z2750,Z2750⟩,Z3771⟩,⟨⟨Z968,(R (R Z5351 u20 20) u26 26),Z968,Z968⟩,⟨(R Z2158 u34 34),Z5954,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2867,(R Z7148 u104 104),Z2867,Z2867⟩,(R (R Z4282 u20 20) u103 103)⟩,⟨⟨Z1193,(R Z5465 u103 103),Z1193,Z1193⟩,⟨(R u109 Z2317 109),(R Z6138 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7608 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,(R (R (R Z5065 u78 78) u79 79) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5092 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1342,Z5493,Z1342,Z1342⟩,⟨(R u45 Z2339 45),Z6224,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3259,(R Z7769 u104 104),Z3259,Z3259⟩⟩,⟨⟨Z264,(R (R Z5193 u20 20) u79 79),Z264,Z264⟩,⟨(R u93 Z1594 93),(R (R Z5609 u26 26) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2591 49),(R Z6472 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3561⟩,⟨⟨(R u28 (R u12 Z585 12) 28),(R (R Z5285 u79 79) u103 103),(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨Z1924,(R Z5764 u103 103),Z1924,Z1924⟩,⟨Z2782,Z6694,Z2782,Z2782⟩,Z3861⟩,⟨⟨(R Z1038 u88 88),(R (R (R Z5392 u20 20) u103 103) u112 112),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2210,Z6014,Z2210,Z2210⟩,⟨Z2978,(R Z7266 u104 104),Z2978,Z2978⟩,Z4362⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5111 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1407 u92 92),(R (R Z5516 u26 26) u112 112),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),Z6284,(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,⟨Z3327,(R Z7808 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R Z321 u8 8),(R Z5213 u79 79),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u98 (R Z1760 u97 97) 98),(R (R Z5630 u26 26) u103 103),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨Z2660,Z6580,Z2660,Z2660⟩,Z3684⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5306 u79 79) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1987,Z5813,Z1987,Z1987⟩,⟨Z2817,Z6772,Z2817,Z2817⟩,(R (R Z4123 u78 78) u79 79)⟩,⟨⟨Z1107,(R Z5418 u26 26),Z1107,Z1107⟩,⟨Z2241,Z6050,Z2241,Z2241⟩,⟨Z3011,(R Z7370 u104 104),Z3011,Z3011⟩,(R Z4462 u26 26)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z5133 u27 27) u78 78) u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1487 93),(R Z5551 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2514 113),Z6388,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3451⟩,⟨⟨Z455,(R Z5233 u79 79),Z455,Z455⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z5652 u26 26),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2713 113),(R Z6610 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3737⟩,⟨⟨Z927,(R Z5330 u20 20),Z927,Z927⟩,⟨(R Z2055 u8 8),Z5839,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2846,(R (R Z6981 u64 64) u88 88),Z2846,Z2846⟩,(R (R Z4205 u27 27) u79 79)⟩,⟨⟨Z1148,(R Z5439 u26 26),Z1148,Z1148⟩,⟨(R (R (R Z2291 u76 76) u112 112) u124 124),Z6094,(R (R (R Z2291 u76 76) u112 112) u124 124),(R (R (R Z2291 u76 76) u112 112) u124 124)⟩,⟨(R u60 (R u28 Z3056 28) 60),(R Z7540 u104 104),(R u60 (R u28 Z3056 28) 60),(R u60 (R u28 Z3056 28) 60)⟩,(R Z4655 u112 112)⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z5168 u78 78) u103 103),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u29 Z1510 29),Z5573,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2553 113),Z6430,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3500⟩,⟨⟨Z554,(R (R Z5252 u27 27) u79 79),Z554,Z554⟩,⟨(R u98 Z1848 98),(R (R Z5686 u27 27) u103 103),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2757,Z6654,Z2757,Z2757⟩,Z3795⟩,⟨⟨Z972,(R (R Z5356 u20 20) u27 27),Z972,Z972⟩,⟨Z2165,Z5974,Z2165,Z2165⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7157 u64 64),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩,(R Z4298 u20 20)⟩,⟨⟨(R Z1198 u88 88),Z5471,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2321 109),Z6148,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3180 u64 64),Z7625,(R Z3180 u64 64),(R Z3180 u64 64)⟩,(R (R Z5069 u78 78) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5097 u78 78) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1354 u92 92),(R Z5499 u112 112),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2382,Z6242,Z2382,Z2382⟩,⟨Z3292,Z7778,Z3292,Z3292⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z5198 u20 20) u79 79),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5616 u26 26),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2605 113),(R Z6480 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3596⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5290 u79 79) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1947 u34 34),(R (R Z5791 u103 103) u112 112),(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨Z2787,(R Z6706 u64 64),Z2787,Z2787⟩,Z3874⟩,⟨⟨Z1042,(R (R Z5398 u20 20) u112 112),Z1042,Z1042⟩,⟨Z2215,Z6022,Z2215,Z2215⟩,⟨Z2990,(R Z7277 u64 64),Z2990,Z2990⟩,(R Z4390 u103 103)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z5118 u26 26) u78 78),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z1411 u92 92),(R Z5522 u27 27),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6350,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3337,Z7819,Z3337,Z3337⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z5217 u79 79) u112 112),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1765,(R Z5634 u26 26),Z1765,Z1765⟩,⟨Z2667,Z6588,Z2667,Z2667⟩,Z3701⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5313 u20 20),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2001,(R Z5822 u103 103),Z2001,Z2001⟩,⟨Z2828,(R Z6798 u104 104),Z2828,Z2828⟩,(R (R Z4138 u26 26) u78 78)⟩,⟨⟨Z1117,Z5425,Z1117,Z1117⟩,⟨(R u60 Z2248 60),Z6066,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3042,Z7381,Z3042,Z3042⟩,(R (R Z4481 u27 27) u103 103)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5149 u78 78) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1491 93),Z5557,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z6398 u64 64),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3458⟩,⟨⟨(R u12 Z472 12),(R (R Z5238 u26 26) u79 79),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1825,(R Z5671 u27 27),Z1825,Z1825⟩,⟨(R u113 Z2726 113),(R Z6620 u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3759⟩,⟨⟨Z933,(R Z5336 u20 20),Z933,Z933⟩,⟨(R u109 Z2110 109),Z5852,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2853,(R Z7045 u104 104),Z2853,Z2853⟩,(R (R Z4235 u79 79) u112 112)⟩,⟨⟨Z1164,(R (R Z5446 u27 27) u103 103),Z1164,Z1164⟩,⟨(R u45 Z2297 45),Z6114,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 (R u28 Z3067 28) 60),(R Z7544 u104 104),(R u60 (R u28 Z3067 28) 60),(R u60 (R u28 Z3067 28) 60)⟩,(R Z4707 u112 112)⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z5176 u78 78),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u93 Z1531 93),(R Z5579 u112 112),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2557 113),Z6440,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3521⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R (R Z5257 u27 27) u79 79),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u98 Z1858 98),(R Z5692 u27 27),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2770,Z6662,Z2770,Z2770⟩,Z3818⟩,⟨⟨Z982,(R (R Z5362 u20 20) u27 27),Z982,Z982⟩,⟨(R u98 Z2176 98),(R Z5982 u88 88),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z2893,(R Z7180 u104 104),Z2893,Z2893⟩,(R Z4317 u26 26)⟩,⟨⟨(R (R Z1224 u8 8) u20 20),Z5475,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u109 Z2325 109),Z6162,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3206,(R (R Z7662 u88 88) u104 104),Z3206,Z3206⟩,(R (R Z5074 u20 20) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5102 u26 26) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1358,Z5505,Z1358,Z1358⟩,⟨(R u45 Z2386 45),Z6260,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R (R Z3311 u112 112) u124 124),(R Z7798 u104 104),(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨(R u72 Z289 72),(R (R (R Z5203 u20 20) u79 79) u112 112),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u98 Z1750 98),(R (R Z5620 u26 26) u112 112),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u113 Z2615 113),(R Z6488 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3645⟩,⟨⟨(R Z745 u16 16),(R Z5294 u79 79),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u98 Z1957 98),(R Z5797 u112 112),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2801,Z6748,Z2801,Z2801⟩,Z3879⟩,⟨⟨(R u93 Z1076 93),(R Z5404 u20 20),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2225,Z6030,Z2225,Z2225⟩,⟨(R Z2994 u124 124),(R Z7312 u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩,(R Z4430 u26 26)⟩⟩,⟨⟨⟨Z88,(R (R Z5123 u26 26) u78 78),Z88,Z88⟩,⟨(R u29 Z1473 29),(R Z5526 u27 27),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2491 49),Z6368,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3352,Z7844,Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z5222 u26 26) u79 79),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1788,(R Z5639 u26 26),Z1788,Z1788⟩,⟨(R Z2676 u124 124),Z6596,(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3707⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R Z5318 u20 20),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z2035,(R Z5827 u103 103),Z2035,Z2035⟩,⟨(R Z2836 u103 103),Z6850,(R Z2836 u103 103),(R Z2836 u103 103)⟩,(R Z4167 u78 78)⟩,⟨⟨Z1139,Z5430,Z1139,Z1139⟩,⟨(R u60 Z2254 60),Z6074,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z3046 u124 124),Z7386,(R Z3046 u124 124),(R Z3046 u124 124)⟩,(R Z4509 u27 27)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5157 u78 78) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1495 93),(R (R Z5561 u103 103) u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2526 49),Z6414,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3464⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R (R Z5242 u26 26) u79 79) u112 112),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1835,(R (R Z5675 u27 27) u112 112),Z1835,Z1835⟩,⟨Z2743,Z6630,Z2743,Z2743⟩,Z3763⟩,⟨⟨(R (R Z958 u20 20) u27 27),(R (R Z5342 u20 20) u26 26),(R (R Z958 u20 20) u27 27),(R (R Z958 u20 20) u27 27)⟩,⟨(R u109 Z2122 109),Z5862,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2862 u64 64),Z7091,(R Z2862 u64 64),(R Z2862 u64 64)⟩,(R Z4258 u20 20)⟩,⟨⟨Z1174,(R Z5450 u27 27),Z1174,Z1174⟩,⟨(R u109 Z2313 109),(R Z6122 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7571 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩,(R (R (R Z5060 u26 26) u78 78) u79 79)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5181 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1567 29),Z5586,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2577 49),(R Z6448 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3536⟩,⟨⟨(R u12 Z567 12),(R Z5275 u79 79),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R Z1869 u104 104),(R Z5697 u27 27),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2774,Z6674,Z2774,Z2774⟩,Z3825⟩,⟨⟨Z986,(R Z5378 u20 20),Z986,Z986⟩,⟨Z2185,(R Z5998 u104 104),Z2185,Z2185⟩,⟨(R u113 Z2933 113),(R Z7187 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4334⟩,⟨⟨(R (R Z1278 u26 26) u27 27),Z5480,(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨(R u45 Z2330 45),(R Z6186 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3211,(R Z7669 u88 88),Z3211,Z3211⟩,(R (R Z5082 u20 20) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29229 ok29229)
