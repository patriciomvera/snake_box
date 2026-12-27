import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s35950 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457321) (lf 1098975077242667046) (lf 57349)) (node (lf 59927477723149) (lf 1144031961552699427) (lf 59927477723149) (lf 59927477723149)) (node (lf 57729796874309) (lf 9371954891426951331886) (lf 57729796874309) (lf 57729796874309)) (node (lf 68726792478765) (lf 138004682637422) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 2885804043) (lf 3162467) (lf 9003074071839315427408) (lf 2885804043)) (node (lf 132504104607917) (lf 117657408552976) (lf 132504104607917) (lf 132504104607917)) (node (lf 16309215443) (lf 7896161332227578953792) (lf 16309215443) (lf 16309215443)) (node (lf 141303419363505) (lf 140754334629998) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14161436819) (lf 10603487262) (lf 14161436819) (lf 14161436819)) (node (lf 1581225) (lf 139648580960286) (lf 1581225) (lf 1581225)) (node (lf 8389369941) (lf 10402054152) (lf 8389369941) (lf 8389369941)) (node (lf 140204310421687) (lf 96766418649100) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 6641602578041397330052) (lf 1008906383028650038) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 175926223028284) (lf 8264952087519248678956) (lf 175926223028284) (lf 175926223028284)) (node (lf 16443580645) (lf 127553751547924) (lf 16443580645) (lf 16443580645)) (node (lf 1157564759124345024) (lf 17181310996) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 1335435) (lf 3408183) (lf 1071964475265761348) (lf 1335435)) (node (lf 130304812884133) (lf 9297870661063897497616) (lf 130304812884133) (lf 130304812884133)) (node (lf 127556839325892) (lf 116560312827956) (lf 127556839325892) (lf 127556839325892)) (node (lf 1135039063399415980) (lf 1130537660042870852) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 79174300680324) (lf 3408241) (lf 1153056760375722092) (lf 79174300680324)) (node (lf 92487031301390908245950482) (lf 6641584558137745408030) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134155184283844) (lf 131954818023496) (lf 134155184283844) (lf 134155184283844)) (node (lf 9445818464106941382832) (lf 108856348950536) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10256777044238822162438) (lf 1080956280485314600) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1466539) (lf 7379472340983537303592) (lf 1466539) (lf 1466539)) (node (lf 17114603743) (lf 129752774836232) (lf 17114603743) (lf 17114603743)) (node (lf 206716105818216) (lf 140749300662284) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 100617059377319) (lf 1008913531800387648) (lf 100617059377319) (lf 100617059377319)) (node (lf 17248559281) (lf 123156845821996) (lf 17248559281) (lf 17248559281)) (node (lf 7449927719) (lf 1130494776941264932) (lf 7449927719) (lf 7449927719)) (node (lf 3514795) (lf 130853695766550) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074117765) (lf 3547567) (lf 140751448440912) (lf 11074117765)) (node (lf 11142328842320922066958) (lf 8264916043329066860560) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14966907023) (lf 105565330604086) (lf 14966907023) (lf 14966907023)) (node (lf 132507192090799) (lf 1044949473161969744) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9731956871) (lf 3359103) (lf 9731956871) (lf 9731956871)) (node (lf 16443154611) (lf 8264925058224903012382) (lf 16443154611) (lf 16443154611)) (node (lf 712789) (lf 123159530176596) (lf 712789) (lf 712789)) (node (lf 7852679253) (lf 127555160834056) (lf 7852679253) (lf 7852679253))) (node (node (lf 999903581552459918) (lf 1135001675037114412) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1024061) (lf 7379562412976084877352) (lf 1024061) (lf 1024061)) (node (lf 843877) (lf 747682759690207244) (lf 843877) (lf 843877)) (node (lf 141304224653533) (lf 936826793187524622) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1333122667058085924) (lf 14227767331) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 125907571875973) (lf 7084369475098456277038) (lf 125907571875973) (lf 125907571875973)) (node (lf 7584161893) (lf 1130538757407031332) (lf 7584161893) (lf 7584161893)) (node (lf 3457297) (lf 1153012775078117412) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355835527) (lf 3244369) (lf 8707800059272789360708) (lf 13355835527)) (node (lf 8781505959783715618958) (lf 9371756716550672252944) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12396716473473078722576) (lf 8265105215404137693238) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 62129856946281) (lf 1130538761970434152) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1225023080250851336) (lf 9664225296) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 12282388647) (lf 105563719991326) (lf 12282388647) (lf 12282388647)) (node (lf 2056413) (lf 9298167936022699835476) (lf 2056413) (lf 2056413)) (node (lf 1135041812513980628) (lf 1062963868517138440) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1400995) (lf 12080930868) (lf 1400995) (lf 1400995)) (node (lf 4228243487) (lf 138549740404776) (lf 4228243487) (lf 4228243487)) (node (lf 1925283) (lf 96767426281486) (lf 1925283) (lf 1925283)) (node (lf 140204310388927) (lf 8560226076996030562318) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 7181017131) (lf 16912769148) (lf 7181017131) (lf 7181017131)) (node (lf 118210990497927) (lf 9298059828740921819182) (lf 118210990497927) (lf 118210990497927)) (node (lf 1049465172316979368) (lf 1098969578946330662) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3408159) (lf 8781587017975575740452) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 155659) (lf 3391789) (lf 8560226090190170095654) (lf 155659)) (node (lf 97318390292645) (lf 1135039058432458864) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259970569) (lf 7822284277342989189172) (lf 57729259970569) (lf 57729259970569)) (node (lf 13429788193594314408036) (lf 138005219508342) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13624270987) (lf 3178857) (lf 1153055658985029712) (lf 13624270987)) (node (lf 132504104607889) (lf 139647641436176) (lf 132504104607889) (lf 132504104607889)) (node (lf 1744981) (lf 9371900858127027437632) (lf 1744981) (lf 1744981)) (node (lf 132507057856689) (lf 96766418583560) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3556941829) (lf 954852741804097566) (lf 3556941829) (lf 3556941829)) (node (lf 516139) (lf 9298113863140357341214) (lf 516139) (lf 516139)) (node (lf 16980386013) (lf 91269867290632) (lf 16980386013) (lf 16980386013)) (node (lf 140204310192311) (lf 792723703766220812) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8412526040113556504708) (lf 900825483422728227) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 21475369020) (lf 8264961094718503436332) (lf 21475369020) (lf 21475369020)) (node (lf 15906676933) (lf 135250333057044) (lf 15906676933) (lf 15906676933)) (node (lf 1157563658807279808) (lf 140753058463764) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 936857585956028486) (lf 7158066364012550996100)) (node (lf 8707655931444491223180) (lf 7084306408210998558736) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1925323) (lf 139650057355316) (lf 1925323) (lf 1925323)) (node (lf 69826572574827) (lf 140754334285892) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 94567664820356) (lf 3375481) (lf 94567664820356) (lf 94567664820356)) (node (lf 12282388627) (lf 8264898036627138740254) (lf 12282388627) (lf 12282388627)) (node (lf 7986667543) (lf 8855392028460266979400) (lf 7986667543) (lf 7986667543)) (node (lf 7852679219) (lf 1062939679260966920) (lf 7852679219) (lf 7852679219))) (node (node (lf 1269899) (lf 819749701120606252) (lf 1269899) (lf 1269899)) (node (lf 2056363) (lf 8264916056523206393896) (lf 2056363) (lf 2056363)) (node (lf 2089183) (lf 130850138996744) (lf 2089183) (lf 2089183)) (node (lf 1007731) (lf 1153035863212032012) (lf 1007731) (lf 1007731))) (node (node (lf 127005875364007) (lf 1144019869408149568) (lf 127005875364007) (lf 127005875364007)) (node (lf 680003) (lf 7896161321232462676012) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 891802896575283236) (lf 16040927463) (lf 16040927463)) (node (lf 3211529) (lf 140750776483862) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1105927) (lf 3260741) (lf 140753059053672) (lf 1105927)) (node (lf 105015240155303) (lf 7084333429808762830864) (lf 105015240155303) (lf 105015240155303)) (node (lf 999913480043151502) (lf 9371810780636921724982) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 17114734831) (lf 1130534362313244752) (lf 17114734831) (lf 17114734831))) (node (node (lf 11745222795) (lf 3473791) (lf 11745222795) (lf 11745222795)) (node (lf 1098981675319574692) (lf 98966650126366) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510256201) (lf 123159664394326) (lf 6510256201) (lf 6510256201)) (node (lf 8389566517) (lf 135251742343176) (lf 8389566517) (lf 8389566517))) (node (node (lf 15100797073) (lf 900815587817930787) (lf 15100797073) (lf 15100797073)) (node (lf 12685058221) (lf 8265006128515753967656) (lf 12685058221) (lf 12685058221)) (node (lf 106994141370981130044981282) (lf 936833944040112140) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445872513900345000124) (lf 792723703900438542) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11342766245) (lf 14362001443) (lf 11342766245) (lf 11342766245)) (node (lf 1026930679425286276) (lf 7896026214343152943150) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129453998121) (lf 138000521805862) (lf 62129453998121) (lf 62129453998121)) (node (lf 3277077) (lf 1044931881579905060) (lf 3277077) (lf 3277077)))) (node (node (node (lf 40134925950983) (lf 3277145) (lf 1153051260133146692) (lf 40134925950983)) (node (lf 97318524526737) (lf 9371765723749927010320) (lf 97318524526737) (lf 97318524526737)) (node (lf 14027399313) (lf 109964048269376) (lf 14027399313) (lf 14027399313)) (node (lf 1657386792662171752) (lf 1130534364192292972) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 114908697059469) (lf 963859940119330832) (lf 114908697059469) (lf 114908697059469)) (node (lf 16577388711) (lf 9298023791147809767454) (lf 16577388711) (lf 16577388711)) (node (lf 2056415) (lf 8855446079352376918102) (lf 2056415) (lf 2056415)) (node (lf 9298262528114529304756) (lf 1062977062656868360) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 55528894308389) (lf 1008905279020367907) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575599) (lf 9298113868637915480104) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 1044920335231418382) (lf 1876069) (lf 1876069)) (node (lf 9445881521099197104318) (lf 1153049057485979662) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 11745468587) (lf 17046683715) (lf 11745468587) (lf 11745468587)) (node (lf 1646665) (lf 123156980039726) (lf 1646665) (lf 1646665)) (node (lf 7315742795) (lf 140754334040102) (lf 7315742795) (lf 7315742795)) (node (lf 3522847) (lf 8707908128071660404772) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204357) (lf 3457327) (lf 1153049059096592422) (lf 1204357)) (node (lf 130303739125925) (lf 6346391609265000529936) (lf 130303739125925) (lf 130303739125925)) (node (lf 7047028745) (lf 9371810779537410097204) (lf 7047028745) (lf 7047028745)) (node (lf 139104127639725) (lf 1130512371275055172) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3020005387) (lf 3178861) (lf 1153051262549065832) (lf 3020005387)) (node (lf 8855301943827497320592) (lf 9371900831738748370960) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 64327135043605) (lf 9371909865326282195008) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419314385) (lf 140746883694600) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 47830836371475) (lf 1080953531370700830) (lf 47830836371475) (lf 47830836371475)) (node (lf 1548467) (lf 9298122870339612098590) (lf 1548467) (lf 1548467)) (node (lf 6510338135) (lf 107762541953032) (lf 6510338135) (lf 6510338135)) (node (lf 1144050111280234678) (lf 9076545758776975998988) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 56628003282983) (lf 12885450816) (lf 56628003282983) (lf 56628003282983)) (node (lf 12953575601) (lf 8265006130714777223212) (lf 12953575601) (lf 12953575601)) (node (lf 15369543845) (lf 137999849668630) (lf 15369543845) (lf 15369543845)) (node (lf 3219847) (lf 936838887815544854) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483101701) (lf 3522875) (lf 1098987172541661254) (lf 2483101701)) (node (lf 1433647) (lf 7895963147455695224848) (lf 1433647) (lf 1433647)) (node (lf 14027415695) (lf 8265105214304626065460) (lf 14027415695) (lf 14027415695)) (node (lf 69826572574767) (lf 1130531063107223622) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 25839664226311) (lf 3219847) (lf 25839664226311) (lf 25839664226311)) (node (lf 1482805) (lf 7379472335485979164702) (lf 1482805) (lf 1482805)) (node (lf 135804653068487) (lf 9298122893429356281928) (lf 135804653068487) (lf 135804653068487)) (node (lf 16443662547) (lf 891803990382395400) (lf 16443662547) (lf 16443662547))) (node (node (lf 156136825651212) (lf 11543273516) (lf 156136825651212) (lf 156136825651212)) (node (lf 4362575917) (lf 8264925063722461151272) (lf 4362575917) (lf 4362575917)) (node (lf 6510338129) (lf 135250333057032) (lf 6510338129) (lf 6510338129)) (node (lf 2056427) (lf 9076861010750892507148) (lf 2056427) (lf 2056427))) (node (node (lf 8486322021408760414342) (lf 13423370312) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1728707) (lf 9298167914032467279916) (lf 1728707) (lf 1728707)) (node (lf 16577847527) (lf 1044925283906158628) (lf 16577847527) (lf 16577847527)) (node (lf 3326217) (lf 140753058463766) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764803079) (lf 3211591) (lf 1108016362028974190) (lf 4764803079)) (node (lf 131403519221903) (lf 9297942718657935556624) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071978770662473870) (lf 9298059833138968330294) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 140203773485231) (lf 1062977065811017832) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 6420178585566483398790) (lf 1335363) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 65424633258007) (lf 8855247890182446678046) (lf 65424633258007) (lf 65424633258007)) (node (lf 1549291054145634376) (lf 131956428636256) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 68727329169461) (lf 1044942872669356040) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 123158188507280) (lf 1008901984982138926) (lf 123158188507280) (lf 123158188507280)) (node (lf 1564735) (lf 7896107275837910876200) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 1062934733606715404) (lf 1876163) (lf 1876163)) (node (lf 14093884496544902529118) (lf 1153012773601722382) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 15637749927) (lf 15033172003) (lf 15637749927) (lf 15637749927)) (node (lf 12027664485213765386246) (lf 105564793733166) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 132506789404841) (lf 936839992360697894) (lf 132506789404841) (lf 132506789404841)) (node (lf 3293463) (lf 1107982276363206692) (lf 3293463) (lf 3293463)))) (node (node (node (lf 9740205138888510980100) (lf 3490139) (lf 1153049061244076102) (lf 9740205138888510980100)) (node (lf 132503030849705) (lf 8265006115321614434320) (lf 132503030849705) (lf 132503030849705)) (node (lf 132506252353737) (lf 9298059838636526469184) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107241) (lf 1130538762238869612) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11879456909) (lf 1134996725959720976) (lf 11879456909) (lf 11879456909)) (node (lf 12953510069) (lf 8855337962174994251806) (lf 12953510069) (lf 12953510069)) (node (lf 1728667) (lf 9372081019704308629600) (lf 1728667) (lf 1728667)) (node (lf 7986896951) (lf 1108015258624950280) (lf 7986896951) (lf 7986896951))) (node (node (lf 88255274414894044026257412) (lf 1135006070465912884) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819292319) (lf 9371954888128416448552) (lf 12819292319) (lf 12819292319)) (node (lf 7047258149) (lf 140747891392526) (lf 7047258149) (lf 7047258149)) (node (lf 141304359002305) (lf 11811340308) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 15772016811) (lf 963886881576763476) (lf 15772016811) (lf 15772016811)) (node (lf 40136939708425) (lf 7896161322331974303790) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726091) (lf 138001998282822) (lf 15906726091) (lf 15906726091)) (node (lf 3260709) (lf 1153051257985663012) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204359) (lf 3375413) (lf 891820490170613828) (lf 1204359)) (node (lf 130304007577765) (lf 86871082516496) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107132035269) (lf 8265042163909842763828) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104127590573) (lf 1062957274601717828) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9887652990688889487364) (lf 3211631) (lf 9076870070726705397868) (lf 9887652990688889487364)) (node (lf 3691421747) (lf 9371954874934276915216) (lf 3691421747) (lf 3691421747)) (node (lf 120960574963908) (lf 9372081002112122585152) (lf 120960574963908) (lf 120960574963908)) (node (lf 9445818464107210014928) (lf 11811323912) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 47832447049751) (lf 864783498371137576) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564851) (lf 9371954882630858309662) (lf 1564851) (lf 1564851)) (node (lf 6376054815) (lf 114359611817992) (lf 6376054815) (lf 6376054815)) (node (lf 7986913385) (lf 1044931879969292300) (lf 7986913385) (lf 7986913385))) (node (node (lf 88858040197222780681601030) (lf 963875884313002048) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953559217) (lf 9298059827641410191404) (lf 12953559217) (lf 12953559217)) (node (lf 7047274567) (lf 135250333057046) (lf 7047274567) (lf 7047274567)) (node (lf 3326211) (lf 140748628738070) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630618117) (lf 3440961) (lf 1062963873080770640) (lf 4630618117)) (node (lf 34637770711055) (lf 6715389541134645952528) (lf 34637770711055) (lf 34637770711055)) (node (lf 16040730767) (lf 9298167918430513791028) (lf 16040730767) (lf 16040730767)) (node (lf 110621361578709332567834670) (lf 1130537660177088582) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 81604190059559036492267526) (lf 3441021) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 64324987297813) (lf 9371720695450234617886) (lf 64324987297813) (lf 64324987297813)) (node (lf 135254360342726) (lf 9371954905720602493000) (lf 135254360342726) (lf 135254360342726)) (node (lf 16309182643) (lf 140748628738056) (lf 16309182643) (lf 16309182643))) (node (node (lf 1288063580368977934) (lf 963864889196724268) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 499765) (lf 8264952085320225423400) (lf 499765) (lf 499765)) (node (lf 15101305041) (lf 698136016963354636) (lf 15101305041) (lf 15101305041)) (node (lf 14020088513050138345532) (lf 96766552866830) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 57727112241189) (lf 963880282359513160) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681115941660810297348) (lf 98967723868206) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 1071946881670430756) (lf 16577781927) (lf 16577781927)) (node (lf 3162383) (lf 792724804888477732) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2617434119) (lf 3244363) (lf 7674737355146901635140) (lf 2617434119)) (node (lf 7010555477762724118670) (lf 98965710602256) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843385361) (lf 131953610063926) (lf 62127843385361) (lf 62127843385361)) (node (lf 16040911023) (lf 1130534363923857512) (lf 16040911023) (lf 16040911023))) (node (node (lf 44531361898505) (lf 864780748316999696) (lf 44531361898505) (lf 44531361898505)) (node (lf 11437512784544503578662) (lf 100066161770526) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12765696389844770111562) (lf 139654083887216) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 139104664461525) (lf 1044943972181000200) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 352291) (lf 819754099167117364) (lf 352291) (lf 352291)) (node (lf 8523358271) (lf 9371846801737359360040) (lf 8523358271) (lf 8523358271)) (node (lf 1892547) (lf 85221680775182) (lf 1892547) (lf 1892547)) (node (lf 141304358953199) (lf 1098975075632054286) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 15637815465) (lf 16107044899) (lf 15637815465) (lf 15637815465)) (node (lf 14430052551) (lf 9298023799943902789678) (lf 14430052551) (lf 14430052551)) (node (lf 132506789159081) (lf 1062940781927301158) (lf 132506789159081) (lf 132506789159081)) (node (lf 3473693) (lf 7674737337554715590692) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9740205152083120300036) (lf 3408225) (lf 1153056757825585222) (lf 9740205152083120300036)) (node (lf 106114751766697) (lf 7896107262643771342864) (lf 106114751766697) (lf 106114751766697)) (node (lf 1728595) (lf 123158187999296) (lf 1728595) (lf 1728595)) (node (lf 141303419363561) (lf 1099009161364930670) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 936845489248256140) (lf 810737553727979550) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1499305) (lf 117658348077086) (lf 1499305) (lf 1499305)) (node (lf 1810525) (lf 85221680726024) (lf 1810525) (lf 1810525)) (node (lf 7986798647) (lf 140753998102536) (lf 7986798647) (lf 7986798647))) (node (node (lf 125905424130181) (lf 12215148598) (lf 125905424130181) (lf 125905424130181)) (node (lf 17114325151) (lf 7084360466799689891884) (lf 17114325151) (lf 17114325151)) (node (lf 7852564549) (lf 11812429844) (lf 7852564549) (lf 7852564549)) (node (lf 141304224686273) (lf 96768163627028) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 59926403964965) (lf 1144030862041055299) (lf 59926403964965) (lf 59926403964965)) (node (lf 7047028807) (lf 8855401021365870575662) (lf 7047028807) (lf 7047028807)) (node (lf 9224444023324234301610) (lf 138004279984232) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3227943) (lf 891809494383247398) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 155653) (lf 3162411) (lf 1107982276497424422) (lf 155653)) (node (lf 11068316684945203691532) (lf 1144031964036055126) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 44535120437257) (lf 8264961099116549947444) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727060930661) (lf 134152231018612) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9597722763) (lf 3195235) (lf 9076861048134287851600) (lf 9597722763)) (node (lf 132503030833297) (lf 123154966773776) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430134419) (lf 8265096213702441074752) (lf 14430134419) (lf 14430134419)) (node (lf 132507191877809) (lf 1130538762775740532) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 115460667555987) (lf 10940039198) (lf 115460667555987) (lf 115460667555987)) (node (lf 105565331554472) (lf 7896161313535881281566) (lf 105565331554472) (lf 105565331554472)) (node (lf 761941) (lf 16844505096) (lf 761941) (lf 761941)) (node (lf 135805995245751) (lf 1107962482066096140) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8412526040113757855906) (lf 1080963977066709046) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 175926223028284) (lf 9297969755648862617644) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638241477) (lf 138004279394324) (lf 15638241477) (lf 15638241477)) (node (lf 1157564759124213952) (lf 140750776483860) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 1597579) (lf 3424567) (lf 1098986073030033476) (lf 1597579)) (node (lf 130303739076749) (lf 9371657637358869921808) (lf 130303739076749) (lf 130303739076749)) (node (lf 127557309112518) (lf 117659824472116) (lf 127557309112518) (lf 127557309112518)) (node (lf 1135037413930598572) (lf 1107993270875504708) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 774698310208405636) (lf 3457393) (lf 1153056760912593012) (lf 774698310208405636)) (node (lf 12282405043) (lf 7379454321087469649950) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 138551887888456) (lf 1761367) (lf 1761367)) (node (lf 9445818463007429755056) (lf 17180049416) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10256777044239291965446) (lf 1134999476013858856) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1466523) (lf 94569274638376) (lf 1466523) (lf 1466523)) (node (lf 1827031) (lf 129750627352584) (lf 1827031) (lf 1827031)) (node (lf 2056315) (lf 1153029266142167052) (lf 2056315) (lf 2056315))) (node (node (lf 127005338443943) (lf 1080969474624847936) (lf 127005338443943) (lf 127005338443943)) (node (lf 565315) (lf 131952938975276) (lf 565315) (lf 565315)) (node (lf 7986798663) (lf 96768030367780) (lf 7986798663) (lf 7986798663)) (node (lf 3547567) (lf 17181310998) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3178821) (lf 1062977067220303976) (lf 13221601413)) (node (lf 11142328850567594852366) (lf 9297933711458680799248) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16040648847) (lf 7896071254737473241142) (lf 16040648847) (lf 16040648847)) (node (lf 140203907735783) (lf 1130531063778312272) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671497359) (lf 3383707) (lf 10671497359) (lf 10671497359)) (node (lf 12685058213) (lf 9371729702649489375262) (lf 12685058213) (lf 12685058213)) (node (lf 6510272585) (lf 131955623329876) (lf 6510272585) (lf 6510272585)) (node (lf 7852679221) (lf 129754184122376) (lf 7852679221) (lf 7852679221))) (node (node (lf 1302673) (lf 1144008874291871788) (lf 1302673) (lf 1302673)) (node (lf 12953559221) (lf 105564391079976) (lf 12953559221) (lf 12953559221)) (node (lf 827459) (lf 1130494775330652172) (lf 827459) (lf 827459)) (node (lf 141304224653501) (lf 1044913185855029262) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1333122667058085896) (lf 14228414548) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 125908377182341) (lf 7379517380278345973806) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047258153) (lf 140748495478820) (lf 7047258153) (lf 7047258153)) (node (lf 3490065) (lf 882802294994272292) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13356032135) (lf 3342673) (lf 1153035866970128452) (lf 13356032135)) (node (lf 8781505959233624260750) (lf 100065222246416) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396716473473078722576) (lf 8855446061760190873654) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 62129856946257) (lf 140753058881640) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1225023080250834952) (lf 954842291477176336) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 16577388723) (lf 7822284265248361283614) (lf 16577388723) (lf 16577388723)) (node (lf 1810587) (lf 9371954912317672259668) (lf 1810587) (lf 1810587)) (node (lf 1135041812513980596) (lf 1098992666072973320) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1466531) (lf 954862087988478004) (lf 1466531) (lf 1466531)) (node (lf 8523341871) (lf 139649252048936) (lf 8523341871) (lf 8523341871)) (node (lf 1990851) (lf 138000521609230) (lf 1990851) (lf 1990851)) (node (lf 9445881521099734106334) (lf 9076734911060837531662) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 3154468875) (lf 16912449603) (lf 3154468875) (lf 3154468875)) (node (lf 15503909063) (lf 9371846805035894243374) (lf 15503909063) (lf 15503909063)) (node (lf 1080992019110232232) (lf 1130537658029604902) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3440927) (lf 9002947946860493013028) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457325) (lf 1153035864956862502) (lf 77978150488493595035746308)) (node (lf 97318390292621) (lf 1144046257687216240) (lf 97318390292621) (lf 97318390292621)) (node (lf 7047094345) (lf 7896071253637961613364) (lf 7047094345) (lf 7047094345)) (node (lf 13429734148749317144620) (lf 17181311131) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 7453250302387237781643) (lf 3211625) (lf 8781713156148537688168) (lf 7453250302387237781643)) (node (lf 7084346957107568115856) (lf 7896161305839299887120) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 7852433477) (lf 8265105220901695832128) (lf 7852433477) (lf 7852433477)) (node (lf 141303419347153) (lf 1044912086343319560) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 5704687637) (lf 963857187447529502) (lf 5704687637) (lf 5704687637)) (node (lf 417835) (lf 9371900839435329765406) (lf 417835) (lf 417835)) (node (lf 16980353237) (lf 137999849668616) (lf 16980353237) (lf 16980353237)) (node (lf 135805189939383) (lf 7674584201973245181964) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1368103) (lf 900825489529700416) (lf 1368103) (lf 1368103)) (node (lf 12953575601) (lf 9297978762848117375020) (lf 12953575601) (lf 12953575601)) (node (lf 15906676901) (lf 17181925396) (lf 15906676901) (lf 15906676901)) (node (lf 3162371) (lf 1108015258624950292) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1089541) (lf 3391803) (lf 1044943977013116998) (lf 1089541)) (node (lf 8707709976289488486540) (lf 7379454313390888255504) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1663115) (lf 7896161325630509187124) (lf 1663115) (lf 1663115)) (node (lf 62129856929839) (lf 936857584546742342) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1171471) (lf 3424633) (lf 1171471) (lf 1171471)) (node (lf 16308953267) (lf 8855193846986918133790) (lf 16308953267) (lf 16308953267)) (node (lf 65426781003799) (lf 9298113886230101524552) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986896947) (lf 1098968476816801800) (lf 7986896947) (lf 7986896947))) (node (node (lf 6241296397) (lf 864785697394393132) (lf 6241296397) (lf 6241296397)) (node (lf 9224227824150015983770) (lf 9371720700947792756776) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826975) (lf 138004682096648) (lf 1826975) (lf 1826975)) (node (lf 2072827) (lf 8707908114877520871436) (lf 2072827) (lf 2072827))) (node (node (lf 6715398561535624495238) (lf 13422362659) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1614019) (lf 8855392013067104190508) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 1130512369127571492) (lf 16577798375) (lf 16577798375)) (node (lf 3227913) (lf 1062963868517138454) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1006706695) (lf 3293509) (lf 1071986465498316908) (lf 1006706695)) (node (lf 97318524477583) (lf 95667175669776) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071971074081079438) (lf 109963377180726) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 140203907735727) (lf 1130537660848177232) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10671480967) (lf 3506559) (lf 10671480967) (lf 10671480967)) (node (lf 1499191) (lf 7822230222052832739358) (lf 1499191) (lf 1499191)) (node (lf 794709) (lf 131955757547606) (lf 794709) (lf 794709)) (node (lf 7852564533) (lf 17181310984) (lf 7852564533) (lf 7852564533))) (node (node (lf 1581201) (lf 11677319203) (lf 1581201) (lf 1581201)) (node (lf 16980091061) (lf 9298023796645367906344) (lf 16980091061) (lf 16980091061)) (node (lf 1892581) (lf 1130517865075179532) (lf 1892581) (lf 1892581)) (node (lf 9445872513899808129212) (lf 7674584203072756809742) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 128104447402149) (lf 14362632278) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412670170696942895236) (lf 8264961095818015064110) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047028777) (lf 882796796832153638) (lf 7047028777) (lf 7047028777)) (node (lf 3162391) (lf 1062946280089419812) (lf 3162391) (lf 3162391)))) (node (node (node (lf 22541129293829) (lf 3342681) (lf 8560226107782356140102) (lf 22541129293829)) (node (lf 132503030849709) (lf 7379562399781945344016) (lf 132503030849709) (lf 132503030849709)) (node (lf 16175079633) (lf 7822320312737077985344) (lf 16175079633) (lf 16175079633)) (node (lf 1657386792662171728) (lf 1130537662727225452) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 11879456911) (lf 1008895936393117712) (lf 11879456911) (lf 11879456911)) (node (lf 135801968418983) (lf 109961766567966) (lf 135801968418983) (lf 135801968418983)) (node (lf 1826971) (lf 9371954913417183887446) (lf 1826971) (lf 1826971)) (node (lf 1135041811574325428) (lf 1099005860212703240) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 88253503491431971867082756) (lf 1008905283517022260) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575583) (lf 8265105207707556298792) (lf 12953575583) (lf 12953575583)) (node (lf 7315726437) (lf 1130531059349127182) (lf 7315726437) (lf 7315726437)) (node (lf 9408965512754617893054) (lf 9076861011850404134926) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11611234443) (lf 17047249022) (lf 11611234443) (lf 11611234443)) (node (lf 44535120453701) (lf 131953073193006) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742763) (lf 107763951951940) (lf 7315742763) (lf 7315742763)) (node (lf 3178789) (lf 9003056033251550101540) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335429) (lf 3195187) (lf 9076861025044543668262) (lf 1335429)) (node (lf 130303739125901) (lf 6641539514444890226704) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912455614661) (lf 109963242962996) (lf 114912455614661) (lf 114912455614661)) (node (lf 139104396091621) (lf 1130517868833275972) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1140957189) (lf 3244397) (lf 1153052362060709992) (lf 1140957189)) (node (lf 8855301943827497287824) (lf 8855401004873196158992) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 134704470319301) (lf 8855446067257749012544) (lf 134704470319301) (lf 134704470319301)) (node (lf 141303419314353) (lf 96766552817672) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 47832446984211) (lf 1134996726899245086) (lf 47832446984211) (lf 47832446984211)) (node (lf 1548459) (lf 9371909846634584522782) (lf 1548459) (lf 1548459)) (node (lf 8523620447) (lf 138001863180296) (lf 8523620447) (lf 8523620447)) (node (lf 1112522164304265398) (lf 882802293383659532) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 30239724199943) (lf 954868685058244672) (lf 30239724199943) (lf 30239724199943)) (node (lf 141300197744817) (lf 9298023798844391161900) (lf 141300197744817) (lf 141300197744817)) (node (lf 9003074085041038983332) (lf 11812429846) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3227907) (lf 140748494503958) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 1107994371796418630) (lf 4630585349)) (node (lf 25841409253391) (lf 8264898028930557345808) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040730823) (lf 8855401024664405458996) (lf 16040730823) (lf 16040730823)) (node (lf 69826438324271) (lf 1062958374113345606) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 25840603766799) (lf 3375485) (lf 25840603766799) (lf 25840603766799)) (node (lf 29140480991253) (lf 94568603549726) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108007568553951430) (lf 9371909869724328706120) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443662515) (lf 936839987327189000) (lf 16443662515) (lf 16443662515))) (node (node (lf 1302559) (lf 13087637548) (lf 1302559) (lf 1302559)) (node (lf 532541) (lf 9371729708147047514152) (lf 532541) (lf 532541)) (node (lf 6510321745) (lf 138005219033096) (lf 6510321745) (lf 6510321745)) (node (lf 2072701) (lf 1153051256375050252) (lf 2072701) (lf 2072701))) (node (node (lf 8486322024707295297670) (lf 954873083104755784) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1613893) (lf 9371954890327439704108) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 1130531060825522212) (lf 16040911047) (lf 16040911047)) (node (lf 3178765) (lf 1108015258624950294) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1543626759) (lf 3260743) (lf 140753461706862) (lf 1543626759)) (node (lf 96218744414351) (lf 9371729694952907980816) (lf 96218744414351) (lf 96218744414351)) (node (lf 1712209) (lf 116560447045686) (lf 1712209) (lf 1712209)) (node (lf 16040943791) (lf 1062977063663534184) (lf 16040943791) (lf 16040943791))) (node (node (lf 1187857) (lf 734173610343907344) (lf 1187857) (lf 1187857)) (node (lf 65425170161703) (lf 9297969747952281223198) (lf 65425170161703) (lf 65425170161703)) (node (lf 778333) (lf 138553498501216) (lf 778333) (lf 778333)) (node (lf 139104664576213) (lf 1062957271447273480) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1335331) (lf 1080959579020197934) (lf 1335331) (lf 1335331)) (node (lf 4362592311) (lf 8265042157312772997160) (lf 4362592311) (lf 4362592311)) (node (lf 1876131) (lf 1071941932861472780) (lf 1876131) (lf 1876131)) (node (lf 14093884496544902529086) (lf 882802293517877262) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11879653541) (lf 15033720928) (lf 11879653541) (lf 11879653541)) (node (lf 12027736542807803314182) (lf 7822284274044454305838) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 132506789388489) (lf 1130517866820010022) (lf 132506789388489) (lf 132506789388489)) (node (lf 3375389) (lf 140749300858916) (lf 3375389) (lf 3375389)))) (node (node (node (lf 79791760605864921497911300) (lf 3539291) (lf 9076861042636729712710) (lf 79791760605864921497911300)) (node (lf 106114751783057) (lf 9298023783451228373008) (lf 106114751783057) (lf 106114751783057)) (node (lf 123709085524113) (lf 9371846814931498893376) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303419363565) (lf 140753327317100) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14026940557) (lf 1144003925214478352) (lf 14026940557) (lf 14026940557)) (node (lf 12282405033) (lf 9298059819944828796958) (lf 12282405033) (lf 12282405033)) (node (lf 2056395) (lf 129752774959212) (lf 2056395) (lf 2056395)) (node (lf 8523800679) (lf 140753326931976) (lf 8523800679) (lf 8523800679))) (node (node (lf 99517413531813) (lf 1144013272338382900) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325175) (lf 95669054717996) (lf 17114325175) (lf 17114325175)) (node (lf 7852630117) (lf 90170355646484) (lf 7852630117) (lf 7852630117)) (node (lf 141304358904033) (lf 17180049428) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 15771984011) (lf 1008922875703066708) (lf 15771984011) (lf 15771984011)) (node (lf 5436416071) (lf 8265096203806836424750) (lf 5436416071) (lf 5436416071)) (node (lf 15906726059) (lf 114361021718608) (lf 15906726059) (lf 15906726059)) (node (lf 3309861) (lf 1153052357497307172) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335431) (lf 3391797) (lf 936856486444400708) (lf 1335431)) (node (lf 103915728511117) (lf 7822131135164449013776) (lf 103915728511117) (lf 103915728511117)) (node (lf 1044949476249747652) (lf 8855337974269622157364) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1135039063399416036) (lf 1130533261996294212) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 95117487743115) (lf 3285391) (lf 1153052362329145452) (lf 95117487743115)) (node (lf 7717953587) (lf 9372080975723843518480) (lf 7717953587) (lf 7717953587)) (node (lf 134155184283858) (lf 116561655005256) (lf 134155184283858) (lf 134155184283858)) (node (lf 9445818464107210014896) (lf 17180033032) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10256632915856606773254) (lf 900812295390167080) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564843) (lf 9372026940224896368670) (lf 1564843) (lf 1564843)) (node (lf 8523603999) (lf 138002668584968) (lf 8523603999) (lf 8523603999)) (node (lf 974965) (lf 1062946278478807052) (lf 974965) (lf 974965))) (node (node (lf 88859811084653856798556166) (lf 1008911876090232867) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1581233) (lf 9371846803936382615596) (lf 1581233) (lf 1581233)) (node (lf 7047274535) (lf 17181138966) (lf 7047274535) (lf 7047274535)) (node (lf 3416479) (lf 108863462883350) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483200005) (lf 3473729) (lf 1071971072335528016) (lf 2483200005)) (node (lf 61026049777679) (lf 7084324422609508073488) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040681671) (lf 9371954894725486215220) (lf 16040681671) (lf 16040681671)) (node (lf 13503521126143666995246) (lf 1130538759688732742) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 9961448974183116652550) (lf 3473789) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11363716799950764785700) (lf 95668115193886) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 135254830145734) (lf 9298239987019668127816) (lf 135254830145734) (lf 135254830145734)) (node (lf 9224480056519836713138) (lf 107763951239176) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1288081174635470870) (lf 1008900885470511148) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 8389107765) (lf 9297969753449839362088) (lf 8389107765) (lf 8389107765)) (node (lf 17248821469) (lf 1130481581190922252) (lf 17248821469) (lf 17248821469)) (node (lf 141304224719085) (lf 747675606019391502) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 57727112241161) (lf 963880284506996808) (lf 57727112241161) (lf 57727112241161)) (node (lf 11953940565910645915652) (lf 7822230230848925761582) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15503777959) (lf 1130534359360454692) (lf 15503777959) (lf 15503777959)) (node (lf 3244303) (lf 7674593222366639472676) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4764917767) (lf 3293515) (lf 8560181070686570725444) (lf 4764917767)) (node (lf 8781505959783715651750) (lf 7822230214356251344912) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192721) (lf 139650191573046) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114718383) (lf 1099005862830047336) (lf 17114718383) (lf 17114718383))) (node (node (lf 44531361882121) (lf 900799095143424016) (lf 44531361882121) (lf 44531361882121)) (node (lf 11437512784544503578646) (lf 7896026205547059920926) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1827037) (lf 139654889193596) (lf 1827037) (lf 1827037)) (node (lf 139104664461493) (lf 1062958370958917640) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 417827) (lf 864790095440904244) (lf 417827) (lf 417827)) (node (lf 4228309039) (lf 117659019165736) (lf 4228309039) (lf 4228309039)) (node (lf 1892515) (lf 738675560569667598) (lf 1892515) (lf 1892515)) (node (lf 141304358953183) (lf 1107982274886811662) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1044931881915957412) (lf 16107462768) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 15503794375) (lf 9371810776238875213870) (lf 15503794375) (lf 15503794375)) (node (lf 1080992019110461640) (lf 1130533259983028262) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3490077) (lf 1153030367264423972) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1138699) (lf 3490145) (lf 8707908152260916215888) (lf 1138699)) (node (lf 97318390276241) (lf 9298059812248247402512) (lf 97318390276241) (lf 97318390276241)) (node (lf 14430150867) (lf 131954281152576) (lf 14430150867) (lf 14430150867)) (node (lf 132507192074449) (lf 1130537662861443182) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1204243) (lf 819744752982736926) (lf 1204243) (lf 1204243)) (node (lf 12953493673) (lf 123155906297886) (lf 12953493673) (lf 12953493673)) (node (lf 6510321749) (lf 137998238859272) (lf 6510321749) (lf 6510321749)) (node (lf 7986667575) (lf 792711609138135052) (lf 7986667575) (lf 7986667575))) (node (node (lf 99517413499013) (lf 954863187500105782) (lf 99517413499013) (lf 99517413499013)) (node (lf 9371810785588483047582) (lf 98967589650476) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7852564517) (lf 16845766676) (lf 7852564517) (lf 7852564517)) (node (lf 141304224555201) (lf 114361021104148) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 59926403964941) (lf 1008923975214694486) (lf 59926403964941) (lf 59926403964941)) (node (lf 4899528713) (lf 9371909855430677545006) (lf 4899528713) (lf 4899528713)) (node (lf 1941613) (lf 129754184507500) (lf 1941613) (lf 1941613)) (node (lf 3260711) (lf 936845490657034278) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 155655) (lf 3309867) (lf 140749300875302) (lf 155655)) (node (lf 11068532865973856059428) (lf 1135030262339436640) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 7047028805) (lf 7379562419573154644020) (lf 7047028805) (lf 7047028805)) (node (lf 62129722662957) (lf 138005085290612) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 11476770955) (lf 3309923) (lf 1153051260938453072) (lf 11476770955)) (node (lf 106114751733905) (lf 131951059927056) (lf 106114751733905) (lf 106114751733905)) (node (lf 16309182611) (lf 8855392024062220468288) (lf 16309182611) (lf 16309182611)) (node (lf 141303419347177) (lf 140754334679156) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3556941843) (lf 10603749406) (lf 3556941843) (lf 3556941843)) (node (lf 516157) (lf 8265096195010743402526) (lf 516157) (lf 516157)) (node (lf 1024093) (lf 90170355646472) (lf 1024093) (lf 1024093)) (node (lf 140204310323415) (lf 96766418665484) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 8412490009117514285188) (lf 1135007172595253302) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 175926223028284) (lf 100067101294636) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638241445) (lf 129752774836244) (lf 15638241445) (lf 15638241445)) (node (lf 9482770506746634698944) (lf 140751447654420) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 1335443) (lf 3473719) (lf 1107993272284790852) (lf 1335443)) (node (lf 6936768500368374268044) (lf 6346436645261274316816) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 127557309112516) (lf 123157382692916) (lf 127557309112516) (lf 127557309112516)) (node (lf 1135039063399366828) (lf 1130538759554515012) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 94567664820362) (lf 3482023) (lf 94567664820362) (lf 94567664820362)) (node (lf 12148170899) (lf 92369580261406) (lf 12148170899) (lf 12148170899)) (node (lf 7986667591) (lf 139651399532616) (lf 7986667591) (lf 7986667591)) (node (lf 1990771) (lf 96768029392904) (lf 1990771) (lf 1990771))) (node (node (lf 1302683) (lf 783720904101576748) (lf 1302683) (lf 1302683)) (node (lf 2056371) (lf 7822194198753371848744) (lf 2056371) (lf 2056371)) (node (lf 17114587351) (lf 138004547862536) (lf 17114587351) (lf 17114587351)) (node (lf 1024123) (lf 8560226075896518934540) (lf 1024123) (lf 1024123))) (node (node (lf 100616656707719) (lf 1135012670153392192) (lf 100616656707719) (lf 100616656707719)) (node (lf 581699) (lf 138550008840236) (lf 581699) (lf 581699)) (node (lf 7986798631) (lf 138000521789476) (lf 7986798631) (lf 7986798631)) (node (lf 3383707) (lf 140750642249750) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221798021) (lf 3195205) (lf 1071984266475061352) (lf 13221798021)) (node (lf 11142328850567594819598) (lf 9371720687753653223440) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16040845455) (lf 8265006136212335362102) (lf 16040845455) (lf 16040845455)) (node (lf 16175194343) (lf 1062963871671484496) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745239183) (lf 3408255) (lf 11745239183) (lf 11745239183)) (node (lf 16443220149) (lf 7084360459103108497438) (lf 16443220149) (lf 16443220149)) (node (lf 794711) (lf 138552693194836) (lf 794711) (lf 794711)) (node (lf 68727329415221) (lf 130853695766536) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1581215) (lf 819750800632234030) (lf 1581215) (lf 1581215)) (node (lf 12953559213) (lf 7822284270745919422504) (lf 12953559213) (lf 12953559213)) (node (lf 827427) (lf 96767426265100) (lf 827427) (lf 827427)) (node (lf 9445872513900345131228) (lf 1107963581577740302) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1333122667058069512) (lf 14227767363) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 1026937276696404162) (lf 100067235512366) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7584161865) (lf 140754334023716) (lf 7584161865) (lf 7584161865)) (node (lf 3178773) (lf 891809494249029668) (lf 3178773) (lf 3178773)))) (node (node (node (lf 108862792384647) (lf 3178841) (lf 1153049061109858372) (lf 108862792384647)) (node (lf 97318524526761) (lf 7822239221555506102288) (lf 97318524526761) (lf 97318524526761)) (node (lf 15101206729) (lf 9298167919530025418806) (lf 15101206729) (lf 15101206729)) (node (lf 62129856913489) (lf 140754334580840) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9731956877) (lf 954852740864573456) (lf 9731956877) (lf 9731956877)) (node (lf 12819292327) (lf 7896071241543333707806) (lf 12819292327) (lf 12819292327)) (node (lf 1827027) (lf 9298239993616737894484) (lf 1827027) (lf 1827027)) (node (lf 1135041812513849524) (lf 1107999865461932040) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1351717) (lf 963869282075574307) (lf 1351717) (lf 1351717)) (node (lf 8523341855) (lf 7896161319033439420456) (lf 8523341855) (lf 8523341855)) (node (lf 1990819) (lf 882790748645785614) (lf 1990819) (lf 1990819)) (node (lf 9445881521099734106302) (lf 1153035863346249742) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 7181033515) (lf 17046683683) (lf 7181033515) (lf 7181033515)) (node (lf 14430036103) (lf 116559910174766) (lf 14430036103) (lf 14430036103)) (node (lf 1080992018976014504) (lf 1130538757541249062) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3473695) (lf 9076734923155465437220) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1106053) (lf 3359023) (lf 8707908129171172032550) (lf 1106053)) (node (lf 130304007577771) (lf 1144052854756982908) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436416009) (lf 8265006135112823734324) (lf 5436416009) (lf 5436416009)) (node (lf 139104396091627) (lf 17181925552) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1155085) (lf 3309929) (lf 9003074085033454960744) (lf 1155085)) (node (lf 8855301943827497320616) (lf 8265096187314162008080) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 5704818709) (lf 8855401031261475225664) (lf 5704818709) (lf 5704818709)) (node (lf 141303419347121) (lf 1098955282677071880) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10182981059645083369476) (lf 963859941058854942) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11585104751533025017898) (lf 8265105202209998159902) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 138553499295956) (lf 11812429832) (lf 138553499295956) (lf 138553499295956)) (node (lf 1144050111280365782) (lf 1153011673955860492) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 30239724216359) (lf 900825483422752832) (lf 30239724216359) (lf 30239724216359)) (node (lf 1581247) (lf 105564659515436) (lf 1581247) (lf 1581247)) (node (lf 16443547845) (lf 90170355646486) (lf 16443547845) (lf 16443547845)) (node (lf 3187075) (lf 140753326931988) (lf 3187075) (lf 3187075)))) (node (node (node (lf 872488965) (lf 3473723) (lf 1062958375522631750) (lf 872488965)) (node (lf 8707709974640019669132) (lf 92368640737296) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772246155) (lf 8265096207105371308084) (lf 15772246155) (lf 15772246155)) (node (lf 69826572574823) (lf 1130517868967493702) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 17043571204107) (lf 3449251) (lf 17043571204107) (lf 17043571204107)) (node (lf 16308920467) (lf 9297915704756752678942) (lf 16308920467) (lf 16308920467)) (node (lf 65426780905495) (lf 9371900862525073948744) (lf 65426780905495) (lf 65426780905495)) (node (lf 7718199347) (lf 140748494503944) (lf 7718199347) (lf 7718199347))) (node (node (lf 156134677839884) (lf 11543085091) (lf 156134677839884) (lf 156134677839884)) (node (lf 1548349) (lf 7379481348182792060968) (lf 1548349) (lf 1548349)) (node (lf 17114587295) (lf 134148673929224) (lf 17114587295) (lf 17114587295)) (node (lf 2089211) (lf 9003056020057410568204) (lf 2089211) (lf 2089211))) (node (node (lf 8486322024707362447522) (lf 13423108168) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1630403) (lf 9371900847131911159852) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 936838892849070116) (lf 15638257863) (lf 15638257863)) (node (lf 3260681) (lf 140751447654422) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1543577607) (lf 3342661) (lf 1108015262517346412) (lf 1543577607)) (node (lf 131403519221927) (lf 7822203192758487072784) (lf 131403519221927) (lf 131403519221927)) (node (lf 1071978771065159822) (lf 7896107283534492270646) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16175194287) (lf 140751448268880) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745222791) (lf 3539327) (lf 11745222791) (lf 11745222791)) (node (lf 30239992635415) (lf 7896017198347805163550) (lf 30239992635415) (lf 30239992635415)) (node (lf 696393) (lf 138552827412566) (lf 696393) (lf 696393)) (node (lf 7852433461) (lf 891820483057057800) (lf 7852433461) (lf 7852433461))) (node (node (lf 1843345) (lf 11678277678) (lf 1843345) (lf 1843345)) (node (lf 16980091053) (lf 109962437656616) (lf 16980091053) (lf 16980091053)) (node (lf 1925349) (lf 1044920335097200652) (lf 1925349) (lf 1925349)) (node (lf 9335178535360133824700) (lf 1153011674090078222) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11879653543) (lf 14362001475) (lf 11879653543) (lf 11879653543)) (node (lf 1026937276495052932) (lf 9371765740242601426990) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108807456308923179341512744) (lf 1130511269750145062) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3211543) (lf 1071953479344177188) (lf 3211543) (lf 3211543)))) (node (node (node (lf 40134926016521) (lf 3359067) (lf 8707800060372300988486) (lf 40134926016521)) (node (lf 106114751783081) (lf 105562780467216) (lf 106114751783081) (lf 106114751783081)) (node (lf 15101206673) (lf 7896107289032050409536) (lf 15101206673) (lf 15101206673)) (node (lf 1657386792662138960) (lf 1108015261108060268) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 14026940559) (lf 1008913528579162128) (lf 14026940559) (lf 14026940559)) (node (lf 135802505322663) (lf 7822320294045380313118) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728715) (lf 9372026971011221946454) (lf 1728715) (lf 1728715)) (node (lf 2023543) (lf 140753058463752) (lf 2023543) (lf 2023543))) (node (node (lf 88255274378863047984037892) (lf 1080962877555081268) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114341567) (lf 8855446054063609479208) (lf 17114341567) (lf 17114341567)) (node (lf 7852597349) (lf 1062934733740933134) (lf 7852597349) (lf 7852597349)) (node (lf 141304359002353) (lf 1153051256509267982) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 15772000427) (lf 963886874261880867) (lf 15772000427) (lf 15772000427)) (node (lf 4899528773) (lf 138550143057966) (lf 4899528773) (lf 4899528773)) (node (lf 7449960523) (lf 138001864065092) (lf 7449960523) (lf 7449960523)) (node (lf 3195173) (lf 1153049058962374692) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597573) (lf 3277107) (lf 1153051258119880742) (lf 1597573)) (node (lf 103915728511141) (lf 6715326490739862650896) (lf 103915728511141) (lf 103915728511141)) (node (lf 128106595147973) (lf 7822320306140008218676) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507057823917) (lf 1044942876092203076) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3020038157) (lf 3309933) (lf 1153055660595642472) (lf 3020038157)) (node (lf 8855301943827363070096) (lf 8855446040869469945872) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 134705007206597) (lf 9298167925027583557696) (lf 134705007206597) (lf 134705007206597)) (node (lf 132506789224625) (lf 1107963581577674760) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 30238650327047) (lf 1144003926154002462) (lf 30238650327047) (lf 30238650327047)) (node (lf 1548443) (lf 8855446048566051340318) (lf 1548443) (lf 1548443)) (node (lf 6510338079) (lf 108862053597192) (lf 6510338079) (lf 6510338079)) (node (lf 1144050110474928310) (lf 891809492638416908) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 56628540203047) (lf 954868679756505152) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953559217) (lf 109962706092076) (lf 12953559217) (lf 12953559217)) (node (lf 1892455) (lf 127553751547926) (lf 1892455) (lf 1892455)) (node (lf 3260675) (lf 891803990382395414) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409392645) (lf 3375425) (lf 140750777352262) (lf 1409392645)) (node (lf 61026049810471) (lf 9371702673355143708688) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027382927) (lf 9298122882434240004148) (lf 14027382927) (lf 14027382927)) (node (lf 69826438291503) (lf 1130533262130511942) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 25840603750411) (lf 3391869) (lf 25840603750411) (lf 25840603750411)) (node (lf 64324987412517) (lf 7895981169550786134046) (lf 64324987412517) (lf 64324987412517)) (node (lf 122060220809414) (lf 8855446071655795523656) (lf 122060220809414) (lf 122060220809414)) (node (lf 16577880275) (lf 1062940778772611080) (lf 16577880275) (lf 16577880275))) (node (node (lf 34636696838159) (lf 954857689941966892) (lf 34636696838159) (lf 34636696838159)) (node (lf 8389140541) (lf 7084360464600666636328) (lf 8389140541) (lf 8389140541)) (node (lf 1585320401457348688) (lf 17181138952) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14020088513050675347516) (lf 9076897039547911536652) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1384489) (lf 954873077803057219) (lf 1384489) (lf 1384489)) (node (lf 11953868501719538221060) (lf 9298239971626505338924) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16040911015) (lf 1062939682415673380) (lf 16040911015) (lf 16040911015)) (node (lf 3195149) (lf 140753326931990) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2617368583) (lf 3293511) (lf 140753864360052) (lf 2617368583)) (node (lf 131403384971407) (lf 7084360451406527102992) (lf 131403384971407) (lf 131403384971407)) (node (lf 62128917192777) (lf 117659958689846) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718439) (lf 1130533264412213352) (lf 17114718439) (lf 17114718439))) (node (node (lf 9346855575561) (lf 810737552788455440) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633159703) (lf 9371756724247253647390) (lf 65424633159703) (lf 65424633159703)) (node (lf 1007709) (lf 139653010145376) (lf 1007709) (lf 1007709)) (node (lf 139104664576181) (lf 140750642249736) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 303139) (lf 1135002774548742190) (lf 303139) (lf 303139)) (node (lf 4362592303) (lf 8855337967672552390696) (lf 4362592303) (lf 4362592303)) (node (lf 1925351) (lf 1107970729880502284) (lf 1925351) (lf 1925351)) (node (lf 14093884496544902398014) (lf 936845489046421518) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 128104984289445) (lf 15033172035) (lf 128104984289445) (lf 128104984289445)) (node (lf 98531217821732469624815622) (lf 7896071250339426730030) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789388457) (lf 1044926383417786406) (lf 132506789388457) (lf 132506789388457)) (node (lf 3391773) (lf 7674728330355460833316) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9740205152082650513412) (lf 3318163) (lf 1153051260267364422) (lf 9740205152082650513412)) (node (lf 132504104607919) (lf 109960827043856) (lf 132504104607919) (lf 132504104607919)) (node (lf 132505178546321) (lf 116561118134336) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192107217) (lf 140753327054956) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 114910844559501) (lf 774708756708950046) (lf 114910844559501) (lf 114910844559501)) (node (lf 1499317) (lf 9371846796239801221150) (lf 1499317) (lf 1499317)) (node (lf 1663131) (lf 85221546491912) (lf 1663131) (lf 1663131)) (node (lf 8523800663) (lf 140753461166088) (lf 8523800663) (lf 8523800663))) (node (node (lf 95119098552453) (lf 1144013269854871604) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819226783) (lf 7895990184446622285868) (lf 12819226783) (lf 12819226783)) (node (lf 7315693637) (lf 91269867290644) (lf 7315693637) (lf 7315693637)) (node (lf 141304358904001) (lf 96768029392916) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 8633859947400709554314) (lf 1135023665269669972) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874311) (lf 9298113871936450363438) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943819) (lf 138002669371472) (lf 16040943819) (lf 16040943819)) (node (lf 3162407) (lf 1153056755543883812) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597575) (lf 3424565) (lf 1044942877501489220) (lf 1597575)) (node (lf 130304007577741) (lf 8264852992934283558928) (lf 130304007577741) (lf 130304007577741)) (node (lf 114362699792580) (lf 9298059832039456702516) (lf 114362699792580) (lf 114362699792580)) (node (lf 9298240007368016167084) (lf 1130534361507938372) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 95117487743109) (lf 3309935) (lf 9076897092324469669996) (lf 95117487743109)) (node (lf 3691405331) (lf 6346436652957855711262) (lf 3691405331) (lf 3691405331)) (node (lf 134154714497220) (lf 117661166649416) (lf 134154714497220) (lf 134154714497220)) (node (lf 8892402629997261095088) (lf 91262015422472) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10256777031044682629126) (lf 11275624488) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564827) (lf 9372080983420424912926) (lf 1564827) (lf 1564827)) (node (lf 15101321431) (lf 127553751547912) (lf 15101321431) (lf 15101321431)) (node (lf 974953) (lf 1098975075497836556) (lf 974953) (lf 974953))) (node (node (lf 88859811120682653817520134) (lf 1008911880586788928) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 17248559281) (lf 116559775957036) (lf 17248559281) (lf 17248559281)) (node (lf 7986864231) (lf 17181925398) (lf 7986864231) (lf 7986864231)) (node (lf 3449251) (lf 114361021104150) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630683653) (lf 3506497) (lf 1098992670099800144) (lf 4630683653)) (node (lf 11142112669538808283150) (lf 94567664025616) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 13624729743) (lf 9298239976024551850036) (lf 13624729743) (lf 13624729743)) (node (lf 140203907735787) (lf 140750776918086) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 96216999387275) (lf 3506557) (lf 96216999387275) (lf 96216999387275)) (node (lf 11363716799950764785684) (lf 7822203200455068467230) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1108007568553951430) (lf 9372081006510169096264) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007157) (lf 108863462883336) (lf 2007157) (lf 2007157))) (node (node (lf 1288081174635470862) (lf 1080958479508570156) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 499757) (lf 7822239234749645635624) (lf 499757) (lf 499757)) (node (lf 17248821457) (lf 85221546557452) (lf 17248821457) (lf 17248821457)) (node (lf 141304224719069) (lf 96766552883214) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 57727112224777) (lf 1080973869248479299) (lf 57727112224777) (lf 57727112224777)) (node (lf 125908377215173) (lf 7896017207143898185774) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076870068535266164902) (lf 1130537657895387172) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260687) (lf 8707610890496253411364) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4765048839) (lf 3178833) (lf 1153030369411907652) (lf 4765048839)) (node (lf 8781442908838841073806) (lf 8264952072126085890064) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1513262256791027728) (lf 7896161326730020814902) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 9372026984762366017710) (lf 1130537662458789992) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1224988445433233416) (lf 900799095143686160) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11437512780695877238806) (lf 8264961087021922041886) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1810643) (lf 8265105231896812109908) (lf 1810643) (lf 1810643)) (node (lf 139104664330421) (lf 140750776483848) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1351843) (lf 864790088998453300) (lf 1351843) (lf 1351843)) (node (lf 4228309023) (lf 123156577386536) (lf 4228309023) (lf 4228309023)) (node (lf 1990891) (lf 747682759824424974) (lf 1990891) (lf 1990891)) (node (lf 141304358953151) (lf 140749300678670) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1400875) (lf 16107044931) (lf 1400875) (lf 1400875)) (node (lf 13490512007) (lf 109962840309806) (lf 13490512007) (lf 13490512007)) (node (lf 1080992019110461608) (lf 1071947981182058534) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3522845) (lf 8560226089090658467876) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1006739467) (lf 3514795) (lf 9003056057440805912656) (lf 1006739467)) (node (lf 132503030833321) (lf 9371846788543219826704) (lf 132503030833321) (lf 132503030833321)) (node (lf 16309199059) (lf 138551351017536) (lf 16309199059) (lf 16309199059)) (node (lf 132507192074417) (lf 1108016360619688046) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1543675923) (lf 864780749256523806) (lf 1543675923) (lf 1543675923)) (node (lf 1581237) (lf 131951999451166) (lf 1581237) (lf 1581237)) (node (lf 8389402717) (lf 10402037768) (lf 8389402717) (lf 8389402717)) (node (lf 69826975031351) (lf 9076437672385918910476) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 125906229502117) (lf 963870386754863158) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 7822230229749414133804) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 138001997414420) (lf 6778560549) (lf 6778560549)) (node (lf 141303419248833) (lf 134152230699028) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 33538124849165) (lf 1080981569252753494) (lf 33538124849165) (lf 33538124849165)) (node (lf 57729259986953) (lf 8855446057362144362542) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930667) (lf 138004548419692) (lf 68727060930667) (lf 68727060930667)) (node (lf 3309863) (lf 1044931881714122790) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 548871) (lf 3375405) (lf 1153029267886997542) (lf 548871)) (node (lf 11068532865973856059404) (lf 1144037461594194016) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 4899512329) (lf 105565196386356) (lf 4899512329) (lf 4899512329)) (node (lf 68727060930605) (lf 135251742646390) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11476787339) (lf 3342691) (lf 1153052360450097232) (lf 11476787339)) (node (lf 132503030800529) (lf 138548129792016) (lf 132503030800529) (lf 132503030800529)) (node (lf 8929188018558074372242) (lf 9298113881832055013440) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507057856721) (lf 140754334695542) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5704425491) (lf 13087522846) (lf 5704425491) (lf 5704425491)) (node (lf 516147) (lf 8855392005370522796062) (lf 516147) (lf 516147)) (node (lf 15101305045) (lf 137999715434504) (lf 15101305045) (lf 15101305045)) (node (lf 140204310323383) (lf 140746883776524) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 8412526037914533249156) (lf 1144014371850010678) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 21475369022) (lf 7896026213243641315372) (lf 21475369022) (lf 21475369022)) (node (lf 16443613413) (lf 138004682096660) (lf 16443613413) (lf 16443613413)) (node (lf 1157564758318907584) (lf 1062977062656868372) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 1597587) (lf 3506487) (lf 140750643134532) (lf 1597587)) (node (lf 8707709976289488486564) (lf 6715371526736136437776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1486246156182241290) (lf 131953475846196) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 1957999) (lf 140750642700356) (lf 1957999) (lf 1957999))) (node (node (lf 94567463469188) (lf 3252619) (lf 94567463469188) (lf 94567463469188)) (node (lf 16308936883) (lf 7822176178857304195102) (lf 16308936883) (lf 16308936883)) (node (lf 5839052823) (lf 8265096218100487585864) (lf 5839052823) (lf 5839052823)) (node (lf 7986913395) (lf 936838887815544840) (lf 7986913395) (lf 7986913395))) (node (node (lf 1269907) (lf 810742501865848876) (lf 1269907) (lf 1269907)) (node (lf 1400987) (lf 7895981175048344272936) (lf 1400987) (lf 1400987)) (node (lf 14967038111) (lf 130852286480392) (lf 14967038111) (lf 14967038111)) (node (lf 1040507) (lf 9076734909961325903884) (lf 1040507) (lf 1040507))) (node (node (lf 100617059360903) (lf 1135012667535679552) (lf 100617059360903) (lf 100617059360903)) (node (lf 614467) (lf 139649520484396) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 882795697320525860) (lf 6912794663) (lf 6912794663)) (node (lf 3178761) (lf 936857579513495574) (lf 3178761) (lf 3178761)))) (node (node (node (lf 107763146522757) (lf 3227973) (lf 1099005864239333480) (lf 107763146522757)) (node (lf 97318524510375) (lf 6641611572038928285712) (lf 97318524510375) (lf 97318524510375)) (node (lf 1071978771065159878) (lf 9298023804341949300790) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 132507192058031) (lf 1130533262801600592) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10671480971) (lf 3441023) (lf 10671480971) (lf 10671480971)) (node (lf 16443154597) (lf 7379508364282998194206) (lf 16443154597) (lf 16443154597)) (node (lf 712777) (lf 139652204838996) (lf 712777) (lf 712777)) (node (lf 8389566549) (lf 134152230699016) (lf 8389566549) (lf 8389566549))) (node (node (lf 1843359) (lf 864786796906020910) (lf 1843359) (lf 1843359)) (node (lf 16980123837) (lf 7896071247040891846696) (lf 16980123837) (lf 16980123837)) (node (lf 843843) (lf 1130512367516958732) (lf 843843) (lf 843843)) (node (lf 9445872513900345131196) (lf 140747017994254) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 97318121824421) (lf 14228676692) (lf 97318121824421) (lf 97318121824421)) (node (lf 954873085387358340) (lf 7822239238048180518958) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7584161833) (lf 96768164585510) (lf 7584161833) (lf 7584161833)) (node (lf 3195157) (lf 936845490522816548) (lf 3195157) (lf 3195157)))) (node (node (node (lf 22541129293831) (lf 3211609) (lf 9076861041537218084932) (lf 22541129293831)) (node (lf 106114751783085) (lf 8264961079325340647440) (lf 106114751783085) (lf 106114751783085)) (node (lf 16174948553) (lf 9371954895824997842998) (lf 16174948553) (lf 16174948553)) (node (lf 62129722695761) (lf 1071986464089030764) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 97316511015053) (lf 954842291477438480) (lf 97316511015053) (lf 97316511015053)) (node (lf 16577454263) (lf 8265006123018195828766) (lf 16577454263) (lf 16577454263)) (node (lf 1827019) (lf 9372081013107238862932) (lf 1827019) (lf 1827019)) (node (lf 1103514964915290292) (lf 140751447654408) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 29140078370853) (lf 963869287243235380) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575607) (lf 8265096200508301541416) (lf 12953575607) (lf 12953575607)) (node (lf 8929278100447367282850) (lf 936833944174329870) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9445881521099733975230) (lf 8707908115977032499214) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 90068884478223274941366282) (lf 17046986878) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8486466154191170060422) (lf 117659421818926) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449976939) (lf 140748629696550) (lf 7449976939) (lf 7449976939)) (node (lf 3490079) (lf 1153035864822644772) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138821) (lf 3408175) (lf 9003056034351061729318) (lf 1138821)) (node (lf 95119232770189) (lf 6198817656675055681552) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729796874249) (lf 9298023803242437673012) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507057873069) (lf 891820488761327684) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1140957195) (lf 3342697) (lf 9076861061328427384936) (lf 1140957195)) (node (lf 8855234388183685070992) (lf 9298113855443775946768) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 7852433429) (lf 9298122889031309770816) (lf 7852433429) (lf 7852433429)) (node (lf 132507057660081) (lf 1107962482066030600) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 30238650327059) (lf 1008895937332641822) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564861) (lf 8855401012569777553438) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 16845766664) (lf 1826911) (lf 1826911)) (node (lf 1144050111280365750) (lf 792724803277864972) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 25841275035655) (lf 12886237248) (lf 25841275035655) (lf 25841275035655)) (node (lf 17248559295) (lf 7822284272944942678060) (lf 17248559295) (lf 17248559295)) (node (lf 16443547813) (lf 91269867290646) (lf 16443547813) (lf 16443547813)) (node (lf 3195139) (lf 96768029392918) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409359877) (lf 3506491) (lf 1071965574777389126) (lf 1409359877)) (node (lf 8707709976289488437388) (lf 7822176171160722800656) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027415751) (lf 9371900851529957670964) (lf 14027415751) (lf 14027415751)) (node (lf 62129856897071) (lf 1044943975603830854) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 17043571204103) (lf 3187075) (lf 17043571204103) (lf 17043571204103)) (node (lf 8929043885775664726162) (lf 9371702681051725103134) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116164807) (lf 8265105225299742343240) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577896691) (lf 96768163627016) (lf 16577896691) (lf 16577896691))) (node (node (lf 156136825651220) (lf 11544059948) (lf 156136825651220) (lf 156136825651220)) (node (lf 4362575925) (lf 95668786282536) (lf 4362575925) (lf 4362575925)) (node (lf 1843297) (lf 138005084798984) (lf 1843297) (lf 1843297)) (node (lf 2056435) (lf 9076842996352382992396) (lf 2056435) (lf 2056435))) (node (node (lf 8486285992611741450374) (lf 13422362691) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663171) (lf 8855446056262632734764) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 1130517866685792292) (lf 15638257831) (lf 15638257831)) (node (lf 3293449) (lf 1062977062656868374) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617319431) (lf 3162439) (lf 140753327489132) (lf 2617319431)) (node (lf 105015240155279) (lf 8264925050528321617936) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071978771065127054) (lf 8265042165009354391606) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 17114718443) (lf 140754334384208) (lf 17114718443) (lf 17114718443))) (node (node (lf 11745353871) (lf 92369916026920) (lf 11745353871) (lf 11745353871)) (node (lf 65424633258023) (lf 8264952079822667284510) (lf 65424633258023) (lf 65424633258023)) (node (lf 794697) (lf 139652339056726) (lf 794697) (lf 794697)) (node (lf 68727329300533) (lf 936856480001851400) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1843393) (lf 11677491246) (lf 1843393) (lf 1843393)) (node (lf 1135012671898681516) (lf 7822320299542938452008) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1990885) (lf 1130531059214909452) (lf 1990885) (lf 1990885)) (node (lf 2089087) (lf 792724803412082702) (lf 2089087) (lf 2089087))) (node (node (lf 128104984289447) (lf 14362894422) (lf 128104984289447) (lf 128104984289447)) (node (lf 1630279) (lf 7379562416274619760686) (lf 1630279) (lf 1630279)) (node (lf 132506789404873) (lf 1130512369261789222) (lf 132506789404873) (lf 132506789404873)) (node (lf 3277079) (lf 1098975077108449316) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9740061023700435124228) (lf 3391835) (lf 1153035867104346182) (lf 9740061023700435124228)) (node (lf 97318524493969) (lf 7822284257551779889168) (lf 97318524493969) (lf 97318524493969)) (node (lf 16174948497) (lf 8265042170506912530496) (lf 16174948497) (lf 16174948497)) (node (lf 1657386792527921232) (lf 1108015258960576620) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 114910844559503) (lf 1080953530431176720) (lf 114910844559503) (lf 114910844559503)) (node (lf 1107989974220161190) (lf 8265042151815214858270) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056403) (lf 9298240000213807661152) (lf 2056403) (lf 2056403)) (node (lf 8523800691) (lf 1099008059235991560) (lf 8523800691) (lf 8523800691))) (node (node (lf 88255274414891845003001860) (lf 1135006073083625524) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819292335) (lf 9298167911833444024360) (lf 12819292335) (lf 12819292335)) (node (lf 7047258181) (lf 1098963530759962638) (lf 7047258181) (lf 7047258181)) (node (lf 141304359002337) (lf 1153055654555844622) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 11745452171) (lf 963886879429279828) (lf 11745452171) (lf 11745452171)) (node (lf 57729259987013) (lf 139649654702126) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 108863463579718) (lf 16040960235) (lf 16040960235)) (node (lf 3227941) (lf 9076861023945032040484) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138823) (lf 3309875) (lf 1153052357631524902) (lf 1138823)) (node (lf 97318390243469) (lf 7379409277394614468624) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107132035271) (lf 7896107282434980642868) (lf 128107132035271) (lf 128107132035271)) (node (lf 139104396091565) (lf 1130531062973005892) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3020005381) (lf 3162479) (lf 1153056760107286632) (lf 3020005381)) (node (lf 1466419) (lf 9298167898639304491024) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364932) (lf 9371954901322555981888) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141303419117745) (lf 140747017928712) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 47830836371463) (lf 774711505823563816) (lf 47830836371463) (lf 47830836371463)) (node (lf 2056381) (lf 9298167906335885885470) (lf 2056381) (lf 2056381)) (node (lf 8523604055) (lf 138001997414408) (lf 8523604055) (lf 8523604055)) (node (lf 9372058511608756486326) (lf 936845488912203788) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 56628003266567) (lf 963875879145439267) (lf 56628003266567) (lf 56628003266567)) (node (lf 1581245) (lf 8855337969871575646252) (lf 1581245) (lf 1581245)) (node (lf 7449944167) (lf 129752774836246) (lf 7449944167) (lf 7449944167)) (node (lf 3293443) (lf 936839987327189014) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483134469) (lf 3408193) (lf 1044949474571255888) (lf 2483134469)) (node (lf 61026049810447) (lf 6641602564839673528336) (lf 61026049810447) (lf 61026049810447)) (node (lf 14966988943) (lf 8855446060660679245876) (lf 14966988943) (lf 14966988943)) (node (lf 13503584177088541573222) (lf 1130534361642156102) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 25840603750407) (lf 3416479) (lf 25840603750407) (lf 25840603750407)) (node (lf 64324987412501) (lf 9297933719155262193694) (lf 64324987412501) (lf 64324987412501)) (node (lf 135254830145746) (lf 9298167929425630068808) (lf 135254830145746) (lf 135254830145746)) (node (lf 16577880243) (lf 1098969576328445960) (lf 16577880243) (lf 16577880243))) (node (node (lf 52228882882575) (lf 963864884028997667) (lf 52228882882575) (lf 52228882882575)) (node (lf 4094074925) (lf 7822230227550390878248) (lf 4094074925) (lf 4094074925)) (node (lf 17248821471) (lf 17181925384) (lf 17248821471) (lf 17248821471)) (node (lf 14020088513050675216444) (lf 1153055654421626892) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 22542605918217) (lf 954873085252239432) (lf 22542605918217) (lf 22542605918217)) (node (lf 11953940559313576148996) (lf 9372080991117006307372) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577781959) (lf 1130533259848810532) (lf 16577781959) (lf 16577781959)) (node (lf 3244301) (lf 140753461166102) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764852231) (lf 3342663) (lf 140753998577782) (lf 4764852231)) (node (lf 131403384938639) (lf 7379508356586416799760) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750363153) (lf 123157516910646) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203773452463) (lf 1071984265065775208) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 44531361898509) (lf 819744752043212816) (lf 44531361898509) (lf 44531361898509)) (node (lf 11437260579116744491030) (lf 7379517371482252951582) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1007711) (lf 138554572243056) (lf 1007711) (lf 1007711)) (node (lf 134706483601589) (lf 936857579513495560) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 319523) (lf 1144009973803499566) (lf 319523) (lf 319523)) (node (lf 4362592287) (lf 9298059825442386935848) (lf 4362592287) (lf 4362592287)) (node (lf 1990887) (lf 140747891376140) (lf 1990887) (lf 1990887)) (node (lf 14093884496544365527102) (lf 1044931880103510030) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 15637749925) (lf 15033983072) (lf 15637749925) (lf 15637749925)) (node (lf 12027736550504384708614) (lf 8265006131814288850990) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 128108474212521) (lf 1130531060959739942) (lf 128108474212521) (lf 128108474212521)) (node (lf 3440925) (lf 1153029267752779812) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9740205152083120300038) (lf 3375457) (lf 1153055658313941062) (lf 9740205152083120300038)) (node (lf 132503030849681) (lf 7822320286348798918672) (lf 132503030849681) (lf 132503030849681)) (node (lf 1080987069898621072) (lf 117660629778496) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 132507192107185) (lf 140754334613612) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14027202705) (lf 783715955963707422) (lf 14027202705) (lf 14027202705)) (node (lf 1581239) (lf 116558836432926) (lf 1581239) (lf 1581239)) (node (lf 9224371956932425629850) (lf 137998104625160) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8523800631) (lf 140753863868424) (lf 8523800631) (lf 8523800631))) (node (node (lf 125905692598437) (lf 864791194952532022) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325167) (lf 8264925065921484406828) (lf 17114325167) (lf 17114325167)) (node (lf 7315693605) (lf 137999849668628) (lf 7315693605) (lf 7315693605)) (node (lf 141304224686305) (lf 936838887815544852) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1417261) (lf 1144030864524427348) (lf 1417261) (lf 1417261)) (node (lf 44535120453641) (lf 9371900848231422787630) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943787) (lf 127555161251944) (lf 16040943787) (lf 16040943787)) (node (lf 3211559) (lf 882802295128490022) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204363) (lf 3359031) (lf 1062957276011003972) (lf 1204363)) (node (lf 103915460010125) (lf 8855148803294062952464) (lf 103915460010125) (lf 103915460010125)) (node (lf 1044949476249747652) (lf 9371846808334429126708) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1080994218402152620) (lf 1098986071620747332) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 774698310208405636) (lf 3375473) (lf 1153055660864077932) (lf 774698310208405636)) (node (lf 7717969971) (lf 6420223629252828135454) (lf 7717969971) (lf 7717969971)) (node (lf 1098999269653364932) (lf 123158724870216) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9445818464107209818288) (lf 11811340296) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10256777044239291965458) (lf 1008898681950502947) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 2056383) (lf 6715389554328785485864) (lf 2056383) (lf 2056383)) (node (lf 1843423) (lf 138004279394312) (lf 1843423) (lf 1843423)) (node (lf 958569) (lf 1107982274752593932) (lf 958569) (lf 958569))) (node (node (lf 88859811120685952352403462) (lf 1008911876090257472) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 2105537) (lf 117659287601196) (lf 2105537) (lf 2105537)) (node (lf 7449927751) (lf 747687708499165220) (lf 7449927751) (lf 7449927751)) (node (lf 3482023) (lf 127555160834070) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630814725) (lf 3522881) (lf 1107999869354557520) (lf 4630814725)) (node (lf 11142328850567594852390) (lf 7822194185559232315408) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16040681615) (lf 7379562420672666271798) (lf 16040681615) (lf 16040681615)) (node (lf 16175194347) (lf 140754334302278) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731956875) (lf 3539325) (lf 9731956875) (lf 9731956875)) (node (lf 12148170917) (lf 7895990176750040891422) (lf 12148170917) (lf 12148170917)) (node (lf 6510272597) (lf 117661971955796) (lf 6510272597) (lf 6510272597)) (node (lf 8389566579) (lf 114361021104136) (lf 8389566579) (lf 8389566579))) (node (node (lf 12819095695) (lf 1135001672419213347) (lf 12819095695) (lf 12819095695)) (node (lf 8389107757) (lf 8264961092519480180776) (lf 8389107757) (lf 8389107757)) (node (lf 1153045214564942032) (lf 738675560435449868) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304224719037) (lf 891790796242731022) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1333088032240467976) (lf 1144024264971190339) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 117111478853765) (lf 8264952088618760306734) (lf 117111478853765) (lf 117111478853765)) (node (lf 1908841) (lf 1107975678689460260) (lf 1908841) (lf 1908841)) (node (lf 3408145) (lf 9002758795676143108132) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208351879) (lf 3211601) (lf 8560226106682844512324) (lf 11208351879)) (node (lf 8781505959783715651726) (lf 9297969740255699828752) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1513271052884049936) (lf 8265096208204882935862) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 1974385) (lf 1108013062084804712) (lf 1974385) (lf 1974385))) (node (node (lf 1225023080250851340) (lf 10939924496) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 11437512784544503480342) (lf 7379562407478526738462) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1810635) (lf 9371909876321398472788) (lf 1810635) (lf 1810635)) (node (lf 134705544077493) (lf 1044949469739221000) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1368227) (lf 900818886352863267) (lf 1368227) (lf 1368227)) (node (lf 8523341879) (lf 131952670539816) (lf 8523341879) (lf 8523341879)) (node (lf 1925315) (lf 1130494775464869902) (lf 1925315) (lf 1925315)) (node (lf 141304358887615) (lf 1153029266276384782) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 3154485291) (lf 16107724912) (lf 3154485291) (lf 3154485291)) (node (lf 127008023060679) (lf 8265042160611307880494) (lf 127008023060679) (lf 127008023060679)) (node (lf 8855486620552901755048) (lf 1130534359494672422) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3359007) (lf 8707800041680603316260) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2885787659) (lf 3539297) (lf 1153049061915164752) (lf 2885787659)) (node (lf 106114751766673) (lf 116557896908816) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916691) (lf 139650862661696) (lf 14295916691) (lf 14295916691)) (node (lf 141303419363537) (lf 1130538762373087342) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3422740499) (lf 864777994370547742) (lf 3422740499) (lf 3422740499)) (node (lf 1482921) (lf 138549069316126) (lf 1482921) (lf 1482921)) (node (lf 794717) (lf 16844488712) (lf 794717) (lf 794717)) (node (lf 140204310421719) (lf 1152999579327774732) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 125905692565637) (lf 963870381587324982) (lf 125905692565637) (lf 125905692565637)) (node (lf 175926223028284) (lf 7896017206044386557996) (lf 175926223028284) (lf 175926223028284)) (node (lf 15906709733) (lf 138002668584980) (lf 15906709733) (lf 15906709733)) (node (lf 1157564759124345056) (lf 135251742343188) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 59926403915789) (lf 1135024764781297750) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436416069) (lf 9298167915131978907694) (lf 5436416069) (lf 5436416069)) (node (lf 62129722712109) (lf 130853696135278) (lf 62129722712109) (lf 62129722712109)) (node (lf 3326247) (lf 1071953479478394918) (lf 3326247) (lf 3326247)))))))
set_option maxRecDepth 524288 in
private def p35950 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16342b35211891a0ee2907c03300e9483616a91fca41700c40168f0aa4130e941ea811d240f47cc42952058b4612b41ea5203911a01d4900c8750f5d47fe2c085e0a3fb055c8fb47f98ff21eee45387baa3f746bc03a51f9893a123c62e51f78b3601640ce51f58d5e1c4a3fdc7fb23e7226c3e751f18e4e144c1b2875523df42f409d51ed8a460f64259511580c644528f5c527096d47a629486490ec544be1bb912e970710642c185da8dd70cd4197833117051b960ae804103011896375854f0dc91886312854d0c41202e452880aa3cf1b243668c86a3cb077c12141898b2206228f1c6af0dc54786357858d0dc5477e17382e3065547762a591db8a9a19728ecc833111d475e457884f07a505b60aa803703fe05b28eac6af2389474e04180d0a3a3020c05151cf8e5a1cac3c147158d5e1b9a388c7110aae1c528e6d0392076198481b517986d245e28e5d03d0e3e40da1e6c3ab0a0e0f328e4c8cd10630c344208830a38f231c411c8ad104547162d887590e1d470e113822f03d602828e0c4b50e1946fe04180a0a37b04a405051bb88fa1aea8dcc16103d600a28d3c051234d1d7e3af838f0f0d46de00d8566a36b169c1e9c3a507a546ce1d2805d07a946c60af85b50acd46be3fa87a694b746bc52f86c714b546be36486cd151d46b603987ed8fda46ae45887a8a3531fd444451a7874a0f4c8d2c0732347213c45787a6a343103c1fa8d16a33f07a412c519d8ace1cbc35a84f6a33716a42ee519980161fac457878aa32f0c3441a88c3105146561aa838091570ccc1c1479d8f3a22aa8c9c3a3076d4646457884ea31f05540b647358e4a1cd2358c72f0d6146361d1856f08020eda3dbc7b70fdd1ac635884f6a31707a404380d0a3131b743a451878a4e05028c2c52d06f21da2052c0a5001e02a28c1c72d0a4a1c243b3516786aa459a8c0c6d90da6159a3a8c7270dea1d428bfc53522fb0e148bdc87b10fa20f28bcc1e904ce097a8bbc36d0ed145d6247812ea29710a439885290c9e1da418d85f88e971cac3a4874b0d5e161c2b35141890610d425a4fa78f521e4600587910f1d3e6e29a87571e8742ec43b4f4186ee1daa79fc57102d93cee0268f3b00a2013c7ca8f9b00963cfc12580db1f4e034c7a08f431f513e5e1b987649e870e8434b82929e83013479d8051009e3e540e68f9a9e77036c026804f0096012479d8f9d1f2e3d040af85bb22953cee026804f00963cec2dd815f009245047a1914b839a06ba7a2c7090f0d3d0e8a0804d00960124125914b034245cc7a182e90e3a3d128b9c695082e178a8a0c04d00a2012c8a051718926125427b516f8a5e05428b6c15f0b5e073c0d7516b8b0217728b4c2ab0655459e19a8384a2cb12343c8884507711dae396876aa2c70eac1e65161875605740228028a2bf15642a583cca2bb1a4481a515b8b060f128acc5890789455e2c483cca2ab22c43e34897915e225a8a9c591008a0f228a8c8751095434634a90d09e7710d479d514f8a7a05428a6c8b10fd9452e0af85bb039a06c28a4c029011704a4045514781a60542124c249048e0caa891d123077121a644d88689e833d041258f96a27f05ec0145135886a44fa3efd1350fbd4516313825e8f4b1f7c3d2914390ee14d28a0cf9b086a3cf289fc43304bd06ce39681b30b6a16e43b5513d82be06ca89dc1e904ca097a89cc65b226f033c12f5135918621da899cdf3086a37ba898c1e904bd443e8878534a25f1cb4294865b0ed144b60af85bb036544ae3b68775192944a642387b7914e1eda877d0ef112d449e893876f0ee6335a893ccd1224b1db46695123821a4486424911f91361f22449c8a71125447635786e0a23714241a591198e561d2a88bc8b1108944562dd81b0a227224c4538846a2231f5443c4809916e2022887d0c910f144361a290f0a21721144588866a213207445687d6a20f051463f47658e5a1d92882c8451162222a881c35906c62f3a85bc549216e2242880c6c906761cda44fc5c702ce3f22335c89f0cd543fe0f4825aa1fb16ac2ed50fb8b021b8c2ab85da8bcb152c38745e38bc6152c2f248c1844a0cac0b28297057522d63ed88bc914702342fd90f0914316c4387479b916a181c3cd88a10cdd227e46088c3113d1e7e3cf88a2a1bf0cf486f50f9a17622ca87bd0c921d70ce487550f585de0c8413150f382c2058c19550f183d208aa877c8af108543b61898262a1a71c9486950eb8e4a14143648736a1ab0d4c86a50e98f3e1f0406f50e7906e1f5645b87d49007435c1c047c3907a037c3d0c7a10f851e363c6880303cd439641b881b916e206a871c3af076213da870c6bd0935437e28286070e71437615190db83d20d2419550d98a0a04ba86bd0c9106d2f0e1aa83531785435614c82daa1a7141439b50d183b20a4a867c7eb0feb22bc3fa50cda1660e1a41fc3810f471e8c41f48818f1a22042a44811914a2042406c8c31019432e23d849aa19322dc45a50c786ae43161c290c3827a430641a90bf91861f7a85ec8cb0fcf21f43f350bb9186230285cc349044d42de4578880a16b0e14859c8c1118620d2858c355215f0ccc1c28095215b20f409887db8f421f6a3dfc0950262037c1c4c7d5116e1efa1c3c389060a0e1a855c4ff066604ba854c51506ae04ea853c5f9064e13da852c429088d) (ReplayFast.packedGroup 6 0x1ff444e87c925023d2c1cd86390bba0a542c08fe3091648f418182b11eee48ec7c8523d85c60b9c105463982ae197c33e8fe10b4208ec2f3923d033e18e41659284a503034c94052858e9e1c3a940d2731faa055c6d78dad07364a0411882511fc216840cf82cb06060ac47bb8f9101fa12340865281873616b48e98293051604fc22186930416461417192318d6e1c3a03dc003048e01ac03380d300f63f62441c5830bb901ee7dd85a7074a3f1c0ab81b51eee3e4407e84a724620f547ea885110aa214c2c18043116221d444d88830f1e22743e7800b024201ec16582d501463f947ef85ab247a1774934870ea4eb03f4090523b81fa0432123c003036a034c0af85af035e06c41b78fc7048e36bc6d6839b05c20cac10d925d0529487e9158fe10b5e057c0da81af04623f6493a923b0b3e4a147ef520b913a18ea001c003009e012c90f8fba8153076492e85e2800702a47ec80031fca482c7dd8f91250216940ab82d523f60672905c0a91fb24a049448f0b01523f64069920aa513035490fcfc70b463d2a905cfc700ea073c9398fd522da16b43d488b1108a48847f185810bba09ac05245a3849645b2054c0d30b46487c015920b1f8e087405452878ab2156c01445a380a2000c7f28fdf0b463eec7c883a505aa4814923922da45a215290fc0031fca014490f92388b47000c7f285a300a20f3c2d78fc722da073c915823124763f84942c8550bce21d444e863b0cbe4a0e2ee85e324f3160c20e524b875a15fc0219278a47f013403a400380063eec91f8fd924964a061d6802b00663f542c19279882a0f22925c04f249549862c19260a4af12bc27b524ba4ae01d291fc0031f76013c91f804f249348cc03a52438a4613da90bc7cf1136485a91ad1b5243f48d442740038b5636bc6d6815f00063f6490f81af036249cc1758fd51f220e8c019804d00ea1ea44588845249648841dc8fe309123f1c2c086af0dc20d2c124400382be16ac028921f03620b2c7c8924900ea000c25381210f9e226c4299242a49301443d8883310ae490e7e3923ba4563f842a2c59f07a501e67ee923b248606d42b48fc700f216b493985dd1faa1a242ba8fde80f301e492192491f763f1c0da85451fb1486e90d87fe8a8b3f9402785690a8a150493185a91fc248e442a88750ffa4a0492e9278a5033f9416a8f9080f3490c9248fbb009e06d42b485430a8216ac93785e11fbe15cc2ba8fe31faa10547ec807923ea128c927d24f07a9492692185af249149fe0289238a4f714a43b55243a4f601dc92142ed85d60bb4195527d8a82469a93dcfdf0aea3f549219271a4aa49ca921cfd900a200042a185410f6220cc42b83d5094e3e4291dcfdd248648ea933c4150bbd496e0269270a487490c2bf81b524ce16b492d5267a48649bc7f292671fb149e60cf823104763d2c1cd80eb052549de45888830a9149d62bf81b524b549be2bf81b50b56496a935c15f0361490e92185ad036a49cc7ea803324ea3eec027926b0bba16049378fe2a4eb490c2d69248a4e716b420a85830bc149260af81b5035e3f1c1258f4b009649242c185811faa3f8c938c03324df48848d58070a49349247f3526d8bc649ae92e8fc6a4873f6492185ab1fca499e0289239249f213c45787a724d5490e7ef81b51f8e0144933924f1f76169c03c815700a2490c935d23300e149a63a7865f0cfa3f842f38636a4870e943d487b1116220cc4418857247a490c1ea4079859601e47c852679fca48e442788af0f4e01c40198fd50b06498a03cc051074a129c03c83d4a4cb21448da52638bba49763498fe6a47b153c35285dd0a9219f491e524f80a20e940af85af03623e4416582e91fca48142568079909e214c457889b0f4e1f3c0388003024101de92785ad0afe4972000c077000201e2930c4150bb5497e17481b0a4bb49542ee525ba49e177292cc6af0e761b82927c6851fcd48ee7ee923b249e3eec027807724af1ea4458884524ae10549298fd4a4af16b49298fd50b06178492ac1d91f8d494e1d1803324a30ee42468f76a49f16b40af81d11f2206c402682cb05d201dc7f287a7095222bc3e5812101fa3dda8d5d1ab108949360199220a49700cc1dc922109123f8c2c08714a49316bc0e786930bb9491e0ab85a7033949161d281570b4e06741ea82cb2487128c389524190aa48b40cd523f8f6220cc42b91b4a47b179c7f0523b9fb2014403b87b11066215c1e88f90a4730e942d184a507a90f461d284a707a148ae126916ca2cb3a9c8b2922b03763eec03185bf001a0074211871f1fc616341e4522b88223f7c024923900c63eec7c8859b1eee00bc03a87b10f5e20cc43a888f0ffa173432f86611fc248ac7f35239a4663f642cc8049246f487403a5235915e1e9c03a5233805e3dda8b2cfd51d4e1024024923300c63eec0dd8033074601d47bb91650f51082e10d820b065548ce7ec85991faa3a9c204803300923e44918c3a31eee129c24683d5077248be88b8850a45b21d43fe522b82ae0674906819b05963f9411892298b621d648e2855d0cb9489e00680170ad63f7c051c21d014548968c88888a44718742ae86e0a4430e8c2bc848b0771487e0e78fc6a43b1ec490dc83310ae0f4a90cc3a507a1485e1d2885307a112ee15886e6897312e427284baa42b11ec25b52138d5e)) (q (ReplayFast.packedGroup 6 0x1e2a2a4c8870a912166442854889b321cc26c482f90da1362416c87109b120ae43784d8884f2164213481790b6109a186c82f06192056416830c902720ac18642a1902e0a82402c81305411e5640a82a083cf20140f3400b8f2a002a3c9c79300151e2e3c5800a8f2f1e5c00547998f32002a8c1c73b0b0e488a2a2c0570a8945de02e9246a2cb0fec93f418982ba06228adc72f237505b62bb816ca2b31cb48f4515780ba46d28a9c125230d44b63969176a22b0eac8ac50dd8756455a869c3ab22b5040e09381028d771cbc35d41f582c207d23b1c72d0ec51d9e39687668ed31cb43b441af82be06ba0d6c15f0359061e0ae8186830705740c1418582ba06120d5c15f03550f1e1d583c68bf31cc42fc47498e561d223a3c72b0e8d1d16395874487cf0eb41f342af82c60aba243c3b1090d06060ae8180828304940a0474d8e561d327f3c34121a50f261d583c8878b0eac1e2484b8a52212a2d1c05f0b453f961b991829fc71cb48c24fe180c644b27efc3ab22a5289e51386f7146908be23d84b2845308a4189822e9fbb137c2264fd98c9a1a723fdc05902ae49d43fd91f69fab10149084fc7807a48427ddc5ef0c353e6e2c4807a9f230dbc86e47ff90661ffa7bbc7590e213d2e170832a876f00e41db4f0b82660f4c903811a9d4f16c493047afa44a1732256c79110a1000e7538fdd0f5e06d4753800303763eec88a84ac908b08c405d47cf82be0ba42dc81ac895b3e442568f768363057c0d881af05c20922256c0031d4e3f643d781bb1f76057c0da8fc70f9e017c2568fe505d216e493281ac895b000c75387af03763eec02f8f4b001a0ff4256923d01aa459478547cf9d4e03f40018fd907fa0e943d781bb1f76057c0da8fc70f8e3f9490284ad10a6226c3e781210596498c0d847c782be3e6a3d7cea70006104475388451f76013c75387c70f5d223e030884f81d603423e3c4a300061c7438f8fe51fc63f9c7c887c71eed21164278fc7039a49523e3c6af000600bc929925701fa1ea43d882cb116220cc8e288450f8e223c7f0859724223f549248fdf0ad619842e652498b1a496439d848923c20ac40865211874615bc908484f8f5e128c75380031fb20e942cc805107aa213c45787a724914a060998150a4e3439c1bf47af9d4e3e44001871d1fca1c7c7f1926f1f76013c924800324de3eec2cd87b10f5e20cc43a88570ffa47f416591f50b6e3f6490fc3a5243d49be2dc82e923e949b60ab823b033549a624883b987460ee20cec15703394996126844aa4c706ac2da824b089549060ab854504764902930c7590e19489e06a8072a2cb034c7e38003002e489c0519164a4bf16641e95257809a494c0549274a4ab000c88ac15f222a0ba438e8fe4a4a700bc03a40c9819200a290fc4a707a947660af82e922293f760268f909f3716e492f4daf8be213da6d6c73b0c3522663d891d90b99212e32d8f40905346ac03a44b18962495a001c0031fba20a41f4926c905349547ee47b9888213da004c0090175113e2898f9a8897112c273844e8c7302ec173c8af0f71091e4618829061902a63e7889b0f59000e7ee8003048e01847a58ea71f22018c7dd85ad00923f1c0ec92731faa02a41f082e71fca0b542549263074615a403b8f7685cf0e8c0ec82e70d123f7c2ba92531096211445888750fee2264442863885cf07646d78dad0bba153c90f871301a6035417182e71e16082c92ec39b0529496e2d69260a4a303f4246803d0219493e078822c848f3f741238002a4170d2416452098a3e14fa42ac6af0e19091e42a8fbb009200347c880652412034c7538fd90b4e055c7bb802f048e46fc78552099d4e3f642d383a5094e493a42ac04900be3d2c7c881d10b5e3f6494184a70cbe49447e3867d0d123f847ef8f770b3e15142f380fd10aa482443a80b3241549467c88ea7094e3ddc91ec02f246748cc038523b8bde19c430f45418a820f4a919c7b11066215c90c521f8b0616047ea925b1fc5000e0018ea68943057c88a449d893a137425043cb87560f2a891c5ab0bb91f2e27684e7096501e642288b100ba499203bc03d091a03f41dc8121108601ae45787ca80073f7403c806b000601dc7ef857524e23f522a1c4ed096501ee1d58043079101ae035807b1f763f6402885431fca48e425288531eee3e4444d80fd05aa1f3c09045439f8e06d402880030ad2150c2a085ab24de17747ef85731fc61abc7c884a707aa21544298875113622743e78f910b5649a47bb870f01fa0b2c090478f846218ea03dcfd900d63f1c028921e80d73f6491980510006150491b400381a6000c0da806700d601ec78580d525123f1c7a58fbb02ae0e6c3c792731faa0e8c89182cb247a3f942d2923aa47b055c0da926f24a63f7c4258875112a1ff491e823104a2067c2d08fe0a47b0a4c145865f0cfa07dc7f087c98bce182a3c7c07b1e16000c9448fbb02ae01ac0338fd90b4e091e1d28f771f22129c07e83d510a222c43c7808f001501ee001806b00ce06d406982471f8e01ec3e48fbb1fca16949398fd50746055c1cd9123059648ee91d8231033e1fdc458884524a1448e1d1830305623ddc7c880fd091a448a91dd25d05251f2600181b500f649cc7ea83a30b5a091c7dd8fc700d6019c0698daf1b5a49bc7ef92531096212443a889b110a) (q (ReplayFast.packedGroup 6 0x6d4034800d005605c48478249042a3cc4021804120ce3fbc7c581b70afa404c82685af0b4606c47b583950436012c127908301b201c431cc7a9222e4aaa127c0f50d2a0a52124d04d049e0924833424f836a160c3de4249880e3bc210ad04d02e2423c015800d1de20e2c80981b70b423fbc02290671f1618e483982150716404c31c90730b423bc40278248842b3bc40db8fef0b0a013c00881b51ce239b406980db01aa420c7b5839b0d2a434414a8231049e07a40bd8215065617742ab82af0596486c0cf46399de218e406d80d521063c2e21a8f6a8c733bc40278071076b1ea488b83b487173bc42d1916d1ed608c4025807d01aa01c431c87a682e300ac006800f036a3bc40dd8597037a404c8268fef008a01048338f8b1e6210240b890731f663bc402880fd25864b148418f6b049603bc0d580d105963c2a0b8c56f1de210240de8fef209a06ec80981b51ce239b496785bb1ed606c402580d5042a0b0c03881830f52163c88b9269213901a60da90991de239c473681711e620e2c0348fef2292423c0dd83fd2026413496b9072a29301a47f78585036a41343dec3e91de20fec2069073210616b495040699de201a403683e91e6206d47388e6d037a06dc8479013209a057c2d785a31ed63ecc03e92cb20e60eb403184a1036206bc45382cb062608c4251852301761ef48f98121096e03ec2769148a5970fec778438b9de200b40da8e711cda4b2c839838b1ed6012c06a80710f521e9c3da82e725a6423c0dd81bd202641347f792d780c616ec0d892d5842a0b0c0c052d39de2035403e804b25a63fbc0db9013209a018c422916ca5a73bc401681b50b0a06140fb8098a5a310541e4438b9de200b40da92cf211e0e2c82690830b46036c80981b7009e3fbc03885850f52061c88b82c7213a49cc9109066a59f01840da8ef10376404c826824b259b16ec0d752cb836a3bc47388e6d2586420c9628f6b0716423c0dd81bd202641347f7805f049606ac0d782e105ca152c964c187030a0b0c963c20906550e2e0da8ef11ce239b482680ef0b46404c0db8fef0b0a061c0c2821504120afc195824f07164342962c02d01aa4ae2961c59f00a200b406d8249a56e0f4a0b8c1b521323bc47388e6d04923fbc0de81b70062423c809904d0b4616bc7b592c303ee086c0d8806320e64aa42a28851229a4ae406980d921061a541cd8293034e17741818569056205c2954cef107d20fc495452b980964ae2961cef104923fbc0db9013209a06f484781b525834aec1ca80f1257f0a5495ec69321414aee2d78e711cda06c42d18063089603d434a925c849306d47788249202606ec826908f042e4ab2124c1b51ce239b4826821f843e085c0c286e50a96153415f81b10492005c0d681f505ca0caa95cc545256f468c038421f8586087a95ac78b0f660262882d193220a1732959c58f030d4ac626d84b6a55f0d2487852ad8b0a0612921c47b24854aae24683b8843f087c0c052a9a30a419a8ddc5a923754a9e2d7858524d606bc0c38f9103094a962c88186a5470c6c11552a18d2a177a94fc59103094a7610b8184a53703f403e8035095b0e94256921ea53300f41d180fd115e494294bd14d02dd1fc688f87f0a25344a404c52958b3606ec0cd52938f521e9c8a687f502de463c0cd819d066e0acc0ef835b1026208416d5291809e06ec92943b5807a0ed289ec5bb018a06ba12bc2570b6a44f2458c2571161121624286b70205487e02d921e810b17cc04245418072117c42f885d222e46442a0528f8b7206ba155c2ab22b54a3627284ed08994a2e0818028a51313ac27a8448a507155430d527f8a560502932c5f7010b02140fa52638b5215fc33885dca4c315fc2ee5189a312117a1dac48d076949662c09122a4ab0dcc1955247873a1a041495245873a0a52855c7d5215549062838498a47b48947e6522d82221e423d7c3d30cca1eba912c6af1d4d488e444919122ad484e01c918ca42315e41dc520789523f42902c52b06e205028fbc30f05dd46d68da80baa3d316ac2f051c1854a040a8ddc6790bb521562d58854a36b1eec3c9518990b6211a8c3c07d0f2146162c183c8a2eb14b40a0512b9b5236ac27b50f586de43d22a0c5412325440641a8382a1bf15bc2e650a7a45a45da461c8c322ad3f1e2c483c89e7f139427684488ff302ec3fc819a9187215c3ff819a916f0934458c5b5035d229626d88a4915f447c00548ad8b760f9a453c5ad07cd229626f844891370174922488789fe45d2442c5b9238106c60e681b08f7f0cf43df43b787460eda43ec59f248106ce0af81b290f71cc485348758756484a439c1551e7d21c639591888ea3145c3a8486f8ee644aa0b8c15502e105ae0aa816a82df05540b743b587460ed21ddc3a30775067e0ab819e8333055c0cc43d5874a0f520cdc15703351d4e39387528eab1c9c3aa486d8e4a437a430c72522011cde392873687af0e941eb47398e4a1ce23abc7270ead21062028fc68fd321043f447dd90821f72416c87d105920ce43e887a8f3320cc3cc47b190661ec240bc875102d1e5e43a87968fa321d43e84801914a20023e0c8a50f812076456881c905722dc4154813916e204a417c8c3105d207e461881e8f2b226c3ca4427914e109a42dc8a710c1201645888048f6b22c43da478b915e) (ReplayFast.packedGroup 6 0x19f43d491171de200bc1e885690b0648aa923c0690b0a075c82692378cfa466a915d2ab20cd1ace19586b3055d489e0d78f9124d544a6900806ea133010c1e34017802e41327d9c5911ce301148b14e6d85f23f8244cc837070521162b88898841700b48d341cf83ea0caa00bc0690b6a3dac7788e711cda09340e781b5035e06b400b800d041619f484781bd1fde0b9417092d50656082431cc5f703e9082e034824d0b6a06d40d7806320e606b47788e711cda21142a6865d0a520dcc3b38fb3211e18e42c285831fde419c01882e1073a491c14680d303ee082c798807d225245ca7d9c069049a16d40da81af001a06b47788e711cda06f47f782e1073a4b54963828c908b01a412685b5036a06bc00681ad1de239c47368845211e06f47f782e505c24b22422c1b507a3466c03441cf80d216d47b58845211e48ac0e7867d00c641cc7d9863921321e9c8c890731de23dac02583d08c733bc41f483f10c72177a422c0691ed63bc44229099081e0ff4841843320e54266778804b043e3cc484c8fef241f00c403a50999de2071c10b8041030a16449079066908b3bc47b5804b1de21e9c8c88069049a16d40e681af00c641cc1fe925e80d301a47d9421f805a012c913416b81d60e8414940f59e760002034d2371de203d4798802d00d2013403a821f1fde05ac84787a9222e03d479888452106484c83380451de242640349237009a475c2b6909d0ad20b1c0c381d320994aa62098fdea4d3074c1638186908b21148264f0b808a0f2a422c7a705ce46443fa821f1fde3bc4026923701ea3cc4034909924d23dac2a2807d01aa06c483990131e1616ec0e38845035d49a63d39191246e42640b5908f0b2e10d41e99072843f3bc4026923701ea3cc484c816b211e165c034857123ae420c10f9073243a01a491b8ef101ea3cc4026802d00e9475e016859701b6199444cc89900e5087e77880f51e62087c0b5908f0ae23bc4026923701ea3cc401690990b2e01a403987a90f4e48048a682e7111a21cc2e681f7209a197c85084351ed601f405d823101ee475a91bcef102d610448474f0b82d6423c84c8ef100c6018480992a71ed5087e06a8f0a81eb05ac8478ef1082203d20b8c17102dd03d677880f5009a3eca07ac16b211e087c7f78571246e42642cb80691de201d43d487a7240245343fa888d10e617340fb865f0cca413484190a101ea4aa4809839d24d14aa60b5908f1de24a5411891d7873a0a4210fd23700d23bc48eb8f6b009601d48eb8f6b043e41328ebc0e50082475a10fcef1009601040b5908f21321e9c3fa821f20264a9e11d9294a543104c03d5269839a0a5210fce711cda071c10f52379de2486e0178f8aa3af474410b904c8f5f165c3d7416b82d641328b6d1d70fd543462c1841900f5072e0e592a68f7b160c96847b9887a1ee21cac85b0f5509262c085da8363168401680d5049105ae0ec806902d63cc477881b121061ef420683950b06426496190730b5a4af42ef4395a1063bc4833840316990e2e1f883d283633bc40d88ef102d63cc4016839500d20e2c833858321a216542d6923720e50e2e778816b1e6200b41ca806910520e2c7f7857d02d60edc79847bd87163fbc8b687bd210545b61f48ef102d63cc4016839500d2426406d80730f52445c8b9916d20cd45ce2be91928f7b0fa41c58fef02d63cc41ca90990832105c83390730afa167c8eb8843076d0e2e778816b1e6200b403487bd071616542d69073072a48dc778438b8b0a0e2c84186950bbe0e2c84187bd1de205ac798802d072a01a484c841720e6167c91b438b87161614778816b1e6201a406d8a2d050617728b6c41520e61fc62cf87f0a1a31a5420c85de8fe300b406d91a68f7b16143de438b8b0a3bc40b58f31005a061400687f120261ef41c547f18b0a061402290990b42419c0b58f31072a01a477887f10f4e1fd40cd823104763dac868908301b645260758a2ca1a31a54077828e8fe33bc4016807500de100c1f880d521063c2c83943959de2013c02590130b463daa10dcef103631ef4203863882d73e2c7d98ef1005e05aa0b8c7f1021905ae778804d02d605c434a8069213245cc2f1907307d2167c03a91a3243d05c684c81cf20261684778804f03aa3fbc018816b00d206c40cd823b1ed610d48398171246906c677880310ffa480403a83e9080e419c021918482e33bc495483f10086419a0b5c1d90736420c86890991de239c47368171042e086c7f7803102d6404c2d785a303623dac83980d9257105ae778908321a205c410b8fef006207dc0349099009e168403a8ef1009e00c43d487a7229a1fd40b5819d05620b2c18142158b5a10548ff4171842a05c48a492bb072a404a8a4cef1005600c40c28fee82e3434410a806921323bc47388e6d0a9616147f7803102e241cc0d89013049e3dac07392be8363018c0d850d19de2100c3de86398b06419a10acef1042a4b547f78031072a4b04809439580d24264778804f0b42093c7b580e7051608c48fd819a849f168402780d9049308ec03991af033508560348ef10056010c02090671fde3e2c2be82152026013c31c8074842b15f477885a31ed6012c03a87a9222e464a0b8c06921323bc4028859f234e0f4c06980d910ae0a2c7b587ff0462168c0cd901280d342647788e711cda)))) (q (q (ReplayFast.packedGroup 6 0xe61938315045600e46fd8d45227a37ac68680451b4600ac193831d17520fec20684111bde37cc6fb84350b5a44d46b0804b01aa44a40da81b7035e371a5d4cd0d1af201146d181ff005613ac2789365036a06f40db93671bee371c3e385af1c0e12dc6c9926b09522ea408582f516fd4d969b2816ca6cf34340228da309c613c41df849b164206f40db8df71b8e16bc8ff513d9a8a37ec01c802b09c613c41d9857526ce34346bc8499080e04ac246884d0f62025407a807114fe06d4028804f009637bc6e3913d1ac14d9e18a8327045635e41d984e309e24d9a9b4c3e900014d9e24c848d173944a60b691290fe54d963f9920101e94d8e1fd840d1c554d6e8c991ab00e5344668880451a0924ce1d6845080730c54193822b1bf6351401c8da303fe4d7a01ccd451bf60c54193822b024e04a40ae916126c600a46f581b5075a15d401c8def126602549b29193109a34343d8935aa6cb0fc46865363824e04a40c2815d0aa200a29b0c35707054d7e0938129125e24cc014535d882a076a9adc05100e54d6634b86931a92103c6a648718a160d2c4385357858e060a9aac3b1075a12d29a9c5890b0e125a9a8c4fd25b14d3e1c1934d904620e29a5c7310beb17d427b53498a261c9c27f882aa68f11ec24c41ef83de097a9a2c6130c1a159a9a1c6d50db6159a9a0c5570a961b9a99fc4ff26653fbe1af8feea22313fc99991110a694cf627684e7096d4cee85d90bf06ca4c2409e8627015611422a1c5230a86114299cc47b266f148c99ac3d909694cce19e809502614cc61b583790f0d100620184011dd94cbe8318ed5081e4192996c0c107ca112a995c54b0aaa4ca6311869ca64f46bc0ce53258b7e076a7dec33125e53aa67548fe903763ef2130c52307ca114212ec26106360972991c0c50c9a09dc12f53218ee64c6e325931aa63f189482a531d86e61c4a98dc3770ed122ee364833f0c0e1cd445c88bb103a202c97e5319870242cc3aa53178b7206b298ac4fd10c14c4e2418102913f0e7444f5311868e4462987c4dd096d06ae02f81aaa61b077c0c6823ea6171284225530986ca146c3ab53078b8e4122982c52522594c0e2c5818483fb44642c381fd0c3d472639386f7053247243aa514581564512980c247100e081297fc58b03054bf60b3820525f70c2c15d52f98c621d4a97bc29905754bd60c1858f0b161d327f7c5131fdd4bce0ef8206a5e311bc32680c508994bbe21580bf01154bb63cb8858a5d71c0438392e98c2a183c2b352938a2e4a4a973c6bd1fcd4b961ac8754a5c70cec3688736a57f14241a685210ede0dcc88c87670ed2184495f4f958a320d9437a8f95211d4ae61a692b8a5bb027496e52e183d209a4062865b06ee097a96fc6310ead4b7604d8028a5b7200c39b50138a36404a96cc38125af435c39c52d58a121d22969c18b05b14b4641187e2a573142495c52cf835a3f8432a844aa59716d40d652c98c960ddc12d805f04bd4b0693b8850a0e71bdc3aa90730e414afe2d8874aa57b11fc08152bb836e3ff295cc77724354a4e37a8754a4cf171c337525f88f612d28e3c6f7053206343aa91c705b1491e1f18566a46b063416c522b8b8e1c82335c6310cd5486e30b91188cd719ac3ab521186ca1d5485e813ca34723148648860a1f30b241908226a14311ec24b509d8a021b1c39b508f8d8e3f9a841d0f90e6d41ce3ce88c6a0cf20b4465504d8dfa1d52809c35f1fdf1bdc3aa4fd58532091a7cad0f90ea93e2e2d781ac9ed7163c0c14f31844a07b430d4ef183420962758c58503053a863e087e49d3b3bc4750805d00b63a72750cef11d6201647504ef1809a013c0288f9491ff013c1fd85a700ea468c1ea421b8b06499a034c5811e61005e778921b00d2005c22190731de210e484183f7209a3dac00b85a3202623fc10d80691de2110c91a907291ff01a400b88ff1de13dae00b80691de23dac47fc05111fd3dae00b806911fe3bc490d8ef1211e0ff42cc921d1ed5095e02f82569ed7086c03a8ef0902b15c401887a90f4e45343fa887302de4a5419b81df102903d607a8074902b166c0279295102a0672407c80f0485205614c835b0486204440a4f318b5219e42ee4e6f8a421d9a47fc44320e520a64149220916300bc92991ab1fa90c3624892108437005c0348ef1036a08e480981b704363fba11cc05f1161086e0da80691de206ec847904d0b0a48da0fec55d0dcd04de2b880310b36012c3d487a7229a1fd4439816f252a067414c8337046608e41238807040d04ae01784072555005e7788f8b005e005c8098f6b0096086c84781bb0b36413420892910f521e9c9009117229a1fd44468fd5252a419c11892470b9a197c850839d24be3e2c10d908f209a005c8098ef108224a4401787a9222e3f54833924721420e7410d908f209a03c4798801720263dac778804b08224a443d387f5252a08e4119802f0f52445c7ea9067037639bc38f909d0b1a04ac9158fee825701f42cd87a9229a055c439816f252607f415980fd048e0c343c8883502860e9c1d4838111fe04ac09b882ca4bf0a4c14881d303ee21cc7f752478ad215c42b68fef213a48ae02292689e17164478543d18cf62e0a10dc01720263bc49238fef036e00bc7b5804b07a201d482681d904350f461e881d920990f46826821b00d2) (ReplayFast.packedGroup 6 0x394420781bd0ae2213c6ec804f23ae2054039484f817235b40468129024a017c01c824b109d2c8e125805f116e4e2a447c0b91ada02344478dd90b46017c07a488f9b6a223c70c8d411a4206dc5914d41881a3482591cd21009e160c01680db017235b404680730f4e464459183c914ea00340758038964710548ab8e32911f348401680db017235b420191731bf621342d187b11bb2013c0db80728ceb2c8c51640b9817234822a3c553079102e6055845309ea023427580b90a8e03d403184488a8f02e4055845309ea13ac22681cd0156114c27a84eb049a4b3422440b9805a012c06b807d1bb2055c6cb80b9244606dc6fd8db50b0a36142a380fd236a0e8c6a08e188173103410f91af00fa035c0258dd90ff2399c6cb802d043e1ea43d39117232202e48ab8e331bf619d48fe888f1ca119d6118802d05960b5400b888f1ca2484c70c8d411b6a19d432f92291ce5350627184f1008a16447d992690935223e2d9867d03b2086c2ee8e190ad2464a3fcc23b0b421fe2422c3e900e1151e0da823b033348dc73340b982ae0b9c3fa819b033202e42a3810f0f1519d60db840f0b362112100d383064e0c5410080f50456017c7078df28403223c118824b040235246e886750d26390468c8411005a013c0dd91fb2529080610086930ce90806447824b04ee09ac128823101564e0c32f86991c5601846a0820119ea34746848d211646166c0dc809501264d7c6938d110bce4634877863a964702545914201a70633d46908125147a29b450c820106ae0e0c41a90bf027a145428d8a830ee62a226a0d3831a82036c9ca4d418cbe35446a98d4126b235342d0804f252a46a49c95395824a29b450c835702a20ccc1c18773107a2a243f393918a3604f2911cdd903763942715c88f04a246c2447d383064e0c544478e2b272208aa715c88f088608e49c1865f272a391468c8e2b244619f46f952239ba2169c72083fd24464e4a9cac88f04724e0c70793918d0219d2707c0f500c2351468680f5001a4e447078dfb03fe368c956929f270e107c5a653919a1a03d40068dfb1b8e4e545918da3255a4e1a447d3910252049444791b0a72b07fc0db8b22a72715ac0dd85cc9c1f0fa4207840307ee38bc8c28e0ea71713d427592cd088d4e0e076868f0d1a4e0c33ac4eb09c60494075853f02a103b69c181250cea03b49c54675a70619d49c8c0f500c246c29c7c50506821ce29c6d0c107054e266fb83fd1bdd4e0e9c1812527124e2e2358150a71311bc9c152cd80c64b329c2c80b1075395e6dc81bd1cad359e6b3938501aa035c68c538599ea03646a44d6799f234e406d8d66a70719d49c15363824a054233ad3630cee19cc33a84eb09c6049429f80f902a14d8e33b84ad01ea19c433a806100be34349c3842326c64e1451553879b8e06ec6fb53858cea4dfc07a538389ea13ac226538186fa05429bfc0c101f14df61fc8d14a6f734d48a7c125229d22be457810ca6f3129c47f4d3d805e34f2256c0f51a8a12b46b080d51a1912b6024806100be34346f78dc71b2600b40ab85a707f6023c25680fd1af14dde2a98028a6eb0eb422353738d0a17729b8c64d04b54dbe193831d02520494068844304b5484628d9210a6cf075c02347b78f6e026295bd0cf03354926018802d1a7d469602891a522c948ee3d4806ea36313d42758446919f01441ea43b58bde46c20e4c3ab075a108207ac0f5076a37dc01c81c9256e364c09381291a1a35e402680fd119e00a41d583ad1bde108425389ba919f3514686802d1bee0c9c18a815d02a6057c1128da31b8e076c0dc9291122e233c91d40f59a8a0ed46fb803903924adc6c98327024e0c54275812926aa00a40ae815302be08946d18dc7006e06e402c8d0d03b635e407a8917119e03f491dc7a901221e420e4c3b51bee351401c92491b8e072438e8e06839344a401585b91a1a10440e48deb2476364a95bc3e9080a4a1e7e38deaa49349242088d0ca49349242cd91291a8a0c9c18a871d1c0e4a1c2e6865f0e3e380c70585870d5e1cec37182c7044a1882943c02b111a480407a8d0ca49306ec68641c98f8e06d40e480f51b461ea488b914d24420ee40b78e0309120ac42c38714a477013420891290056004c275831d008a368c6bc81bd01fa494c3d49155229a05bc15c8e030e3a381c35782e9249221d438785ef0ed144a62b785711bd601146d1455f809a364a1dac039024e04a41da912900520eac6f5855f0afe138c2788e0b0d0a186c39d8e03092e122c4e351298072057418a8327044a15842bf91290c3d2ea60938129250d0ed601c8d45064e0c740158ba91bd60ed40da8d0d080e4d9c9b785a90b5e16b42d58dc704b637bc703804f24764adc8b2536f8d0e49829b3c3b5036a00e49b3936d8afe4dae89485dca6cf13d427585a90b5a111a89ec051080e1ea43d391172322493491c8e030d5e381a1dacba91bd63434203802b1a8a35e41da80f4975300e46a28327062a01141128da31a1a35e45d4913ca47704a409280d301aa03446b0513d9a1a00ac91d913d0b5e16b42d58dc71bde381c25288fea47734342bf83e9083210546f98def258648ec6ff513d8afe382c34285daa2531a147054ba989d613c40da81b71b8e1f1c2d7926b1c0e364c165804d096e12a493a91f310a645946f78415114d)) (q (ReplayFast.packedGroup 6 0x6d49c48def1bee157c0de85991b460f4c4278857095a35143d8802d00e103b62a285ab036a15fc2bc884f01ea00340c384eb063a13c4931912323d22484076876905e21c441f084b48a8b151418e84eb0b521dac2bc81b50afe213c07a800d030e0b1c27885ad09c6126c70586850bc60e7c3c38fb30a7a1072427c041109d15e62bc80ee924315fc9b945798b5e15162bf81b526d503be6e38da3036e3432051c03901de028a1c5c73b043b0e743c040ef81de08742bc8cf3071613ac50085ad0a8a189c27a84470d120c74275838b0a8a189c3b5892094031a242bf81b50bb915e6344857f036a08642bc49218a7a0e743c345798af2242e2aa861e8af315fc34485dc8a8b06d4931821d01de15fc0da8d511cfa08649ab871b1cf10e2e0da857f0d12448a10ec1b50afe1a2409a40ef8d1215fc0da80ef026b16bc2ee40ef8d1215fc6808cfd01fa342402c81570b7e06d4275831d064613c40929123096e0bbc69885a505aa12a4090897f15b61f343e8839b0ffa310c0cf833306ae0dfc118883b0526200407580f1038a33e467a803b230d028e01c81b5014605942c5838b04324d5c015804503060ac407781351a22347467e856f080a4aac424911f24a2340209ac1351b2a06ec6c74135826a360472d8e150af2242a09ac1bb082235d46f085451b9503be01c80a30b1606d410c818305624d5c1c58045093a0034020816509d60c7427880ef0f8e22dc3b584b7043a248409a8d691ab235bc6b284110a8b151492649219b2a1c746cc4135826a12a472f8e231b1215bc485c12b0a8b44849284135824a15140ac815b126e242c500833d026a1c9c9804545924236242a28d549243248438e8d809243151438e8d4c8a8b012c03e92991c2a1c7c70f421d89d613c425b802b1a2233f467a8d0119f234c41d19251091a03f403e805309521f144f6878a814706d427a84eb175215146828d1d02aa087407780a3124222dc07b844c92432ea42a28d1d1a0a055410e80a3036a03bc03180f72511028e0da8d0101de33e402980a3036a340427584f10f8e22dc69884b71a4e12a469a839b0d1a453c54986651a3103be591805f01dd0876069821d19f2017c490421d81a606d468a821d1aa634d268ac0ab01a6359c1cd937a8147003403180a31a2a4df467a8599253633f22a2cba91a42151469f800d00be35046ad80d301aa028c6a64d5b975234842a28d3f00c638bc25383fb1b6200c402692329a7f06d45d48d210a8a36c4018804d09d613c43e38e5f096e34fc6ad87a700e20fa41fd88ad1c5d356e254804d036a4644173806b22ca38bc96684a10462092c1658d41001300240904d3f975234842a280d31242350406a8d4d043a02922a2c1bd1752151420881b509ea13ac2788d6d001a010c3e388b71a7e12dc72b8d5b1b524b34456824b082611326add2c3258a000c6ad80ef81de24826b6c04d037a2ea42a28d73005e0eac208815f09ea049c27584e309e204a444780292256017c2cc8d41243e215c3d8807101a603540518d3e8a8b06f45d48da71ae610440de81b509ea13ac27184f11082210c8c8871d1b7e1f1c3e7806300be09348958d410a8a395a6a9c68d2489028e09480a29aa337740db8db899e7370c0db8de6975333cc5d48d1c9a931c241774d419ad206f46ad4d219b2a06f46c64cf399e637540db8db099e706ec0de8d9e975334240dc8d04924304a4092824b01a1213e2c582230309205618a84e30c42187c2c3874887170864981421b873605420b8c57b057205c201ccdfb0072391407b839b229e39ca100d0cf231d071e02191bc826f0c9c18a8129014202940208226817301444219191071500e6690840d102a0eac01c8d510086213c4478dd91a4208046fd81c71ada012c06c80b91b6a00c46798073049e04dc7338e510b6619f40ec821a911f049c094815f00c600a240ac815109f071c27584f508a6112240ac0b91b6a38642be803f038e35b440a80d31a42100c025820100e61ea488b812b1b0908060da81c7017236d422984f509d606dc6fd8dd900c6080240ac45309ea38640e38d6d017236d401c8d51064e0c5427580a5237a07dc113800d1a420364201804b03aa06d40db8dd9040322dc22641d58afa00fc8d6918e838f02e46da80391aa204a40928dfb01ce02940fb81d500c2071c0688e1904620944125803f0afa399c6ec85a11a4206dc02792b7231d075601c8d511bf6039c05c8db508a60754690805f1bb206dc7198d21017236d401893791b2d075627a84eb025204940688251088d071e01c8d5100860eac6fd80e7014a02e46da81270252049403080d100522ea4128824b04d609947338dd9043639440dc8665124106660558448817300e46a880b9042e37ea05cc0410252029a01cc453011a02e46b688151a8206646ec805f0072071c59141999a42062c40a80b91ada07540da92230b0a37ec10080611c664b0c0cc4201902a161405c8d6d011a114c27a84eb02520494075839b01a2080412884470b5a17720eac8151a42036c05c8d6d011a213c728888f007207548a4488f805a013c03987a723221fd409280611c66365c2d3917707aa075c08c8aa4909f348406d802d009e01cc3d49117102a02e46b68453024e04a42df92131c3245847ef806108452056690802d01b602e46798db5111e) (q (ReplayFast.packedGroup 6 0x3e2c8024c6381fa2ff46318b6d213a063408690050f8a3f840d69191206a165490f4d9f82f608a26ccc2271b2f0afc1954d958a5a0de43b546578cae159a6c9c2bf04591c0638085669b1f119c34e466d8c4e19b26b0c3351ac20e1a6c6c3531005362632585d904e21a726c2c519027936061ab813c9af30dc41954d7580824a726b9c1191adf146409d4d6d8a0a4cca6b4cd15084935964368505116a4cca6b0c8372192357628287389ab70c841164d59845208b40f482929aab18fc32285669aa7119c3504a798a461132335c1e9044d191e1ec84b88c83190432385668a830d8c335444f86be41ca1f5c3eb0a810fd6393844e87df147c53c42df87de0b7a0d8c3f503611fe602a87f887171a341c54d518b364e4a6a6c33526a1351601b936491631014458457b86c64b7a105c57b0415350620892909a7f013c9534d3d806e45ca01ec03d25550a860ad82a08f2b056c3ca480582b620120f3c15903cd1e360ac878c884f0e9c2134817874e205a680c51b1a0133f61af8cfc902b0d0440a4d39807e45ca698c58f26ad349e28092e29a43101c926430d807a0c32679c52b19e5223e1d6888e9a2b011494f48ad80c622b20c4c0450311344685d851b1a02343637684b69a134bec1014d058a7a11da680c3650ea933f628b904c99f30cc41bf4cf58a064cca679c375019e05020d1c1a30ace1cbc15390da8347068c32390fe96471e248974a93827a3a840704a7988d6113426f853e915f01f401a88ae94033d0c3aa48dd86de3bc2467c52d06f21d9a461d17b0a69226e3248fe290fb0cd484e48158a0a04c23f8c1310fba22fc39c47af88d614fa2bcc7730a7d157e3d2813c8a8b0de48ba440f86a60dfa16fc0330ade166403a87a90f4e445c8c883b90982233a16ec2df060e0b721f8c04f25290c8e01f857d0771087e7498f5703763d3a105c2b902dd06c602e87ae834b07648914049809234320cdc05d0abd03a600e91b6809306946f9803901d2066c6f781b10092028c10580f5095a351401687f1234a37fc70385a91c1613d42758579019a1122105c03901d2066c6f781b100a2028c0948323014e46f40fb822301a6368c03987a9229a49f48c741a5807203a40cd8def03620144024857f014604a4343820b1bd62a4c0198def00a213ac27880f5095a01cc8d287a7227a381c3fa91910b56226c2ee8dc7034a12d4389420b88323f1a0d8c3e907e24a1a0cdc0e90072066c20684071be628046f5419b841601846b083ad01d2223c6c98dc7009e055c0518125033612b46a28001005a01f40d887a91bfe10cc07c83e507ba29e450b88dd2459066e10583ad01d2223c0308dc7009e01242d6803901460c8c92580751bd61ea43d391170fea48840cd8e031bfe19c41ee824884170eb4074888f1b8e013c02480a30072049c09480f500520c8c925815d1bd6368c2be840700ea1ea48a68545231d03a600680f5008637ac2038049007220540748def001a03d40158049014600e410f8dc71be6082c6ff824f081e3582105c5ad064e0c74105844304b103a600680390092028c02888151b8e03a42d4820b0462157a074cdc7079e37fc074887d1ac120562d781d126d9157e2d388c281d30c9c18e825b01ea04a409291b101d20342207c0e526dd082e00980150afe0c5427185ef0ce2159c32e820b0c35087e2d6857f0d0e105c2ed40498072012410f83e91f36157a10fcdf70092103c10f8815007237ac6f9858925412a4e8de80a701a607dc1118a92902b20540518dc7009e22c46bc4a9383aa368a40ac40f043e20542198df2902b0c9c18e881504be39b49664815879e44ca10fc049081e205410f8043014637ac6bc8a931ac2012c4584a9381ca028c2218dff0b2e199486f888b229a2c8c052421f881e0eb444788150092028c09480a7237a07dc069821f10e61fcc9008073009e012c0728d5c843f00e4094821e902b01241918038881f012401c840f0bde028c01c81291bde01442cc8a93064601cc3d49201222e45344468b23014e010c8948deb1af217341dc830d0cbe1224701918310292c8e051803903ee088c4398da2864704a41914a9380a204a40698a9300560282549c0d3025202840698a92881f012420780d31bde01448de802b1527166405180411b4602940fb916d10e515160fb80a6881f0124051803902521514191c02b0062087e6d18223014d012607a804900be371c20793891bee087c2cd84ad0146469c6f7421f805a3512024c40f009237ba105c20b0af21d2a105c4eb063a0c8c27886bb0e761d9a024c0f5009212b40518df707fa1664105859907fa028c69c921d043d15e62f787590ce619722a2d3891bde37dc6ff8597234d103e20780f500c61514030800d014600e42198a010af2371a500c4131f8d15e66ff924901ea0124256819b0ffa4804039855f9bee10246f5419b8b42066c11d8d608a8b03d403080630092028c2078433255237fc6f58dc71ac237dc6a284090361087e039821f1a79103e18e80f500c20c9c03182590036028c01c8dc71ac237dc6a28d931be6166c016840f049e087c6ff87a90f4e48042f785b3222e1fd44469213241a37ac70388751c0615b42e6865f0cba1d6470540eda21e1ce2051c039036a028c0768d0d270e157c42780f500c615122afcdf7037a368a2a2cd0d01da) (ReplayFast.packedGroup 6 0xb74058829702b603fc14f86330c6a04743e681bf05921af439085c313aa49da0dfc34b02ca0b1c0df874d01aa142c09884d30a061d5437b8c5ea45320dc3ea812ea4473c8406a8f5ca443439c8ca521f8dee4be211ac2350ea532e641a835919722d720d1c1a319a507c60f88e50a3af13b425a49a1884a26842114e2b9c5612d28dbc66301bd469e214864f0bf1452667c93851f7944961ec841c9b5336a426b813c840f0bd41034da78fc243ba0fac32b0a8a17dc0fa4c638a32431a5d9c73d21c64d0a5c4d0e30e95081e8a4820696cf1d3435e8720840f44946d38dcb0346034c1488b67115620dc3ea82ff234e21c41038bb319ea338a5b3c7870f12081e5f48dcb115620dc3ea82070a16475a103c3331b9622ac41b88090faa20d417f834b040e2d9c5c4809519ea4bcc8db8c5e96cf372c0698c6302a1081e1a58b29012a077c67a8207236e2d9a631c80d031a15140558c62a36f17ec8db4da7a24a335406982ff0526487c6d351a799de2dbc8d385c7035a16bc8244da79b4e33428d3cc65234e401290fc0d305fe0a4c3c483871076200441b87d5106a207c4068dcb03460ccc17f834916ba2fa462b9127031a171c0e181c102ca487c09884f90a06330436e82c909360a5c23d92350df6332290fc08d01aa08940ee823c8c5707943158242a43b0c6c11651fd8c9244aa8fdc76d225d475e6608cf5174146de36e874ca24b034c8928151113633528d3cb6f031a2ffa892c1a3224946962df8720a24b449466a4d8f8a0604c2631c2450616189c3768d948347034c750833503460d641c1883721920bd417f8d8f0faa1ccc3a787830562034c14991a51f020fa440a809318c63e8a6c7c1a3066a0d641c188370e661d3c3c191a71b1e09ac89f51b186ea05428d3c33506b20e0c41a883721920bd4973881f05fe469c5ae8c571b1e2fa40c686f7069221f416c8cc1052e46b616491a99fbe12728d3c2ff066a0d641c18835106e432417a92e716ba119c85d8359066a141462b8be90e7217ec43e86f719821d4c185849d0c4e02ac34c8415089532e637b830a8347034c65c82ff0e660ac40d18789234a452414951a58bc641247658411196a171c5a9513d8086126265ccd8f05fe32e40f4826b19aa19349648377234a212a65cc0d30e660ac40d182f505fe0cd46e5837f107620048d38c011972319c5b8806d031a44f28d3c0d302a20bd417f85451b9602ac62b86491b2a1bb419a837f106a2d741858be8a34b1f1c87f518387b2112a1f0c3e1097145d615292bca2e7058c722516d8c963f8a8a2d309228a4e428a4c0d31d4144fe86487d50a0a205439c808d0bf64aba89ec5cb038544ce39881ed065536a685f880d1b52091a6fbc51b1bed1e863d080e097fb0cd49c64b15962a2ff2898d27121b144ae29487688fcb43a43f24e5b8196396a894c1190a3244861bf9003a18204ea185c81f101a06348014235861608d416c40cd86c204f2064c0cd0191444e09382a521b541ce282834120e604ba887c4430872106a877c0b306c2361286fc1ab259d41ce45a8fe6a09b02ac2a25003a46a0c2c11e41f5818e07d273cd2e91cf2159a7fec22d0d1a08927c5c50521613bc6889860a9d4333cc0a84e7d906e0e1a73cc5d30d3939ce68a849c9cdb01242568e678bf604da72fc35506ae2b0258ac0b31629396e0638028836706cc02f8544926735b45d743af875e24ca35dc2a70d75395e3038ba09ca310a42fc4e45854a00a20d1c1a318f136a611e82cd02711c0638387008f431e8441e41a399aa30946d481a31b1d38ce35a87129c5f1f5440a4e2b89da111a711c0cf02a1387e17f828a9c3316dc3894e0b80861092703c35706a62b726e5c3551c0d36d687383869b1f0e1c41b86778faa35b45d041a38692363c4ce8db50c1e068c33b82190d1e1a34344852922b21da418c8423084a0b244d0c3db10e9068e30a860f0bf626744d0804908ce372c34281a31c060bfc6228bd71692063470c842307b24b3464586fb2005380e324852906e64bac3b541a38c9214a41bb8e031e82068c7054e19988a2f5c4ce8b490f9e06347fe8423084a1c7c1ed88752001372e32484670a5244bc3b486a117ae0dcc2ec85cf188a06b46dc8b489b6b372c6da4e1583ba08b26dacd8f133a268423386490d3a174c2e781510a520d24396812506f236643b5832103d607b42b386af0d6a49fc06582c9020644fa6c7cdb51b1d383e8b184249c1743fc06687c69c0f0d4c5e54e0386ee44c26ffc2a7065537ee1d583ad0835363e6c78dcb8c92372c0a84df7816604f26f9c3bd0dbe164a6f7c54f0a961c4a6e5c4670a520d24396812506f2226c6e5876b0d260bd421183d907b61c4c8fa8ddd854e0b226e8cd5b05911fbe44987ee9b1f19246e88d8f0ba6173c34885291bb237740a84de1865643cc0f685669bbb14a41a4872d024a0de48798d990ed60c840f581ed0ace49fc35783490196121489f82c89bb30ebc9ba4d99869236626eac17d04513746233869e9b970d2415f92c69b8f010c8b14dc38d6a159a6dfc5290ec536a66d48789225e0bfc5eb8b490526054417a88cf188a1f3c6dcc18d200936d62fd8d609b531e246d44db1810e07d26d4c335070e20dc864912f05fe0fa414982f51d963e8c7c0802f18c7318c6d3cb5d18ae2fa42e3818d2092))))) (q (q (q (ReplayFast.packedGroup 6 0x324c5d0542181622e0419c8639283f0d541c28835106e42ec3ea857b09a604c2649cbe9192645260588c249927324c33b9149236f1db444d480f83be506c4075149828a507ca114c939926051405880952842303461b8bbf06aa077c2a2914919f202ac41a883b101a1f048db8242a8432fa40a2942306aa0d6ca108b48a847077c19e941b106e0dfc63c541b812a1f54a0d84d52665324e0a280b11926303461b8c3b177e0cf41aa8385216220d426990bb0af5324e0a28be9283e077c04a94232666134c26a941b118a20dc67c8c92a847507c0ef83370fa61f5441b8cf91692325c39382470532508617c8c449927324c2bd8c96a83f0d541b18c96a83b1abc9a0870ea74b4e945e5835f1801506e19e87d51012204c09682b38566080aa0cc1a121e9505e41a8cf89673034c9c046778cee2ce4a0ac0d328270c040a8467799a6051433b54118dda47aaa07c83725d919de33b8837070e31e2a06c47f08fa0aba043c255010d502e37692d2a8130414084879896732ca45b7850526661f7445f80b121d62ce2a03c2a90655061e2c28186a80b059c184cf210dca3f4a122c1e9114623143f09144848309141848240a80716043b254018b0a08a29d6c16727594ffe2919214a69f4d3c86a53fd8b0612729fdcbd71b964fe61bf93f7a1ae43aa9fac3390a06042c09753f3906e103a686c47b1a19228e1a085050faa4324451514586ca45126b9c35d1ae54fc62a586e2a7df22cc43048a3902a228c39c53ed856e02342fd824703ba08aa9f5c5052346404a9f4cfe304a215129f3c0b11702359461b52a5808a4a92968c1190a320b6c968813a9eb340040d58f58a1cb0dfc87282baa7cb160437153e3866a4ea69d4837ea213442415e53e18456089c9efc04125654f761ff8ebaa7b7008400980a0a5e70ec41d58496a2db1db48b64ceb99d64bcc6334ceb8dee1bec67553d9812a2e429ebd3af106944e619882048caf0dd489c46518ca2195a9eac45107b211da9e9c51b06ca04ea9e8c34b0dba142c3a6539186ca4e429e7c4670b9e0f6c20f53cda1ce33e29e5c5810dc2155c2ee5383a706098a9e4cdff0acd1cd61ef842283f307e439a46478dda191a9e3c3d92467148c91953c58c4e02ac12e530ba61609729e1c55d0aaa1c4a9e0c5b90e254efe85a8756a77b05840af825aa5bf032496f53bb8f3e19a29dcc429248518762c5861c8cb3194c32c8566a5bf09740f781a700510b461af851b1a020b4409d4dff8e5e37fa2dac25f04b216d49354639812a2e82043c0870c713bee96f8efb01aa036478b532582ca4c929dbc0a51e414ed635f88809aa717646a95247889a112c2149246a767274c4eb8028a7631bb425e4d79854635e29d7d0bb1a014bb61ac8384832b06540c992ec846b0d6c85d881f046a091a9d6c0952757077c10153a9a1ae3f9a9d3c5b70e1d4e961ad836318cd498e1b090bf101a04f4121850f24c54e8e2dc870ea7431f6c4654fa79f4e01d21c4c09507114e7e1b0836316314e561b69394a73b36c4195539b89e6022421481cea733161c2c08698a72f13bc2708498a72b1dd48fe52c98b524b229c4c1e904ca089a9b9c64f26e5363e1998d8ea3a7474c00691bea707128422840b185fa02c49c452bba7063f2495d8ec0a7074e0c0dd81bd1f714e4e2e7869ca717123c390538985fa31e29c3c72b119e3f8c29685b117114e1639583491b32089c27182c70e99487e1ad921ea4473b2c80281b71fa50afe1a482bf24454e0e75281b91d5d4df68b18fb3008608929bdc5b50cb94dd629487690ece193c38053738caa4d0a9b7c3490db618643a3536da26619729b5c7790c2e1a6a9b2c62726114d7e37a9210a6b30d0486c535787b6112a9a8d2e91ca2159a981c70f0dee415a980c65b04c54bee3c48fe2a3df0d9428d91ef26114be60678262a5e71bd463050bd86ca42f2975c443097144fe1a0913e8fe30d0428287f0a5cf0634757522384220caa7aad2231d951d6e389875b24bd3bee7498efb01b63d52971c4db09be114296fce931d12035c75f52cfa3361774964c5ab0ed54b1e37b9210a58b0f64961c523088d4ade1908224a36346c475c52ab8a4638aa954c57f0b0237420d7c5b900be06ba953c2390a891d962ee919b0b561d92950c5ab0e1d4a7e24384f6871320541c480dca53b123c457529b8a320d9467e811923dd4a561b0924aa5230d8c94952879cb60a94195527d83da3942934c52b1cb60502931c6270ed142f60f4825921fe02ac31390bd2721493696593170ec9492e3188df7217b42f498452498a2e15ea0d1c26b03d20dd40d152458a460dcc384829ea46f0dcc8fe51bda59646f2919cf3f096948b698b8fe1097146f67f081ab089546c675681b91dd944de29683790365436e7fe8321059132e619a87368b871c243b5429f8c921daa103c1e90696185c135874d058e089a0dfc835070d02c6058820706b20bd44558835106e42ec3ea8c570dee1d5426993331741068e32691368163081c17a80b1070e334441a90bb0346315c37b8d0119e62bea0d1c35918ae1bdc97c8be88163068c1a5872b040e034c30b80b103d209ac9578227008246f415f91b121b502c630b82f505fe0d2c1ac8387106a20dc41d8839217e42ec40f87d510021e741998c5716ba2fa467e86f7031a32e46fb92350ea6) (ReplayFast.packedGroup 6 0xdb41a387650b0209562bf874683eb019c06980dd036a44bc147411f81a607d40a880b103ea24cc08f830303ea02c41a7806706f23f8c467812504a9047e05881f512660c0c0fa80b1069e019c1bc8fe3119e049408f4933836a0372403c6b7055d0c261ae92d083eb02c40fa80dd028a019c1b6830917622c5c19c912f17fe4eb40ef80b324c6201a184c0dd036a0c241cd806706da1b242e3905528064122184c0dd036a02c46778c37175e24cc9ec8341012a1f643eb86c91016207468442558e5a0b8c19582550a8907d69f38c38823f1cb417181f482374c949f7406799aa452418480d302a233cc86c83090162019c1818cd118f20d641978385106a20dc85d87d517d2492408f4067a1b20c240588cd10606037418480d321b20a4c765806d00ce0dc493f8fa3059604cc63c8f8106b20cbc1c280fd106a20dc08d90bb219247cc42991090c62492482992191c29507e0dd900486130c240a2941f06d2099c17b9440a83f0514668941f15f5508619c91c8a83f4a545f453b787c612e26fbc1b91dbd2a4e1b1851b01662a4a5bbc3631bed0c2605893b7061230dc5c0833106fa02c40698151012a507c6798bbe861343649db80b101a60df414a830901ba05445bb81671fa63ac49834309975e0c249eccb6d02ce2eba184c09506112ddea108cf316ed24ce4998ceea76f02c49ec93b7181950163638c2ca76f02c40698b81012a0e6c9db53d9a1b202c406980dd27b243645d080dd02ce02c404a839b06114f6614a8b9127b2501297fcf6b25fe1d1aa06cf011e120ae478e53fb85320b6a86cc1b521b14fe611d9004a7ef0cbc15e53ed8a4634429eac32f06622e02032c3e500c94e1e1978384a69b0cd439c5325867650ea929c48109ed467676083f91d7946662418103064a13da72bc5b72339324e1ae836518cd1ba60ef833710250ad629193d514f108164048813056a081233bc6b10dd1195e6698e5719a103765ae8c9301a603740a8423585320d4c207934d05b1037633b823501ba07a41328656a183430420750e5869a0caa86cc235225e03765ae80b1184a324c33b80dd069a31e46698e7da1ee39f24ebc177045122e62c686e681bb324c06981511172037411a8677016230945f490d9024a1cb41bc90f30a5a0ccc0588355070a20dc3ea943313ae142c17c913718ae466487286bd0e9a126c308861908fa50342b3832b259208440ed50e5870a20e43ce90e5264a1c8286cd0d917d144268758bfea1b30d54199838519a61c9441b90c90faa20d440a90d91fce4fb46ae4e15888640d24cdc58b0c350b6e19c82da81bb324c06980dd02a11fce0b28e1485b744249fa420d8042006c06840dd8162309411a852d06f2049416d867704fa1cb4058833911720be46e58cd118ae0dfc14c8835106e207c3ea8be9286627544e8850b133e1514055919905b2064c0ec81d301ba1d3424d820d281a0caa06ec33906fe20e43ce883b0f8220dc40d8835053207dc35e873b057a43943908105021217142e0899b231e03743f9920124a5466637686fb242a3322729c6110c321c024cfc3790e5a049487993872231266e0fb808d011e08b43cb81dd0fe6091c0b688731ca522e66498c7885b7324c069815101623094669867719260be413e8789067208d4649867703ee233c37693fb28b6205486c808f012604149fb835b27f20a6419c899b133e1b2487588b31172207c40e879d05b20b6c15d872100b2466443953f7a7ee2f2c8b38c44a70f18449c34ce18d9a3382460c3410e4a0db41a2872d28b6205404684ad0d9243ac45988b9103a315c1ad8299048e0774460545b8fba22fc87554598bf608a27eac35b1fa9515e29485670e0219543b554558e124852938c33924e1514e4518836a8a31ae424182ae846b08d45ae424584ce0da41a28244a89f0ccc207944d8dee4f5a11ac301046a451aa25c26503420dbc85e4fdd89b63f72a24c26503420dbc87f53bf86b24efaa23cecb1e42036c8205445a8621d5a11accf30469510e00f80110141510619c8afb2392315aa1fd0bf2176451211acb5d046a33529cfc32f25d908d65f4823501624e7ca208df7217e20d4180943f1bee42fc41a833925da31e2a20c23515f550fe4558c0ca74b1bb49ff423596ba051417c8cd5016231e461293a5046a2fa2a1dc299285108d6393832f070a20d462b82990469048e8a6918e823f0dc409293f519923304295943a800b048c002811ea87b0f64211543ba2a650e6395850b08f61ee425a50e585324392a1bc7d527e922d69fa88b51a4d503e3ea940ea86b0cbc1c288370faa50ce9fa8cc0a8630d0485a542f8d8a49daa16c43924fd44260859108a857166c0ce54298e4e08d637b8234a3931bdc8e450d58df64352a13c6f725c950961a9835918cd4b4e85f90bb27224c2405592d28f871f0c1c3542383f6091a33bcc9301a619dc0a852d38c4e098a33bccf30ced47261af82990a36340490891c9118e02ac0ee882325a60962a0dc5fb0d7a1d32a09c6af0e1d324e1808b5c965317ec988467781a6324c33b9413165119de64980d30cee05422e1c3730b8519de0588c250cee0c0459846c38d861b2c2a4480f8b5a159a33bcc930cee506c3b8836d0a521da43139423101e0d8457d542381662beaa0dccd503be324c9cf941b0fc237dc1808aa89927)) (q (ReplayFast.packedGroup 6 0x8a411590f31f6605f40bd81ed1d3a1c043708e5b0c7203ec24185951b862a2c1c387a1107a22c440288330a6a144408e87cd23e6445c4298d2107ae4062354c52f02a2365406780cb251e1cb41bc8d5d0d52492405592bb0f7e2c82354c0cf1f6635746e183330f9e492409980ab05620b1c17a82c3070e1e8474e81dd1b6220d441e93c31066128c29a84d711621aa412384cf178522c67be8f592046411c0dd88b08d531aa4402c71f1f3d1aa635480ff023a1f3488b88051a420b347fb47df8fbe04ea0d9c1b30a5e1dd42a2815083671dd429781b302a1365e04a8a1885870b0c6cb42a38e5a0a8c92a5109a212370a0d9c1b30d261a343b6877527d20bfca0286490a52033c1bc8dd90e5a0a2c1049433078e0f142c69402a8671cb4294864906f250146ec80cf05160824092834921e6111c27694332382396aa19cd5d008e395e0468e56a50f115c5164209824a0d24879820902f64a1aa02c0cf05fe1924294844709da3654145841b05ea5014357858d0dc150167d9940322c612d46f754038692010c6e853e98c9236543b685290e5a16dc21e80cb024a14bc28687b91cf21ad41f38b2585ea2c92973c6490a5249141b983e70e0e1daa15fc349057d395e6e18387106e1f54715c33302610e2626284cb190106ce3ba916f0a5e1db428685290c923764396812506f23654715834921e606cc38286ff1cf24ba4852869d0ace0afe2c2858121f106ce71583890a520bd4067864906f21cb409281b31b2a37bc17f91e90d3a0afc9684e2b871214a417a86491b2a0494297876d0a1a1cb472b8e2b1cf312bc3dc4e5786f236549e18def0c461a7496482ff0bc10e263248d9506f2049417a85291bb21cb42978389069243cc72b83d90e0a1bfc8528e789caf0de43968125069243cc3248d950eda14342948dd9278637bc72b83490c9236541bc852925ce1c4c9648ff4a5cf0a9c357841d1f660b2272bc43d1cad0e26324852907120f648eb92c4871314a417a80cf0c923654092852f0eda143439693c31bde188c34e85cf0e261ad43dc8d95278636c409283790eda37bc311869d0b9e1c4c6ff85d9036602ac05282c3083a458c0158a8b27d24f9c06d8ec31d4a0e2433a92e703fe2e121c4cbed07122dca9f3cf9d1ff63afc81493e700054fa67878f151d123c2478293e7836e4de29ecc58523d14eee2628998a75b23f48e48912a69f13f457f532586620cd44a052ff89fa32e2874c47b248610bc25a4a31870e4aec41d90e914614b6e7ef82c709394b4695d8a1c9c331dac6ff8e18a54f115c6514f57a1e63916722832a9e7320cc29a421f9e7a3d3c79c8f531d26087c7ab8059116149e686b8386a4c72a2c1ec8a778996133c53b4a8b898a132c545524d8a2a14d2924c4cb14fd48d626f8446a3b7132c58451c9866a4b6a86cc4c521b146be43e83351005452e86b8cf8a29320d485f8ce10a2a04f28a2c515218d44261c38835217e30dc67050d9960621f45884ff5964a10f42114e1588ae2f726e1c4cf099631aa592c467258a38642234b21964213345924d81899e2d026aec4fd09f633126a0c4cf15e528c62628a3099df0d5c09e81bfa17e06fa621c4c518852b962628ae499c3132c57b4c378a2a36025d7c4ed08a12ca68ba8e5a952b0cc419a8a428f431e841c34a1d898a133c5a848eda17642fc0f4826906de451216bc36105ad20961ac90b525252086285852922961d1488c9181061e19543b4481186b20d5c58c425584aa44bc1808529225a193c32a814b00ce28cc5278a5d06da1d9c376912d0c4e0bdc533829906b6063491a8821104a1f548648811047e077c520834511da23ac9fa8a8d089e43ac54b48c9a776232212ac14b04a922ee2718b290145113e28591810e910956180814500ce287452e83391532095417b8a67175e0da48e4425580ce2a6450e851b14662a5452e82f714ce30dc1338a4102ce22ec54b834725fe1bdc2e38ff5089e3fb435e8255034922ee52e8a331176290261bc06714ba2a6428d8365149e299c8e38a32975f019c54a8a99149e18c451985c720a6412458ad19b0b52476a460c3410faa432440a8d5d011a516216dc6cd05b50b5e85f881f048e04e411982d68ecb11ec68844ad8342031412c43f18e364152170c32b05c20962147c3f1235e35020fac58f0dc5047e08f8ce11871047e364940481d30834074856681bb0d4c9a7406781a6047c0a880dd036a07d40338fe306f24a9c0da900524463b2c37281bb2091047e033876501ba06d40fa811f068a0db40a2828f05ee02c4396912f0a5249343b392bb162a034c00c91d3100e12b4195918b0422003495987468ecb019c1b680dd036a1d9437280670a5244b40fa811f06da051417b80dd036a44bc92688c1162b087c9838b149183037421c844308462304036919c918302c465b8c1911822f7a3b2c1f505ee0374033836d036a44bc92692228dcb16143b241f581ba06d403380d3073607d41494019803e00640684639a1c6370c27b40e981d2008c06841f5a7d2054208fc0dd023e02c40fa81b5060507d608f80d302a2019c1b988cf0a8a0ba40338fe3023e034c06e81b5052a02c4a16844303ea4aec372863912673c3c74481bb1e3107d62f192790ec9047e033836d023e0d1c05880dd036a4bfc17b81f5051e4aec897924c851f) (q (ReplayFast.packedGroup 6 0x43cc8b98029020613743a682c724c612840e28eaf1d3e3a6475d8ec905aa12342548c5c838b151c0e2844101b640e22a3cffb01b63c3a220c1c501b6000c0db8d44838b3c4c7828f011e123c7c16a848d036e2cf20d9c2fd07b2110421e8467002214bc3c1834b038a1a742fd86170e821cec02481b31ad20b220e2c52f00221e0c1ec83db08ce16fc3429273075a14bc0a8813f019e0bd424a871103891256009817b270a07b49a18804838b0bd4966834b014a011c0b282c70e9a13749318389070e20ec4008495054a036c0e28674854b3dec7ce8ffb207e0a9481e44959e0a3c047878f1f1e3a0a9616a84a923f106ce15281b28427184c8b141b3864a0a9c94f405f8792004c2b3401185fe00443b687750366017c109868d0d26192423785290506125422684df09da112c21484ff1bb2126424d86bd0dbe1b5c1e48013248e159c2db876b06a213142a391c9099e31b22a3c4cf19611256294844d09be13b4214844b26ae0f640a185471be614a46ec849b0dae159c35e84ff05ea47d43b58351275a3d6424a91c9188614ce6b98998892b13144ff42138c9214a40d9846f00be113426f84ed0896004410984950d3a12647cd80f8892b16b429985e084271dd43b680110366017c324852908de1134215842909be13b42258dd926ae0f7424a869d26a6188c35a872d0c9214a4237844d09ea112c1ee935709da137c1ec84950d3a10a49a98623244e376435483490bf603e424d82130dae38649a883512776353495d8922892b49cc24c405f836603ac00881b30eea11bc324876d092a2ca434e80c500be030c05585fb25b613fc5a38333257636025a3d2bb1b020e1c41a8837217e432439c8c371a812ca624a8649036611bc062805f018614a4008876d0eea1a4c5a3844709da137c29985e1259216ac1a884b316512d8689e80a696532ca4055849909360f2435e802b09fe4f9c2988b6115ca47246a04b478b5a49cc2f086df093912560d9846f092a108c2e780110c9206cc2378529092a111c299876d09be13b485280c3015637643ba849b0d7a1b5c2b384b50a520bd4389876b06a213fc5a34b619eb204f235ac15d0d6a1b5c974449587b606cc05f80c10a5219242378dd900221cb45b08425077a0efc7be85fb0d1a012424a876d01ca3fd43118561215b45d40144ff58692436c35ac68d0bf60124396815d0d6a4ba418c875d22b53df6324846f01d61a7224ac49509261ee25b0c01103661a143b687750ba6192423780c3015614a46ec8b609eb342fc41a8e031c8b131463b4e0386664d825b0d273093a1b5c35e84ff07b60f6429482f51c061dac18d83511ca2159c5a3d3ad0a2a04f485f8835070e4eea0d9c7750a5e06cc0a84b299fbe1262518c6d722b522ae18c915a80bf017c45545479a2a1262299c4df09da1b7c2c18496858b003c00680d0836715140d986970d221a2c008876d0eea19246ca8cf301964a3c21a846708a614a41628fdf24be4b42162c6491b2a33cc065928f06f214a439680ab024a127417a92db05820b1435e832b24be4f0c6d88229011a14cc26192bb14622d1a0d9c5450c9214a43ba876d002239140d9844709da42947ac80cf1bb20de4092872d22ea2ca47ef8547069243cc17a926900863ff419082c90d7a12d426785338a663df45b08f9f898a31b25b0c33316c13df627e8ca296c32f0c5b0917f0a2232c2299c533194631a45b0cbc32391151e14585470b121a72594c44709be13b424c454785164ca20d9c6491eb2032c06788ab0a5237646ca8379024a1cb42db81b307ce13e437f92db1efa12545b0854716512d8600983c30ace2d84307940296c30a2c34e92bb0bf636041c3883721920ccc39c8b609efb45d4092849d0dbe0b041628de121e6029402392689eb314a41bc92c90bc21b7c9fe4e459c8a0042354c3490d5137861a48de09c8b14a43248dd91b2a0bd472284251fea0efc2b28b289c8b192429485cf1c06111c3ad84ed09be38ce36b849a9c070f6493991f5093900460088dc7899e35762658c9a9367133c26589b2964b0ccc07dd0ad0709004607d864908de004422583d9098a132c65f48b1a6ee458a008c2ff002122ae29490df251e0dcc3b5401181f603ac00841b38e5a4b9c0d94805869243e20d9c7b90b6e39e4719401181f61dd4061801103651ad61a4821102f63912354c72d06e643cc70141b381564422008c0fb036614bc00846398b12371a008c46f0eda143421186490d3a17ec024876d0a521cb421e83d90f7218e43b5830f063610942c4916326fa0044311855d090d06ce07d864908de1db43ba86a921a602fc06080c3015614bc28685291bb21cb407280f50d6a111c27681b30aa6161402391c1005106ce2f092c906a206cc6e146b58b5a229c3dc85e10906154c2c2804700511aa607d876d0c9211bc3ba85cf0ba61aa406180ab0a52111c27690a51bb210748b180130ace1ad437f91ec8d6b0e241c38837229243241ab90d88d530f6421e80fb0182030c055852f0eda143429486490eea1cb407280f50f7218e43b5835103660e2231cc6490a521ad459241b3a29222aa07dc77501f615148b740fb836610c421a876d0d221a2c34b846708a61dd4324914f05fe357472b852f02a2365406780cb251e1cb4286852909ee1ad48718379026602ac6ae86a90692) (ReplayFast.packedGroup 6 0x288e289851514453606456844a819b02cc0664baf89d213cc2264b658a4612d23efd2bb16c919fe2728bae8a571f7c29a42138b76159a0f9c35719f1071653c83e6836706f40db9008827f4d5c6c04087810e06ca050c1f30bf1021e09f80a10d0207141a48673054a18fc322867f0cf214ac0928087002214bc1cf91cf0f063d6410f8bb3114a498c66f91ca827f028434081c50ce6191433f8679010e00442978425073e1e0c109813e96cb2d945a784bf16a12d9626484c316c9230e2e983c688a3159c0f6935081430714008852f1ef605140e2852f00221e0c30b80870a560d2405084510896137c34b8d15058e089c18d927e875f3fbc62940a1838a14bc00887830c2e028404383af0d2e13fc1a4927f0636395c11543af838a14ac29780110f06021c226861709be345405082c70daa1b6c1d7834909fe49fc18d8ffd27b6491c6e19263163e0e1c66f88c28143021c29581c5002214bc2339357089a137c2798429085605141a4852b024a1e0c30b821f0d6a02847be41c5810e14ac0e28ddd002214bc7ab4ddda7a21b743458673089a125627684df0935084e233852b0f064f4436e850b0ce61134276849a838b021c0e282130d161a3424a42138ce614ac345844d08520ebc3429357084a1624311873b0425360621282138696084c7d980131bba4d126bcc33322fd34561a5874c964f3ce44654a01940214d2590c333153b0e1485588369517144c9724487a40a4c5a10fc34b043d07161cf8cf31c3e0bfc2978087073e00443c181c50c7e191433f8679090e12560528efb14ed121e1cf852f239e0d2c295812524fe108c212831908760f6468a82c90e7a1b545d984f7004a121a0e2c39f05fe071210fcbb30e990716679808700222a2c22984670d2214bc3c184ff0a5607143e792cd08a213b42598dc3168e2c7a0e2c0a509fe087c16392bb164207146e1833d086f144c1ac917e843f0d2c295874d09be1144158927f06320b2468a9263086e087c03e80d509292a2e29780110f060d2c8e780870a560494226844b0d3a137c21485ad0e9a2ecc8ff83d9164d12567578e9f1d323aec0ab80552531021e04381b38a5e35e2043c1450a5e00440d986731c460e7c04342a582ba386209fc3ab06923ecc11391c306361252043c52f02a204fc0928087069206cc22286810c7e1914221867f0cf219cc008852f0f06473c879842305fe0bd45d988051f6608e4297878306921114221874d09ba12d47bb8a8b19be0a92043c1b30ce60044297808727a22a72043c52f073e021c0a84563a5760b0c6fc82579a1e06ec6e44087827e04941cf81b3010e1a0432284430cfe19e431380110a5e1e0c8e7834b0ac60b0c6ff84ff04ae1c3c0ed84b908464aec6c08b1f18860d641fa4ff589d213cc2234b9386822e4a7bec15d02c23ff27bdcf591eaf05143c141b38a5e06cc6bc4b3386ca2cca6bcc39f02a128c61538a308b7b0f6c2de4563824a35e20d9c1b3002214bc1cf8f570ac61e0c7acc61727a13d5e1cf868b1c474f443c14563827e0e7c067852b024a06cc008852f1bb20bfc17a91750f06473c14581ab069650e49e886dd21e61a1424e8e5b077e345496842c189fe1efa104c3b10ac615647ab41b3873e06ca0e2c4cf16b106ce29781510a5e071400887831c460494295813f0d2e37648e78209069243cc27f81b30156370c1c3883b107a1f0441982c119be037c29a808d0a263ff458f83211ad20b2472d86db078a011a160c2c11516498c8eb4e238a5e388c0a84f578e1e12f2711ce230a5e473c0e28349024a04fc87984ff0a5600443c186170366370c1c38837107a1f5441985350a262c7c6b493551cb605ec789c229011a38aa711c52f038a00443c186170366114c34e82bf05fe47a42f085ad0972337c5454e1982c2089a707c33525d937ce2fd80489ad3120c8e04d4186aa33e2054c0a9023919d62678b94886f3c6438f8f1c838b0bfc0e242c1a4c64b0c54541c58366071421a868b086e114c008852f0cea1cac1a58779229e13fc0a880cf027e370c17a8387107a20cc29a8513163e12d425c84dd09021c3c3a6855505824e7233ac52f1a8107166b487790a5e07146b481b30ef202ac0088dc309fe02941c3883d106629dc66f8df30cea3c5a6f9ccdf0f4214d40368513194935a629780111a830bf43c14cdf88ae3572621d287169930de88a869c968f0e1c461c51311852cf62c183ca96530d648e441b385fe06ca2e9c04528050d0e26284cb160506ce23381b308460d0c23381b30ba6458c20e4b27898a132c4f74b1f898a132c66f43438366119c211834302f60d2429780110366119c2a386930d0a173c11381ed163d0d0e0d98467084614bc00881b308ce151c34285cf0ba60d0c0f88b1f8d6a2a761cf87828687004c00a8547058a04942958447214a159c15386b50f060d0c1b5939a8d6b004c00a86a986964d0c3a6454789b648d2220cb1f16562c9c94d8a9c838b388c14541b383661a4c34683db00c20eb423380110a5e0e840a88783239e049409f80cf018e0d2c879828b041207147ab917303da4d0c16441c5869643cc212834b0086500c11681ed268506ce17e81b308ce00442978783038a1a743098e0e838b14bc0088783239e0f6423383e90d0a49cc17a871100c246fc07a834b075a14bc0a8813f018e)))) (q (q (ReplayFast.packedGroup 6 0x19f44ef4b4fa14e398470b8585169d37761e784f31bb9398616f91491c4a39a468981bb1b99397606b845e84331cc4395858b0431360e11c8448969f35d46f648858c3619c47fa42df802e0f3c7be90a7083a2d3200bd0091b0642b427784e1092e360c4428017079e3df485382df169e122c6974d83802e360a5a7c421169d221600b88851b073df48048e5d0e36360c7304885879e1cbc274872d09de1c7c38e90091a5e3a0c0dd88851bc540262c790f89cff122c64d4e698e5e1cb42dc82e90e1d360e70b8d83061a210c8c88e690b72455c6eb4e698e5e1cb4386870f09460ba462e8dd69c4338842e6477f8e561cb43bf424d8e621cb4126937a9c4334dc0dd8de89b0f395430e8df881730e843c240178b0a005c05c90f90e36381205cc585002e1cc439784e90e5a057470485ab0e1a4d542b340178b0a429c30e86950bba16ac87c80b91cd61c6c00b40b98b0a43e4804861d214e1a548cd85dd0b56361c2ca8135074a179c05c8e211b9a38942b9815722ca1a9c96040b98b0a1a5485385dd0b2a39a405c8d209cd31cac396877f1d09361e7be8e1d1cd239fc2ba916510a2445c01e8d8696ab2d645aa8631165940262c290a7201244c469785dd0b561c6c69951318b0a43e6397872b272e1b827bec3e921f23f7c7be43fda342346c1fe8e2ca1f344c487c910907d210447ef8e16a2931c640fa8e20a27b179c330860aa26343e41f48fdf1a2543e620290f9221305742c2880ea1f3101c68f50e380664632109c7310e5e0eb410950df8e5e1cb42dc870ca1b71cbc39693a6a1b3102c68d50ad8e3e3882855ce390e3238ea853c1d3214e07d438f8e0483eb1cbc39582c703e9429e0eb81d31bf1086610c8622a0ef1bd4743503da14e3172804c6911a6d203e398872f075a203a7fec041042e039e07391d08c3b1a3c30e4073805a036c039461d8e621cac10c861c9efb3df468983fb1c213df61f684071a2d3dee2058df49eef38043328df48eff14f43bf4f57950a181c5434f438cc6179c0ff860a85af0d5c197829906fe0b5c41a43f58c620fd274cc45b0166386272bc3570a2a45fa711c33f0c0e03b270cc51509fa157a443c7d52192221c7f34dfb806615d41dc4dd9858e4f7a68ac4db24bd34266848d151db936be77b83fb20ed364e6c983fb081a41ba6c9cee707e63b7268ac40720b934261f683fb1da92016402889498bb169c8d94bcd8b3e22025e0d19107ad2ece19a9130964f144c59392e497273aec1f68ebc963f145429a8f431a0127c627684df092d26ee28e925e936f139429f48b1950a115c6504805a2a20eea3efc51314011b6e22a845b14e91ad628390ca8ca70d240b98dd08c8b0d241908d928c7f4d4c30d87311b5d174619a860725ae33e22b1c5d10d39121e1978824888b0d949494441867204ba0e2c1c50895060e0d78486830306040c1800d0a9649aa1c4c28126d50b7e02882de86f70ccc36d420b8076082a0f8c65303e10d7e19380490bf60c5411542c3866e342210fc51b2675082619b92fc80ef0e8c03b40ed89fa03b20d5c3bf2159030e1af8bc0817f0d641aa83531799021e19e8130810b021c23780110a5e021433986790c9a191431f868105fa0bd43c191cf06964f4416182a50712030c06080bf088611141bd8423270a0c9c5d9821f118613742208209035511061908441041e2012220c56325150e2629782fd0f060d2c15293d1239e0bd407c814306f64e14193820f100a2ecc9a185231bf606aa161c0850ce614bc00882fd0f0618fc3228679010e11bc16180ab0186110c22282fd27a2108c17a8e231366082435484dd16c90b0e042867300221934340863f0c8a19e4043846f01f2050c29782fd0f06499417a837b0d6a4f441a582ff2596473c31380a70042008c09486a9058637fc26e84db238a12dc28892bb08822c7c1a1838906ca1d5c19890b48e83144c28a8aae8d6b0d2c00a801300861ad4020934309c6164c9e441c9839222c421246db867a2e4a0d5c1ab137612fc4db456382f6011a0d5c4c3099227c209fc495088d0216043846f00223864042868d04ee0bd42978783239e4f441a580eb0286112c7ee837b075a345436d86d5027e148c53c924709ea43ca09fc51107122c7c1a18387106a42fc85d90a925ca12a42658fef18b9021617a8e19010e050c008852f0f06158c1bd834b239e11bc17f813f0a464cb46b492ab1bb20f8c1ec8085017e039421e80f521e600a40d5869d24e617842c2804683571d049299344810b4aac1f185231bb24cb41a58fdd251a03e453c84b709ea10a438790f3043e37fc96e8084827f38640438143002206ac09f80ab1c4504fe17f81ab010e14bc0088e190f06158c0a1846f0562112c7ee8fe1027e1a149398d15058e1f7c711c389163e0d0c50ec1bf27211f7e2888389163e0d0c1b28387106a42fc85d813b25ca1d5c02984a917ce02d411d8f791fee3ee40aa9298827f021c29780111c321e0c0d5856308de112c7f083ad01f20bfc34e873b109e04fc3ef456388de031417f930a8357021c29780111c321e0c1a5846f27a21b747ac850b093a17ec342860d25e6126c24a804909ca11ec23f928d25e2030405f8db122c20b2417f82f5063245cc0d583bf0ac6287270fcebf036e3fea70cc14b010d144628985150a222c4a6eec4e90891) (ReplayFast.packedGroup 6 0x3b62248c51506ba14aa20dc41b075a0eac248449f85961c3a248c4911d9a0fcc767449187fe0fb476b441b880e106a22ec2ff0dc511260ac815b1025009e0598f5e80470d8474c401d84d64aba00ac027003a005401193b28763112426d83ad0762131425a89ce88930eac1d884cb0932271a20fc3ad0756107220dc3ad075610341fd9058877712441dd42e585ca3d2a1f5c5ef0be6097a1dbc54b121501be06a806e861b15c42e64257867e181c27e87388473161c39d91e2843308645b685c516a508662e385cb1969085e01f83b8838b16dc43a4199816228ca0c2c4a71b39005e8538185002e0b1c9524185802e164427084ef093639c2073c34110064e3a05ccdf1094a382203cc4b50e21015e1ed8422802f429c02b8453002e01e496680630472005c8848df902ba005c03c82130b1e429c2508e0505d21c647044079817237b402b80e71efa01e400b9109017237e433390e3222e222c10b40b981ce005c884807900ae3df40c28e17006615d48c9884710b60664395872d08ba117c297865f017239920ccc017221201e402b80d901b635ac7fe8d4e830b01e40cc8dcd0376005c884805708a63df485381848333015c073866700f23df4871911711163544804871f1bc5039e00b910900ae114c2128017221201e402b84531efa429c2798b4d01ce086472a81bb1bb64b342dd8063116e092c0e240e7802e442403c815d1bf237f40dd858b0426372200bc01701ce095c71a40e7802e38440738e310ade015c2298079083e0e8c7be90a709e613a439590e3194626ac5a688430376373c8048d831c7238dc2f385972769039e03c80171c2200cc02b84531efa1cc4397815d0b0a039c71a85752326211c449819903ee0b7c71b85a90ace10744d842df8cc61f220ccc0171c22039c71a807900663df42ba9193108616141d190a70e621cbc0ae8eb1255a00542b38199058e38e2073c017221222143428e3e80f3039c00b807881cf005c0738d1684af08646f840e781ce349410c8d0e847322dc0fac24b175d039e07383ad0e621cbc0ae8d1f1a5616cc2b3858f0e3e34ba0c2c4251699039e02b8f7d214e179c3318d1f1a2615ac2cb8d0f01ce33dc9098843108e224c42d8609030a33ec0fa8d0b04964b320facd130746055c44086bf201234ba0c2c6631cb9039e02b862708a63ff45d74079a212345a02bc0e700ae01e400b8f7d214e06147088e31074615d42c290091afa38e41868843033238fc34885dc833316542d485ab0b5e38dc71d8dcf0bce1a9c0ab8880830b061402b910901ce399434b877e830b44246fc80e781ce005c804871f1c71039e0738057201210cc38f8e7a81cf015c0c2859700f219842f38f7d0332222c44491170fea225c80481f501ce344c697830d19fd07d6853878f2599039e80491171efa039c69f8dcd1bc60c346bb40e780f2165c2f380e702ae06ec027819d0596445c03c856b1efa1c740fa90db1c4a3a0c1d18dfb0d8249da10bcd511b9106660fa80791efa1c7438f8d2f1d0635447348de2830b01e4330856b002e3df47088d17030a445c4458d511b9e39a40fa90aa830b3df485383b71a8e376471c830d1af9039e21a8d5e80f3005c03c8e350c3a37c203cd1091b0e01e430e871f201239aa03ccdfd110a1a2c7064057802e38b48848e4320121c7c7254017802e015c03c8d4b1bea0f3c27984e901cd01e600b82df030a015c03c8e43079e066411c82171c8e16641d28f7d0ade0edc8a88e4b09c21cac2778d7f093e12445ce89c1198a180435f8858847308646fa421783ee061400b805700f2390c2b78f7d1c8e08e472485e70cc2085c6a58ef1076d085e02b8017042e37d211cc057002e01e472182df079e429c27984e9047106662b78f7d214e13cc274858f1bea08646ba8e471a960edc4238893033207dc89e8e490473360c6e981bb1a3506668538d3080f3005c1e78ff500ae005c1e780790cf2393a03cc7310b5213cc274872d0cba11241288df480af005c1e790a70e6213cc39784e90e5a05744ef80570b0a16a42b38015255a01e432e844904720944067831f0e5a27ac85e890680f319f433c8e0c80af277c0c2801700ae06646fc88851caa15d47be824d1bae37747fe80791a9d066602b8017079e3df40cc841b194106664ef80570332093444282df0cce376c0dd8d248333005c4cd89de80af277c00b90a700ae095c42782191a9e06641f58d3a84af277c12b86811bf2277c12b8681002e266e1e784f309d211241f5d0a7047237244cd82de84af015c4ef82df002e0f3c85384f309d21a8c6c1825703320fac7fe8d43037633da1f5cd5f037633ea0ccc3cf09e613a40cc4257879e13cc2748d4f01cf010410b80e70891015e32f89df030a0b7c00b83cf1efa429c27984e907d6015c6c182571caa375c2ba807980f20eda12bc4e909e6429c1e7801713be360c0c29213222e222c0c2856f0b323df471040578cbe015c85386811bf2358c11c8256933706ec68743eb93be19cc10c8e0c80af015c06b83ea910b1cc4395899a830b005c1e787310e56398470b8585030a221470d41859cc2385c00b8e13079e1cc427984e90e5a061432f86631c3a37b42d4865d04a211220c2c18513bf0f3c00b8ff4830b17ec7308e170b0a429c39883290e5e0c5c0ae85a90ace00540c28b4f0456)) (q (ReplayFast.packedGroup 6 0xc7e00b81bb037a368210ec1b10426061401e805f02de02e400b872b0e5a08747008dbb1bbe0e742cd804f033a1fd43c088890cbe0c3210ec1b10426061401e80170e561cb42cb831f009e067410e87f51b4a000c444839d0cca35443c0868d1b6d0c7e10981b1030a05bc6e9826d009a3642136c0171b4200c42cb866524060c3210ec597033a1fd4444872b0e5a0c3432f8665043a37d20d8c213030a00f402f816f0172005c68d8d0b1a56341c3328571037206c468b826d00b2340a136c0171a0e06e42cd830d11121fd40ce82cb21b634cc9068d02849b1a34310421380be347c02f8df9007a0e74395872d0f02017c6fc8e43007a05bc05c8e59002e36cc6eb81b7030a00c41278d6b073a03ac3468e55042609f40528d4f01b607fc51e42138e561cb45a08b5716b228ac70780db1c5e20da0c2c05f030907d63748836817307d46fc8df5081607d46fc80171b4a37240dc872f042637c4126903d09463a9c05c424d83ea37e4397872d0596228438e8e088427005c6d28dc90372166c39883290e5e0c7c39684430b6609646b1865d00aa197c18688890e3a1fd4704849f033907d6395872d073a1a043c041cd802e15c42b68dbc830b0614721840d1a3d061620890d882df017c01e816f030a1a0412641859bf21c747348e0882df017c0b781851eee37e20b7c05f02de06160e68ff482df3fd400b8da502aa38046fc85970ae206140af872b042607d40da830d1a1e222c8a6826d006205bc6f6858d0b1238146fe869d0bce32ec4de942e84db005c6d28571007e44120fac063115a13a427787c7096d07360e681f4830b06140e681f507fa390c68f83f71c6107d60fa92cc830b3dec6fc405f802a00f4398872f00be057c2d781d11cd2159c2f1892123fe15a42c186790d26005c6d28e011bfa37b47028e0902aa00fc2f383a30b3a1a9c42c9151077635ea02fc03d0e620ca418f872b0e5a017c1368185092d09b62d684430cf219743c085e304da096224bc5ad09c213bc27992730bc647fc24b86931bea37b470283ff1cfd13ce0ec81b5002e37246fa8da51c02343c2d0840d0062093c6b18061114e005c6d28031009e13a427784b71a960b2c99380748337005c6e48da5036e343a02fc03d0e561cb40cd867900bd066e01e84e909e6111c0c2c6910efd017e1cf8780807b017c71f819b1b16005c6e281851c5215f41f6803d1086464469b80171b8a06dc8b28de91cd23a1a0c2c01500be38fc0c28e65033606d42c191e91d0e005c6e287310e5e13a427784b3094a1b444dc85670b5e35dc6f4419b83361b4602f8e3f07f634da10bcbc10fd5066e0c28e650e5a1fec251819b1bd2074486f907716b1066e0c28e65189a00540c28e6503363a042d487fb0946017c71f80171b8a1cc4397872b0e5a246c5ab8b5923fe159c74285690b0638a410b87f722ee0b2c37e87171d0d066e0c28e6500be38fc3138b511c1a1b440cd4b51830a313473247fb80be1fec5a846d1846213cc274872d16aa1a542234217807e445c8a682170da205ba5a8c1851cca2d44626c1d91c1906160c2871d1d0d061600b8dc5189a017c71f83f90e5a39a46f48d5f0e220b2c0c2903c9abf017c3fdc4e909de12d202fc0171b8a017c3fd8e65189b06f469b47fb80be06d46af8e870b5a47fc38d8e84864b03cc052405f9abe3a1c274831f064a13bc02f8e291b3a12dc25488ad1bd20bbc16a8c4d080e34da02fcd5f00be16ec2d68e871cca37a46ce84a905aa1fec6c5405f9abe3a1c02f871d1cc9017e00a87310e5e017a6afc72f0e5a16dc6ce8d5f1cca39a46a5870d1bd2128c02c8d751afa0be49394d7d8596005c6e28e290afa01dc6c54d77836e34da6bac0151abe39942db87310e5e34dc2038e2900bf160c02f4d5f9a6e367400b8dc5006206f4026841100ea1e9c3fa8e6921b637a4165942a9a971cbc39692a081f70d5c19984ff01f5150e1f18542876b00542c583b4954f31e466a8c251543121c66443b195420b6c55343ab9b6a4fd200ac3ab076200526a3c83526c1097e0f4826904bd350e28587889a7f14843b14d3b86664bb2698c5130af534be22d8d1386c60fd2684cf5d27f2414a67fc36904ce43fa67dc771225933de8d881b7037a40425b6d43f22852d3e062825c969b07fc81c42e59dce06dc805425384a60b924e3c329138d27ae70f800293bf059c78449cf8156023407c49c7802e089a200c401265d1546133855093630cbc8608d72916313fc1998e568db71b6c458499b802247f2485c76d246d241e0dc8f6891270d3430b8746910b0d3490d484f8a16211e3bc8617262119ae30b866a9007435c9b047c98c921a7a3c7c6c723911ce63c380668e330a6437d83088d83149c25a46838a16126220fc6831fc50eae1d58465083d1a2e28485210ede14fa30ec26722190eae1d589b08be703dc07980f48adf147425a4559a05a3f140ff8f148aa30da48cf441b8a120eb628e853e8757106c1d583ad0ade163c2f9855107560eb42b785590b1d17ce3488d088b1f0fec208840720b515be20d858f0be61a442b745f387560eb468445958a4a13da2b7c3ad075615bc2c8c3ed07f23b422acc55907d2176a2c7c5510ab20fa41d6858f07da10142ed8ed88b1f0eac75d83e90aa215641d583ad1d9a0fe476881d90bbd15be766852b880a) (q (ReplayFast.packedGroup 6 0x133c4c54d498ab6057c2b2815d0bb24d743c3875b097123e601888de83f707ec474c0310286237a46ac37102be058c6a441fb9ba600c417c82ff059a07ec46a82cd1b9a0e5c0a88dd711f225ac4ac85152242046447489638996258a6ebc2cd1bae26041c188370faa4fd426288e912f5375e14c8dd7121e0b6c484850b093611ec486c4c51219375e14c871905b623a44f989278a2a13fc1c18b25106a20f404690bf106604f429a80ab08a603e2474c50b093611ec4e548d5829a235446b88d305321c6416d88e90d6a2392166c35706a623ea0fdcdcd070620dc86481fb124e43ac4a041fb93c21c941c1883721921f540af815d01ce205487581fb03fe25644098fb9059a3e3a6e9c031072e23640a18d1591fa057c009815d05f20bfc4bb81db12b60a6438c82db1332264c23d849d09361ef468a4dcd865e0cc44934d758026006c0128021276500c617f80309a9702540964cf589fa47224bec72d06f243ca018c2f901a635d41cb80311256256c4bb829905b6264c49c8151133a4cfc3e987dd217622fc7f790eb13522694296854528724eea49cc97712b6156c2a98565028e141c47e87191332147423d86b524be485424c86e30e1e352c345403182be057417c81db036a373406980130042027c2df8939094600c44948981012a3c847448f011e0a14f492b840d1e2d00c61c3883710721f543ce897d19ea11ec018893b0a3a1ad425b86bd0dda1c82018c15f02ba02547448f091e1e3c04782803105aa03f40b8872099eb154c2b2815d0dce24d44b18095281925f69fa8cf5124d24e606980130042027c2ad85650e2624e44be4dcf828e24224bec92912fa025478f84a91e0924e60af8387106a42fc6e78939012a3c3c78f82d51e09373e6b98d4f13a537364978dc9870e371641b87d5267d0fc61f890569b8314943874dbd9136250a6ddc46b0d1536de1bb815f02c24dc26dad3d71a7503b619f860708aa03b26d9cf4f1eb60b5479e4397871a0e5a6d5c9730d9a27da6d0c6c911f136463648960872f0e5c1cf8e0c9b17057c0ae8df91b4a06e46e44d87925e278430389da9b07261430389829afb3c740ff8fce872f0e5c6be4d7f82be05747878e89036e3c226bec16102c60cac0a58d749af735ec4b786cd13e935ee36486c712c535de7e79001036e3b1a6bac0130036008404f80f49ad705840b18345054a37cc195496d92da1b245044d6392d61b24502436b86d60d1c8794d5f8ac2154c0b0815d27b6186c11647658a3a1d926aac35306aa25126a8c1471229353e0a389029a97154c009841307911ebe28f87ae9a7b0d5c1ac89149a6f10cc25c4d3382be057495d4d2b829e263a299c53312ed347e3ea88371c05346e0a388f88cd709ac33549178e12212a2fcc095122d139e3068d1b0ed2136c2739119062617e268dc30f0636446426f85f89a2f0e2c7cb4d0f8e0a26f2685c64b0ed5341e36e90ca9a073d5c51e4cff894233fa62ec5911d9931361ab938d01992f8e1ab833321692f362c0911c9783084c3b34b59890612da5abc7050dfe07825aad29316a342cc69d4b418a2a03321dac33525b1097e0f4825f04d2096487883b5044928ae19992291a7526f629287629373142448dc465241122be86490e10e6d2236232868a91171dbc1a5874890e71484284876704261da2410c6550c9e078201ec4030079080601881b7009e08040ce47fb80ce23aa3e3cf3f23d91dfe6f791228e9700cc201804f26b51c8e6da9332842716c488c85ef04251c5e2f785b303c101be025802d00dd1c0619a93608dfb4d6445788148da314a4214864f08991aa634885e285471c4c151870c835716343a64015802a06aa32cc0151bc1114600a84508ca30054354444f802a113a320c0151041166e00a8e528ae30054a2b456d802a4b7a2b3c0150cb113ce00a865089d300549b944e1802a491a24fc0151aa9125e00a926887fb00549ba40c9802a03221ddc0151cb50e2e00a870086530054974431f802a1902186c01526890b4e00a9342859f005496e426d802a4afa126c0152371087600a9180842700543a541e1802a159a014c015005107361d28bcc8363075c9ec416f81b6117a054c04d01fa02a40b7418584ee09720b7c031247d02e62808b2880f313a439684ef21b601e2039c62523c2126202fccbd183e22d4656403d9a7a46ac0394007800e00f41cf853d239d001e01e80170e5a084c00385710ad607346d2838b1b6d001e0d8803d02de017c05c818504260c7c10e8007009e0b2c00b81e1049a22244469191240209b49078dc084db013c00b872d21b61c442518c5d241e36aa126c59b0e561cb42e6865f0f020e747bb41e1842600f40b7805f017206140d8831f043a001c2cd80170e561cb40f0888b0b9a197c37b878116b20e740ed41e184da0934109803d02de017c05c818503620c7c10e80070b36055c0f0927684db05bc0c2821303620c7c10e872d0dee26fa126c16f042606c418f86f1043907968cb838083c300f40b7805f0172061410981b1063e087400382cf05a6005c391872b0e5a1bdc65e8b5903b60e746398335070220d40f08b9b04ca2f8c0f2824683c30784123400785960c7c00b872b1b42374c6ef8dc902aa15c4018866504da165c186800700a2222c6e7914d21b621cc6f281f70de249dc2f3824d1bb5) (ReplayFast.packedGroup 6 0x258e3b88bc119f521ce3b788728f8f0d343e349538e564392489c33302ba0e0c41b88c111ea249c489492986ee0caa3dbc92926c100de01b87b7231d24d696284ed23d924562be874a921f156c2a985dc91df35ac1cb48bb85324fda3e3c617054919ae19983570a2a22c41c280d7218514ce48a8533128d1506199810b15390e461a6866a834b254c4e94031834a034c3958031069a0e4487993631ad60e8413c88ba8723034c2a0839127b624d22a0c35111de00c41a6816102ba1f1c1ba837112c625ac487896d045a17ec4ed89e7129a144c2a0496b80620d34069816102ba25aa4b6c0d327b525ae30b93db0459258e0d2898111de281c058896b05322674197895106fe50a441a48ef80620d3439588ef06da1dc418090f3117722ec48e48ef80620d3447c87c68063034c0098021013e00c2347c15f02ba488a1b5c513222109c64b589f3140e0836281810b145500c6069872b0ac2154c018827107420d1c1b5839121e6138c988861f0d1e09d41068d6684e31f1c138837911de1db48fe48ef8f8e034c0188cf305211f1e0d2914684e323bc3e380310e5604944a9827106ea243c879832d131e279c27f843692a724bc4c7894d09fe42c2477c031034a034c0a880d319e60a2a3e3c1a51ae91c8e23d9334806300c44778d7f123917e61ec87c68a670d8447e41a5834a34aa22ec5090f5d069622e81a501a64f6c95c85f90a6609c40a380d3041a23bc3918efe8a6711740d280d327b64ae42fc837d051625f41c3883502be05840a385330606279c1b792d3120517e60af815d0062488c2fc8f208a670d2c299491186b20d544ab45338a124464347920888bb034c0a38533069a06949ed816102ba0894488891d04ca117410685090e921cac2a985650666240c4a6872313b6147c626924b1ae214644f389cb0d160bfc87486e6922314cc1a6816102ba034c9ed822d0bf608941be81470e56058c0da80a305260cac1a8837712c6279a299c0d306fa06949ed855b0aa6057c0ae8533052207ec79085dd257617e2299c147034a44bc4f381a5225e25b20d2c1470a6e14f43b7877b0eee034c2ad8565122226a447e8365122a254c6809211119602ac3f381a50e1e14cc90a923313260f64266898a834b1cac2a9815f02c2058c0ae836f05de09640d282f924ba24641a68ba90655254e0af81630dda1bdc4b7897692231ddc0a3876f1a7a25ec4888a0b0666146c626896312a525ee3b7897b13ce353c94a894c92f71dbc4f3876f028e25b669e896386660e1441a90bb12c61bb485d815f02c225b44bd92d306de25e24bdc15f02c623ec4b7c36f05dd25b637b89639a02240a4a0d0b3243d24f64bb835b128d24d60b0815d068e08941cb436b824a1cac1b543f588b60fd248ac94711b2268c47e924b135123de47b88df121f116c4ed48f791be25343f2cb4101661f921c9c30f02c20574927827b072623dc1b98909829a1e1a47bc5610aa6186c39d89ff060523d60a48a0491e3057c1a283a1072237a46f390f28e1b1c341774899829222644b1896a913305244788899140923c66bd84cb066627d440193a912120d641a989f712f6131446a89ee91cb4bac6ca4899916a27ca183c6bd0d690b36987853e8293052418382f5059a226435a86bd06664ea44f0489982920c1c17a82cd0666154c2b286e111ca27d42828383106e43244ff8935215e2262472c5530aca1b840a4830705ea0b3428189ff11ca250485788f091cb052418382f5059a46ba44cc14d11c90b360a382cc860f154c2b286e30d6a35ec199830713ea4ea41ab8dce860f0ccc47a896f27ea0b6c3ea8307113123d619993a9116a0d5c68d48ef812a24ba0a4c9e1121e05243b9855b0aca456498e91fc8e47253448180b311bd11761ab8355028e23da0a4c915029211741ab8d610c0e051c47a445d8a0a17444974149922a141419989fd127a1c8c477814912220d5c28c91212752039c08c896d05ea117248ac505066605840ae891527522c94073808d0bf608b41a48d90922b14141998357028e0b341c388372192245439b4a03a4f221b24ffc16302ba482a4fdc0951afd23c60a688f092cf0d4c9e68d6c921f27ec487835912ce2d544ff4967921e0d64199894327521b2417a896692870d645aa4915828e0bd46d0490f941a14140b0815d122a250c50187d5219220549c78861011a17ec487897294070ccc41b93611aa1245628283330e4623cc501883726c2052448a4a038a0a432443082f512e527ee199816302ba27ec5068a03130e0d4c1c393a9106a20dc35e86c9217e1f544b98d73122a0b241a489431ada052447949fb86b234ec41a90bb2526272a472c8f1211e23924bec521264124a641a90bf2176374a487c3490459243619a8d8d0e6d200e27e833510062182474c7a31c1d11766c1892883f707ec2a9856511d2117247cc12512f923a617c8dcd1a9223a447c82ff059a05344fd890d121d27ee6ec89fb1bae26026ecc333124d375e38c84c512d537366e681fa9ba74e449e293089b9b154c0af80130aca057417c82ff0dce076c285847b09321ef46e0c55b0aca497c6e084b89a9323a447c81fb072e154c0af80130aca057447e82f905fe05344bb895b0dce076c38c850b133211ec24c8d491b9a14943de925e9b9b25dc2ad8565260626a26a4c99d1a92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x256440189850062376446b41539aaa24f2074c011113500f6754803d201a06dc774403d837a06e475a403786961b9a012c31d09d61da200dc0e90ac2154c00d8025032a03dc07880eb04360a1413d826f02a6187c07480d302be057401b89db131e24bc4a6833106aa0e1441a880d0392405401e8ff08393077c3028663047e07240ff8ead0e963f5a0e4cf0d1d222454791403d9eda3bcc799906900aa00f20a9c0130aa60f240ca9163140a006c074821b04f6054c2b0861f04de0a1407580f713b6263c4e9892f129a0d541988385039220d44f090bb0a1634c488c874513ce0c3c18a85290ed213148b889cb087648ca01bcf2900063d94831908500fa15f40ff803685cb4cbc200907f08123b9a10dc025123906561d08194839323cc2e84195832a07244c7814913a507260ca801b0a5e1e220cac0e901d603a40e4876f0036156c2b280f713a6050c4ed8903131e22c422a84c5099626b44e589c30bf20f645aa81948393006c1728786804b03a407581b50036009407483a103920a3410d890883930094074801b074207240b081630726254c3c482e5829a03a20e4c1b502be05744878ba882a7154c2b0861f0e56361c73b40258aa6006c0da855b02ba057c2ee81a48037006c32c85eb01d211bc13b815f002605740d2867d089614cc3de82e506e9006e074828900361ddc0a9401b81d21a3423785eb0d023f74349815d0cb2057c5d4928d175e1fec1448283050e004c00d80250042274c1fa80850eda0c0c448873f093607244d948918aa605842b291df0e9a1b9c9ff93bb070e20d485d8903139611144f343f593a61e0c008834f07320c0a1bac15f02ba3d347e0823b12990b96074815d02be069433e853306ea03c4141827701a60b9444c889107ea249244cc1b7081a405468590068ff7050c074465981d20a1c48e45eb81d603a2299c15f02ba405c7f981b71de90fd674881ff1de50dd60af815d0d1a1a240d2ccf723623f040dd8fec81d303a40d28275131e0fd407481a50a660cd432683751a7a0e1441a815f02c2240c4f392d306de25e485d901286eb057c0b0837525f10fd60d280e904ea25f41fa45339aa227821fac151019e086e0af816106ee4c020d2c1a519e603a20d2c1a50a5e086a13cc52f06fa3a820d2c0e9034a0e8475081a5074235440a941a58ff6354413c41538292263a074c0e902a619642f580e91aa206944bb8987130a25144c19167029220d44c090bb1a61069632c80e90a6635443c287fb034a0a4c1c38835106e42ec86488991fde1e143fd84fd05fe21844b941a581d219644d481a5134623644a3836309fa0fd244cc955141a34c450445339aa203a432c8149028e14ca32ccd510cb209e60a48d2a834b17ac0d28d51134a25544c2827911e2063449146598736069410d88f9069203a414985eb1aa2156c2b281d925f61e242a288cf088610e43898dc10846364c44c898a82a706946a881528bd703a41cd82f905250e66396837321e5054e1cc8d5e81d3054c39681a504fa0a042ad85530aca058c074812506f2196418181a5050217ac0a980e911aa26640a384c5133903a60d2827d050217ac48c894711b2054c2b0855b0aa615940ae80e911fa02cc468818d12ee0dcc0a8851f0ee61da47a6867d120d2346140815f1ea21dcc0a8489182be05748d88eb91d2e19f411d8ef48bd7054c0d282811aa205240a888f9069227841c38837219236447f3415393ce06940a98281131d054e6a889e11aa20524707883721921f5441a90bb066a069448887270cbe07dc9ac8fe7271e1af42b989ff12c21b1415b82470bd6182c448815313a623445458b890b3a2202479c4fd13a5237e28384710a7d06961cd81a51aa20a442b285530ac2156c07480130042054404f814911fa23644d2892b128e02cc6b680951dfe1f4c3b990bf16ee26a20d2c1a5028a263a0d2cd5106fa4c9414888df034a23d449d8951113623ca4a8cd5111ea237c27f932506fa0a440d2893b216236f247ac8df034a0df41488d51264a255444d891111ea255a49dc35513c223d61c2883521762a2c41b90c90e364bfa46fcd51029223d447589511f1624ea0d2c52f11be0e840d24d718d9247226b5c45b1c45359e84184449ac343347f74d0d8a3a34326a8c03111bd353e0bb93889a934b2c98b87629a7303f4029878a9a37014c03e91b483970aa4989406380c6072a685cd390cc646220b8c0fd02e10f462d483d099f709ac87845798a42141c2f085dd08e215e2163c2c7256520a6019840710511fbe2bb816d0fde3d0a5e0c127059e0d7a5c4c3590a26511212fc36f03d209640d3872b069a097c1678127280d097e1a6872b06de07a41af916904bd2d66055923296ab1494a2a4b4d865e4402505cb4d1e2d08d619782348adb0dbc2b6430b86b60c2a2c8c3fb0b21281e0558efa895b0dbc25641cb802e072a1d6c50707592816283891a89cf1db427349fd8a4e2d624fbc3771a1527d628390a0938f16048f14317862e271a3adc0171b49081619b8204832b1d6c387415782ae06524f9c72b17110b861b782e093df148ca1c456da77a15b2270c52309c1267e1ad91c6918744544614451893e114215fc57f057d12b613784ac81bb0cbc06e457186e615c24bdc34d133d0ff61b983fc92df14945ab876692db14944b5c34706da) (ReplayFast.packedGroup 6 0x1ef699e8a788ca30f643ab87550c4e1bb4328473f8996265238ac3e516c90e8e1d483a720ce0d941d1470d8c86343a2b0c76d1fc9156e3b3876b0c921e222a9c37922a50e2e285838a8a6714a41c5450f831a0b72279c76f225d009e0a789910a66009c4d74307a1920c1c7f34027804e1cfa236c51d2429009e28f802713ba11ac26689c50a0e14fc3b9877713d2278c28d850509e50e8e3f6870c863b0f1488a858d0e89009e0998026849f0c7418a82c2804f156c1d483a713c615841278027074627a4393846c8747093c2b0853307460ea41d3876f07fa389c236c82d107a380a013c53307460e9428d89e90d161dbc1fe846d0aa641744708435004d093e2b083330a121c54287851b0a3227a44e6868b0ede11ec236824f0aa64d4c47090b11262485430882ce8e2b0d5c1d483a7070a20d441787150e4e1ef44f485fb0f8d1586199835709a6140c4e28385106a42fc85d813b0e2a1ef42fd87c713d215843f6c4a91a011f1e3b7824e8e2b14cc4d784590e291ef629989af06ae0e1441d879f0b8a19ba3bdc3770585156e482850506ae1c941d483a71c06472441a86bd0d8e20bc4e285190ab51d7e0ec84248e970f6427045338a661cfe0a389048e7b0f645b292ab246612042418679221e066c1e081628d1f0f6436045338a66223434747178a3233ba347c68f13d1000613480008e2b0534470468f88ca14cc38a877b13221a3c4e68be308891c564dc85328e1b0ea41d384d90fd204ea347c51b06ca19669e380ab027a48443f386ed11964d9423289348ca31f2c962456193d2273468692e48aa744bc4a7453393c6154c269853306ae15843c789c48ac3146428785608c8342fc6a345eb905e351a2cdd0bf0ae320d470145678e1212e22b2c3a9074e13643f487dd027a035c09845618e4627322adc6b51399154e2998357066a1c941d483a70a0a20fc26c4533829e2642279c72507520e9c47484d889d702ac9e344e986e60b0a270c52724bd0a7e294829e83cb0d6439381df0662079224fd2a719a5125e174933c88a30e9c1d4882a889f14243a6432380ba0fb491c922f0645102613288dc88031a1c87e43fd8a12445488c8745061e0d2c2c687151cdd0fd627e91a31fdd0eee29a85130a2a132c58543998c9211bc14186170d3d0e5e22d911084bf161c2f8801a8003000412f439380022f021c7c00112c50e2e000896a86eb00044b64329800225ba18fc0011a2d0c36000871685a7000441042cf80022d5a109c00104250b0e0008872838b00040e242a58002203a00ac00100290a16000845084e30004328426d8002113a127c0010c810876000859a843700042b841fb8002159a0f0c00109e5075600084e883930004270419b8002127a0cac001092d05be00083fc81930004064416380020eea0b0c0010715057e00089f282bb00044d0415380020ca20a4c001063d03be000830c814f0004169409f80020b3a018c00104d900a600088748043000410e401b80020782009c0290003029c0ae801b02c2156c00081b502a605bc49090b902c603bc0af8013004223ac6a88148804300c40a480b08027004c010809f0002006c49589fb11b1058e0a689d302bf029c0a98001036a05bc042890e814f029c077c153000206d400d855b072e0d140b182a51242362a053c5530aca029c37180ef0002006c0af815d134a07246bb416f8002006c699416382a6006c1c788ee814f00040da801b02be0574053890f2575029e00d815d000203bc0a9877912b61f1c49581671eea057c7dc81b50062197c2ad85530026008495d8ea50d221784027802f13d60fa403887ab10b605bc0538d7e81df054c00081b502ba057c00d92bb121e03bc3bb814881df054c1c388370faa156c2a9800102ba057c00d92bb036a0df4181892101de15940b186e30f0635dc1cc8d63069e13fc789416382a60e1c41a90bb02ba057c00d8001036a4aec487837d0606156c490876d032a35dc0b182711b561c6c54541638ab6057c2b281630a16126c3a6847b061e1c320cac37d02a600040da815d02be006c95d890f0eda156c181892101de066c39f873d21e60dc444889d282e3059c16141538002006c3474001803615940ae891d032a000417f815327ca41547c08fd31f4600ee247803b02e1054e48e8001032a006c0fd855b0aa6057c0ae80310f8e176c1f48f811fa640147d18ecb007601649bc81d524b640d2000c01b123a07ec0ae8001069a086c1428789032a1a1411493db003624740fd8001069a086c14287890f0636dc17c81530aa615941a486e30286244c68a4195923a006c0af815d03b50006142821b003624740fd82a50bf6012400091cf21e5000600d815d02c224740fd8225011a0a94142821b0ab6154c0af835105f2076c34293310bb61e1c3af878907d20ddc3ae80310e760dd407980e5000206544bb40018036057c0ae8db3072600041fa9051207e3f441278ec88003006c0af815d1f723abc80080010fda082a1fac01b02ba0b547ce8f8f1d3e3e84127c03b049d0e4e00d815f1ef23dfc16a8f7086eb086c47588f711a50a16180891c8437006c0ae8161123a07ec10d834d044a05349ed41d5803624740fd81f702ba3b2c7e981d5204d086e48e814f02920be417f89a51272258445a899283931b244ad419585fe0be400d88fb1302)) (q (ReplayFast.packedGroup 6 0x3132011cccd0046053c011814104ca31dc19a8a810a0a051c47383b523920e146678af9139215cc41a88370a362f8c85f87d51a021d5c09e813b102a4d64353859d0bce02bc056809311f10996540814718ee14144be83770a421cb457c82d906ae07a424291c90cb61af41788e7d2226239417a849504ca174c06493828ba7141462a82d906a612148e483b505e21af42fd85d30939121628291c90d8e32fa1f8ce0b237d05060118c771502051c19a887f070a20d441b8be713920bc457c90bf0faa43242828e7d016604e4715812f10fa03f40478093021a0bd43e28c55022a1e2a011c14106fa008a0a0c14102a10b7e4018c2285b323c466588eb0fe105066798cc9004605040a88a8105b212141a8835906aa2fec4cd83f085b30bc40fb80e909fa0cd416f82d88283008c5408141090a0d545fc8d6516e9121619a83850fd220da0a0c15126c6008c3c4814105e10fc673e8bbc85e339f4611414189fa050431988370faa432440a92ff269a023435e85fb0ca60bd4149871107e105061a483790a5a233c7f185b105460c840a0835506a60bd45e44141869233d435e82f505921c4c0bd848502c6050216cc437199d09160ab82d88047008c63b82f1048a09d41cf8771950202944788f20848b0bc40a28af9272a091466744918eea4c6a178ccc9150223ec3e38a81028a0bc428a88f5161d0bc627e87710a6a21e488887d52192132c430893716fe0bc45c3835d0922043c08a86fd1c3123ee540814504ce0d1427e87c711462be443c924c91f303f442cc79710b11fa63ea87e891ef0ddc4cd48f59aca2ad2011c02318ee05146648a81272a2f9c57c8ccf11bb2d0405992110fc2432446e48f3999e1bdc62a48f1812a2e7a3d2c5150f4a2d02011cccb150231dc0a28cc917ce008c57c48ef88b63322475c607173d1cbe397916891cf0d641ab8b1291cb0cd41c28c23227e20da013c0271a7123860138d1a8dfb009c37e48d7804e3e9a361c0270d852346013940882af009c0ab4899804e4a723c9c0270f25002e013800a8f33009c3cc478b804e1e2a42cc02710b1152601385489103009c4404797804e1e5a3c8c0270f2111fe23f83bf093921fe1ab8355157d20b61b986358ee647f223fc49d09360ef423e847f050a066c0b193568c67459c7078bfa85bf009c27e8be7199e27241aa91670a262ca46a688350ae642ec3ab87550c6a18cc16f86a7216d208621b8cec8fe732445ea8d2f19191fa66b68b9e854737fc15147c788b6332a335c66b01f51dc655a8d6b161d1cfe8a5886c8e470d3416144d789ae091c3f982ba8af70d6485a857a8beb224c30b936f0daa066c14285cf0d3117ae02980b508a31f54228456588a61a2a228c027068214149ac813101fa00d495a42d186ca1c9c85f90bb05a2091a1d4c8cb01561f9c9c843a79ed639ca1d1c0270d92014c8759073117a03f408487db024220548c387cc804f1f1c41084cf004e0e8c27083d9135d0e8e41084cb13890c361b987090ab5009e0138904860b160c1694027860a1c9401389e2860b009c182833306720d044d382fd12e10c161d383a9104213fc28a882d117a009c18285fb271e278a182c82109fe14541d383a909b21f74098808d004e278c182899107460d844a7861d126235b418643a3904213fc28a845110f214d42b2830d82962382182c3a70752208427f85150bd5009e3e3802708f6142c18288d70a4a0dd49a983150e921b4c18689bd1a1e057a186c213061a12ca18ac525061e0c543b4934b06510dd6292847b0a161cac3a291190db20c3c18a83290bea1da2182c3050f8e009c41083a3099e4ce44df430586ea0d5c3e38027060a4e34410851509fe1c8c29a84530f8e14941ab8027027a02ac90a87590dfe11ec285849b0db20722391c35722f90dd63e380270a16208426788d706ea26343e380270a4a1c8a182c50b07460ccc19c83050ee2341c4ba43058a16341c4ae4027860a1fa401383330e7d1fa618283570e7d009e410851509fe1f1c0138133060a1cfc1be87e9074a14d42298151124e03ac9e347e98fd2208426589b48fd3133c410473f90421cfc3b888d0874b21fc3d18e02860b1f1c410851509fe0ea41d388e709b211443f487a310f214d422988e51c0623ac0a58899074a0c145ac813c874b208428a84ff08a221e429a83a5074e0ea426c87dd0262036c76e48e59042145427f88e708a221e429a83a7075213643d188e51c0623aa472c14b11c923ae39f882091d316341e248e78f8e0e9471e8821099e132c1ec89b491a30e8c468882091cb1f1c410889907b2337a1c5c5290715235e1d189e88f8f273426288208747208427f83a9074e1c9c2899349118a235c47283a30f8e3fbc17b897e8f8f0ea41d38821269223144728d010dda1f84984851309fe21e429a93910156189c3e348e591ae051448248dd8e363f9a46cd3092722340431380ab0dda1ef246bc99110420ea41d3934911ab20dc69d48d38c9e0ca2468c4cb13f1226641084cb11cd224628580210e89223623d93ec90eb2d449724873866644a242dc4810d75057e3968769004a0c3c0af84f70be2446216dc29905b518f61a68705059e029c30c817d1ba1139e31e84e6907f10a4308887a9043009c4ea480f8e361cda3fdc78900cd156e294855a8fdb23942a247c788a6) (q (ReplayFast.packedGroup 6 0x542091c47b0a4614bc003936324be0f8c09187d18a1615a427b41238a5e148c0a8925f0f4211ec8f586ed19e611dc36d84ff02d6048c92d90fb09391e867f184430aa519fe29787870f12473c0e981508ad3142c21483d78042126a16ac74d055618ca0c1c34d0a1611ec29186ff0e0a1d64319883f0305074e1a6850b08f6148c092855309ee10a421f8d950dfe1c14319818380421d320b5c6db121d048e83f84111dcd00ae015924881871f54864887f12062a3c9fa8a5e80ef298445a8a9a80b73f8c1bc942c805714bc061812302d605441ec84b90e164cdc2418fe505960fa4251813319e60dc40ca81d325560be40c182931d3a00ac5c185dd0ad2016c0028fa280b73e0c7d4807720b90016002805b242d074e1b891dd285a108c17c85dc82d7048c061852f02a202a699b848109e213bc26e83d909720fa409980a927462284387867f0b5600ac37440a9a66e12042768fe306f250b4182402b9d3a00ac25188f91f6606940b580a92432214c42b91f30f62047403a80fd1d3502a67c18fdb01523b720b5cfa91f3223fc751412381860f6429781231e8a12e2091c0c307b214bc3c38789069a4cdc25c84dd09e2120424187050eba201c3ac91330c660b3c3a68581005223e2061c52f0db611dc0b5815119e6410414982f90a5e11dc36d816b02a233cc6e190410526001c09180bf03a61bb40618b2083a70b5425c4123836a393429181f709463f8c4678553226e193c221900b059e12d483785a700ba15a40bb84dd07ae000c37488510056048a0b5c52f0f0e05ac38487ed02a105ae29787890f0e11dc36d84a302a204cc67985530fda1c1437f8633099e370c0558bc3070e1e8441d87c101be00b479d816b060606d403a87a700d6047407e8b2082d73eac7ce816b03a606d46a2800285ab14bc23b86db02a23eb4679813309463f8480582d501863e1216ac0590b4a0b5400287d10ffa06740da88ee921f244465240c389fe243c26480c3198d243e48789118a26440c500490f983e042c65640c38a2614d443b90bb0eaa4b940614909884610742c19162920f1cb40f48928920b0d5c9c3490394b632e2182c3d9258a4494182842291fb18cc93e82708abf14542af44bd9e7e12f247dcf271dca03547b148f9a556108423b48f588ce23ce1ec92aa91df0a4c82048eb89962f4a473c27d0c92456468786ff02a60a142ea869a91cb479c60786c71811235e1bc860f0c2a0b3c19486731b2913ae275921090ff29bc5398d2714a920862658a908fe7132c7078a6e8fd3137495847c789962a3a3bac4cb1435061e0c38771a54a108239ec4811141030e1b180c28dd3058c24187b916c91ace22b8ca48d4f120425b45bd88ae31a2116c1ed045916762658cc68acb19fc5b2448587b20eea23fc6190dcd0fd630b8cfa87534f1c1d486508777148c09984b916ca1bb42769211043e02ac43b923308a60eea1c7c4fd19b50d0e0f4826b04490bc650983f51429018603080128283119c39e40fb81c20bdc07d802301c2211c285814105fa03820a0cc5518460b6c65f40fb8a5e0384540838d01f60bdc17840fb85f644bc070838d0a5e0db45408023028213fc1a1850b01f50d0e1a185150a6a21dc85f8b4109962fc21c6c14501c10bee1cf80e085e313fc28881410a6a21dc85d8af911e6340466741c381fa0484084865282d30e3417d86b2828323bc3e38ce881f70d1c294838e81c3008c07d80e102731ddc22e40e19996008c07d80e109e631dc5408333199e0d641c2883b100220dc3ea8835217642fc4e4814715f24e446809309015602bc05686ed11e61bbc37986270c520bd4a0c90f518462d6c0c585c70386070406a8169025a23442a440e199962a0463b802301f614244e48be706aa0ccc1788141070a0d3441a88371076446485f87d50f821e7c2fd814715f21a9c0598c4d09d204e42698c55021e38ac04780930aca0382178c76f028e1a9a0a0c2910ee103ee07d8cc8826f10a401040fb98ee2a0407d8359026e13fc8578b9e826f167463b80fb00462a0424284ff0282185c1ac8513168e114c22b8c9d06660e1441a88371076132c85d87d5100232fc54587570262142c23f86ed0e3a189c06d86d30db20a142e7869d0b7a09f40c581c316b503ee63b859d00462a0409b88f101f60bc235bd16d02a103ee8fd80fb19e62c4a178ca8100461adc0a0413780462a0435b813702832be40a08be6826f008c30b834d04d633ec09b82f1199d1ade8db8cce8b3b167466442b390120cbc1aa81df05661ba22ceca810b3a1adc64687c709fe0ccc41046b78b3a2a0435b845b09fe2d1c66746b78b3a13fc5408ea10fe51a9e6678af9252a2f9a2cecea115021f1c6658c770b3a2a0427f8b9f21622f9a2cecc771502008c2ce88b115f116761a684ff13922f9c1998355153a0e1441b883b10721f543cf879d1c56023c04984cf0996167464e8cbf0d4e142c61181050d6e1dd482687a08eeb3cec46b46b78b8e499ca0d87208d4f142c8ba93d10dba1864308849d09360efc23e816305a6006c33f85b71b2919b60908653a3e6002a319c6190c22006a2e9c5130af51676376871d0cda3652242c1a302a10bc60f4872d06ee192c19590ff053e0bb435b93c085b30d646e28cf881c3038433792671e76171446b4265867204c20a0c5150666) (ReplayFast.packedGroup 6 0x107c3b393050f4a114c0d1884711260e2497185810f41068e7aa808d09fe133c46188790a6a144c28a8af4830f061c17e8004830f19741078005260a107c0a28767056a10e405581a307b20b1417b922d030e488a21cc65d083e1f9215ac65d083e083c29782b509da14bc21c868e8d67115c3598e15093e237457547e58a5e21d23d2c6a10d3e112c2bf83d90f430f8c2f044ef91ae12e20d1c1a309dd10e699b8476841f10e4002820f05ee110c39e4439800a1974107841f0602110c21c836d23fa23e4428420f841e001432e841f06021e8458a867b0d1d1e8617b8301245a05141b691fd0bc61b94441845324461e92107c00505ee083c20f891908661cf625c873d16c91d9e1808004841f148c0028145083e19741a2852f06da47f418082fd1206083c219847716ca497c210802b0f41083e32e8523000a0db43b386ff23fa1cb47368345110648cc77d86db07ca0234a219037055e0cac107824d13d6010c3fe87e4862f0c5c6cc49198cba1a3a469c36d11a5245605780ad0f2d244e3f4874c80ef099c0f4834500ed24463668b08921f1cac48742eb8a4612e425a856505d616e4278936c921f142c9214903a59a159c91645958e5a16523d2c4ff154a1e94597468388f61a0a47ec57f28010f7e1ef85ab0971040e19081030499170e29285c291f3108c20e8583233523be2d587ca91070f642918423224a4b2444147a19f661e8486e91c28bcb153c2f247e5965a1f9455148d789021c3a467c5230b861c2497548cd8a46170c3848d36918738bc651488787b2229243fc073093518760bb81da80ef187403b822690eb11dc428c6db2081201e80d84071d7d1ff6202901a8fe70cac1538807096d1f461f185a925851e8602183c10c891d2e2a592828d8313c4153455f888633fa277c4ff09de1e94599855e8cbb0e7c00246459e6208a22c5d34b0cb913be5578a9f1a262aaa112c22b0b16089220fc39b00090a9e27794510655068e22d8b5e82d7139c167801b0c8626f205fc411080a3b3a054c6551a1d001629781510346001405480bf11360a9a05fc52f02a202a4679816a815314bc0a880a90346226c00280bf083e370a054c52f02a2068c05f80050152370a1d7c341075d17562978ea0875f221c46241a3800a02140d141d38a16341a0d1c52f0f0e00140e983af034614bc3c381d3017e370a0b5c52f02a205ac2978151000a03a40e9c1510a4e11ec25a872d0f42074c3c4459385ea298a21bc3c50b1a230a1d7c15108ee02a41ec93370f121e1c99884b909ba1204a16870511f9068e0a887870fda1d6447940bf8a5e054400280bf034603a4153c2f508f60d2420f91eb09c216dc3879413054e46b20d1c52f1d4214bc0a880bf034605ae27f847b23d64cdc37684cf02d5068e05f872d03a614bc3c48fe30aa602fc22184e0817f14bc0a884370346164c00283af05ea0ccc05f8384875f164c002883521760bd426583af198d164e21b80e9000910de679843688ff16b425c443788fe14bc3c3800501520ccc27f86db086e156e2678ca488ff001417a833308fe0e141a9835509962f1a23fc8370faa11fc27f8e2b011a00141bc812506921fb438286ff0c7a18cc322913288ff0de429785530e5a0494002850d0f12156c7f18e790872364c0548d5c883f119c1ec86c1255612e424082f5114102a617a80a8846b1a5c20f41239e1608a2015c34d09ba12043a4847f223100162978151000a1d2c29781510246164c002802b034611ec2ea941109fe16f411a47c7824a27ba091c12308a6164c002802b034611ec27f91eb0dda08d6267890e82470494003800508f6148c92f83e30fa2148c002925f07c611ec8f58593005614bc3c187c70a5e164c3c18005024600ac0d180bf046a17ec2678d4d14f508d6291925f07c611ec8f5870f0a9e068c376823504fa504c34f844322a60c3c18d822b00f61272091c0050056048c30b850b069a1d3436c86d3050a0f8c27041238b26001423d802b0a4614bc3c191eb24be0f8c09187c7a40a1c0c221828502a61a649cc93fc8247148c92f847b23d61bb40d1852f017e048c13e87c70d3e17ec6a6849f20811f1e221827d0d1f41047ae80d91d9517562678a6a8b2700ac3248d950e0a1bfc1428553000a491446b8593086a13822c9c303028309f42ea869c8187133c60940058a5e00140a84077808246fa002c005005601dc53b83d90d82050426e888480ef001401580c3110a13743478076818700ac0a080779b8600ac00291b709fe337c2678b471949001629781510b2613fc015889b000a030c03b88370fe61f1a002c0050a63132c63a400580561ff423385931136001429884cb198e0d646638cc528621942002c3d907d204cc251906f0d823eb425c92ab0902001416588a08ffb370c0158593113613fc66f84cf168e017a2c9c52f02a200ac29787830c92473c28681250aa6365473c859308ce4b1427686c08b2714bc28691cf024a1e0c2a9802b0c92365473c87050dfe0a1446b8625024a1ba4955817f0d2e1a442c94235846a144c43a423594c2294c53482351469048e27f87fd0a264b9446588cd10661e8c09185348ffb30a45f78c5b16c608d60c682348cff322460888b51931164e11490990b2501de03b8a90824714bc24f91671c2900ae297802b08f619fc09183d90d82)))) (q (q (ReplayFast.packedGroup 6 0x30920fac835217e2e8447c86050bfe0be462b8d73199224bc1ab833103be20d445d80b5016e20dc3ea881f13a204c40978097126a0d5c0fa8299020a234439482450df2152247cc1df106e20243ea8835217e0cc41ab8fbd2272024404b82f918ae35cc45d8cc9016e23e4097892f89aa140c0fa8cc103a6309247cc1b513a2034c47c873b126a07d4082892f1a4523e60da89d111f224d617f8c2491f307d415c8105125e34b2060c0c1002515962508564843f148c1a683590f6e0e0c41a8d110902087a42dc19110b1190e285874d0c8619560f691a68c9f047c98f463d88d20f6432788f90e0a18f2327c46907b21f2c47e42d58216216a10ec3730a52142c10e876b0caa193c1a6850b0c860b52498d28d0ad21132497c791247522ee85f8da890b71b3445d482188f62082032c0e500ca027a3b1d27127e907569b787630c9e075416982cf10b51d8e05485230c7a1d8a495c34d06ea1844136492988d223ca0f5c1eb25dd18f637f863d0c6649f243dc5230a1611ec0c18683093608bc2c6873b0da60f8c169887b0035249e291850b08f60dd4410868309360edc30f81370c9e009243dc42910f50aae91093f482c30584155492589521c82153c2a70219056e0ac815b048d248e66e93f5186108761a686ed043a2d9a481c6c90676359a161c34b058522be1b7932288f3146c39384791a21211ea29870089c723b46a3430b861620d48ca4345868222ba170c0b505c10c5e2fd80e685c34a444814209856e091a0b4d43b106901de0f4836905020d143958779108e185c1fa82091126138c03b831728864f84170816889b7136c26f92f083eb0d5414c81f51a81079614c81e4923b51349cf411d8ca6047248cc1610ed5240e9e993911a0203f405b86f70cd923f647c92c491df119489248dd885e12c209bc72b026e45c20fdc1fb26ad23661a6874d27a24f8246bd05f080e3b7a469c58f18b9230e07e86fc911f1b249f1431f8a960c7a321c6d30db2086a18fc643063d221e04a8b848cbb0d1c28593110e92184c30686d30cba008243ac6231b1121ce30c873b0c220874155821a840f1cac7c884e3040d12b60f484ac8d431a8434e86170f05203e19a83591c1e440441b90bb2192203c54543d787ae103a428c35306ae2b620c2c45518d1018e13b80c50c9a112c7ec806303090e8e87588b3217e4f4c1d19390905f1f541dd48218a164d4c1ba47fd8782175c210447988f220ba3f2cf412816097210fc1e92176340437693090c4e42fc9c880ab043e150c25086331ca2353c00d44418882042408288e08f4b09dc06287a48f9f072c00947a588de4c2a3d0c53508a61dd6062864d26151aee062864d08de09cc0c281d10d4109ce062864d08de1e92104c34704e60da40f4889307220fd430b877527c2075c35d42059036202410282088003031400047758c2e4e12248c52509211dc6a1f93ee86db0d6c986421387b20d8409e80ab0896221c109836c8cbb066c32e476981561cf23b3c3d9043d1cf623493c68e6318546ea46bb81e61a8a359c1cb03291a6e921819b07c623bc35041cf8856073a347c09f0c6608ac11481ed049a05fc00d465d8b9e1a8210fd0bb0a46087c68084ed276100ae23d802a8beb049c8cc45b588ce17d22d8c35d10e505e63b68178828318540a0416b8eda05aa1ccc76d073110062bf840087eb0d341fa40fb800a03ea204c1e90811018e44780628b17148c874455f86ae44822a8cca508aa336225ec0ab251a3442242c34d0c2e1d32175c6d30db20baa21cc35506ae2aea0d6d183035a16c42fc442d86aa0d641ab8ac2883f0d541ac8a5287af42cc7f742f18eda139c1a582f1014e13743a3861301de0b3c35d43bb918a1f8446c436d8a4612f21afd15b01dd0bc61a580a70e910bae0cd81c8854f447c005426788d2460a0d7c2c90bf6356a0bcd1590dfe05aa050c42d0141017e0bc81da800b001402f82fd06020bdc1b4826703d20d140d782a706d2099c0f4871516ca157c2da420f88f6142c1eb41af8092399c1af405f800a0bf43b38005041e4ce417b805f000a05140d793951446083c42784ff15122964175888d05e22882175c877116614d41758a63133e310a1b3cfe116c90bae5289315148d083e00282fd041e001432e81af05ee0bac4238893283a1fa2175c05f000a19740d782810c4a296c82a42c78b5a12ca107c005272a06be32e8005035e4ce429786db08ee0e6c82041af8ece197410783bb000a0d149168367245a4b3417581af0971083e107805f000a13fc0a28a77104212143ba420f8cba1d9c02f8005028a0db4292876911a6107c53b83d909fe0e6c17e82c711064cdc37288fd0eea114c015808d0a2a083c29a441f899628ba1ddc5251fca35221c4d2cd0f9e12e2163c77103490ad639893b8841f21e43ea88c104ca297a0d6c3d925120f642919183110e3cfc2c5405f8ece017c0d6800504ce39b41b481e9068a0bf417b82a70abe2d920d6c65d00be44bc00291790aa21d9c17b84a10e79068e2409336830f06b496585af0d35017e1078005028a061c47a8767083e1974982852f0346474c16282b50d66017a15ac61711260b1c114405f8346001432e841f208210d417e800509fe083c2918145030e23d432e930524be132c267805f07762bb20d1c20f000a05140c388f50cba) (ReplayFast.packedGroup 6 0xa0c32f810700ca06242df86950d2619f47588c2516ba31e440886eb070220dc41d880910020c0c1658ba102ce000c75681c10316067c1fb84031fb649cc7eb419f81a6059c7568ff31f82075402785a110ba218c3fa87b1033e01c401693aa831309dc1438289020e062407b8065259a1e0c2118d93193d06261448283020e06e40c4846f00ca1e0c1728425193d06e60328289050e041c3c181b883ab034c0b384630005073e18891f6837306945ae416582ca06e40de8eb682cb403c0db8eea820f041c1d081070512095205fc165017e235a0b2c3ff081610347684107820e020208acedf07f23b5a083c64901d603dc083837304ee0a0c3968065069e14a414f86d1089a0b8c27a81ce820f0a1c18140ff813a367a032c14b020e03fc30b8063020e03fc0b282ff1eb2045464181d5043e01942608c8a843f041c07f8f5919060a0c30b834d045208ac0bd84c1191635a4126821d88de4dfa0eac2f502c9045608a835901fe041c0b28f5902862bec4e88be919820ccc1c08503106a2c945158a1d217e42ec01a82e080c70e441fa804108de018a0b2c165043a041c07f86170506142c24286d90d7a081408a829b08de087c0ea819b118e1a743ce91a48537087408a874f1b6a4e94553421d98f204541ac9435184907d630b850b040a121436c81f4840b142c369848483eb0a140cd856280cb35a491680648343142c46c4115822a03fc0d0814b192d06861cc810681ff052c07f4115834233541be80ff020e1db444988850d7a142c62b8cc109824fec6648115184906860d0837d01fe158466a41a186fa03fc66a81610439041e0a58143020e31e20afc64902bd041e57d820518ae513c08381f50342335443881150439081617a810683431db466a417984ee19345a74107974230940a5814318f205e408381f518ae2bec48e871919aa05ac6644179828605e463c40bd817a07ba0bcc29b02f207d45f48afb04ee4e7c0d08db5040a20ec5ae818b1002059c38e81c0853707d4083816119a905e6083817918f108fe15492bc843f1bb437a93ff191507562228d01274a322a0bcc1f502c233546a088351542223457d4107829630940a18337020e05e40ea8c83192e2b9c62286cd02160a6437b82bd275e20620eac179020e075410f939f123a20dca1b8c5e843f319c16d8ce282f3041c0fa8c7902f2075656e82db160905e63b68387106e47f43ea830f02f20752083c1f5043e303461681430a060cc41658acf06ae242c61d851b047e0e042af8b25106e024450e87d500a6041a11fc357066242d4222421f843e335463c820d1981087e0fa876d1fca087666084c1199105863b684e7063e05820d0c1a1040b0ccc3db8afa84070edc93041f5829602020f1c60510b107569fa89231362317a096c7d5010e04b426a82b2820f4fd42818969164a04bc04b81070cd905be3a491190b0e05ba0c8cc4f023232ba0b5c4e70eda05aa0afc76d08de14a48ac928d1fba112c2db815e82d720840b58329059e1b4c45541798eda11bc32481792732184c3a3416189ce1db444880210c26058407741158eda04520c7c2cf07c1045638682f0810303fc0b28c7919a2334c19a818f022a335428d8081184a0d242bd81d517d102060c88c570a3607dc0408c78832331e419a819109c62fa20c8c51b18f20cd42bd4115831e31e46698115184a0d240c881d584d2211a0c8ccd3022a30940c88c5718f22fa48b38835106e42fc8648d7319920bfc5ae922d031a2d746688cd30f12171c847901119824ce42f1411599a6063c0c88c5703aa4b845f4408185320d5c19a872513a2034c1c3855f106a20dc08a90bf048e1144040813c83ab31e40fb8725066a0a641ab9195106a091c0f1883713a2034c16b811508a1064663c83570a0a35c447c418f98f20d5c6688cd30e7e2e8207fc0ff02cb050c57d40ff98f2334407f8cd50a360ccc2bd8be902ca2e84134800118ae4a6c664851b0af6087c5f4416583e620d441b90bb0faa340437684450dee332462b93ff02c903fe07f8c7925c22fa40c78c5703220ccc8ca85b1106e33243ea80a91256330428193f50262309404681d48323063c62b833306ae0e1441b85b10faa332443d8cc10a064fd40988c25011a0bfc31e84cd193d063e668833306ae0e1441b88390faa1e7417c8b5d0b8e08740b2ccc127ea23e207fc0ff18f22e840f98835103e42fc1ab816518ae35cc664818f018a196c1338c9f099a33040e98302831f35cc664826f0a4a031432d87e5053224d20b2c529018a196c42589170e0e332426084c71982327c234893081ff31e45d081f3106a42fc5f4852901fe059462b8d731992063c61282ff16ba0a346a48db8831f0b6c4938cc082cb2e845f481df18f233440f98835101a0d5c1b9912b0c4e08fc0c582f916ba0a3498386e5244503fe5d08be903be20ec4008835101a42fc6688c7906620d5c0fa8b5d051a171c07f8c57031a35cc45d836d03823324055862702ca48b413385e3257503fe2e381df1076200441b8809106a42fc198835713a2063c26984d5027a04ec40980b7016a03fc17a8c2502ce081414d8203038218142ff809710b5063e2e3883b100220dc40d87d506622744098812f012224bc30285ff03fe07040c7819111f223442a486c305360aea497c1df101244e40b388f985ea)) (q (ReplayFast.packedGroup 6 0x95e2628ccc837f380c194810f906a347c226405b85ea016c18f810f0a2a0bfc13b84ff074a1e82087c2f5063e052c72284ff05fe0c7c02d82770562052c28a839d03a606fc16e87a106f612240878876837f074c1db410f90f2043c43b90bf05ba04ea02dc2f5053a0ac41ce84890462021c14e82b1073a0c7c12b833301a6122411884ff00b606fc8548d1f06ae1454226910084af095c1ce831f029614bc28586dd10e24f440f0c78706ee127424d858909ca11f40f0876b2786187a14ec257063e052c722425785620e7418f80d30462074c17a8257053a1224043429d866613fc0df90a900b614541ab84890e0220d441b810f8faa113202dc51506ae06fc09e90a909fe2e2c49f810f164a016c5904257873a0c7c0a581d309122e3463e833f04ae22cc45e87db0562052c27f8515217e0a74226813a853b0d941ae829d1891113685f8725027a056c14f425784ae31ea1fbcc8f0232311a1cec39d03f10fd667988f705ea0cf458083d715b10e7667983f519c10b46679839d15c10a6e27f866b06ae0a6c0ac82d0810f19ac27f83570a2a33e45908835106e42fc3ea90a9027a021c02980fd012e024408680bb05ce1f121fac3f5099619ac1ab84ff0a2a08c467c8b21106a20dc85f87d5215204f404380fd012e270447043f589960c7c0a58c7487c3203c58543b7829631f2126d1f12422093468043a986ca19421cec14b063d0db614e8ab8866f24540f34331812a2aca194c3330abd0c7e17e85d485e3128493585af08450a7647b829c85bb0d7462042c18c9a1e9215ec8d30b1e164429542bb9d96507c82442af867a13fc09742a989de12d214ec52f1645099e2ba85e7100a1822126d3a1053d08ae234937e83db0a7c09d401185fa00420cfc79b04ad02161aa8dd8802303fc0708255043e001457c8c770a2a0d8427f8333010a333440791010996333c85f8cbf027a133c0558c9d08de0044294864913364564226935706e647d424a4085899632fc042887081ff03fc160825503da13fc199821f06c2145488090bf027a02ac99c819f111a156a0cfc47b0a4a485437f86491cae114c0cf41ed8a2a087c1998c4d06c249240f6846f0b3a0ea46e341ed8a2a0ccc10f8c4d24920d8432482bb027a02ac1338dc6833f3f740e486df0935063e26782bc82af02142da40ff800a087c12a82a9063e122417882af269e0d546b48901101e2c0417a8ad901ce4f8c59285fb0d7a023424e815715660d2407d828301fe1cc411583c903da063c1264157866a103c41b87d526b200d41aa93e30d7e039c2b98835103e20340ef819f0c02024414e810d02ae1f1411e802711021be416e431f85e20abc9a783550f1e2bda178c2af15fd0b8e2898b0085770ccc1b0938c8107020c00942a78a2a22c4199857b0aa1095610f82bb04aa31dc1b0851509fe0ccc5908385106a20dc85f87d5027a42a471580b5016e03f401a82a7091204343e289c90f150a9e26589ed054d0b869ab863284ab087c15d825505820b8417182e5899e4ce465042e386660d8428a84cb099e32a488090bf0ed204f2170c3610a2a13fc19988b116420e1422a8835106e42fc3ea813d215238ac05580b5016e03f401a873d099604343e289ab0f150b5e0b281888583132c2678c75057b4ce463442bb800a2be4002821f04aa0aec570835516420af4267847b269e0ccc1c2883715fe0d1457584df05fe0f6423488fc857b4d3c8ed91c9091e2bda15dc005055d0ace19985d2855f074c67042a9800a2b8210fcbb905fa087a14fc053118604ba10fc005043e2aec28a84cb17a20d5c5fe813b027a0bd40298335178a252c207810f106e1f5437e429b8a2a42fc854813d164a28ac087805a843f087c2628be684ab00148b74241a2f607ca10fcbed03a6132c5f2405b806a2382002c00500b605145e841d58aae4fc20cbc197048106e635c82ae800b0514002805b180d03a62898396800b050c0a2805b037206ec29781450aa603a400281d3043e1382002c005028a03a42a980ab09fe095414d81d5028a29b214dc4cb171d09562658c8483ab116c3df41c188b60b020dcc14300b605140dc81bb05fe14bc14582f503821e0c0e98530838348b48028c41031a2d0a02dc14300b6292c02d81b91b922dca02dc1c100b629620e0c05b0372070202dc1d500b60df426284cb01c2074c53f41d58372016c0ea84ff216207e62658b9c83ab0df40e981bb898a038202dc05b03722a1c27f83551a9a203c54480e91a05016e02d81b9898a03ea02dc1d506aa06ec27e8333070a20dc3ea8835101a0df429781f903721e3c12a855301d202ac3c482911fc6016c313904123ca116c5d542559ada2eb20dcc37d0a5e13840dc855301d2087e22192fa83f313f440741bb83760756262802283770d541998385106e1f5441a880d06fa14bc0ea81bb0aa603a4055878905223f8c02d86272082479422d8bb483ab0d541998385107a20cc41a90bb0a261d5c31384ff0a6a114c22b88f321622e620e0c4ff21622dea0ddcbb7267e2a6a0dcc333232a20dc3ea933f174d062e14c8337106e062c40d92f6833f1414392941701ce508c592418b8e4a20d441b8247219207e20c4c35722ce20d441b90bf027a17ac09d416586ae1cfa083c1651d563fac0dd8fbe8103041c040839d04a9041e0a182870512) (q (ReplayFast.packedGroup 6 0x24055801f018a02ec28a805b047a1f4c85f813d06c223aa048c01f012104762628c0a821b132c64340bd8996302204bcac515c622d4574408786ca0d845ed4071800a45ba00fc0050a5e05441998009015645140028ab3000a002402d8ac9018a070441b87d527ea090c57b4009800a14bc0a8815900e2002400f8087012e0d5c02d80bd08de057c0868b7b111e2e92086c6491fba4a3422586d109fe350441b83450932126c0e287bd04ad02f610f880317da13140b58be6812f0014038801f010e0ccc27f805b15762b24559843903be35045908835106e43240af8aff0e4a082439b4087803e01c400480bd023a001499c851107d210b432f848901a6021c04b80b5898a2e7a04bc4ff1a8222c45908835106e117c85f87d510be42a409e8e2b22aa014c07e80b5012e04343c8829b13c9021e002851117de021c5f3411da672001402d8ac91602121c57c40bd803e02f402d811d0186156c14d8674823b133c5ee40bd800a090200fc071001209dc00f83770c9607bc237928d1fba2d8407c401f80e209dc004852f023a11d407c864d26724d5c9468fdd16c2003c00f80bd0ada0c643ba85d91aa63f643c187110e760d7a08ec07104ee0024297846f02f21934225928d1fba16ec4568a79085615a45b08783023a09ca0c7c80317c101c60388159801202ee262818f18ed02460028ae080e302ec5d18009053a01c405d815906660d5c28a80d300b6130c5f58d4111622c8461389d9106a20dc22f8109217e04b442e90a9027a024401340bb853a00240f984c5017507ce004829d00e20ccc27f816503e622c441b845308aa1f54715808d098a0a9c16880f9051a1d7c0ec83bd08461b4499c83db00363334369847d05b3142c24d42d188a63274651847b0a4a497c25b86830da2142c157c1c509350a9e28a82a7035a2f9c2bd8cce854f0a9c5ee4071801201c4262815985ca332a043c333010d01c614e8009098a122403880bb81764ce45cf40bb916211545ca40878abe12a46da4071866613fc11883570a2a034c04381f311622c8441a883708aa042408290bf0faa2024854813d1c56014c04888e1017605640aa84490f7644e439387ab0cc62794038865b1a510a7600480050487131457c93390483133c57540098a62090c120800905a2016c2658b7c80130abc14e82d905362f94069835700122d3216cccc702be200c662429b85361c9c19984ff06ae14546a0940f106a2c8409890bf2176056c0848105012242a409e8755095202dc32992748537079414d4009846213fc32f83570a2a42fc85d90a90eaa12a49c384cf107a002479c429b86660e1c14d8834855f016c2658c2080130ccc85f829b06ae145485480090279090612184ff04820abc168c29d17390abe12184ff055e330c27f829d04810abe120833306ae145406981f3106a20dc4588b21217e1f5422984550216042408290a9027a04c464d89c1011a238439e823101f232fc1468d7305f2314a120c05b16f6145402d82410a6a309c22a8c21182612fc39e8c22853b0d5c2a0400980a6117c42e82e700d60022143c4c5185509e60028192848700140c983ab15ed08f611e8b8f27ea2de211ec2af18ea042c60341c19a822aea0c9c05b1591047614380f8800b051400240dd8a5e127c543400581ba050c08e81930a8a46dc06780050c920704262838d16aa23cc27f84cf18d22f0c6b88ca2838303740a1811d0a8a10d42708278832703740a1852f023a33cc14880a50326070431087891fc6413c79084431a06131427088f08383064c06e81430f8e09e20c9c143023a154c13c411d828a0474262814301ba0494070852708f612d490a85b719e64ce40dd80050326070422b85bd05b22e520e0c4ff0dda144c29a8b270fbe21e41b190c9262a2f620c9c0dd098a050c070812508f6149c25a92150b6e06ec27f9339023a29b440784cf14f504760a28ba7024a0374262814301c211ec29384b5242a16dc0dd838f023a064c63f41bb88f615a44874193a16233cc5f7411d82862a2206ec1430376132c679800501ba0b4414e81450aa62e3c055933f03821f7464288bf236e43ac64340dd99e6132c0dd8143053a03746e48b9c81bb154c05584a3000a04cc27f8a3f11c629341aa8d4103be2c945908835012e0244082880d048608f43138d950b861bb453280dd0326047214ec14304f313141c641bb84f213fc0dd814519e60c7c14e851306522e3c5e9933f22220d8c3e9845308ae42ec3288c6a86530b645ce429d853a322218fccf30376051427f82790286293451f8a9114de0d8c6a08513106a35e485d84530ca229da0ddc1bb04f2051463a42d1828a29ba0ddc14306fa06ea14ecbad21622fda13cc14309f609e48838513053a4fd43e987d5217621e425f85350992114c679838d028a0b4418f865106c623aa18fc1450b790b465248a6b06c6194214eccf3000909e667983ab000907868668cfc80b70ac402d84c50021016e02d8cf303c2131457c41e1873a11ec0f0829d09fe09e402d8cf305a20e1c41b8aff09b60d12168c1e1053a0b4402d8cf315fe280c57e42d183c20a7427f837d00b633cc55b880f06d90786679805b053a0e740e982d107ea078216ec3d715b5078614e839d05ea074c9e888710dba142c1be852f03c10b462628ab484f309e414ec05b05a1) (ReplayFast.packedGroup 6 0x13140a180ff0202144c087857b15c1043e0b58b0682032c4c99c8b0a812f052c0808097098a00446034097812e021c0c941018202025c043800108ea001414184cb1bb2030c6449339098a3242061c005098a030c99c9125077604347d988c08187323c4cb80c28203025c043800108ea001414184cb1bb204042628c8107b244945b284230b0612042e782848203185c2858205090a1b64142819b2725025e0a5810109fe025c0a1810f02e22b4c4078ad4812f040400084ff0562132c0a1815726722c241f0809682af2b94216888f098a2c42080c14b000a0004080814302ae131456684cb26722b2a087c1711589040600084cb02860404571933915c9040600282830286132c19c82b10c2e11d427f842d164a13140468229021e4ce408082dd1625043e7d991251605040630b8283045208ac1a68475040a040411f92a5279e1a3a07fcabd26722afa000c00500024b8407f81a1099e034c087814b00ae060c0c7821f0a2a13140088c1d12be06220c1cc691006328a087c14b099e043c0c1418f980a06162628254830713140088c12821f06842678001000a034c265810f030a31ac29484c5030631b20c2c1a106c2132c19c8515099e000427f8905098a20f48628833015614d42298c9d0da248cc1f1820f1935043e19c851509fe25245e78357120a20dc2af8b25218a1f5422040ff8296068428a84cf09fe06140c7821f06c206e425180ff183a30141a08e030abe46bc087418f8002133c0d08005029606140d482830a2a0ce4265818f06c207040f58725100643ac61f8c6b116622fc14c847b217e19241b38831027a08cc11b8ffe83d7133c002814b06c20a0c6ec8c70838307044018f9e8383131465841a9835206e417a8b55099630520dcc4c50022305a0d4c4cb035231ac2628b5518d906a640184c519562d54658418f831e2f3a0c2c1850001068626781c0830748543828183125506161cc80048003052c00281eb028609a4267800118e62bd4031c3571bb1000603184cf000a07ac0a18ca10002068427f8c4b289e1bdc0c28b1e834300140a1800104d2001c1b784ad11da42f441a81a9034e0e4c9138c69273e304a000c4ff037200040d041eb8296133c03181eb18e6050c57a8551116107ae2678063194213fc26280110a26304c19c8bdd1a2615ec0c241c182862baa0cfc51309fe2db2031c14b099e00140cf81430506018c0e08c7315ea32f44018c1f0692211a0e0c00503d222bc27f8143034207040f5944f1fde1bdc4c48c71075e0d0412641eb98a2203c61f41c189fe050c0e081a080c700140cf861700c506e656f8d6115ad067e0a584cf033e050c0f58c7315ea32f440181b883d7133c0a1819f09fe131400881a1038230144078c1c838313140e08c711312030a0e0c4ff101e328a0d0cadf101e2bca0cfc4cf000a050c0cf8c7315ea10b423781a0837305c460f41a18a2a0ccc26584c5195a4314659850b01560bac242419f899e050c002828308de001457584c50996067c6da8c9b274a32720cfc00718da31ac285810108f612140b78b6505d60c9c3dc4193800a0a0c6ec4171898a00420b7c6170341030604d80c082cf120c99b415f869a142c0b78873069a190a080c27d03e903be1b886b2810f0d5c04340e9843e2efa02bc1f700ad0046158801081bb04040dc409b813607aa05ac35b0489016e09286e880131dbc1fe400581ba001402b800902be02d427f805b147a2e945bd8ab30a2a13144308023116622f486490bf1066033429a8b7308a612440f740dd80ae001405a815f1566145427f805b147a2e8c5d28b7b08b614d487b8878816b015c0e0815f01ba03a499c80b481d328f422b8b9481bb015c00481c10a1614cc0028ab30a2a2e9c27f853510ee223405a40c3a7d60e8a02bc1c10186015c0af84c52672008a02bc15f0012070407480c3068e142c06e877908ce1d24988865d0da61a2402b80ee81bb145406e8397098a4ce466540dda672131454040c381d2016c0af84cf14ea4cfc3ee88bf02ce037487580c282cf0704003815f099e03a428a805b001229d488886db267e1f4c85f8b410fae20743ec880b08a602541a387790a161d2498880a501862f7435e86d30db203bc6ab84c504ea0c040b8869b16b5037628a8a7b01ba4442076ca0b000503a60af8279000a13fc0748861117a1f6c99f8a1881d303a40028afe81d30024180815f0012070400280e91b2e02943bc81930a160d1c02d92f51e1a059c55240e9800a2bf400280e902be28646b28afe81d303a40e0800501da13140b5d339161d03b60e0850b001214cc002815f05c60e5c50c40e9800a2bf4074815f000a133c5798d65142d03a6074800907160702074c009000a057c0b580ed060203a2076ca1f1636115c1b540e9800a057c0b581f901da11542e4819f163a03a4510416b82d6285a0fcc0090382001402d83470a16178c97a84cf158e07e455140ed8e822ab40768aa283f3171c0b3889f1fd907060e081f883e742fc1b29391066e091a0f7c3bb174d07062658009000a2bdc0f781c1272a145499f91110fa6114c66f84c52176331c1d48cbe8383132c0f7800503822bda0f7c15f2491070628a8397198505ae57a80e915e1057e0a5800882b30c34181409185be3332038c60719b5007e2f6863b102e2272004c0710122))))) (q (q (q (ReplayFast.packedGroup 6 0x89c7cd80bf031315fc2ed417580ca010403f814b0286148c0fb80c501ca08a4121874b262603040238589222a191430d8fbb242a497c187855d24b6040e3c4912b0e1e0ba417c818880ff0f6423493c71252108c072819704510106020807f02ce11a406093c680ff010400b8523013601947ef81c100fe0af405f83e5085e03cc2f980130bea35a424193130fd2040c188822506e901fe0eb85e28083005c0a1814b00ca034c0fb800d008205ec0bf8175008a091407c9125018a178c05f820905d606e40f581bf05be0d8403f42458726148c032846904ea0f8c21785df06ea48543f4867700ca09121bac4b10a1a478c24e42758a46497c2f182bd032708240c981be84b3027c0098229222a011a113c4832626040c1888226848b086408f904684870c4495b418980ca034c3c281a5049a095c13a824504b2090c28d8188862b11bc3e4426d880a21048858390849f11ec284872b0a3a093c1ba882109ee17c418a82cf04da34fc2d9822e8003000472f419180020642040c001010101960008064823f000408f419980020662216c001154d0ff600087388433000410c40678002019a1fbc00110210fd60008c9287c3000432b43db800250921ebc0011c0d0eee0008dca876f000443743af8002449a1d5c00118c10ea60008a66874b000452743a380022ffa1cec00119a50e660008a70872f00045414391800213421c7c00108c10e360008cdc871700045e543818002300a1b8c00118ad0db60008c4e86d700046224367800231921afc001194d0d6e0008a8c868f0004660433d80022c1219dc00118bd0cde0008c82865300045f943278002338a18fc00116190c5e0008cc8861b000464542eb80022bba173c00115f50b960008adc85c7000457342df800231ba16ec00117010b460008a5c8567000460642a7800230e2151c00118750a760008a40853700045d8428780022e8213cc001172109d6000891e84e700045b5425980022cc212bc001155109560008b3e849b00045a4424580022dba121c00116e109060008b5c847b0004519423780022d4a119c001152d08ae0008bd6843f0004668421380022c5a104c001196d08160008c9683f7000466a41f9800233c20fac001153107be0008c0083d7000465a41c18002327a0dfc001183106e60008bde83530cf46a541a7860e23146868d008343146c32c419f8c2a275a0cbc57f1f75046e000814d1929042600080671466052c5a44105861e4a8a05bc00115822b745678b1902362c5a04cc001031e31e203fc505066a1c947018b2527c6039c41a88370d8a1b3c2fe880d02b61f549ac810502120adc123807f01321ecc3c5878d110202dc31781968327000445a8ca6831f05340c58e7d00020194669418b800230920c2c519030746bc1ab8505066606fa0bbc3170d3d05c6000814d00c905be0b78acb0d8e2b4a0b7c6c9122105ae81184071d8d056633888f282af055c775840b1dc5055e208840d20f9052632488f4827b000464184cd18dd047600093d4821f043c5b486c9166d043e36386cd167504360008a5d149e2a5c54c811b14cd04060008c7881ff000432740fb80022fa2061c0010ff502f628085d081770d4c19d818b070102c61ac9292812f0004058407587d201d2048c00119d5021e28c8c4c810b00040338a7080c7185c24281e904d651249f0400583d20d24131913b0b724e0c27a82a28003000426280fb0009015e13590fe802319340bc80c51b0100060a5800500224b840318c7f000a0044134808705fe015c0008469018a4c2c3138349010a018c04b80bb23de2314451873d07ed021e042805700c6025c28a8005002209a400084ff08d2021c061809080c7025c002801104d2018a05dcfef1881024664c8c4921d60d7405d4057810a025c002801103d209a41b782f500c6024411f80bd08a6015a05ec51509fe14d40cf8879182243dc64c40918cfe02f427f877102190216002801125c20212043c097000a0044134800108d2031403193c702390216002801104d2025c265806318ea00040028011069a14bc28580850f0e44643a486190c221b4c1368469018a07ea042c1e904d211d41c8820502de05dc2ec81490d41015e06280f904b2069c04f4011829605c400084690022024410f8087000a0214141827b098a015c605888306e60c0a02bc085000a131413d83610a2a000402b80d306660e142658835217e04f4055873d06060a1c0af80fe810b00042628085020103fe61a8965031100460488143098a004456440918296025c04384cb05620014297810f04f6055c04880ff098a056464040ff82d60002048c00109964ce407f82b1098a02420abc0970002132c0ab8c7502d7132c19c9145098a02ac39e8cbe82af00140438097021e09ec158815f0605043e00084cb00c603fe2628c75267231da05dc8b3117a42fc3ed813d139e099204bc14309962bdc0008143098a4ce457c40878296025c00080050a5e1e1c07f8087043e131400880bb0203302c99c80bc817713fc1998c290a2a203c72b857b187a19042298c33069a084a043c0ff010e131408084cb017631d2080c3390562145427f800500ae034c8a28dd90abe2c9403e827b00a62c84084810506060b2c09087cd0f6a026207fc09701fe087c0c2814315a22b141598ad481ff132c04b83390002) (ReplayFast.packedGroup 6 0x27bc1ad4045828e050c67981450a4e022c022808501ca48148a980ef06320c3c1f180d507320e941d481f50666103c41a943b05a20b242c69413242a0f1206ac527028a33cc0a1808b010a039490280ef07c6454c1878043024a0ff404b830301aa06ec3c18f5504fa068206ac10d0f06047c3128f6f1dee035479b410da22a0f142c685e51225021699b93390782120404282f5021a0ff4233819b11e504361cc841f032102161ec84b9055216ac39a846707fa1e1c0428a85074a0ea40fa89411a750396293814519e6050c07280ef088610d4055808b0086049409e92150f8e1bb403c8e7909f205d41cc83a507520434199830b05fe06620bac78307fa068404b944704fa0c0a09ec527028a33cc0a180ef07c60f142a685890b1a17943f4813d0f0e1e0c242874d04e20cb40ba81af03f60eec1b88189036703a40d8c2db065106be159836b05b60cda0c4c387106a0dc437b943b026a0b7426990ae82eb0e641d283a903ea0a740f282d0827b16242c1869907fa496c1d28a8503ea18c40ba40efa4be12e42f283c481cb022c022814319e6051429382f905ea0e240778b6524be137488a83c50b1a04f43a6834d0516434c95d80e5046d04f63c1811f1b5e064a077ccf305f20e2404580450286051421a844324e6062409e84dd095e073c88a83c501de16343a68782831301140a287c70f06062209ec14505ea049409e8007035e13e43dc41af870e20dc3ea8163866604bc085c18b02160d1a077c1a50d320ff411e408b8116058c241816716ca0f8c07789fd246206c2045c527240a454c18c831b262606e40d783e5002610ac04581b3213106be92f81af097106e61ec933922be0aa20d9d2150bca0f220d8c9fd257a06be2f283ca8343025c080818b06e20a1c07d81e503f50646168876306b506260d28240830b0d248e483b50d7a06ba0c1c003036637dc7594115822a103420583f31db1045608a841107f641aa0bfc373123105f6187921c82f30f5c115836105c505d684d90930cce421a0a9c34d0c2208b2091c14d002904264a18b0081e7087c0bc814d0212332c63d894319b203cc0a984c1198503ce10f80f3184e051c1b98afd05860d5c28c818319ad0426542821f18f6042466c817501e6309ca2782f518b1042610f80f3184e31ec17a8c5902a60d4c6618503235e335c1d7850906961a2c08481470ef6446422986d515fa2fac05987bf02462e8a079c2b102fa03cc10f417d984e087c0a6817d1996087c0a38afd06ae2a141978487111e021c66c8cd709e62faa0bec21f02ea0df4197835706fe20d441b87d527ea330c0a98b55111a33620bcc14f043d054e63d8c5902a6309c1a9821f111e05e41d78cd9123a05d20bcc353111e335c10f814715fa513c38c8cd9049e332a0a9cc5918f60d4c10f815302f2051c4388afd19ae4f8c2d886bd0d6a03820bcc153043e05d463d8333081e20dc10f944f0b6233640708307075d05d60a38afc82a7053410f413586b24c62091c0a90c650426284888a820714640f640f3829e31ea073cb93080e0fec80c40e5a33a0fec208902a818b445409140c1828e284205cc29b00ca0a7205bc6c70171027e23281a0813b1ddc4dc409b91921d4204ccb4b166a22d45a24071974e01c466c40499566181c57f40418faa0ccc04a8d6d025a0a9a00bc0650f1100560a58015002e026417a814300ca0bfc020804907760ac404d836705ca06141d5409b862e16c4173404984560b8c1b5830d02321bec28788270fce35ca00ac01508de0a0c00b806503d24b8432680c502f24c8c008814b0f06112c1b78d5307ba0bc200ac0150091024628289028093052c04c4015802a050c00b806505fe0bd417e87890082026c15d877f2446415c0be80490121026e17e82f505fe005400b809b057e04d204dc0650f12026c97080910e22415a04dc0650f1246f48248469043101268cd8dbe808309cc12b82550b62093200ac0eb01ee020417a826904f646f40a1806504fe1e2400b809b00820054024817d01e2011a024c5dd23364d5a023c349255100560208423084a0f7400a8fb3034a09cc12b81090b620952020c5e3043241fc7d88eed081a0644175401780ca052c00b80f704f60a0c075873d0f1207042f1821920fe103477640178296148c020846f008e005c02483e307ca0f6404e8649088603e404f84832626072c25b82ad0e1d027634e81d70b0a1782024c46f0a4648cc25a92ab09061204060817f0335005e00b846f0a4617ec30a860f04460884108804901f2027425a84b92556120416791df1141027630786150a460f8c1ec844302a6120425b81b1059e1a82023c04108de052c0a1852300ca011c04e85fb0c2a19c43428049255623cc35d83e3054a17840a982ff11ce0be40e88481020212dc07d83d70dda342405587b909f202dc073921103f1027611480e5013a48cc1f28227013d011e237943d00ca011c03fc69d0d4619243c1404788de01942fd8047011a3e6c05f87f10411011e307861508de148c04d80f9048608749898013008e445490a925f059e110c35040418296050c291809b00ca07dc020807f038205d40dc80f30452090c3a59313031207ac322861b1f760c3c2ae83eb0852098412c8103242907ae04d85870b12127415e83e504b106e604d80f9246602741f183e50026)) (q (ReplayFast.packedGroup 6 0x223c09c81ab032a2bca0d5c139032632ec0cd832f06b2146c6268be103d209ac0d58c4b06de50fc5a641ab827206c40e0837d13620e1c10680e1106a1d94655419b833606c409c8a7b06b2223a0cdc1b10382066c0a38a168337066ca278c4a833706c40d541398326328409c81c083270d6439381c1032a06cc19983851356066c5758835106e146c94a90bf2176064c86487570eaa431c09d90af006238ac097862d0c5202bc0568ca3012603f40f9938f0f321aac3018548836729d40d8c14d038106be0d790950e3a428a0d7c71f0e36425a0d5c2cb0342295a074c51b06ca42ec3aa84450dda03a20d0c2f51895066e3ea88d483332bac0cac1470381064e0e080d3217642fc1be84d30a06326c0668ca525ca1bb437a80e988da0382066c5051946134c0e080cd028e2baa066c1c1019a13cc5ee4031906e1f5406985090e6638ac074834d032632943b7877b12f600c45754193906e1f540698e2b01d24ae4079808f01264ccc199812f135620d485d837d25260384029804115d5014e39390bb217e0ccc9c893d31a024c2494a944f00a603f4377862903861e5c15081f283230cd41ac8383106a146c2af88370faa46bc282888f0899063626e89b683131474166418786622862074c0e9172900c6651803117b9029e1ab88bb220100c60e0850906ae0ccc1be80d3070a3134043883709a6146c070881b216232945ca876f01520d34018892b22321d246258c9b0c22029c16a8c12822f05945ca4035829a0df40fb8aeb01c2002e282851906ae0cd43928c63070a2ecc1da91c9106a20dc2fe90bf02b61f5409d8815022e044403e8035001611443cb8793010e079c213881310561ab415b879482af0e7c0ab4097812e0e5a0abc18700ce034c0a282f7272a055a0c3c14b072d055e173837102ae4b1c0fd4157872e02cc07d839702ae01dc32f83fd0736025c0c583970cbe0ff41b4942103f5055e04b8157116642ec80981fa82af43ac0c540cf819e151208ec777083504360ab8c2682170cd419f827880ef0e740c4821f0322025c0868617023a1de4140884f00ee061c0c9824106e206340858f78832706cc1c5418182020cbc0c5411d8322062404b8302821b025c069811d0482062c052810d050e277c758818112650476069839b05161adc04b818b023a04341b8810103f60f6c1bf8835106e42ec3ea826509a6509a08ec11d06720aca0c8c191282a0622086c0d3021906460c4821f073a025c0a28041236e10b20c4c39d02eb01941cb410d821a0a1a0b5c32f012a04b20b4c097035d058e020815082af1b243668ce482a7410c33190448293050c109414186a60e1c14c8b25106a1354123413d80820382086c095072d03be04a8a8881d3025453a40e78b5a4caa072d0d3186d03562d0926c818f0f1488a81aa8187141c92140858a7a4aaa02fc05f04560d8c102405f86b20d540f74041828e0102022c48d04d9010604280c700be33cc02280e900820352022c0c722a60d4402f804519e6149c09280e50186223c92f81f907c606ea072c0c722a60d449028cf3008203940d8838a81cb0ccc1c180e5106e50dc19d40e5866605a41c14041a40a01140208527242a497c1f194130939031e0a28100810b0514080805f008a01040a18cf3028a149c04283a503de03a41fe939f018e20dca1b8328810b0d54199805f008a05140a180410a4e04941c188370faa432407282d121d64fd404240e586aa0ccc1c188370faa0ff4063808a81ab0d5419980cb870620dc3ea808a818f485492f8683093a478c21a84430f064e62045c08b02c5030e19981ef05460aac193408b8a060d1a02fc09700b7050c1cb4045828633cc0a28545119e1fb408080ab0dda017c2a288cf19e6051408083bb0fda1cb40208143024a022c02280cb00b6030c4f780c7057a0352063c435018e39e202dc14519e61fb437f87050a8a233c89b805b0196011402091b701ca0d3c0738db10a9a1b8c24e811f032605ac11a80be81cf032c1bc8527008a05140808545119e1cb40208cf3024a1fcc360914116ca1ee4063c0bf09f2031a072c28504fa1872065c05b03b2149c02287ed028a04042a288cf0e5a01040a18cf3024a03940658e7881cb497c07380d5837e0db416d835e81970eec04584dd09f22d940638435100e2c9406d93dc818f0eec0df836d1ae20b6c10489ef06bd016e2a288cf028a0c0a022c125028615144678145020233cc1dd808b01561cb402083d9266e137402d841d08a61f0c046830326ce1082020c14319e6051409280450e5a151446787ed0dfe44dc0a380ab018e032c37681010776017c181808b00820f6499b814909ba13b424180c300b60c148b080430ffa106416781db02a60a4202fc09705fe0e941d4819906660c2a020c0d5008a1514467814719e6051408083bb0fda1c1437f8143024a022c02f87c70786030c142804101f5017e0928143008a15144678147028a040467983bb01160c0c06a87ed226e1cb402f91b700ce1d641c388370faa11dc9558e7909f2058a02fc11f0c4a030c44d8193078a160c02f869702ad0356022852706f21514467872d00b6065426e914116ca110c1e38125028615141bc8147028a040467983bb032a35a404583030f8e4bec07d83c9028201061c3883700820a1a045c3a905a2223c16d80858466) (q (ReplayFast.packedGroup 6 0x3f342cf821d011f129c7c7408b879e0ecc2108d211f9e107404581b500c6023a05ac1930dcd023e2c085dd24b2155c7e884a522ca214c434822509124d040c986e0811734847e7803300a201d43d3919122ca3f447e982190422167c251923c80c71a447e94053803e00840298371022e0d4c04540538042014c1cb806305ea022e447818a80c70d5c0a182e680a7034c73e80970315008600f837d073a05c40c9839700a60ff41c388370faa022c0af8171072e0df410f83fd00c60de4092819303160dc414c835302e20e5c1be8387106e1f5404588390f3a20d440f880d03020d34395804101c21bec86a81130a8a02ac01080dd120e0cac07d81dd0c563f540a087290126023c05a85c10d962492010c5450a5a0de4092850b0e5613dc21f876b278610c424d852d06f21dac01092c902ba07c2031c1712701014e1ce865f00ee0df402981fb0326062c0b88397069a10b49cf8835106e42fc85d87d50116142c02082e716ee4c2407d862700c5014e0b8876d02c23f9407084c1068d007e07b8ab301d628f4143801f174e0ccc0298ba50a121dbc2798b73010e2e7c06a891b040a2e72029c35701d628f4143833300a620dc86487d5213a4f8c40a8103173a1af435a88f081ef051c1434053850e051c19993611565007e69d8835003e42ec0588b9f01d60a1c1be804101d22aca00fcd3b173a03ac51e82870a060ccc4968835106e42ec3ea80b11c5604bc5cf8093011e147400f81471565007e85d80b10a363134680930900a611e4379801e81e303a441a40eb829a0a1a05ec1d1022902e6238811c814f053c1cb408187b20682024c1f7014d009e04082f5073602e4013814305c5009e09180b9017a009c2808049043e09dc1dd878e809302f4032814300920f5c1da40bd80ca052205cc027073602e407580f1020201941ce821f06c202f2078c0eb0736009c080865f00ee14041b0878e81d703ac13b80fa81d702e4099839b004e019410f80eb04de0e8c1158001017903ae03280270736048c1f0862101d6034c0e0824d043e12243c486c70b8e427c9e5909081d7019405c81b1073902e6091839b04f20d5c06980b9235e009a053c1c30cdd009e1a381430246009c144827701d611ec032839d02020ccc07d82e7050e10e467c81df032220dc0fd81b908de49143248fdd06e202ac05340eb8246009c14482770cbe03ac03b810b02f103ae17a8080805b1b4410d40278102019409180d302860e6c3c482f501ee03c4075810107c21884199838707ae39d47998f6d1f1a3bcc8428fb5106a056c016807d009607cc01387a71089093e19e83290676093c1c6417982f204041b880fb05ce0c5c127c5190232400c8ca42478b0646ea122c333010d090e0e18a84847b0d343198d58846f28a46da8a34846b40740f3902a846707b480c40718c4201c40778f1a845b0f642b3422787d21732112c3e90721088e1f4838e84430fa41dc421d87d20f5210cc3e907a508461f49218803b101c00e42098b920072103c405003901b6036801c840b133400e41f788b200720fac403003907ce206801c83e3131c00e41ef87f600720f6c3f9003907ae1f9801c83cf0fb400e41e5882200720ebc40b0039072e2e5801c8387171400e4063840e018a062d099018903563b7824e808f1614023401188de004202ac05501a9065e3388196833f09f40cf41c1823629ca0dfc2c3032506ee1a0829e825b0cbc09641b98a0a0d120d9c3ff003906c60b2821e83570a340918292806f446401b87448143148c85283e503e2028406841a188ca229448d419b80922bf20cac09516e5054e34e8a85239a06540a9419981b63b020cad1cd0cca199c82540ef81de2e9a05fc0bf084a00720c9c065012d061600a839682731b1c3648c2e822b108c08a801c81130af400e40618112018208bc015012d007601a801d18d103361cf8066806b053c0ab403188f618fa00ec1c1029a007465281c1028e00d41aa803106660e1441b837d15d603340708117027246bc64d41398062328a08bc199038103360188333006a045c28c808711b60b5c53d4031838200d41aa8333070a20d485f8a75019a00c201ac03517b9045e0d88a75022e312c00e81c1194a20b4079411786660d4c1bf88370faa045c65191af1cfa14144b3881527c6326c6098b95011a1af48d48184822f007465281c11b7603ca081c385106a1c940ad85051cfa20dc3ea90bf0206318a01ac0350382064c2798ca2806b14140e0819312fa045c1ab80350ba203ca08bc01d022e07040a38af4822f07040a68035038225f46798af1142e045c6b28af2822f13cc0e04035832a00740e08035173625f408b84f31731045e08b8b96806b065457581c103260ddc391897d0272034c0ca837d06ae066c07081a11c0620d485f8d73035600d465141ab9976223c60d41a186ae0ccc9c68d730341066e0e08e03106e06ac183819a8357070441b90c9033621f464d419b86ee1c8c6514199860e328a0c9c01d194904e600e81c10272053453e4139838213cc09c8a7b25c22e6209cc1c112fa29d409c92e1172d04e653a819525c2045e08b8ab0803b066c09c801d06b214148578b94827304e4651401d8272328c0d58c13066a0d641c283350336064c41b87d5219220549c7808d0bf60664079851b189a00745ee41ab86b2) (ReplayFast.packedGroup 6 0xdaa0a4c35d235e04020a0c6c715ed04961eb91ae823f4e540a1804d812e197c04780770a0a1ccc1cb811f02d2243402640b9817200dc8dd412383ee03ca090c7810bca113c1b790ec822f045c76781ef20b1045e00e81e71dad00de2c281d90bae00da089c01f171903de0ec820281d71b1c57f40dd8ede3f92013c14d004d034e84081d72119033e28d86f7263102f605e90d3017502f62838162817702ec83181f31da902ee0d9801d1dcd02e633c85e2811f023c08082f5031d02d600080b5235e0eba05ac00106660ebc1738103062d023e0808397012e023c1c3883701f6014c0b5818a811f033c0a8408b8c420f84827407d8d9202ea037c1150a7a017602e81ef1dba0794838406b846a081c119405380a60402031c51d217e12f49c840619dda081c76a405d9dda07b476e405989820cda028c50708f6497c03084f6809b0e0445a833a808b0be42f1403f807e07cc0d98eba807f3afc00e901a806f00dc0aa803f008a06d40e8805100b201740f7801d206601347fc90190b02169486883d1206a3c548178691049215546d6902d0ab215dc0b685e704021fac378888080bb01441028eaf1d7a3b24191871b1d763b2c763858321a20f4434882491d123b142aa805d1b5a3b0a02ec5a700ba05542bb816d0bce1fac3fa81cd0de2067202cc05103e200dc20080591d5e3af4761805d0b4e079c75d90d11d12085c0b640598b5607bc00e901922ba2e0a028c0511d7e07bc814405183d607cc75e4045808a07cc0f790290d5240d2022cebd03d60112026d0310e3640ca01fc03f24e601340f9801d20361aa4813404d9d7606cc022cebf0d523b2a01fc5ad006e06d40e880451d5e013475d81b3007e15f475f84351d2601442ed857f0b023b0c763805908663b1202cc1550b4201542f387f70ffe1b0c94b40518d223b2a026c58300f6013475f925b03e23a2402884431d8a1fbc76186851d95014674485831d263bec07c807d072e2a043fc8ec5048e0eb41e2404da4b6434421a83d10d0e3a247498ec51d8605b48678054808b07440da81f3003a01140268ff71ff61a4492d404d836a0744022801d03e600dc0aa804d203616b4348824920461c6c81285db0afe407c2a784351bd6074410280511ea606d417f82f9238a408412e85a100aa08ec2f387ff0d862eea028c5ad0d22176c2a78249000e27c418082f90e2612c44fa8d42809b16b492d8583048e197c348868500f600dc81c85772076179c2d081551e2e03b40b682010fd60b2c44b88810d4a1bc431b9285207d011600e81f3006e409c820900524b6434421a83d10d0e3c847ae806f0f521e9c8a687f502da015482540379d4a00dc0f281f303de00747e480031f8a3f0c2d68063170500de01b8ea5009a3e3a01bc0451d4a00dc7e283d900a20c5a022c06b1fa23f4c0228fc900a23a9402c8489044a219443591910f6245947e284151f8600cc422846d01a60bea02cc0451f9201ac7e8871b1f9e16040478fc5082a3f0c7c78fd10e363f3c7e980511b463dd402c853b0a6e053443382fb22aa4cf492886b1097501ae75280bd00d601147e480511d4a10547e1803300ea1eb44348225091a3dd2035c1b51d4a02f40228fc900a23a9420a8fc300d63f3c690848b109221a4112406b808a3f2420b841524b201ac0458bcd0d1602e442a408b8b0216ac2bc8507268e2152035c0451f9216ac357858100363a9420a8fc30066014405a8489044a219c43591170f620884422857501a63f2c04b860d138d01162df871d1fa2037404580dd00a201ac2098fc3008a3dd2035c71f1f9e1c747e880dd1f1e16dc35785bf00a23a9405f858d1eea00bc07e80750f4e1eb4035886902420894165848928261b8434580b481bb02f4752408b836a022a05ec0371f89023e01b8ea480b31234112405180a2481c7c7405183e2016475284a300a101660f88fc90e3a01647e8408ba3b24aea02ccf8f094e3f142db8fc909461c7c7e98fcf244a47d49378fcd05960bd47dc85970472016495d8fcb033a15ac33087f51112089a028cf8f009a00dc7e284151f8600cc20b80030b5a3dd4246805101163f3c6908849109a447c3d89251108a1b2406c8fd31e9224842218fcb1f9a198c133408b8d5e47d442a858122d6006c17a84e7138d01460da82f9105247d47e7403783de023c1e7803700a203ac08a4051806e03740da808b079e01447e79259029e0534070851d0172497c5e6405180a202f2075c53d1fa503760288f75005e01d43d391911f1e129c1084069831a15ba01bcfd300a200dc7e1808b00d23f3c05ec0bd091e3dd205ec22510ca46441084069879e163405a8489044a21948c8821d0b32167c2d38fc91f9a3ee420c80bd00d102d635780b52239022e02883cf1fa212948b288571fa61ec406e80d3108a00bc7ba4037879e0ecc20e808b08e600dc7e884a51fa6037625c82fa806f0f3c1d984210b5610740458471006601443ad8da301ba06d42eb882900ea3f3c3d387ad0d5e4644434801b011e23fc10e82251f72167c2448fcd179a1b9c2f785f70a120d2c01b82ed23a903761e783b3084249647e7848b1a42212443480ea81170f3c1d98421006601440458843109221348c888690f62459403a8fd1036a16ac06e916b1f9e122c075c08f044903761e783b30842464420e80510cf6)))) (q (q (ReplayFast.packedGroup 6 0x513c1b340458196010602d802182ae0404010865f228e025c03b8387106e1f5402f4021819a0404033837d0f122ce40c98733070e20dc0c58021012a04b467980fa807f3ecc11485891f7500ae116802980820134032814f005200fc23588cd1a0a0114015806d00e2021417c81aa810b03148248207204d01c66828453064a1884148904f00e241247908d0303360794549819480db11ac29c8d05063a0182035c34d25aa446431986af0d4d00ae026803f08d6053c032802b00d60be414a406b807e01340158539005211ac0328d0500da0c741b7804500d644d418982f503fa4b52015c06d009a00fc235853900ca3414042852305ea0d340159119096e1c0c319406d809a00fc23580651a0a00a417a82f90c4a01b408681e51ded01b601f804d005211ac0328d05008a189484a810f14b601b477640858e164eda01fc029009a053c0328523007e14fc0c4850905ea02f407a91e11e160be417480ff034a043a01fc0dd005201340a780650082148c29d8007010a15bc25b8709007e029c05f87b909ee010c4749115078a10ec17a82f9092e028404c812103563bec0a940998eee0262050c0a103e6079483e40a19dd6075c7714099817e3c2c087812914b601b40c180d703963a2a01fc0290172011434980e5007d02160268065008213b42408099017201143498685010a29e405083e30036160c01f4099890213b4026853b01ba00340078029029e01940208115017e0bd41f184af1e16010c17c88b9024e170c53c80d101321e0411e80c70e860a540a981232395026605f8777013209ac062409986de02ac05f8f0b09e2001c1a7825305de0a5c190825b0d1a04a408383b1013228740698003165504a60b788e5143a081409c8ce68007000c0ff8f2d0e3a3cd2093c481017e22e40218f0b022a110c09387770d0219cc77d822914b602dc6be80d2824f045422180bf008612bc0068129039e22dc77d8243024d04a62218043095e031c3c0884b03563bec00541279d8207cc81b40dd81ba01340c68029024e011459e807280073fac0eb8002824f00a41e380be81bb1c5409a80dd002704a40938012826b01342918029029e019429f83c701e903fe84a81d7211103d605e80be81bb013429184b70ade1c5429d8007096210ac3e740738d2600fa014c04d00520bd49ff870b0a0e26ec23d85230d6a4904039813705f208540534029a7fe1c2c026847b0e2a141c4dd814f00ca148c2358433085e001c25882f50d6a490401491e1038e0be441f829501e901960a6804d81ba010402693ff05ea0bdc17c82e902a2009c00a83a724460902026c0dd05ea0bdc026802700ca03fa06ec13516aa0bdc06e410d821e0824086406180c2079400e9064826b0bdc0268065002e00443c140dd812e0372092c1f303d606cc76640f1846e283a06ec78300ca0542060c5e3006e43f2053c0a71c82079468c40a783e6075c68e404d872e013404783fc8017002c0538a6c8017002c09e8a1901ba2964a27859280170e5c54480c1001620b4542400b9512030406e8a5906e606fc54382cb027a28640b280f100162a02060c13d1432298c2d88a8101e2030454340f1866604f450c9361106e0d5c078839681bb04f450c80a714da0d5c1cb888f150e049453f820d09820b6c5448a8101ba298a092c397027a28640538a6d06ae223c5438905106a03a4544876f01aa2a0450281f0823f3ea4254907881830e5c060876f151103061cb8a630a3a0e1c41d879f023e1424060853f150a114c54480d514fe0b6c52c911b0bf6499c17f8a2c823f0e1c41b8353072e2a1c078d1af060e29fa060c45d072d02de1cb80a7147602dc19980c1147e04d4522876f148649e484e40c1824a2a040538a3b072e0ccc0788a450182074c51b939f106a03a40208a108183049454080a714760e5c19980f1148a290c0d380c081e30e5c06a8b55148628e418393f2816f0e5c0928a81016e28fc0538a3b01e2290c54a81471422069c1838a45106e3f942078a38816f029c51d80f11486049454080b7148a3f9451c8353235d03c60538a3b024a2a0419980f1147e0e5c2848a3b0a3a051c29f8a1108a60d5c09a8a451fca047c51c8a8505b60e0c51b883b22361e7c2fd926705fe289209ac397028e2844106944f146e0bd451c40f194760e5c4388a37028e03545088a4501e24e7a092c125014e28ea092c12514862a5409e8a1102070d5c2608102824b049451b8397069604d451c84e91286291209ec147072d04d60928a370b62284409a81e1148904d61bc81be824b0e5c0a38a1106ae223c2438a43148a1424290876f0a7e11940f8411f88d64e54237928081970fd41fb82e2812f025c0a2808e812f05140a18097008210b202fcd6d00a5016628b8134809b0544026805902790136026809703023a8402f80ca809b4e540268011823e0494008815d0a5227dc0b19158802305840a48733002a4e542378125011e4f0c6f7815f10ea00420afc15d023e04940af91fd02c7197c05a4161829200540ae93950216049408f808f07ae0b048d7824e82bf05243998015004e04941b9875d278637bc311831482bb4e5409280590619052632f807706e605241db91fc8293197c03b814186fa023a092c65f024a491403b4125868e4e54047811f024a0b8c0a083d727c504960a4808f024a) (q (ReplayFast.packedGroup 6 0x56c26c8573012624542f488950c15000e0018073806a017e05080e080ab02d4719404b8006010601a80a103e20382006c0a10015000e02f804b00aa23a48698003012e021405083c701f60b140d7810b0ec20332001c04b00be01541e2909911d2434c01485e5035e02240018437033e0c0a001c04b0052017c02a83c50bca02140508003030e017c025805511d2434c0d78099213201cc04280eb15ed000e02f804b00aa23a48698029078a17940d78089222a00341e390991fbe028409980b7022a002c05386810f7a02ac162824b0462030c08980410005030e07792c7110d010638d8040816f01dc0d740a7823a1a72039ce8d03ca3cb202fc07f009602ec038807f0096043c03980be80ab01fc07b404b88ce4cdc479943d0cf20482022c8fb01ae036c74a40419e223a3c797828f1e0500f61488044807302f4223400d801a07bc01e400d801a00e401e81f320d900f600680391db607ac7704039801a00f403b805e801b00e4006803d80ee3bca006c01d001900e600681b3003a3b82006c0a7001a395470d85830549003600680a7008202dc025803900da3f7c21a8433115a019c01e8054809700e40368fdf086a10bc061909921a63cac7c38fe91ece42347d780fd02aa012c15c8898816f010403b90688083003402081f320c1010600680a70072010406880c321a602da020c00d014e0104068c067016d01567f48f67211640348468f8700aa433c1054041885210ec21e84df001a029c1f18041016f07cc83d4041817a01f40508fdf0b06461486981c90086083c06786af146243ec34982291df602dc0f980ec801b029c01c8ed31dd234942c183c5079202d400688a7018a490c217925b00fa1a4c02040a7807207947698d2503ae3b8438f8eef00db23a405e842f22e101ae0358edd03d63b9a035c1f303de41ba02bc5a90029013605e807c808b013480e801d1d81003e03b800f00da004405c8117222a1a1400a874b0e7604fa007c045115a003c39d812500da01c403b8007014e02fc7ef91151f8e3e6c249800d0c7e1ee41f38089012e1a3407c8efb03aa076c04282f5257601aa022c0770061003e05080450d1a19cc04c812500e201dc05f8fdf222a3f1c7cd849b019e003c006928d115a0f9c0738057010a034202bc343061e015a022c12500ee02fc88a8fc7019e00341f3804503e20bea092c5ad0d0a005208bc125022d04d60ec86a880df01bc46e411d88863bea034c0c505ea04742a58583083a01a415480970029047608e84b90b560bfc2ee411d823a025c034411d85ea031408e85ab0551047606284b30f96048433c92c281ef01e4067847b16ca03d40638097023a031490a85b728260bd48f040c788f64cdc23d8129019e02d40638b65014e0ad40e293fe81cb031c00a84ed0fa1031e062801501820b1a031d0bb2612189c031407988f604a2018c03100f20564a1e8079806200a406380a7022a02fc08e80c501ca02d49ff847b019e01e443f85b70dae097c8b840e5a22a02fa063c0310d0a1a2433880f501ca02ea018c0c50062016c03e873b0e86033c063813701ee068c31940f78142021401881350272031402d807d0e861cec06780c701ee50f209cc0c500b601f43a1873b019e031c2c481390c3e17bc47941398b12458c00680c500b601f43a180d326fa07a48c581ac826f0f7c39a41358062031402d807d0e861cec0679125018f016c06380bf01e30054060847e806303143a580f1002a029c05f9115016a00c2078d43d032e23ca035ca2701e1009e0138294800301ac000412d93760002034c069000104a6920800081030204000406380c60002028c0510001027604e800081d303a4000412783420002090c18d0001047608e80008187030c000409f813e000206ac0d50001046e4778000821f1ebc000410d89e60002085c6350001041e18380008203113c00040098012000207fc8df000103ee4be800081eb0eb400040dd940a0002069c68b0001033e35a8000819b0fbc00040cb879a0002062c51d000102f628f8000816b141c00040a1829a000204cc7770001025e3b98000811f1484000408b8ede0002044c77d000102160a3800080ff11ac000407d8a7e000203bc53d000101c629d800080df14e4000406d8a6e000202dc5090001014e1028c74809b07941038eba808b05c43a540419d8607cc81c403788ca0002010c4210111005e48d8000802301bc000c021072e052c0088000802b178c01b85da800300040108397002e009c0ba808a800300841cb800102960402008c0210309000600881b500420e5c000837d002a023c1604015808a07ea008c021072e090417f818e80030114026837d008200040088015111e0bd415140118c9201140268021072e11bc00880530a0a0104000837d0cbe009c0ba91c9076a1af42fd831500fe02d423d849b093a151c17f927280a70114026814106fa014c1b8807d031501361be80210cbe05d40fc808f00ed0116022837d0e9e016c19a8041009a209418f404d8a360df43a7805b066a00840ba878306b20e5c2378027277e189c0bb40458e9e0df402680158042016c1cb801502160404022804105ce07ec067837080cf229c006918480cb088c1ca936880bf07bc83a405b80420e5c0ba805b023600840c7839680b70bd40108175072e046c0fc80410426) (ReplayFast.packedGroup 6 0x25c2b8834d06fa16c414c807308f603dc01b81c300920b642fd86bd00a61c8426b80330abd01a61be85710166074c17a8871015e16c462d403d86660d5c1c1806d106a20dc3ea8077007a02a466393f5185201a405785b105ea316a034c3d900d2019a054c767104a02ba01ec1f1040a01cc01e8cc6807f037400b8037024e151c128803e80170d2417f80a88003016c04580170001000e001800a804f000c01340bd8006039205dc00301e100560018014807f000c01f400d8006048c006404980920032028c0bd00a102d60d4800c8143028407740b3814203a2043c0870019001605e8004808b011400640af81420bea011c0a1004502b600180c08153000c0508d58814f313400640a5a15e003204fc0a105890276503800c8033028400c409ba1de003204ccd650019025600180a11a09024e050914e811f02b40064089815e0032041c095001901fe059800c80fb0284052407b81c6003203cc0df001901d6001861a80df000c3c0403d80ba00f2036c05b002e001a02bc003014200dc03683d9018e0272029c6d900f601e2025c10502fa05cc025401d8006014c02b81350039011e05a804680db00dc0d64065806e23ca031c0370bf1018600180a680ab11f402a4059806e4d5a004c0350011014e00185e28097000c0d5400b814200dc0058d851ae602ac013810d1096196c3688fdd08964a340238d6d1989011e1578128804f028400580a5004e316a01ec06100c500ce05086ed09524ffc0704009805a011c069808518fe2b840048c75007a310404980a109824fd44178032807b02840048047005a021457080d318fe4a6c37b803309d6014a004c0a1001600b4023808515c2034c63f8003018e00cc94d935f188202ac00480a5004f0be40138efa80130284016800b008e034c63f800301e6021457080c700664a6c620929517a20dbc9af80ab0dea03a4454834d289607a45a185c724561af40f881010bf6028c04d872f0c4e0b82000c0bd00b6000c04580d5021a02a402c8009000200f2023c03700c100b60258037005a01b405f402d814201d4019808515c200b4620871900de301c17f8b42805b028403a8033008e02d403e808515c2012c1df83bd00da019463f808f18fa002c00180f3047e0be45a185c700fe1b44016817f08fa196c0dc8da717a101fe050800301920fc40d5903703323c6203ec037009501d60259339008d01b6025804700da03dc20c807880db02840368c41006601d40428ae10e320bfc603407580da31045a1809900df028437d8047016a000c079800b18fa35945c6806518fe1c6408c8d730612301c3f087e3052e0d240dc882309e2143c4838bd080db011c0328c7f011e000c1b992c905f245ac9fe85dc80970284023800301e6019463f808f00d60304025822f03e200ca035c1c3014202d40f8803301ee11ec0088077085e398c2ca404780a602840058c7d0a0a0d0463a908f117a1f6c098808d116a301c00180f31aca2e340328c7f011e01ac023806d18820dcc17992ce80db0284035808515c231f463a908f116642fc45a8c071ae600cc01b83d900d101ae050808515c231f463a88b5180e423c45990bf05ea31046b9803300cf00dca1e40658142000c63e808515c20d943a78781011200cc04f800680c301dc00340438086020a02ec365013d00ee06e8006803b074412e4007800e01ac05d801d007641fc0f98eec807707940eb8ee6803b019c07a90d2800f019400e807500ba01f4030800700de01b47ef88ad034a01fc0f28ead1dee00ec74d407fa12a3fb401d8f8880fb34d40f28e6280eb019403080a1003a01d42548033018a485447481ae80eb3be40f2909680cb019403f80a1003a129c078803280cb01fc050806501e200d407080c1023d019603f804a806700d4070401d80663eb401b801d1f620794751401d80663eb401b8ea31b36367400e81ef1f4a3ea48698067009f02d42c5403380663e9403e8fb100663e940278ea30006037400b8fb300b63e4c0de80751f6a18e42c48f071f76036c7db866500c901d67d880030cce03ca027c04f03ae3ec2027c03300fa3e92019c0a11d4600cc0fa83b308a6030c783800b01b23e8c7a38ffd1f263dcc2be80bf0256168c4268f990f62013c0db80748187036c005407d88a602f403e858301963a8c0218f0701b6003201ec0a1007902de35e80ce808b23ec0228efd01b23a3a053c3a1004d02761628908813302145704097800603ca048ce0321ce363a02cc0c100ae36fa025c5ad0029000e042804b08ce0164069809115fe02640488059011e012c233809701fe034c07d8003001a09142608bf48133000c048804b00b2023c04b80ff08ce034c01a84c1190d024602c80910096023c04b80ff000600d42608c7481270bd460340918006024419a81028123012c02c808f012e03fc07d808515ee024443e88bf0f46459c55d4091810a00d45704059806a021402c8ae100b2012c01a80030122027463e409198fe022628283410e4a146437a836501223e542229211118a232c3ea84490fce06ec09d4059809602741998003001a024c04c805906ae197c04440998666000c049810319b5024e0428109000502261998385106a42ec85f851918c635bc08884ab0112111466d408986660e1441b90c90faa1e8c41a87250a0a47246b68815271e))) (q (ReplayFast.packedGroup 5 0xdc0f8400f80b6022c00b81f0801b000c57f4001806a0024000802b00060ccc0068353081e20dc57f91af020e2bda006c00315b100260018035001a002401b800f0dee1bd402f802915b1003e0018b00801300d4006800900be191c003400980060024006c003006a2b84001800f00062c0469d8035106a42ec058805f0eaa134c41c879d106e1f5400680970c4e0ccc09780650006070c9c58721016e2bda006c38700060034007c35916010036001883521761d4c58040098dea2c02003c00701ee0102003c003010a081457b4003801e000c01a800d001200541ab8333000e022c1c288371076025c089801321921f04436808300f202ac03f806b17da00740084015800e022c0164009800e005400483650e4e003419985711c0642fc85d815b106e20ec04b811327224f4c9848d010faa1f043cf8083016a023c04480fd0c5218b4377807b009200bc0f14015801a01f40508097038601dc0088f248007003c01b800301a6005407b805d0142331c0488008802b003c001803500fa00dc069805b00be013400a8009066616c463180ab004d005602f86f526be02ac04e804500c20be43884003800600d401b80f7005a0d5c009c097022602640094003806a0dec0118519002a122406e806f005a1d3c1ab80a70ae242fc04b81131c06026441b8bed0faa000a00ac023006a0dec01683570206007c009ccc50a060292008c0bd0081003e004800f0022016c04580170022003c0458006802300c400881f100450046018800f0e5a004c89781e91096245c32d8377012e0044055913b0aca098a008c0ad001a070c012807700e200447208e78802700c4007872d00260064010807f012e070c0038025017202b42a18014804b003404a8f6080430d5c5f691af17c900661be80f70e5a04b4219804f01260092009c133013e0064010812d00a20f940094021813e0f1c05d80bf086a0082018c00f026600dc019802307b203dc01880670236242432a8583059e212c04f80628067003c2cd803706660d5c6c280ab0da200cc425865b08964a3408184c1008e3312019c59b01360ccc0818bec801f0df4007806f0ae242fc85d80332722111405580230102001a019c03306fa003c0378133198e00ec01e84c1004500f601b81210102015c1ec816702361c54021803e80770df4037800680670df4007806f0075003e01e834d06660d5c1be8571070642fc0598097107620e43cf879d00d230a40198c5b00a601cc0438d6f0e2e2fbc05581e906de00ec2048b630b8e249435e81010bf6003c33480a30c4e1cbc02c863280a74ce4014403386660d5c1c188390f3a20ec3cf88371036) (q (ReplayFast.packedGroup 2 0x141404c8e7d003e2b24003865b10960ddc17a8def27860014889885100ea03240bd8b25011a002a003c003006a000404b8011000e002402f800f001a39f45648099003e14141998439070a0ed48e491af106e17ec35e8af70faa195402a849d092a20541de808d05a6006c025927b0b6e00e2008c03500be) (ReplayFast.packedGroup 0 0x10a000c01a8ae1000600d4004872d0002017c04b800f001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35950 : (runProg 6 (evenMask 217) (s35950,get4 s35950 0) p35950).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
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
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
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
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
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
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 53] [60] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 54] [60] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 57] [60] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6655 := (m.poolC false [51, 53] [60] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h38 h44 h60 h64 h76 h80 h92 h102 h103 h108 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u80 (R u76 Z597 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z603 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z608 76) 80) 92)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s35950 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3512,(R Z7575 u24 24),(R u1 Z3 1)⟩,⟨Z1115,Z4689,Z1115,Z1115⟩,⟨Z1830,Z5580,Z1830,Z1830⟩,⟨Z2743,(R Z6480 u24 24),Z2743,Z2743⟩⟩,⟨⟨(R u1 Z206 1),Z3765,Z7809,(R u1 Z206 1)⟩,⟨Z1242,(R (R Z4870 u38 38) u102 102),Z1242,Z1242⟩,⟨(R u109 Z2121 109),Z5732,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2875,(R Z6700 u64 64),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4217 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u92 (R u76 Z1456 76) 92),(R (R Z5284 u38 38) u102 102),(R u92 (R u76 Z1456 76) 92),(R u92 (R u76 Z1456 76) 92)⟩,⟨(R u45 Z2335 45),(R (R Z5966 u68 68) u75 75),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3038,(R (R Z6905 u24 24) u74 74),Z3038,Z3038⟩⟩,⟨⟨Z930,Z4494,Z930,Z930⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5438,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2550 113),(R Z6210 u74 74),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3312 u124 124),(R (R (R Z7237 u24 24) u64 64) u74 74),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3574,(R Z7648 u24 24),(R u65 Z29 65)⟩,⟨Z1139,Z4782,Z1139,Z1139⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z5618 u38 38) u102 102),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R Z2784 u102 102),Z6560,(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3827,(R Z7848 u64 64),(R (R Z295 u78 78) u102 102)⟩,⟨Z1278,Z5195,Z1278,Z1278⟩,⟨(R (R Z2188 u74 74) u108 108),(R (R Z5757 u38 38) u102 102),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z2891,(R (R Z6770 u68 68) u75 75),Z2891,Z2891⟩⟩,⟨⟨(R Z536 u12 12),Z4298,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1493 93),Z5317,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2411 109),(R Z6010 u68 68),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R Z6981 u24 24) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩,⟨⟨Z967,Z4536,Z967,Z967⟩,⟨(R u80 Z1652 80),(R (R Z5476 u38 38) u102 102),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u49 Z2588 49),Z6352,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3337,(R (R Z7339 u24 24) u75 75),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,(R (R Z7666 u24 24) u64 64),(R u65 Z67 65)⟩,⟨(R Z1171 u24 24),Z4808,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u103 Z2021 103),(R (R Z5654 u38 38) u102 102),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2817,Z6606,Z2817,Z2817⟩⟩,⟨⟨(R u103 Z333 103),Z3880,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u92 Z1337 92),Z5230,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u60 (R u44 Z2245 44) 60),(R (R Z5797 u38 38) u102 102),(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨(R u60 Z2949 60),(R (R Z6823 u24 24) u68 68),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R Z776 u75 75),Z4362,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5363,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2490 49),Z6050,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3198,(R Z7060 u75 75),Z3198,Z3198⟩⟩,⟨⟨(R (R Z1011 u24 24) u28 28),(R (R Z4593 u38 38) u102 102),(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨Z1754,Z5521,Z1754,Z1754⟩,⟨(R u60 Z2639 60),Z6396,(R u60 Z2639 60),(R u60 Z2639 60)⟩,⟨Z3395,(R Z7500 u64 64),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3691,Z7743,(R u65 Z127 65)⟩,⟨Z1199,Z4837,Z1199,Z1199⟩,⟨(R Z2055 u39 39),Z5693,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2841,Z6668,Z2841,Z2841⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4015 u38 38) u102 102),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u92 Z1388 92),(R (R Z5259 u38 38) u102 102),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u109 Z2316 109),Z5845,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z2993 u124 124),(R Z6858 u68 68),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4434 u38 38) u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1567 29),(R (R Z5388 u38 38) u102 102),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2517 113),(R Z6122 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3255,Z7146,Z3255,Z3255⟩⟩,⟨⟨(R u29 Z1051 29),(R (R Z4614 u38 38) u102 102),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1800,Z5549,Z1800,Z1800⟩,⟨(R Z2678 u124 124),Z6438,(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3462,Z7542,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3528,Z7606,(R u1 Z12 1)⟩,⟨Z1122,Z4714,Z1122,Z1122⟩,⟨Z1834,Z5601,Z1834,Z1834⟩,⟨(R Z2755 u38 38),(R Z6488 u24 24),(R Z2755 u38 38),(R Z2755 u38 38)⟩⟩,⟨⟨(R u65 Z233 65),Z3793,(R Z7816 u64 64),(R u65 Z233 65)⟩,⟨Z1247,(R (R Z4875 u38 38) u102 102),Z1247,Z1247⟩,⟨Z2136,Z5737,Z2136,Z2136⟩,⟨Z2879,(R (R Z6719 u24 24) u68 68),Z2879,Z2879⟩⟩,⟨⟨(R u14 Z476 14),Z4226,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 Z1474 29),Z5296,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2358 109),(R Z5978 u68 68),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3044,(R Z6947 u24 24),Z3044,Z3044⟩⟩,⟨⟨Z934,Z4513,Z934,Z934⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5449,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2554 113),(R Z6226 u74 74),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R Z3316 u124 124),(R (R Z7282 u64 64) u74 74),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,(R Z7652 u24 24),(R u65 Z34 65)⟩,⟨Z1144,Z4788,Z1144,Z1144⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5624 u38 38) u102 102),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2789,(R Z6568 u64 64),Z2789,Z2789⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3858,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u93 Z1292 93),Z5203,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2199 44),Z5770,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u49 Z2902 49),(R Z6801 u68 68),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4322,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1497 93),Z5322,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6015 u68 68),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7015 u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z980,Z4550,Z980,Z980⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5488,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2602 113),Z6366,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3352,(R (R Z7369 u64 64) u75 75),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z88,Z3637,(R (R Z7677 u24 24) u64 64),Z88⟩,⟨Z1179,Z4815,Z1179,Z1179⟩,⟨(R u103 Z2025 103),Z5662,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u103 Z2821 103),Z6616,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u103 Z342 103),Z3884,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1358 u74 74),(R (R Z5238 u38 38) u102 102),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u44 Z2253 44),(R (R Z5802 u38 38) u102 102),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u60 Z2959 60),(R (R Z6827 u24 24) u68 68),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u80 Z812 80),Z4381,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1531 93),Z5368,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2505 49),Z6070,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3207,(R Z7083 u24 24),Z3207,Z3207⟩⟩,⟨⟨(R u92 Z1017 92),(R (R Z4597 u38 38) u102 102),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R Z1761 u102 102),Z5526,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2647,(R Z6404 u24 24),Z2647,Z2647⟩,⟨Z3417,(R Z7506 u24 24),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z151,Z3729,(R Z7762 u64 64),Z151⟩,⟨Z1230,Z4848,Z1230,Z1230⟩,⟨(R u103 Z2063 103),(R (R Z5708 u38 38) u102 102),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R (R Z2862 u24 24) u64 64),Z6676,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z383,Z4026,Z383,Z383⟩,⟨(R u92 Z1395 92),Z5266,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2320 109),Z5853,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2997,(R Z6869 u68 68),Z2997,Z2997⟩⟩,⟨⟨Z898,Z4449,Z898,Z898⟩,⟨(R u93 Z1581 93),Z5401,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2522,Z6146,Z2522,Z2522⟩,⟨Z3261,(R Z7162 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4619 u38 38) u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1818,(R (R Z5554 u38 38) u102 102),Z1818,Z1818⟩,⟨(R u49 Z2687 49),(R Z6448 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3467,Z7552,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3540,(R Z7622 u64 64),(R u65 Z21 65)⟩,⟨Z1128,Z4769,Z1128,Z1128⟩,⟨(R u44 Z1838 44),Z5607,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2769,Z6536,Z2769,Z2769⟩⟩,⟨⟨(R u14 Z255 14),Z3810,(R Z7836 u64 64),(R u14 Z255 14)⟩,⟨Z1251,Z4888,Z1251,Z1251⟩,⟨Z2156,Z5742,Z2156,Z2156⟩,⟨Z2883,(R (R Z6730 u64 64) u68 68),Z2883,Z2883⟩⟩,⟨⟨Z525,Z4238,Z525,Z525⟩,⟨(R u93 Z1485 93),Z5301,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2383 45),(R Z5990 u68 68),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3048 u124 124),Z6969,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z943,(R (R Z4519 u38 38) u102 102),Z943,Z943⟩,⟨(R u80 Z1640 80),Z5459,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2558 113),(R Z6244 u75 75),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3320,(R Z7312 u75 75),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3596,(R Z7657 u24 24),(R u1 Z38 1)⟩,⟨Z1148,Z4793,Z1148,Z1148⟩,⟨(R u103 Z2007 103),Z5638,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2796,Z6580,Z2796,Z2796⟩⟩,⟨⟨Z306,Z3868,Z306,Z306⟩,⟨Z1307,Z5212,Z1307,Z1307⟩,⟨Z2232,Z5777,Z2232,Z2232⟩,⟨(R u113 Z2927 113),(R Z6809 u68 68),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z4335 u38 38) u102 102),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1502 29),Z5335,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u44 Z2440 44),(R Z6022 u68 68),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7029,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z986,(R (R Z4556 u38 38) u102 102),Z986,Z986⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5501,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2612 113),Z6378,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3359,(R (R Z7387 u64 64) u75 75),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3644,(R Z7683 u24 24),(R u1 Z92 1)⟩,⟨Z1184,Z4824,Z1184,Z1184⟩,⟨(R u103 Z2029 103),Z5670,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2828,Z6654,Z2828,Z2828⟩⟩,⟨⟨Z347,(R (R Z3939 u38 38) u102 102),Z347,Z347⟩,⟨Z1376,Z5243,Z1376,Z1376⟩,⟨(R u44 (R Z2264 u12 12) 44),(R (R Z5807 u38 38) u102 102),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z2965,(R Z6842 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4402,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1553,Z5376,Z1553,Z1553⟩,⟨(R u113 Z2509 113),Z6082,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3232 u64 64),(R Z7106 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u92 Z1024 92),(R (R Z4601 u38 38) u102 102),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R Z1787 u39 39),(R (R Z5533 u38 38) u102 102),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2661,Z6418,Z2661,Z2661⟩,⟨Z3428,(R Z7510 u24 24),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3739,(R Z7786 u64 64),(R Z163 u12 12)⟩,⟨Z1234,Z4854,Z1234,Z1234⟩,⟨Z2073,Z5715,Z2073,Z2073⟩,⟨Z2867,Z6684,Z2867,Z2867⟩⟩,⟨⟨(R u80 Z393 80),Z4042,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u92 Z1440 92),Z5273,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u109 Z2324 109),Z5868,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u60 Z3003 60),(R Z6876 u68 68),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z908,Z4463,Z908,Z908⟩,⟨(R u93 Z1591 93),Z5411,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2526 49),(R Z6166 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3294,(R (R (R Z7176 u24 24) u74 74) u75 75),Z3294,Z3294⟩⟩,⟨⟨(R u93 Z1083 93),Z4652,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1822,Z5566,Z1822,Z1822⟩,⟨(R u113 Z2713 113),(R Z6460 u24 24),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3493,(R Z7560 u64 64),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3563,(R Z7643 u24 24),(R u65 Z25 65)⟩,⟨Z1134,(R (R Z4775 u38 38) u102 102),Z1134,Z1134⟩,⟨Z1856,Z5612,Z1856,Z1856⟩,⟨Z2778,Z6550,Z2778,Z2778⟩⟩,⟨⟨(R Z270 u38 38),Z3820,Z7844,(R Z270 u38 38)⟩,⟨(R u29 Z1255 29),Z4897,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2184 u74 74) u108 108),Z5752,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z2887,(R (R (R Z6752 u24 24) u68 68) u74 74),Z2887,Z2887⟩⟩,⟨⟨Z531,Z4270,Z531,Z531⟩,⟨(R u93 Z1489 93),Z5306,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2395 45),(R Z5998 u68 68),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u60 Z3054 60),(R Z6976 u24 24),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z957,Z4530,Z957,Z957⟩,⟨(R u80 Z1646 80),Z5471,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2578 49),(R Z6286 u75 75),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3327,(R (R Z7331 u64 64) u75 75),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3616,(R Z7662 u24 24),(R u1 Z42 1)⟩,⟨Z1165,Z4801,Z1165,Z1165⟩,⟨(R u103 Z2013 103),Z5645,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2809,Z6592,Z2809,Z2809⟩⟩,⟨⟨Z321,Z3876,Z321,Z321⟩,⟨Z1327,Z5221,Z1327,Z1327⟩,⟨(R (R Z2239 u75 75) u108 108),Z5782,(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨(R u113 Z2939 113),(R (R Z6817 u64 64) u68 68),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4346,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5347,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u80 Z2476 80),Z6030,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3182 u64 64),(R (R Z7041 u24 24) u74 74),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z993,Z4566,Z993,Z993⟩,⟨Z1736,(R (R Z5512 u38 38) u102 102),Z1736,Z1736⟩,⟨(R u113 Z2616 113),Z6386,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3382,(R Z7489 u24 24),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3665,Z7733,(R u1 Z102 1)⟩,⟨Z1195,(R (R Z4829 u38 38) u102 102),Z1195,Z1195⟩,⟨Z2049,(R (R Z5676 u38 38) u102 102),Z2049,Z2049⟩,⟨(R u103 Z2832 103),Z6660,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z360,Z4006,Z360,Z360⟩,⟨(R Z1382 u28 28),(R (R Z5249 u38 38) u102 102),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z5813 u38 38) u102 102),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2989,(R Z6850 u68 68),Z2989,Z2989⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4422,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1557 29),Z5381,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2513 113),(R Z6102 u74 74),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3242,(R Z7115 u24 24),Z3242,Z3242⟩⟩,⟨⟨(R u92 Z1033 92),(R (R Z4605 u38 38) u102 102),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u103 Z1796 103),Z5540,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2673,Z6430,Z2673,Z2673⟩,⟨Z3455,Z7531,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3759,(R Z7796 u64 64),(R Z167 u12 12)⟩,⟨Z1238,Z4862,Z1238,Z1238⟩,⟨Z2083,(R (R Z5720 u38 38) u102 102),Z2083,Z2083⟩,⟨Z2871,Z6690,Z2871,Z2871⟩⟩,⟨⟨(R Z402 u68 68),Z4202,(R Z402 u68 68),(R Z402 u68 68)⟩,⟨(R u92 (R u76 Z1447 76) 92),(R (R Z5279 u38 38) u102 102),(R u92 (R u76 Z1447 76) 92),(R u92 (R u76 Z1447 76) 92)⟩,⟨Z2329,(R Z5958 u68 68),Z2329,Z2329⟩,⟨(R u60 Z3008 60),(R (R Z6883 u64 64) u68 68),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨Z925,(R (R Z4478 u38 38) u102 102),Z925,Z925⟩,⟨(R u93 Z1595 93),Z5432,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2530 49),(R (R Z6186 u24 24) u74 74),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3305,(R (R Z7215 u24 24) u74 74),Z3305,Z3305⟩⟩,⟨⟨Z1102,Z4671,Z1102,Z1102⟩,⟨(R u44 Z1826 44),Z5573,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2731,(R Z6472 u24 24),Z2731,Z2731⟩,⟨Z3501,(R Z7569 u24 24),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3517,(R Z7576 u24 24),(R u1 Z5 1)⟩,⟨(R Z1116 u24 24),Z4690,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1831,Z5593,Z1831,Z1831⟩,⟨Z2745,(R Z6482 u24 24),Z2745,Z2745⟩⟩,⟨⟨(R u65 Z221 65),Z3767,Z7810,(R u65 Z221 65)⟩,⟨Z1243,(R (R Z4871 u38 38) u102 102),Z1243,Z1243⟩,⟨(R u109 Z2122 109),Z5733,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2876,Z6704,Z2876,Z2876⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R (R Z4218 u38 38) u102 102),(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R (R u92 Z1461 92) u124 124),Z5292,(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z5968 u68 68) u75 75),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3041,(R Z6915 u74 74),Z3041,Z3041⟩⟩,⟨⟨Z931,Z4498,Z931,Z931⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5441,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2551 113),(R Z6212 u74 74),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3313 u124 124),(R (R Z7264 u64 64) u74 74),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3575,(R Z7649 u24 24),(R u65 Z30 65)⟩,⟨Z1140,Z4783,Z1140,Z1140⟩,⟨(R (R Z1869 u68 68) u108 108),(R (R Z5619 u38 38) u102 102),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R Z2785 u102 102),Z6562,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R Z296 u102 102),Z3829,(R Z7852 u64 64),(R Z296 u102 102)⟩,⟨(R u93 Z1281 93),Z5198,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2189,(R (R Z5759 u38 38) u102 102),Z2189,Z2189⟩,⟨Z2892,(R (R (R Z6778 u64 64) u68 68) u75 75),Z2892,Z2892⟩⟩,⟨⟨(R Z537 u12 12),Z4306,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1494 93),(R (R Z5318 u38 38) u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6011 u68 68),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3105,(R Z7000 u64 64),Z3105,Z3105⟩⟩,⟨⟨Z969,Z4538,Z969,Z969⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5477 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2589 49),(R Z6354 u24 24),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3339,(R (R (R Z7342 u24 24) u64 64) u75 75),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3632,(R Z7673 u24 24),(R u65 Z68 65)⟩,⟨(R Z1172 u24 24),Z4811,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2022 103),Z5657,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2818,Z6608,Z2818,Z2818⟩⟩,⟨⟨(R u103 Z335 103),Z3881,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u92 Z1344 92),Z5234,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u44 Z2247 44),(R (R Z5798 u38 38) u102 102),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u60 Z2950 60),(R (R Z6824 u24 24) u68 68),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4366,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u93 Z1527 93),(R (R Z5364 u38 38) u102 102),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2493 49),Z6052,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3199,(R Z7062 u75 75),Z3199,Z3199⟩⟩,⟨⟨(R (R Z1014 u24 24) u28 28),(R (R Z4594 u38 38) u102 102),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1758,Z5522,Z1758,Z1758⟩,⟨(R u60 Z2643 60),(R Z6398 u64 64),(R u60 Z2643 60),(R u60 Z2643 60)⟩,⟨Z3397,(R Z7502 u24 24),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3696,(R Z7747 u64 64),(R u65 Z130 65)⟩,⟨Z1200,(R (R Z4840 u38 38) u102 102),Z1200,Z1200⟩,⟨(R Z2056 u38 38),Z5698,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z2843,(R Z6670 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4021,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u92 Z1390 92),Z5261,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u109 Z2317 109),Z5846,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z2994 u124 124),(R Z6860 u68 68),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4442,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1568 29),(R (R Z5389 u38 38) u102 102),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2518 113),(R Z6124 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3258,Z7150,Z3258,Z3258⟩⟩,⟨⟨(R u29 Z1056 29),(R (R Z4615 u38 38) u102 102),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u103 Z1808 103),Z5550,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2679 u124 124),Z6440,(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3463,Z7543,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3531,(R Z7611 u64 64),(R u1 Z18 1)⟩,⟨Z1124,Z4718,Z1124,Z1124⟩,⟨(R u44 Z1835 44),Z5602,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R Z2757 u38 38),(R (R Z6490 u24 24) u64 64),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z244,Z3794,Z7833,Z244⟩,⟨Z1248,Z4883,Z1248,Z1248⟩,⟨(R u44 Z2150 44),Z5738,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2880,(R Z6725 u68 68),Z2880,Z2880⟩⟩,⟨⟨(R u14 Z478 14),Z4229,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 Z1477 29),Z5297,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2361 109),(R Z5980 u68 68),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3045,Z6951,Z3045,Z3045⟩⟩,⟨⟨Z936,Z4514,Z936,Z936⟩,⟨(R u92 Z1637 92),Z5452,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u113 Z2555 113),(R (R Z6232 u64 64) u74 74),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3317,(R Z7285 u74 74),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z35,Z3591,(R Z7654 u24 24),Z35⟩,⟨Z1145,Z4789,Z1145,Z1145⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5632,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2791,Z6570,Z2791,Z2791⟩⟩,⟨⟨Z300,Z3860,Z300,Z300⟩,⟨(R u93 Z1293 93),Z5204,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2205,Z5772,Z2205,Z2205⟩,⟨(R u49 Z2908 49),(R Z6803 u68 68),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u14 Z689 14),Z4326,(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R u93 Z1499 93),Z5326,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6016 u68 68),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7022,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z983,(R (R Z4553 u38 38) u102 102),Z983,Z983⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5490,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2603 113),Z6368,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3353,(R Z7372 u75 75),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3639,(R Z7678 u24 24),(R u1 Z89 1)⟩,⟨Z1180,(R (R Z4817 u38 38) u102 102),Z1180,Z1180⟩,⟨(R u103 Z2026 103),(R (R Z5663 u38 38) u102 102),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2822,Z6620,Z2822,Z2822⟩⟩,⟨⟨(R u103 Z344 103),Z3885,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1360,Z5240,Z1360,Z1360⟩,⟨(R u60 (R u44 Z2254 44) 60),(R (R Z5803 u38 38) u102 102),(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨(R u60 Z2961 60),(R (R (R Z6828 u24 24) u64 64) u68 68),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z4385 u38 38) u102 102),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u93 Z1533 93),Z5371,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2506 113),Z6072,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3208,Z7087,Z3208,Z3208⟩⟩,⟨⟨Z1019,(R (R Z4598 u38 38) u102 102),Z1019,Z1019⟩,⟨Z1762,Z5527,Z1762,Z1762⟩,⟨(R u60 Z2648 60),Z6410,(R u60 Z2648 60),(R u60 Z2648 60)⟩,⟨Z3422,(R Z7507 u24 24),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z153,Z3732,Z7770,Z153⟩,⟨Z1231,Z4849,Z1231,Z1231⟩,⟨(R u103 Z2064 103),Z5710,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6680,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u80 Z387 80),Z4030,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1401,(R (R Z5268 u38 38) u102 102),Z1401,Z1401⟩,⟨(R u109 Z2321 109),Z5856,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z2998 u124 124),(R Z6871 u68 68),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z904,Z4450,Z904,Z904⟩,⟨(R u93 Z1582 93),Z5403,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2523 49),Z6148,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3263,Z7165,Z3263,Z3263⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4620 u38 38) u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1819,(R (R Z5555 u38 38) u102 102),Z1819,Z1819⟩,⟨(R u49 Z2688 49),(R Z6454 u24 24),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3488,Z7554,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3555,Z7625,(R u65 Z22 65)⟩,⟨Z1131,Z4771,Z1131,Z1131⟩,⟨Z1845,(R (R Z5608 u38 38) u102 102),Z1845,Z1845⟩,⟨Z2771,Z6540,Z2771,Z2771⟩⟩,⟨⟨(R u14 Z258 14),Z3813,(R Z7839 u64 64),(R u14 Z258 14)⟩,⟨Z1252,Z4890,Z1252,Z1252⟩,⟨Z2170,Z5743,Z2170,Z2170⟩,⟨Z2884,(R (R Z6736 u24 24) u68 68),Z2884,Z2884⟩⟩,⟨⟨Z528,Z4246,Z528,Z528⟩,⟨(R u93 Z1486 93),Z5302,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2385 45),(R Z5992 u68 68),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3049 u124 124),(R Z6972 u24 24),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z953,Z4526,Z953,Z953⟩,⟨Z1641,Z5462,Z1641,Z1641⟩,⟨Z2574,(R (R Z6246 u24 24) u75 75),Z2574,Z2574⟩,⟨Z3321,(R (R Z7319 u64 64) u75 75),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R Z7658 u24 24),(R u1 Z39 1)⟩,⟨Z1160,Z4794,Z1160,Z1160⟩,⟨(R u103 Z2009 103),Z5639,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2802,Z6582,Z2802,Z2802⟩⟩,⟨⟨Z308,Z3873,Z308,Z308⟩,⟨Z1315,(R (R Z5213 u38 38) u102 102),Z1315,Z1315⟩,⟨(R Z2236 u108 108),Z5778,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u113 Z2928 113),(R Z6810 u68 68),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z724,(R (R Z4336 u38 38) u102 102),Z724,Z724⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5339,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u44 Z2446 44),(R Z6024 u68 68),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3158,(R Z7030 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z988,Z4562,Z988,Z988⟩,⟨Z1712,Z5502,Z1712,Z1712⟩,⟨(R u113 Z2613 113),Z6380,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3372,(R Z7390 u75 75),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3647,(R (R Z7684 u24 24) u64 64),(R u1 Z99 1)⟩,⟨Z1186,Z4825,Z1186,Z1186⟩,⟨Z2030,(R (R Z5673 u38 38) u102 102),Z2030,Z2030⟩,⟨(R u103 Z2829 103),Z6655,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z353,Z3982,Z353,Z353⟩,⟨Z1378,Z5245,Z1378,Z1378⟩,⟨(R u45 Z2297 45),(R (R Z5809 u38 38) u102 102),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2978,(R Z6843 u68 68),Z2978,Z2978⟩⟩,⟨⟨Z830,Z4406,Z830,Z830⟩,⟨(R u29 Z1554 29),Z5377,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2510 113),Z6086,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3233 u64 64),(R Z7108 u24 24),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u92 Z1026 92),(R (R Z4602 u38 38) u102 102),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R Z1788 u39 39),Z5535,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2666,Z6420,Z2666,Z2666⟩,⟨Z3451,(R (R Z7511 u24 24) u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z164,Z3741,Z7789,Z164⟩,⟨Z1235,Z4857,Z1235,Z1235⟩,⟨Z2074,Z5716,Z2074,Z2074⟩,⟨Z2868,(R Z6686 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u80 Z394 80),Z4046,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u92 Z1441 92),Z5275,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u109 Z2325 109),Z5935,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u60 Z3004 60),(R (R Z6877 u64 64) u68 68),(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨Z920,Z4466,Z920,Z920⟩,⟨(R u93 Z1592 93),(R (R Z5422 u38 38) u102 102),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2527 49),(R Z6178 u74 74),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3298,(R (R (R Z7187 u64 64) u74 74) u75 75),Z3298,Z3298⟩⟩,⟨⟨(R u93 Z1088 93),Z4654,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u44 Z1823 44),Z5567,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2714 113),(R Z6462 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3495,(R Z7563 u64 64),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3564,(R Z7644 u24 24),(R u65 Z26 65)⟩,⟨Z1135,Z4777,Z1135,Z1135⟩,⟨(R Z1865 u108 108),Z5613,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2781 u102 102),Z6552,(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨Z276,Z3823,(R Z7845 u64 64),Z276⟩,⟨(R u29 Z1261 29),Z4903,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R Z2185 u74 74) u108 108),(R (R Z5754 u38 38) u102 102),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z2888,(R (R (R Z6763 u64 64) u68 68) u74 74),Z2888,Z2888⟩⟩,⟨⟨(R Z533 u12 12),Z4274,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1490 93),Z5309,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2398 45),(R Z6000 u68 68),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u60 (R u44 Z3055 44) 60),(R Z6977 u24 24),(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨Z959,Z4533,Z959,Z959⟩,⟨(R u92 (R u80 Z1649 80) 92),Z5472,(R u92 (R u80 Z1649 80) 92),(R u92 (R u80 Z1649 80) 92)⟩,⟨(R u49 Z2579 49),(R (R Z6290 u64 64) u75 75),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3331,(R (R Z7334 u24 24) u75 75),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3617,(R Z7663 u24 24),(R u1 Z43 1)⟩,⟨Z1167,Z4802,Z1167,Z1167⟩,⟨(R u103 Z2015 103),Z5646,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2810 u39 39),Z6596,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z323 u39 39),Z3877,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1329 u28 28),(R (R Z5226 u38 38) u102 102),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R (R Z2240 u75 75) u108 108),Z5784,(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨Z2942,(R (R Z6819 u24 24) u68 68),Z2942,Z2942⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4350,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1507 29),Z5350,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u80 Z2477 80),Z6032,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3195,(R Z7055 u75 75),Z3195,Z3195⟩⟩,⟨⟨Z999,Z4568,Z999,Z999⟩,⟨(R Z1737 u38 38),Z5514,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2617 113),Z6388,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3385,Z7493,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3668,Z7735,(R u1 Z103 1)⟩,⟨Z1196,Z4831,Z1196,Z1196⟩,⟨Z2050,(R (R Z5679 u38 38) u102 102),Z2050,Z2050⟩,⟨(R u103 Z2833 103),Z6662,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z366,Z4009,Z366,Z366⟩,⟨(R Z1383 u28 28),Z5252,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2313 109),(R (R Z5816 u38 38) u102 102),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2990,(R Z6851 u68 68),Z2990,Z2990⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4426,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1564 29),(R (R Z5384 u38 38) u102 102),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2514 113),Z6114,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3243,(R Z7116 u24 24),Z3243,Z3243⟩⟩,⟨⟨(R Z1038 u68 68),(R (R Z4606 u38 38) u102 102),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u103 Z1797 103),Z5541,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2675 u124 124),Z6432,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3456,(R Z7538 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z194,Z3762,Z7803,Z194⟩,⟨Z1239,Z4866,Z1239,Z1239⟩,⟨(R u109 Z2110 109),(R (R Z5721 u38 38) u102 102),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2872,Z6692,Z2872,Z2872⟩⟩,⟨⟨Z406,Z4206,Z406,Z406⟩,⟨(R u92 Z1450 92),(R (R Z5280 u38 38) u102 102),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u45 Z2330 45),(R Z5960 u68 68),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u60 Z3009 60),(R Z6889 u24 24),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z926,Z4486,Z926,Z926⟩,⟨Z1604,(R (R Z5434 u38 38) u102 102),Z1604,Z1604⟩,⟨(R u49 Z2531 49),(R (R Z6188 u24 24) u74 74),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3306,(R (R Z7230 u24 24) u74 74),Z3306,Z3306⟩⟩,⟨⟨Z1105,Z4674,Z1105,Z1105⟩,⟨(R u44 Z1827 44),Z5576,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2734,(R Z6474 u24 24),Z2734,Z2734⟩,⟨Z3503,(R Z7570 u24 24),Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3524,(R (R Z7577 u24 24) u64 64),(R u1 Z9 1)⟩,⟨(R Z1117 u24 24),Z4702,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u44 Z1832 44),Z5598,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2747,(R Z6484 u24 24),Z2747,Z2747⟩⟩,⟨⟨(R u65 Z226 65),Z3773,(R Z7811 u64 64),(R u65 Z226 65)⟩,⟨Z1244,(R (R Z4872 u38 38) u102 102),Z1244,Z1244⟩,⟨(R u109 Z2128 109),Z5734,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2877,(R Z6708 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u14 Z465 14),(R (R Z4219 u38 38) u102 102),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u29 Z1468 29),Z5293,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z5974 u68 68),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3042,(R (R Z6920 u24 24) u75 75),Z3042,Z3042⟩⟩,⟨⟨Z932,Z4506,Z932,Z932⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5445 u38 38) u102 102),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2552 113),(R Z6214 u74 74),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3314,(R (R Z7271 u64 64) u74 74),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3577,(R Z7650 u24 24),(R u65 Z31 65)⟩,⟨Z1142,Z4784,Z1142,Z1142⟩,⟨(R (R Z1870 u68 68) u108 108),(R (R Z5620 u38 38) u102 102),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R Z2786 u102 102),Z6564,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3830,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u93 Z1286 93),(R (R Z5199 u38 38) u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2197 44),(R (R Z5760 u38 38) u102 102),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2893,(R (R Z6794 u24 24) u68 68),Z2893,Z2893⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4314,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1495 93),Z5320,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2420 109),(R Z6012 u68 68),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7010,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z970,Z4546,Z970,Z970⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5479 u38 38) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2590 49),(R Z6356 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3341,(R (R Z7361 u64 64) u75 75),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3633,(R Z7674 u24 24),(R u65 Z71 65)⟩,⟨(R Z1173 u24 24),Z4812,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u103 Z2023 103),Z5658,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2819 103),Z6610,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u103 Z336 103),Z3882,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u92 Z1346 92),Z5236,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u60 (R u44 Z2248 44) 60),(R (R Z5800 u38 38) u102 102),(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨Z2953,(R (R Z6825 u24 24) u68 68),Z2953,Z2953⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4374,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1528 93),Z5366,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2494 49),(R Z6054 u24 24),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3205,(R Z7066 u75 75),Z3205,Z3205⟩⟩,⟨⟨(R (R Z1015 u24 24) u28 28),(R (R Z4595 u38 38) u102 102),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨(R Z1759 u102 102),(R (R Z5523 u38 38) u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u60 Z2645 60),(R Z6400 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3412,(R Z7503 u24 24),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3725,(R Z7758 u64 64),(R (R Z139 u68 68) u75 75)⟩,⟨Z1228,Z4842,Z1228,Z1228⟩,⟨(R u103 Z2061 103),Z5700,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2846,(R Z6672 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u80 Z381 80),Z4022,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u92 Z1391 92),Z5262,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 Z2318 109),Z5848,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z2995 u124 124),(R Z6861 u68 68),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z883,Z4445,Z883,Z883⟩,⟨(R u29 Z1569 29),Z5397,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2519 113),Z6130,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3259,(R Z7151 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u29 Z1057 29),(R (R Z4617 u38 38) u102 102),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z1809 103),(R (R Z5552 u38 38) u102 102),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2680 u124 124),Z6444,(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3464,Z7544,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3536,Z7618,(R u65 Z19 65)⟩,⟨Z1125,Z4730,Z1125,Z1125⟩,⟨(R u44 Z1836 44),Z5603,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2762,(R (R Z6492 u24 24) u64 64),Z2762,Z2762⟩⟩,⟨⟨Z247,Z3799,Z7834,Z247⟩,⟨Z1249,Z4884,Z1249,Z1249⟩,⟨(R u44 Z2151 44),Z5739,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2881,(R Z6728 u68 68),Z2881,Z2881⟩⟩,⟨⟨(R Z483 u12 12),Z4230,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5298,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R (R Z2381 u78 78) u102 102),(R (R Z5982 u24 24) u68 68),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R Z3046 u124 124),(R Z6958 u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z941,Z4515,Z941,Z941⟩,⟨(R u92 (R u80 Z1638 80) 92),(R (R Z5455 u38 38) u102 102),(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,⟨(R u113 Z2556 113),(R Z6238 u75 75),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3318,(R (R Z7286 u64 64) u74 74),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3594,(R Z7655 u24 24),(R u1 Z36 1)⟩,⟨Z1146,(R (R Z4790 u38 38) u102 102),Z1146,Z1146⟩,⟨(R u109 Z1917 109),Z5633,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2792,Z6572,Z2792,Z2792⟩⟩,⟨⟨Z302,Z3861,Z302,Z302⟩,⟨(R u93 Z1299 93),Z5206,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2209,Z5773,Z2209,Z2209⟩,⟨(R u49 Z2913 49),(R (R Z6805 u64 64) u68 68),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z4333 u38 38) u102 102),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1500,Z5330,Z1500,Z1500⟩,⟨(R u109 Z2424 109),(R Z6019 u68 68),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7024,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z984,(R (R Z4554 u38 38) u102 102),Z984,Z984⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5493,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2604 113),Z6370,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3355,(R (R Z7376 u64 64) u75 75),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3641,(R Z7680 u24 24),(R u1 Z90 1)⟩,⟨Z1181,Z4819,Z1181,Z1181⟩,⟨(R u103 Z2027 103),Z5666,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u103 Z2823 103),(R Z6626 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u103 Z345 103),Z3886,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1374,Z5241,Z1374,Z1374⟩,⟨(R u60 (R u44 Z2256 44) 60),(R (R Z5805 u38 38) u102 102),(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨(R u60 Z2962 60),(R Z6839 u68 68),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z4386 u38 38) u102 102),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u93 Z1535 93),(R (R Z5373 u38 38) u102 102),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2507 113),Z6078,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3209,(R Z7094 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R u92 Z1020 92),(R (R Z4599 u38 38) u102 102),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R Z1763 u102 102),Z5531,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2651,Z6412,Z2651,Z2651⟩,⟨Z3424,(R Z7508 u24 24),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z160,Z3733,Z7771,Z160⟩,⟨Z1232,(R (R Z4850 u38 38) u102 102),Z1232,Z1232⟩,⟨(R u103 Z2065 103),Z5711,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6682,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u80 Z388 80),Z4032,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1404,Z5270,Z1404,Z1404⟩,⟨(R u109 Z2322 109),Z5859,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2999,(R (R Z6873 u64 64) u68 68),Z2999,Z2999⟩⟩,⟨⟨Z906,Z4454,Z906,Z906⟩,⟨(R u93 Z1583 93),Z5408,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2524 49),Z6150,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3292,(R Z7166 u64 64),Z3292,Z3292⟩⟩,⟨⟨(R u93 Z1077 93),Z4649,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1820 44),(R (R Z5557 u38 38) u102 102),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2693 49),(R Z6456 u24 24),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3489,(R Z7556 u64 64),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3559,(R Z7626 u64 64),(R u65 Z23 65)⟩,⟨Z1132,Z4772,Z1132,Z1132⟩,⟨Z1847,Z5610,Z1847,Z1847⟩,⟨Z2773,Z6546,Z2773,Z2773⟩⟩,⟨⟨(R u14 Z261 14),Z3816,(R Z7841 u64 64),(R u14 Z261 14)⟩,⟨Z1253,Z4894,Z1253,Z1253⟩,⟨Z2179,Z5745,Z2179,Z2179⟩,⟨Z2885,(R Z6746 u68 68),Z2885,Z2885⟩⟩,⟨⟨Z529,Z4250,Z529,Z529⟩,⟨(R u93 Z1487 93),Z5303,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2386 45),(R Z5994 u68 68),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3050 u124 124),(R Z6973 u24 24),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z954,Z4527,Z954,Z954⟩,⟨(R u92 Z1643 92),(R (R Z5464 u38 38) u102 102),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨Z2575,(R Z6270 u75 75),Z2575,Z2575⟩,⟨Z3323,(R Z7323 u75 75),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,(R (R Z7659 u24 24) u64 64),(R u1 Z40 1)⟩,⟨Z1161,Z4798,Z1161,Z1161⟩,⟨(R u103 Z2010 103),Z5641,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2805,Z6584,Z2805,Z2805⟩⟩,⟨⟨Z314,Z3874,Z314,Z314⟩,⟨Z1316,Z5216,Z1316,Z1316⟩,⟨(R (R Z2237 u75 75) u108 108),Z5779,(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨(R u113 Z2933 113),(R Z6813 u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z741,Z4342,Z741,Z741⟩,⟨(R u29 Z1504 29),Z5341,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6026 u64 64) u68 68),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3180 u64 64),Z7034,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z989,Z4563,Z989,Z989⟩,⟨(R Z1734 u38 38),Z5504,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2614 113),Z6382,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3373,(R (R Z7391 u64 64) u75 75),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3649,(R (R Z7686 u24 24) u64 64),(R u1 Z100 1)⟩,⟨Z1190,Z4827,Z1190,Z1190⟩,⟨Z2047,(R (R Z5674 u38 38) u102 102),Z2047,Z2047⟩,⟨(R u103 Z2830 103),Z6656,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z354,Z3998,Z354,Z354⟩,⟨Z1380,Z5246,Z1380,Z1380⟩,⟨(R u45 Z2300 45),(R (R Z5810 u38 38) u102 102),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2979,(R (R Z6847 u64 64) u68 68),Z2979,Z2979⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4414,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1555 29),Z5378,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2511 113),Z6094,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3234 u64 64),(R Z7110 u24 24),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1028,(R (R Z4603 u38 38) u102 102),Z1028,Z1028⟩,⟨Z1789,Z5536,Z1789,Z1789⟩,⟨Z2667,Z6426,Z2667,Z2667⟩,⟨Z3452,Z7523,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3756,(R Z7790 u64 64),(R Z165 u12 12)⟩,⟨Z1236,(R (R Z4859 u38 38) u102 102),Z1236,Z1236⟩,⟨Z2075,(R (R Z5718 u38 38) u102 102),Z2075,Z2075⟩,⟨Z2869,(R Z6687 u64 64),Z2869,Z2869⟩⟩,⟨⟨Z395,Z4194,Z395,Z395⟩,⟨(R u92 (R u76 Z1442 76) 92),Z5276,(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨(R u109 Z2326 109),(R Z5954 u68 68),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u60 Z3005 60),(R (R Z6880 u64 64) u68 68),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z921,Z4467,Z921,Z921⟩,⟨(R u93 Z1593 93),Z5425,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2528 49),(R Z6182 u74 74),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3299,(R (R Z7203 u24 24) u74 74),Z3299,Z3299⟩⟩,⟨⟨Z1091,Z4666,Z1091,Z1091⟩,⟨Z1824,Z5570,Z1824,Z1824⟩,⟨(R u113 Z2719 113),(R Z6464 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3498,(R Z7566 u64 64),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3566,(R Z7646 u24 24),(R u65 Z27 65)⟩,⟨Z1137,Z4779,Z1137,Z1137⟩,⟨(R (R Z1866 u68 68) u108 108),Z5615,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2782,Z6556,Z2782,Z2782⟩⟩,⟨⟨Z285,Z3824,Z7846,Z285⟩,⟨(R u29 Z1266 29),Z5193,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R (R Z2186 u74 74) u108 108),(R (R Z5755 u38 38) u102 102),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z2889,(R (R Z6766 u68 68) u75 75),Z2889,Z2889⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4278 u38 38) u102 102),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1491 93),Z5312,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2409 109),(R Z6006 u68 68),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u60 (R u44 Z3060 44) 60),(R Z6979 u24 24),(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨Z960,Z4534,Z960,Z960⟩,⟨(R u92 Z1650 92),(R (R Z5474 u38 38) u102 102),(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R u49 Z2586 49),(R (R Z6292 u64 64) u75 75),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3333,(R (R Z7335 u24 24) u75 75),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,(R Z7664 u24 24),(R u1 Z44 1)⟩,⟨(R Z1169 u24 24),(R (R Z4804 u38 38) u102 102),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2016 103),Z5648,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2815,(R Z6599 u64 64),Z2815,Z2815⟩⟩,⟨⟨Z329,Z3878,Z329,Z329⟩,⟨(R Z1330 u28 28),Z5228,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R Z2241 u75 75),Z5788,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z2946,(R (R Z6820 u24 24) u68 68),Z2946,Z2946⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4354,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5356,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u80 Z2481 80),(R Z6034 u74 74),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3196,(R (R Z7056 u24 24) u75 75),Z3196,Z3196⟩⟩,⟨⟨Z1005,Z4575,Z1005,Z1005⟩,⟨Z1752,Z5515,Z1752,Z1752⟩,⟨Z2626,Z6392,Z2626,Z2626⟩,⟨Z3386,Z7496,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3689,(R Z7740 u64 64),(R u1 Z104 1)⟩,⟨Z1197,Z4833,Z1197,Z1197⟩,⟨(R (R Z2052 u38 38) u39 39),Z5687,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨Z2835,Z6664,Z2835,Z2835⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4011,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1384 u28 28),Z5253,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2314 109),Z5838,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2991,(R (R Z6855 u64 64) u68 68),Z2991,Z2991⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4427,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1565 29),(R (R Z5385 u38 38) u102 102),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2515 113),Z6118,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3244,(R (R Z7117 u24 24) u64 64),Z3244,Z3244⟩⟩,⟨⟨Z1042,(R (R Z4607 u38 38) u102 102),Z1042,Z1042⟩,⟨(R u103 Z1798 103),(R (R Z5542 u38 38) u102 102),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R Z2676 u124 124),Z6434,(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3458,Z7540,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3763,Z7805,(R u1 Z195 1)⟩,⟨Z1240,Z4867,Z1240,Z1240⟩,⟨(R u109 Z2115 109),(R (R Z5723 u38 38) u102 102),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2873,Z6694,Z2873,Z2873⟩⟩,⟨⟨(R u1 Z408 1),Z4210,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u92 (R u76 Z1451 76) 92),(R (R Z5281 u38 38) u102 102),(R u92 (R u76 Z1451 76) 92),(R u92 (R u76 Z1451 76) 92)⟩,⟨(R u45 Z2332 45),(R (R Z5962 u68 68) u74 74),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3018,Z6899,Z3018,Z3018⟩⟩,⟨⟨Z927,Z4490,Z927,Z927⟩,⟨Z1606,Z5436,Z1606,Z1606⟩,⟨(R u49 Z2532 49),(R Z6200 u74 74),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3310,(R (R Z7235 u24 24) u74 74),Z3310,Z3310⟩⟩,⟨⟨Z1112,Z4678,Z1112,Z1112⟩,⟨Z1828,Z5577,Z1828,Z1828⟩,⟨Z2736,(R Z6476 u24 24),Z2736,Z2736⟩,⟨Z3505,(R Z7572 u24 24),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3527,(R Z7596 u64 64),(R u1 Z11 1)⟩,⟨(R Z1119 u24 24),Z4706,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u44 Z1833 44),(R (R Z5599 u38 38) u102 102),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2749,(R Z6486 u24 24),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z232 65),Z3774,(R Z7814 u64 64),(R u65 Z232 65)⟩,⟨Z1246,(R (R Z4874 u38 38) u102 102),Z1246,Z1246⟩,⟨Z2133,Z5736,Z2133,Z2133⟩,⟨Z2878,(R Z6712 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u14 Z466 14),(R (R Z4220 u38 38) u102 102),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u29 Z1473 29),Z5294,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2356 109),(R Z5976 u68 68),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3043,(R (R Z6931 u64 64) u75 75),Z3043,Z3043⟩⟩,⟨⟨Z933,Z4510,Z933,Z933⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5448,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2553 113),(R Z6220 u74 74),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3315 u124 124),(R Z7278 u74 74),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3578,(R (R Z7651 u24 24) u64 64),(R u65 Z32 65)⟩,⟨Z1143,Z4787,Z1143,Z1143⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R Z5621 u38 38) u102 102),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨Z2787,(R Z6567 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3854,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u93 Z1287 93),Z5201,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2198 44),Z5769,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u49 Z2895 49),(R Z6798 u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4318,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1496 93),Z5321,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2421 109),(R Z6014 u68 68),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7014,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z979,Z4547,Z979,Z979⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5480 u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2591 49),Z6362,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3351,(R Z7362 u75 75),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3635,(R Z7675 u24 24),(R (R Z87 u68 68) u74 74)⟩,⟨Z1175,Z4813,Z1175,Z1175⟩,⟨(R u103 Z2024 103),Z5661,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2820,Z6612,Z2820,Z2820⟩⟩,⟨⟨(R u103 Z341 103),Z3883,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u92 Z1348 92),Z5237,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u60 (R u44 Z2250 44) 60),(R (R Z5801 u38 38) u102 102),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨(R u60 Z2958 60),(R (R Z6826 u24 24) u68 68),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4378,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1530 93),Z5367,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2497 49),Z6068,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3206,(R (R Z7067 u64 64) u75 75),Z3206,Z3206⟩⟩,⟨⟨Z1016,(R (R Z4596 u38 38) u102 102),Z1016,Z1016⟩,⟨(R Z1760 u102 102),Z5525,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u60 Z2646 60),(R Z6402 u24 24),(R u60 Z2646 60),(R u60 Z2646 60)⟩,⟨Z3413,(R Z7504 u24 24),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z147,Z3726,Z7761,Z147⟩,⟨Z1229,Z4844,Z1229,Z1229⟩,⟨(R u103 Z2062 103),Z5701,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2852,Z6674,Z2852,Z2852⟩⟩,⟨⟨Z382,Z4023,Z382,Z382⟩,⟨(R u92 Z1393 92),Z5263,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u109 Z2319 109),Z5852,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z2996 u124 124),(R (R Z6862 u64 64) u68 68),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z894,Z4446,Z894,Z894⟩,⟨(R u93 Z1580 93),Z5398,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2521 113),Z6138,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3260,Z7158,Z3260,Z3260⟩⟩,⟨⟨Z1065,(R (R Z4618 u38 38) u102 102),Z1065,Z1065⟩,⟨Z1815,(R (R Z5553 u38 38) u102 102),Z1815,Z1815⟩,⟨(R u49 Z2682 49),(R Z6446 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3465,(R Z7545 u64 64),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3538,Z7620,(R u65 Z20 65)⟩,⟨Z1127,Z4768,Z1127,Z1127⟩,⟨Z1837,Z5606,Z1837,Z1837⟩,⟨Z2764,Z6534,Z2764,Z2764⟩⟩,⟨⟨(R u14 Z249 14),Z3800,Z7835,(R u14 Z249 14)⟩,⟨Z1250,Z4887,Z1250,Z1250⟩,⟨(R u44 Z2152 44),Z5741,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2882,(R Z6729 u68 68),Z2882,Z2882⟩⟩,⟨⟨Z524,Z4234,Z524,Z524⟩,⟨(R u93 Z1484 93),Z5299,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2382,(R (R Z5984 u24 24) u68 68),Z2382,Z2382⟩,⟨(R Z3047 u124 124),(R Z6959 u24 24),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z942,(R (R Z4518 u38 38) u102 102),Z942,Z942⟩,⟨(R u92 Z1639 92),Z5457,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R u113 Z2557 113),(R Z6242 u75 75),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3319,(R (R Z7308 u24 24) u75 75),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3595,(R Z7656 u24 24),(R u1 Z37 1)⟩,⟨Z1147,Z4792,Z1147,Z1147⟩,⟨(R u103 Z2004 103),Z5637,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2794,Z6578,Z2794,Z2794⟩⟩,⟨⟨Z305,Z3866,Z305,Z305⟩,⟨Z1304,Z5207,Z1304,Z1304⟩,⟨Z2229,Z5774,Z2229,Z2229⟩,⟨(R u113 Z2921 113),(R (R Z6806 u24 24) u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z4334 u38 38) u102 102),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z5331 u38 38) u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2435,(R Z6020 u68 68),Z2435,Z2435⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7025,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z985,(R (R Z4555 u38 38) u102 102),Z985,Z985⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5499,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2605 113),Z6372,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3357,(R Z7383 u75 75),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3642,(R (R Z7681 u24 24) u64 64),(R u1 Z91 1)⟩,⟨Z1182,Z4821,Z1182,Z1182⟩,⟨(R u103 Z2028 103),Z5667,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u103 Z2827 103),(R Z6628 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u103 Z346 103),Z3911,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1375,Z5242,Z1375,Z1375⟩,⟨(R u60 (R u44 Z2259 44) 60),(R (R Z5806 u38 38) u102 102),(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨Z2964,(R Z6840 u68 68),Z2964,Z2964⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z4387 u38 38) u102 102),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R Z1552 u78 78),Z5375,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2508 113),Z6080,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3211,(R Z7095 u24 24),Z3211,Z3211⟩⟩,⟨⟨Z1022,(R (R Z4600 u38 38) u102 102),Z1022,Z1022⟩,⟨Z1765,Z5532,Z1765,Z1765⟩,⟨Z2660,Z6416,Z2660,Z2660⟩,⟨Z3427,(R Z7509 u24 24),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3735,(R Z7775 u64 64),(R Z162 u12 12)⟩,⟨Z1233,Z4852,Z1233,Z1233⟩,⟨(R u103 Z2066 103),Z5712,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6683,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z389,Z4034,Z389,Z389⟩,⟨(R Z1412 u75 75),Z5272,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u109 Z2323 109),Z5864,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u60 Z3000 60),(R Z6875 u68 68),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨Z907,Z4462,Z907,Z907⟩,⟨(R u93 Z1590 93),Z5410,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2525 49),Z6158,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3293,(R Z7171 u64 64),Z3293,Z3293⟩⟩,⟨⟨(R u93 Z1082 93),Z4650,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1821,(R (R Z5558 u38 38) u102 102),Z1821,Z1821⟩,⟨(R u113 Z2708 113),(R Z6458 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3491,Z7559,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3560,(R Z7629 u64 64),(R u65 Z24 65)⟩,⟨Z1133,Z4774,Z1133,Z1133⟩,⟨Z1850,Z5611,Z1850,Z1850⟩,⟨Z2775,Z6548,Z2775,Z2775⟩⟩,⟨⟨(R u14 Z264 14),Z3818,(R Z7842 u64 64),(R u14 Z264 14)⟩,⟨Z1254,Z4896,Z1254,Z1254⟩,⟨(R Z2183 u108 108),Z5746,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2886,(R (R Z6747 u64 64) u68 68),Z2886,Z2886⟩⟩,⟨⟨Z530,Z4254,Z530,Z530⟩,⟨(R u93 Z1488 93),Z5305,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2394 45),(R Z5996 u68 68),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3051,(R Z6974 u24 24),Z3051,Z3051⟩⟩,⟨⟨Z955,Z4529,Z955,Z955⟩,⟨(R u92 (R u80 Z1644 80) 92),Z5469,(R u92 (R u80 Z1644 80) 92),(R u92 (R u80 Z1644 80) 92)⟩,⟨(R u49 Z2576 49),(R Z6274 u75 75),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3325,(R Z7324 u75 75),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3615,(R Z7661 u24 24),(R u1 Z41 1)⟩,⟨Z1164,Z4800,Z1164,Z1164⟩,⟨(R u103 Z2012 103),Z5643,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R Z2808 u39 39),Z6588,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z317,Z3875,Z317,Z317⟩,⟨Z1317,Z5220,Z1317,Z1317⟩,⟨(R (R Z2238 u75 75) u108 108),Z5781,(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨(R u113 Z2934 113),(R Z6815 u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z742,Z4345,Z742,Z742⟩,⟨(R u29 Z1505 29),Z5345,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u80 Z2471 80),(R (R Z6028 u64 64) u68 68),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R Z3181 u64 64),(R Z7035 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z992,Z4564,Z992,Z992⟩,⟨(R Z1735 u38 38),Z5508,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2615 113),Z6384,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3375,(R (R Z7394 u64 64) u75 75),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3651,(R (R Z7687 u24 24) u64 64),(R u1 Z101 1)⟩,⟨Z1193,Z4828,Z1193,Z1193⟩,⟨Z2048,(R (R Z5675 u38 38) u102 102),Z2048,Z2048⟩,⟨Z2831,Z6658,Z2831,Z2831⟩⟩,⟨⟨Z357,Z4002,Z357,Z357⟩,⟨(R Z1381 u28 28),Z5248,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2304 45),(R (R Z5812 u38 38) u102 102),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2982,(R Z6848 u68 68),Z2982,Z2982⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4418,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1556 29),Z5380,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2512 113),(R Z6098 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3235 u64 64),(R Z7112 u24 24),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u92 Z1030 92),(R (R Z4604 u38 38) u102 102),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R Z1791 u39 39),Z5537,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2670,Z6428,Z2670,Z2670⟩,⟨Z3454,(R Z7530 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3758,(R Z7795 u64 64),(R Z166 u12 12)⟩,⟨Z1237,Z4861,Z1237,Z1237⟩,⟨(R Z2082 u102 102),(R (R Z5719 u38 38) u102 102),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z2870,(R Z6688 u64 64),Z2870,Z2870⟩⟩,⟨⟨(R u80 Z399 80),Z4198,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u92 (R u76 Z1445 76) 92),(R (R Z5278 u38 38) u102 102),(R u92 (R u76 Z1445 76) 92),(R u92 (R u76 Z1445 76) 92)⟩,⟨(R u109 Z2328 109),(R Z5956 u68 68),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u60 Z3006 60),(R (R Z6882 u64 64) u68 68),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z922,Z4470,Z922,Z922⟩,⟨(R u93 Z1594 93),Z5426,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2529 49),(R Z6184 u74 74),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3304,(R Z7207 u74 74),Z3304,Z3304⟩⟩,⟨⟨Z1095,Z4670,Z1095,Z1095⟩,⟨Z1825,Z5571,Z1825,Z1825⟩,⟨(R u113 Z2720 113),(R Z6470 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3500,(R Z7568 u24 24),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3572,(R Z7647 u24 24),(R u65 Z28 65)⟩,⟨Z1138,Z4780,Z1138,Z1138⟩,⟨(R Z1867 u68 68),Z5616,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R Z2783 u102 102),Z6558,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R Z294 u78 78),Z3826,(R Z7847 u64 64),(R Z294 u78 78)⟩,⟨(R u29 Z1267 29),Z5194,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2187 u74 74),(R (R Z5756 u38 38) u102 102),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2890,(R (R (R Z6767 u24 24) u68 68) u75 75),Z2890,Z2890⟩⟩,⟨⟨(R Z535 u12 12),Z4293,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1492 93),Z5315,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6008 u68 68),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u60 (R u44 Z3066 44) 60),(R Z6980 u24 24),(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨Z962,Z4535,Z962,Z962⟩,⟨(R u92 (R u80 Z1651 80) 92),(R (R Z5475 u38 38) u102 102),(R u92 (R u80 Z1651 80) 92),(R u92 (R u80 Z1651 80) 92)⟩,⟨(R u49 Z2587 49),Z6350,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3335,(R (R Z7337 u24 24) u75 75),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3619,(R Z7665 u24 24),(R u1 Z45 1)⟩,⟨(R Z1170 u24 24),Z4806,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2019 103),Z5653,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2816 103),(R Z6600 u64 64),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u103 Z330 103),Z3879,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u92 Z1335 92),Z5229,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u44 Z2243 44),(R (R Z5796 u38 38) u102 102),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u60 Z2947 60),(R (R Z6821 u24 24) u68 68),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u80 Z758 80),Z4361,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1509 29),Z5358,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2482 u108 108),Z6046,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3197,(R Z7059 u75 75),Z3197,Z3197⟩⟩,⟨⟨(R (R Z1010 u24 24) u28 28),Z4587,(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨Z1753,Z5516,Z1753,Z1753⟩,⟨Z2628,Z6394,Z2628,Z2628⟩,⟨Z3393,Z7498,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3690,Z7742,(R u65 Z126 65)⟩,⟨Z1198,Z4836,Z1198,Z1198⟩,⟨(R (R Z2053 u38 38) u39 39),Z5688,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨Z2840,Z6666,Z2840,Z2840⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4014 u38 38) u102 102),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R Z1385 u28 28),Z5258,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2315 109),Z5842,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2992,(R Z6857 u68 68),Z2992,Z2992⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4429,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1566 29),(R (R Z5386 u38 38) u102 102),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2516 113),Z6120,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3246,(R Z7136 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4608 u38 38) u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1799,Z5546,Z1799,Z1799⟩,⟨Z2677,Z6436,Z2677,Z2677⟩,⟨Z3460,Z7541,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3764,(R Z7807 u64 64),(R u1 Z200 1)⟩,⟨Z1241,(R (R Z4869 u38 38) u102 102),Z1241,Z1241⟩,⟨(R u109 Z2116 109),(R (R Z5724 u38 38) u102 102),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2874,Z6696,Z2874,Z2874⟩⟩,⟨⟨(R u1 Z420 1),Z4211,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u92 (R u76 Z1453 76) 92),(R (R Z5283 u38 38) u102 102),(R u92 (R u76 Z1453 76) 92),(R u92 (R u76 Z1453 76) 92)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z5964 u68 68) u74 74),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3037,(R Z6900 u64 64),Z3037,Z3037⟩⟩,⟨⟨Z928,Z4491,Z928,Z928⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5437,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u113 Z2549 113),(R Z6204 u74 74),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3311 u124 124),(R (R Z7236 u24 24) u74 74),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨Z1114,Z4686,Z1114,Z1114⟩,⟨(R u44 Z1829 44),Z5579,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2738,(R Z6478 u24 24),Z2738,Z2738⟩,⟨Z3506,(R Z7574 u24 24),Z3506,Z3506⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35950 ok35950)
