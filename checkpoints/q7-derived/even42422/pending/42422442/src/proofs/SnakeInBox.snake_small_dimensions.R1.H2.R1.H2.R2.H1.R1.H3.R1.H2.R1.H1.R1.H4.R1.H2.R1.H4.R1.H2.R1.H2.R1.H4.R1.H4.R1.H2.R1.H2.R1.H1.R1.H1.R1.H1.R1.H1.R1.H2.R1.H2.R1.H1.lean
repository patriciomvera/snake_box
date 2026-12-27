import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s27098 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 109960827043856) (lf 155653) (lf 155653)) (node (lf 125355869642884) (lf 1044920335634071572) (lf 125355869642884) (lf 125355869642884)) (node (lf 1613893) (lf 1062926485121531916) (lf 1613893) (lf 1613893)) (node (lf 128108541542600) (lf 8781695123058330501190) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9597722763) (lf 7084360459103108497438) (lf 9597722763) (lf 9597722763)) (node (lf 61026184060967) (lf 1130511269750145062) (lf 61026184060967) (lf 61026184060967)) (node (lf 15101141137) (lf 7231952420594004721684) (lf 15101141137) (lf 15101141137)) (lf 9224480056519836713138)) (node (node (lf 5570207763) (lf 7822284277342989189172) (lf 5570207763) (lf 5570207763)) (node (lf 134702859460757) (lf 1130538761970434152) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076770979996205891734) (lf 129754720993336) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3522845)) (node (node (lf 13745439023113) (lf 85221278351368) (lf 13745439023113) (lf 13745439023113)) (node (lf 11584834534455200006170) (lf 828737101985349640) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1585337444088922200) (lf 1044926379994775590) (lf 1585337444088922200) (lf 1585337444088922200)) (lf 3539297))) (node (node (node (lf 11074084997) (lf 98966247473176) (lf 11074084997) (lf 11074084997)) (node (lf 2617548809) (lf 1130531059885998102) (lf 2617548809) (lf 2617548809)) (node (lf 126458200129735) (lf 91268994875406) (lf 126458200129735) (lf 126458200129735)) (lf 892973)) (node (node (lf 95118293049483) (lf 123155906297886) (lf 95118293049483) (lf 95118293049483)) (node (lf 3288719405) (lf 108862053597232) (lf 3288719405) (lf 3288719405)) (node (lf 1089988771796639890) (lf 135249997512726) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 135805928259798)) (node (node (lf 99516071190675) (lf 109963377180726) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107957911) (lf 78074452492296) (lf 101717107957911) (lf 101717107957911)) (node (lf 12691792317210438467608) (lf 134153707094086) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3424565)) (node (node (lf 101715094462601) (lf 1107970729612066824) (lf 101715094462601) (lf 101715094462601)) (node (lf 9224227824150015983770) (lf 8560172030501967134728) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925349) (lf 972885277557686320) (lf 1925349) (lf 1925349)) (lf 3187075))) (node (node (node (lf 4765048839) (lf 8855211860285916020764) (lf 4765048839) (lf 4765048839)) (node (lf 7046832137) (lf 14496784472) (lf 7046832137) (lf 7046832137)) (node (lf 12101532535098123534404) (lf 747675606690611214) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 131957436235950)) (node (node (lf 3154255887) (lf 100067101294636) (lf 3154255887) (lf 3154255887)) (node (lf 4362477585) (lf 1130531062167699512) (lf 4362477585) (lf 4362477585)) (node (lf 134704738771093) (lf 91270471270436) (lf 134704738771093) (lf 134704738771093)) (lf 141303419248833)) (node (node (lf 7822230220957885309074) (lf 123158187999296) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9076626847213796245654) (lf 82472499068936) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008925627771322520) (lf 135255903092846) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3293509)) (node (node (lf 1302683) (lf 1044920335097200652) (lf 1302683) (lf 1302683)) (node (lf 12685058205) (lf 9003083039456151584776) (lf 12685058205) (lf 12685058205)) (node (lf 16443613413) (lf 1108013059601662000) (lf 16443613413) (lf 16443613413)) (lf 7822122127965194256400))) (node (node (node (lf 4899086345) (lf 117658213859356) (lf 4899086345) (lf 4899086345)) (node (lf 90673421238059478307651596) (lf 828752501791981604) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14564270217) (lf 6789077440436839301140) (lf 14564270217) (lf 14564270217)) (lf 141303419363565)) (node (node (lf 9346855575561) (lf 7822284274044454305838) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325255864341) (lf 1130533262130511942) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441748167) (lf 135251071254566) (lf 119311441748167) (lf 119311441748167)) (lf 3547567)) (node (node (lf 100615582834823) (lf 131956428636256) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288719513) (lf 140746616209416) (lf 106115288719513) (lf 106115288719513)) (node (lf 9224371956932425629850) (lf 1098968476816900132) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3490133)) (node (node (lf 10551960965571011592206) (lf 1044920335231418382) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1581121) (lf 127552744914956) (lf 1581121) (lf 1581121)) (node (lf 16577798375) (lf 8707755023276515573828) (lf 16577798375) (lf 16577798375)) (lf 6715398548333900709904)))) (node (node (node (node (lf 1204357) (lf 123154966773776) (lf 1204357) (lf 1204357)) (node (lf 3691372583) (lf 16845553686) (lf 3691372583) (lf 3691372583)) (node (lf 125908377182341) (lf 7969876222341210996748) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040960235) (lf 8781713137456840015942) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624270987) (lf 7379517371482252951582) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 1130522264866586662) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15034024080) (lf 9445561709443177447444) (lf 15034024080) (lf 15034024080)) (lf 134706416615636)) (node (node (lf 12013723795) (lf 7896107282434980642868) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 1153059509154873452) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348821) (lf 108864805060676) (lf 53332287348821) (lf 53332287348821)) (lf 3473695)) (node (node (lf 48929945346057) (lf 882790748243132424) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548443) (lf 1044909887320358920) (lf 1548443) (lf 1548443)) (node (lf 193522637217880) (lf 1153012772662280230) (lf 193522637217880) (lf 193522637217880)) (lf 3342691))) (node (node (node (lf 13221601413) (lf 105563317338136) (lf 13221601413) (lf 13221601413)) (node (lf 7046832167) (lf 1130538756467507222) (lf 7046832167) (lf 7046832167)) (node (lf 126458200121478) (lf 108861181181966) (lf 126458200121478) (lf 126458200121478)) (lf 1080994218402152620)) (node (node (lf 95118293049477) (lf 6641611587432091074604) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362477615) (lf 127553751547952) (lf 4362477615) (lf 4362477615)) (node (lf 48933972254741) (lf 828744798566744086) (lf 48933972254741) (lf 48933972254741)) (lf 135805122822326)) (node (node (lf 117110136283283) (lf 123157516910646) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802505339063) (lf 6789041405042750504968) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311441764505) (lf 129756868477016) (lf 119311441764505) (lf 119311441764505)) (lf 3424567)) (node (node (lf 119307280490633) (lf 10403020812) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362575901) (lf 7969885227341442498568) (lf 4362575901) (lf 4362575901)) (node (lf 1990891) (lf 1153029265336860720) (lf 1990891) (lf 1990891)) (lf 3416479))) (node (node (node (lf 13355786375) (lf 95667980976156) (lf 13355786375) (lf 13355786375)) (node (lf 11611234443) (lf 15838961772) (lf 11611234443) (lf 11611234443)) (node (lf 14564270279) (lf 891790796242944014) (lf 14564270279) (lf 14564270279)) (lf 70926084202605)) (node (node (lf 87420906365063) (lf 105564659515436) (lf 87420906365063) (lf 87420906365063)) (node (lf 91882494649641645491191824) (lf 1130522266879852612) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9003002018649834406036) (lf 118758262374436) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 141303352131776)) (node (node (lf 1237015) (lf 7896161336625625464904) (lf 1237015) (lf 1237015)) (node (lf 35737953558581) (lf 90169080578056) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810635) (lf 747687701318516772) (lf 1810635) (lf 1810635)) (lf 3260743)) (node (node (lf 10478020865789331144716) (lf 1098963530625744908) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362592303) (lf 639588116121894924) (lf 4362592303) (lf 4362592303)) (node (lf 16443547813) (lf 1099009158747635760) (lf 16443547813) (lf 16443547813)) (lf 6420178585559972954128))) (node (node (node (lf 110510650499207) (lf 1277980) (lf 110510650499207) (lf 110510650499207)) (node (lf 130303739125925) (lf 972867689868099620) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772246155) (lf 107762072190996) (lf 15772246155) (lf 15772246155)) (lf 141303419347177)) (node (node (lf 1224988445433233416) (lf 105564793733166) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 101716973740197) (lf 1107994370387132486) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110881943) (lf 13288128560) (lf 122610110881943) (lf 122610110881943)) (lf 3408145)) (node (node (lf 118208171532435) (lf 698134917183275016) (lf 118208171532435) (lf 118208171532435)) (node (lf 864792845495992472) (lf 7305649318299359805448) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1826911) (lf 9445561718239270469668) (lf 1826911) (lf 1826911)) (lf 3277145)) (node (node (lf 855771350710796430) (lf 1130538755930636302) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11806492703664705601592) (lf 140746884644876) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040911047) (lf 8707836088069808390212) (lf 16040911047) (lf 16040911047)) (lf 95667175669776)))) (node (node (node (node (lf 80273610948740) (lf 6420169582758764707864) (lf 80273610948740) (lf 80273610948740)) (node (lf 127005338427527) (lf 85222217875478) (lf 127005338427527) (lf 127005338427527)) (node (lf 1026937276696404100) (lf 8707754992490189996044) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15772246187) (lf 8781713156148537688168) (lf 15772246187) (lf 15772246187))) (node (node (lf 1946263563) (lf 105563719991326) (lf 1946263563) (lf 1946263563)) (node (lf 131404458746023) (lf 1071947981182058534) (lf 131404458746023) (lf 131404458746023)) (node (lf 5839167571) (lf 10066722838) (lf 5839167571) (lf 5839167571)) (lf 1103514964915290292)) (node (node (lf 1220629) (lf 117659824472116) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 5460866824533992112136) (lf 1499191) (lf 1499191)) (node (lf 53332287348761) (lf 130855037943876) (lf 53332287348761) (lf 53332287348761)) (lf 3375405)) (node (node (lf 48932092846101) (lf 972862740790706184) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564827) (lf 1152996279987863560) (lf 1564827) (lf 1564827)) (node (lf 15101305049) (lf 9445777892120896274470) (lf 15101305049) (lf 15101305049)) (lf 3375473))) (node (node (node (lf 7231862348606289805445) (lf 116558433779736) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3825606693) (lf 16845684774) (lf 3825606693) (lf 3825606693)) (node (lf 40136939708425) (lf 130851414065166) (lf 40136939708425) (lf 40136939708425)) (lf 1957999)) (node (node (lf 774704907479523466) (lf 95669054717996) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 62126769446959) (lf 138004682096688) (lf 62126769446959) (lf 62126769446959)) (node (lf 12544308436063486623764) (lf 7305739397988488773654) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 208915800162364)) (node (node (lf 99516071190661) (lf 109964048269376) (lf 99516071190661) (lf 99516071190661)) (node (lf 135801968418983) (lf 8559928836122088685576) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709622493385) (lf 140751984918616) (lf 123709622493385) (lf 123709622493385)) (lf 3375425)) (node (node (lf 972861642219094152) (lf 747682759690207244) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 499765) (lf 8560262102494514708488) (lf 499765) (lf 499765)) (node (lf 7852597349) (lf 1071965570347876400) (lf 7852597349) (lf 7852597349)) (lf 3539325))) (node (node (node (lf 11208417415) (lf 100066027552796) (lf 11208417415) (lf 11208417415)) (node (lf 1417261) (lf 16846323828) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 8781478919489890746382) (lf 128106595147913) (lf 128106595147913)) (lf 70926084202545)) (node (node (lf 96217938911367) (lf 117659287601196) (lf 96217938911367) (lf 96217938911367)) (node (lf 16308936883) (lf 1130534361507938372) (lf 16308936883) (lf 16308936883)) (node (lf 1761367) (lf 140748495257636) (lf 1761367) (lf 1761367)) (lf 3219847)) (node (node (lf 47832447049751) (lf 117661971955796) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953558553) (lf 107761266884616) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827019) (lf 8560036937906308562980) (lf 1827019) (lf 1827019)) (lf 3457357)) (node (node (lf 121506572181645) (lf 747682759824424974) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228243487) (lf 81373255860236) (lf 4228243487) (lf 4228243487)) (node (lf 7449944167) (lf 8560181064089500958776) (lf 7449944167) (lf 7449944167)) (lf 86871082516496))) (node (node (node (lf 110511187435657) (lf 94568603549726) (lf 110511187435657) (lf 110511187435657)) (node (lf 846771849111306380) (lf 1130537657895387172) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 22280699916) (lf 134150351650836) (lf 22280699916) (lf 22280699916)) (lf 1153054011731837160)) (node (node (lf 1225005488064790536) (lf 116559910174766) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 134702322573461) (lf 1130533263338471512) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116164807) (lf 15972810800) (lf 135804116164807) (lf 135804116164807)) (lf 3277077)) (node (node (lf 118209782210711) (lf 698139315229851656) (lf 118209782210711) (lf 118209782210711)) (node (lf 516157) (lf 9002749773083725561864) (lf 516157) (lf 516157)) (node (lf 778327) (lf 8707755005684329529380) (lf 778327) (lf 778327)) (lf 3473755)) (node (node (lf 8191210140077751713934) (lf 1130493676355878932) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 141300197744825) (lf 7969732107153134878732) (lf 141300197744825) (lf 141300197744825)) (node (lf 15503777959) (lf 9445777908613570691140) (lf 15503777959) (lf 15503777959)) (lf 98965710602256)))) (node (node (node (node (lf 1409392645) (lf 94568200896536) (lf 1409392645) (lf 1409392645)) (node (lf 126456052375686) (lf 891797948437413910) (lf 126456052375686) (lf 126456052375686)) (node (lf 12027736550504451858438) (lf 9003056020057410568204) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 925805)) (node (node (lf 1946263557) (lf 109961766567966) (lf 1946263557) (lf 1946263557)) (node (lf 1071952929991475342) (lf 1153059504457252902) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309199059) (lf 127553416003606) (lf 16309199059) (lf 16309199059)) (lf 1684411689229664342)) (node (node (lf 46732801155093) (lf 1474612) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424633159703) (lf 7231754255613330292744) (lf 65424633159703) (lf 65424633159703)) (node (lf 48933972287513) (lf 118760544075846) (lf 48933972287513) (lf 48933972287513)) (lf 3359023)) (node (node (lf 10330573028832560971784) (lf 1130533257969762312) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 2056371) (lf 8707691939896383438856) (lf 2056371) (lf 2056371)) (node (lf 1153045214564942040) (lf 1044936275599491120) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3309941))) (node (node (node (lf 1543626759) (lf 6346391615862070296604) (lf 1543626759) (lf 1543626759)) (node (lf 7046897701) (lf 16845832248) (lf 7046897701) (lf 7046897701)) (node (lf 57730333745221) (lf 6125057700878335901710) (lf 57730333745221) (lf 57730333745221)) (lf 132507192058031)) (node (node (lf 1140973579) (lf 8855247897879028072492) (lf 1140973579) (lf 1140973579)) (node (lf 7583703085) (lf 882806692436803640) (lf 7583703085) (lf 7583703085)) (node (lf 117112149942421) (lf 8560181045397803286550) (lf 117112149942421) (lf 117112149942421)) (lf 8657969249)) (node (node (lf 117108525670533) (lf 116561118134336) (lf 117108525670533) (lf 117108525670533)) (node (lf 135801968320663) (lf 6789068426640514777096) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008925627905638600) (lf 135255500439656) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3522881)) (node (node (lf 972878684850651272) (lf 882790748511567884) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953559221) (lf 8781695088973470040072) (lf 12953559221) (lf 12953559221)) (node (lf 15906709733) (lf 1108004263508508720) (lf 15906709733) (lf 15906709733)) (lf 7822104113566684741648))) (node (node (node (lf 1122313) (lf 105563585773596) (lf 1122313) (lf 1122313)) (node (lf 59926672416781) (lf 17181925504) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107668906181) (lf 7969885230639977381902) (lf 128107668906181) (lf 128107668906181)) (lf 70926084153393)) (node (node (lf 783713206245908618) (lf 1409068) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1482805) (lf 972886381565771846) (lf 1482805) (lf 1482805)) (node (lf 65426781003847) (lf 118758396592166) (lf 65426781003847) (lf 65426781003847)) (lf 3326211)) (node (node (lf 118207768879251) (lf 131955623329876) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825639449) (lf 129751499767816) (lf 3825639449) (lf 3825639449)) (node (lf 2056403) (lf 891802890870849572) (lf 2056403) (lf 2056403)) (lf 3457359)) (node (node (lf 990895282651873420) (lf 891797947900542990) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819292335) (lf 101164465455116) (lf 12819292335) (lf 12819292335)) (node (lf 7986864231) (lf 8707908139066776682552) (lf 7986864231) (lf 7986864231)) (lf 8264916043329066860560))) (node (node (node (lf 900803497552822404) (lf 7822203200455068467230) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8707709974640019669132) (lf 137999849750566) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 183624750645262) (lf 828743699055116308) (lf 183624750645262) (lf 183624750645262)) (lf 16443662515)) (node (node (lf 9731940489) (lf 123156980039726) (lf 9731940489) (lf 9731940489)) (node (lf 134702591025317) (lf 1130533264412213352) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116066455) (lf 107764488110136) (lf 135804116066455) (lf 135804116066455)) (lf 3391773)) (node (node (lf 7896026202252887867526) (lf 16845438984) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516147) (lf 8560036922513145774088) (lf 516147) (lf 516147)) (node (lf 15101321375) (lf 8781713118765142343716) (lf 15101321375) (lf 15101321375)) (lf 3440993)) (node (node (lf 125906229502117) (lf 1130504671472320532) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231151800) (lf 828739301008605196) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13282160193960349040712) (lf 8560262136579375169606) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 8855301925681393827856))))) (node (node (node (node (node (lf 1161938600137375748) (lf 116557896908816) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 125356406513796) (lf 1130531059751780372) (lf 125356406513796) (lf 125356406513796)) (node (lf 5704851525) (lf 8560117989505461846028) (lf 5704851525) (lf 5704851525)) (node (lf 131957033582792) (lf 9003056051943247773766) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 11476770955) (lf 7379508364282998194206) (lf 11476770955) (lf 11476770955)) (node (lf 61026184060943) (lf 891803996086911014) (lf 61026184060943) (lf 61026184060943)) (node (lf 16174882961) (lf 7305739396888977145876) (lf 16174882961) (lf 16174882961)) (lf 2007157)) (node (node (lf 10134659219) (lf 8265006135112823734324) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 1153059508886437992) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061472918) (lf 134152767569976) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3359007)) (node (node (lf 31337759301653) (lf 137997836484616) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564861) (lf 882780298319101960) (lf 1564861) (lf 1564861)) (node (lf 193520556818520) (lf 1071947978161651750) (lf 193520556818520) (lf 193520556818520)) (lf 3162467))) (node (node (node (lf 13221568645) (lf 100065759117336) (lf 13221568645) (lf 13221568645)) (node (lf 7046750245) (lf 1071941933532561430) (lf 7046750245) (lf 7046750245)) (node (lf 117661167575174) (lf 9529851918) (lf 117661167575174) (lf 117661167575174)) (lf 132507057873069)) (node (node (lf 86321394720901) (lf 131951999451166) (lf 86321394720901) (lf 86321394720901)) (node (lf 35737416622125) (lf 138001997414448) (lf 35737416622125) (lf 35737416622125)) (node (lf 1744981) (lf 140747555733526) (lf 1744981) (lf 1744981)) (lf 135805928259766)) (node (node (lf 117108257235091) (lf 116560447045686) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802102669491) (lf 6051171642093026263048) (lf 135802102669491) (lf 135802102669491)) (node (lf 12691792317210304249880) (lf 135253218738246) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3473717)) (node (node (lf 119307280507017) (lf 1130538755527983112) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548349) (lf 8707745983091911983112) (lf 1548349) (lf 1548349)) (node (lf 1990885) (lf 1044942872669356080) (lf 1990885) (lf 1990885)) (lf 3219847))) (node (node (node (lf 9597689991) (lf 94568469331996) (lf 9597689991) (lf 9597689991)) (node (lf 7046897673) (lf 16846094424) (lf 7046897673) (lf 7046897673)) (node (lf 13490512069) (lf 8560036925811680657422) (lf 13490512069) (lf 13490512069)) (lf 131407344877742)) (node (node (lf 3154370575) (lf 100067101294636) (lf 3154370575) (lf 3154370575)) (node (lf 7583834161) (lf 1130537659237564472) (lf 7583834161) (lf 7583834161)) (node (lf 121510330671253) (lf 11006246948) (lf 121510330671253) (lf 121510330671253)) (lf 17248944352)) (node (node (lf 7822230218758660702340) (lf 131954281152576) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361651826838) (lf 6789077433839769534472) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 190221820510234) (lf 140753461313646) (lf 190221820510234) (lf 190221820510234)) (lf 3342661)) (node (node (lf 1269907) (lf 1130531059214909452) (lf 1269907) (lf 1269907)) (node (lf 12684992669) (lf 9445804897225986129928) (lf 12684992669) (lf 12684992669)) (node (lf 15906676933) (lf 1153049056546455600) (lf 15906676933) (lf 15906676933)) (lf 85771570872336))) (node (node (node (lf 4899151881) (lf 123155772080156) (lf 4899151881) (lf 4899151881)) (node (lf 90673421238057828838834188) (lf 1130504672546062372) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638012041) (lf 7969669061156398088212) (lf 15638012041) (lf 15638012041)) (lf 16175194349)) (node (node (lf 26939175854093) (lf 8265006131814288850990) (lf 26939175854093) (lf 26939175854093)) (node (lf 64324987297813) (lf 1071965573368102982) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415315) (lf 140748629475366) (lf 135804250415315) (lf 135804250415315)) (lf 3211529)) (node (node (lf 118207768879239) (lf 131956428636256) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288703129) (lf 6125057697579801018376) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101305045) (lf 7305739405685070168100) (lf 15101305045) (lf 15101305045)) (lf 3473751)) (node (node (lf 10551960982613777399830) (lf 1130531059349127182) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 70922862534705) (lf 129751768203276) (lf 70922862534705) (lf 70922862534705)) (node (lf 15638257863) (lf 9002902928456405270596) (lf 15638257863) (lf 15638257863)) (lf 7084333429808762830864)))) (node (node (node (node (lf 1138823) (lf 131951059927056) (lf 1138823) (lf 1138823)) (node (lf 10847144912193109417990) (lf 738675561106538518) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125358554284229) (lf 8560172032700990390284) (lf 125358554284229) (lf 125358554284229)) (node (lf 15906726091) (lf 9445804931310846591046) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624500363) (lf 100066161770526) (lf 13624500363) (lf 13624500363)) (node (lf 96218744414351) (lf 1044926383417786406) (lf 96218744414351) (lf 96218744414351)) (node (lf 16107765904) (lf 9445705824631253565460) (lf 16107765904) (lf 16107765904)) (lf 134706416615604)) (node (node (lf 14161207443) (lf 109963242962996) (lf 14161207443) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 1153059509289091182) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106603593) (lf 118760409858116) (lf 48934106603593) (lf 48934106603593)) (lf 3522847)) (node (node (lf 48932092846103) (lf 1130511267736879112) (lf 48932092846103) (lf 48932092846103)) (node (lf 2056381) (lf 1062924286098276360) (lf 2056381) (lf 2056381)) (node (lf 15101321433) (lf 8560118003799113007142) (lf 15101321433) (lf 15101321433)) (lf 3178857))) (node (node (node (lf 11074183301) (lf 7822320290746845429784) (lf 11074183301) (lf 11074183301)) (node (lf 3825524745) (lf 11007123492) (lf 3825524745) (lf 3825524745)) (node (lf 1646665) (lf 118756785979406) (lf 1646665) (lf 1646665)) (lf 131957302050988)) (node (node (lf 6346382602072256233604) (lf 7084333445201925619756) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719377) (lf 138004279394352) (lf 3288719377) (lf 3288719377)) (node (lf 64327403610133) (lf 972859988790083606) (lf 64327403610133) (lf 64327403610133)) (lf 2056435)) (node (node (lf 86321931657349) (lf 123157516910646) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107859607) (lf 7231763262812585050120) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509769) (lf 130856380121176) (lf 123709622509769) (lf 123709622509769)) (lf 3359035)) (node (node (lf 119309428007061) (lf 16845471756) (lf 119309428007061) (lf 119309428007061)) (node (lf 532541) (lf 8560181037701221892104) (lf 532541) (lf 532541)) (node (lf 133056612319460) (lf 972886377069330480) (lf 133056612319460) (lf 133056612319460)) (lf 3441021))) (node (node (node (lf 10134610055) (lf 7084360458003596869660) (lf 10134610055) (lf 10134610055)) (node (lf 15772000427) (lf 16846258284) (lf 15772000427) (lf 15772000427)) (node (lf 15638012103) (lf 972855590743572494) (lf 15638012103) (lf 15638012103)) (lf 62129856946225)) (node (node (lf 96216999387271) (lf 7896107278036934131756) (lf 96216999387271) (lf 96216999387271)) (node (lf 3691421747) (lf 1044942876092203076) (lf 3691421747) (lf 3691421747)) (node (lf 9002984002601856041108) (lf 127554355527716) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 141303352131776)) (node (node (lf 30238650343447) (lf 116561655005256) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825655861) (lf 91268592222216) (lf 3825655861) (lf 3825655861)) (node (lf 2056413) (lf 6789149506826970382372) (lf 2056413) (lf 2056413)) (lf 3408201)) (node (node (lf 1279055281468424212) (lf 698140415144149006) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 4362592287) (lf 7231763265011608305676) (lf 4362592287) (lf 4362592287)) (node (lf 15369543845) (lf 1153052355081388080) (lf 15369543845) (lf 15369543845)) (lf 7084261372214724771856))) (node (node (node (lf 110511187370119) (lf 7084324430306089467934) (lf 110511187370119) (lf 110511187370119)) (node (lf 103915460010125) (lf 1044925283906158628) (lf 103915460010125) (lf 103915460010125)) (node (lf 15705137290) (lf 118757188632596) (lf 15705137290) (lf 15705137290)) (lf 16175177961)) (node (node (lf 10035244958226898321416) (lf 109962840309806) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 101716973740181) (lf 1130538759688732742) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415303) (lf 14496235568) (lf 135804250415303) (lf 135804250415303)) (lf 3457297)) (node (node (lf 118209782145171) (lf 1130480481410842632) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717040857240) (lf 7969732104954111623176) (lf 101717040857240) (lf 101717040857240)) (node (lf 6510338135) (lf 7305793448880598712356) (lf 6510338135) (lf 6510338135)) (lf 3342681)) (node (node (lf 999886538786652302) (lf 10403086356) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11806492703664705601584) (lf 6125057699778824273932) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 16040911015) (lf 9445705851019532632132) (lf 16040911015) (lf 16040911015)) (lf 95667175669776)))) (node (node (node (node (lf 1089541) (lf 7084252369413516525592) (lf 1089541) (lf 1089541)) (node (lf 100067236438150) (lf 137998776008726) (lf 100067236438150) (lf 100067236438150)) (node (lf 125358554259588) (lf 8560262104693537964044) (lf 125358554259588) (lf 125358554259588)) (node (lf 9224444023324234301610) (lf 9445795942803289505896) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 24740957921293) (lf 105563719991326) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403384938639) (lf 1130534359494672422) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839151123) (lf 101165136543766) (lf 5839151123) (lf 5839151123)) (lf 134705476960436)) (node (node (lf 15944596496403) (lf 123157382692916) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339772698647) (lf 76974940848136) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106505241) (lf 134153572876356) (lf 48934106505241) (lf 48934106505241)) (lf 3457325)) (node (node (lf 48932092846089) (lf 1130522262853320712) (lf 48932092846089) (lf 48932092846089)) (node (lf 2056383) (lf 7305739390291907379208) (lf 2056383) (lf 2056383)) (node (lf 141302345474265) (lf 9003083055948826001446) (lf 141302345474265) (lf 141302345474265)) (lf 3408241))) (node (node (node (lf 1105927) (lf 123155503644696) (lf 1105927) (lf 1105927)) (node (lf 3288637449) (lf 1269808) (lf 3288637449) (lf 3288637449)) (node (lf 57730333745223) (lf 134149948997646) (lf 57730333745223) (lf 57730333745223)) (lf 7584211051)) (node (node (lf 774704907278172292) (lf 95669054717996) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 62125695688721) (lf 138005084799024) (lf 62125695688721) (lf 62125695688721)) (node (lf 119311307530437) (lf 7969822184643240591382) (lf 119311307530437) (lf 119311307530437)) (lf 208915800096828)) (node (node (lf 117108257235077) (lf 8265096213702441074752) (lf 117108257235077) (lf 117108257235077)) (node (lf 135801968418967) (lf 8781289765007005958152) (lf 135801968418967) (lf 135801968418967)) (node (lf 123709622493337) (lf 129757942218856) (lf 123709622493337) (lf 123709622493337)) (lf 3408193)) (node (node (lf 972878684850667668) (lf 85221546786828) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4094009373) (lf 8707836055084459556872) (lf 4094009373) (lf 4094009373)) (node (lf 7047258181) (lf 1153030364848504880) (lf 7047258181) (lf 7047258181)) (lf 3383707))) (node (node (node (lf 13355901063) (lf 7822284264148849655836) (lf 13355901063) (lf 13355901063)) (node (lf 26941055131661) (lf 16510050422) (lf 26941055131661) (lf 26941055131661)) (node (lf 14564270277) (lf 7305793436785970806798) (lf 14564270277) (lf 14564270277)) (lf 70926084186217)) (node (node (lf 6420178585566483398790) (lf 123156845821996) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12282388627) (lf 1130537660042870852) (lf 12282388627) (lf 12282388627)) (node (lf 65426915254343) (lf 11140464678) (lf 65426915254343) (lf 65426915254343)) (lf 3260675)) (node (node (lf 84023517546404981246148614) (lf 117661971955796) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825655833) (lf 108860778528776) (lf 3825655833) (lf 3825655833)) (node (lf 2056415) (lf 8707610890496253411364) (lf 2056415) (lf 2056415)) (lf 3490125)) (node (node (lf 846763051944411276) (lf 1130494775464869902) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575607) (lf 90169349013516) (lf 12953575607) (lf 12953575607)) (node (lf 7986815079) (lf 9076689898154307928120) (lf 7986815079) (lf 7986815079)) (lf 6420241635954756255760))) (node (node (node (lf 684626317392527492) (lf 6715398556030482104350) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1062952877763674276) (lf 1107975678689460260) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 22281027596) (lf 135249863294996) (lf 22281027596) (lf 22281027596)) (lf 7986913395)) (node (node (lf 79724190736521) (lf 117659421818926) (lf 79724190736521) (lf 79724190736521)) (node (lf 103916265447589) (lf 1130534362850115672) (lf 103916265447589) (lf 103916265447589)) (node (lf 118211661586583) (lf 16375513136) (lf 118211661586583) (lf 118211661586583)) (lf 3326231)) (node (node (lf 6715326495144419672198) (lf 1130484879457419272) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 499763) (lf 747672308155727880) (lf 499763) (lf 499763)) (node (lf 6376054815) (lf 9002902910864219226148) (lf 6376054815) (lf 6376054815)) (lf 3318163)) (node (node (lf 1351717) (lf 747682760227078164) (lf 1351717) (lf 1351717)) (node (lf 141300197728441) (lf 8560027917512914272268) (lf 141300197728441) (lf 141300197728441)) (node (lf 9076870068535266164902) (lf 8781713136357328388164) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 98965710602256)))) (node (node (node (node (lf 4630683653) (lf 95667712540696) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981531652230) (lf 1130512368188047382) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 127008023060679) (lf 9445777877827245113356) (lf 127008023060679) (lf 127008023060679)) (lf 7584194605)) (node (node (lf 3020136461) (lf 116558836432926) (lf 3020136461) (lf 3020136461)) (node (lf 1071961176664260750) (lf 101165472088112) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14295916691) (lf 129752439291926) (lf 14295916691) (lf 14295916691)) (lf 13798700558169410289718)) (node (node (lf 46732801187861) (lf 8265006136212335362102) (lf 46732801187861) (lf 46732801187861)) (node (lf 93694038668630720082395158) (lf 7305541231908302716936) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287234073) (lf 127556637229126) (lf 53332287234073) (lf 53332287234073)) (lf 3457327)) (node (node (lf 84122774184073) (lf 1071941932593037320) (lf 84122774184073) (lf 84122774184073)) (node (lf 1400987) (lf 9445561702846107680776) (lf 1400987) (lf 1400987)) (node (lf 942183) (lf 1062950674377408560) (lf 942183) (lf 942183)) (lf 3211639))) (node (node (node (lf 2617368583) (lf 6420178592157042720796) (lf 2617368583) (lf 2617368583)) (node (lf 7046733833) (lf 13154607172) (lf 7046733833) (lf 7046733833)) (node (lf 48933166948361) (lf 738668407435853838) (lf 48933166948361) (lf 48933166948361)) (lf 131957436268774)) (node (node (lf 1140973575) (lf 98967589650476) (lf 1140973575) (lf 1140973575)) (node (lf 35737416605713) (lf 1130511270958104632) (lf 35737416605713) (lf 35737416605713)) (node (lf 121510599237781) (lf 8560262110191096102934) (lf 121510599237781) (lf 121510599237781)) (lf 8657969217)) (node (node (lf 117110136348821) (lf 117660629778496) (lf 117110136348821) (lf 117110136348821)) (node (lf 7010591510958326464662) (lf 7969660047360073564168) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8265118743802991411352) (lf 140753058660456) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 3547567)) (node (node (lf 237595) (lf 1130511268005314572) (lf 237595) (lf 237595)) (node (lf 12953559213) (lf 9003056017858387312648) (lf 12953559213) (lf 12953559213)) (node (lf 16443580645) (lf 1062977062656868400) (lf 16443580645) (lf 16443580645)) (lf 83572547584016))) (node (node (node (lf 1677795335) (lf 109961632350236) (lf 1677795335) (lf 1677795335)) (node (lf 59926403915789) (lf 747687708499165220) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502109321) (lf 8560181040999756775438) (lf 119310502109321) (lf 119310502109321)) (lf 13577380161132323242032)) (node (node (lf 783713206245908614) (lf 98967723868206) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 29140480991253) (lf 1130522267014070342) (lf 29140480991253) (lf 29140480991253)) (node (lf 47834326425623) (lf 127554489745446) (lf 47834326425623) (lf 47834326425623)) (lf 3416479)) (node (node (lf 87421443301511) (lf 1736788) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362543129) (lf 130851011411976) (lf 4362543129) (lf 4362543129)) (node (lf 1728667) (lf 972867685371478052) (lf 1728667) (lf 1728667)) (lf 3162451)) (node (node (lf 8117414155484147122316) (lf 1130512367651176462) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819292319) (lf 107761535320076) (lf 12819292319) (lf 12819292319)) (node (lf 7986798663) (lf 8781713129760258621496) (lf 7986798663) (lf 7986798663)) (lf 8855211853688846254096))) (node (node (node (lf 900803498022609030) (lf 8855220868584682405918) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1062952877763625100) (lf 828753601303609382) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 183625824583694) (lf 891794094777827348) (lf 183625824583694) (lf 183625824583694)) (lf 16577880275)) (node (node (lf 79724123619464) (lf 131953073193006) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702591025301) (lf 1071984265065775208) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571270) (lf 108863999754296) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3440925)) (node (node (lf 7896026205551489900678) (lf 738675560167014408) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 516139) (lf 8707610875103090622472) (lf 516139) (lf 516139)) (node (lf 14967038111) (lf 828753594659766310) (lf 14967038111) (lf 14967038111)) (lf 3473761)) (node (node (lf 125906229436549) (lf 1130511268542185492) (lf 125906229436549) (lf 125906229436549)) (node (lf 140750441922748) (lf 891789696731316236) (lf 140750441922748) (lf 140750441922748)) (node (lf 1080992019110461640) (lf 8707836089169320017990) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 105562780467216))))) (node (node (node (node (node (lf 1106053) (lf 116557896908816) (lf 1106053) (lf 1106053)) (node (lf 1026919682631049348) (lf 1130537656821645332) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 11953940565910847266820) (lf 8707691942095406694412) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 131957033566408) (lf 9076843028238220197958) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 13624254603) (lf 98966650126366) (lf 13624254603) (lf 13624254603)) (node (lf 61026049777679) (lf 1130512369261789222) (lf 61026049777679) (lf 61026049777679)) (node (lf 16175079569) (lf 7969822183543728963604) (lf 16175079569) (lf 16175079569)) (lf 7852433461)) (node (node (lf 12013707411) (lf 105565196386356) (lf 12013707411) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 1130534364192292972) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798001593970114710) (lf 135252279214136) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3408159)) (node (node (lf 48929945346069) (lf 828747552714588168) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548467) (lf 891787497708060680) (lf 1548467) (lf 1548467)) (node (lf 1585337444088922200) (lf 1098969576328527910) (lf 1585337444088922200) (lf 1585337444088922200)) (lf 3195235))) (node (node (node (lf 10000375941) (lf 100065759117336) (lf 10000375941) (lf 10000375941)) (node (lf 3825606695) (lf 1130534358420930582) (lf 3825606695) (lf 3825606695)) (node (lf 126457260597382) (lf 101164599672846) (lf 126457260597382) (lf 126457260597382)) (lf 132507057823917)) (node (node (lf 95117487743109) (lf 131951999451166) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941189365777) (lf 118757658394672) (lf 26941189365777) (lf 26941189365777)) (node (lf 64327135158293) (lf 7969732112650693017622) (lf 64327135158293) (lf 64327135158293)) (lf 135805928128694)) (node (node (lf 99516339626131) (lf 117659958689846) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015777091751) (lf 6124958618387998687240) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709622509781) (lf 140750776959046) (lf 123709622509781) (lf 123709622509781)) (lf 3506485)) (node (node (lf 119309428007063) (lf 1153059502443986952) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362575925) (lf 8781532959386884407304) (lf 4362575925) (lf 4362575925)) (node (lf 1925351) (lf 1062957271447273520) (lf 1925351) (lf 1925351)) (lf 3375485))) (node (node (node (lf 10134560903) (lf 94568469331996) (lf 10134560903) (lf 10134560903)) (node (lf 3154485291) (lf 15570526312) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147973) (lf 8781397854696597929998) (lf 128106595147973) (lf 128106595147973)) (lf 1974385)) (node (node (lf 87420906365067) (lf 8855301941074556616748) (lf 87420906365067) (lf 87420906365067)) (node (lf 7583703057) (lf 1130538758749208632) (lf 7583703057) (lf 7583703057)) (node (lf 9003002018649834406084) (lf 101166076067876) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17248944320)) (node (node (lf 7822230220957683957892) (lf 131954281152576) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653868811560468630) (lf 7969669054559328321544) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827037) (lf 135256305746036) (lf 1827037) (lf 1827037)) (lf 3162439)) (node (node (lf 1269899) (lf 1062934733606715404) (lf 1269899) (lf 1269899)) (node (lf 1564735) (lf 78074720927756) (lf 1564735) (lf 1564735)) (node (lf 15906676901) (lf 1071986461069115440) (lf 15906676901) (lf 15906676901)) (lf 85771570872336))) (node (node (node (lf 79791760533807327459983364) (lf 131951865233436) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90673421238059478307602444) (lf 882795697320525860) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128107668906121) (lf 9932505108) (lf 128107668906121) (lf 128107668906121)) (lf 16175194345)) (node (node (lf 26939175854089) (lf 8855301942174068244526) (lf 26939175854089) (lf 26939175854089)) (node (lf 93089501971846011145191444) (lf 1130534361642156102) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311441748119) (lf 12348489776) (lf 119311441748119) (lf 119311441748119)) (lf 3326217)) (node (node (lf 118209782161559) (lf 1835104) (lf 118209782161559) (lf 118209782161559)) (node (lf 864792845495992472) (lf 738665108900970504) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101304989) (lf 8560118002699601379364) (lf 15101304989) (lf 15101304989)) (lf 3178841)) (node (node (lf 10551960982613777399822) (lf 1130534357884059662) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11806208975238779568176) (lf 134149814779916) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638257831) (lf 9445624786226239815748) (lf 15638257831) (lf 15638257831)) (lf 7379481334988652527632)))) (node (node (node (node (lf 1204359) (lf 131951059927056) (lf 1204359) (lf 1204359)) (node (lf 100617059360903) (lf 747682760361295894) (lf 100617059360903) (lf 100617059360903)) (node (lf 116561655931012) (lf 7969885229540465754124) (lf 116561655931012) (lf 116561655931012)) (node (lf 15906726059) (lf 8707908156658962727000) (lf 15906726059) (lf 15906726059))) (node (node (lf 7453250302387237781643) (lf 100066161770526) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971431) (lf 1130531060959739942) (lf 131403384971431) (lf 131403384971431)) (node (lf 16107962512) (lf 9003056024455457079316) (lf 16107962512) (lf 16107962512)) (lf 134706416484532)) (node (node (lf 14161436819) (lf 116560312827956) (lf 14161436819) (lf 14161436819)) (node (lf 9002857884217955877012) (lf 1130538762775740532) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106603545) (lf 127556503011396) (lf 48934106603545) (lf 48934106603545)) (lf 3162407)) (node (node (lf 31337759285257) (lf 891797947497889800) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564851) (lf 1071931485487235080) (lf 1564851) (lf 1564851)) (node (lf 141302345490649) (lf 9002839861568947552294) (lf 141302345490649) (lf 141302345490649)) (lf 3211625))) (node (node (node (lf 13221666949) (lf 109961363914776) (lf 13221666949) (lf 13221666949)) (node (lf 7046897703) (lf 16845668388) (lf 7046897703) (lf 7046897703)) (node (lf 48933166964805) (lf 127552879132686) (lf 48933166964805) (lf 48933166964805)) (lf 130307833233580)) (node (node (lf 702640716170477700) (lf 8264925065921484406828) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7583703087) (lf 138004547862576) (lf 7583703087) (lf 7583703087)) (node (lf 64327135043605) (lf 1107967979624464406) (lf 64327135043605) (lf 64327135043605)) (lf 2056427)) (node (node (lf 99516339658901) (lf 131953610063926) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802102669479) (lf 7305550239107557474312) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622509721) (lf 134154915053656) (lf 123709622509721) (lf 123709622509721)) (lf 3391803)) (node (node (lf 119309428007049) (lf 738675560435449868) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094074925) (lf 8707754990291166740488) (lf 4094074925) (lf 4094074925)) (node (lf 1876069) (lf 1044943972181000240) (lf 1876069) (lf 1876069)) (lf 3473789))) (node (node (node (lf 11208351879) (lf 98966515908636) (lf 11208351879) (lf 11208351879)) (node (lf 11745452171) (lf 15973179502) (lf 11745452171) (lf 11745452171)) (node (lf 13490512009) (lf 1044913185855242254) (lf 13490512009) (lf 13490512009)) (lf 70926084202601)) (node (node (lf 96217938927759) (lf 109962706092076) (lf 96217938927759) (lf 96217938927759)) (node (lf 12282405043) (lf 1130531062973005892) (lf 12282405043) (lf 12282405043)) (node (lf 9003002017000365523092) (lf 129753378816036) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3187075)) (node (node (lf 47830836387863) (lf 123158724870216) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339772813337) (lf 9127198728) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810587) (lf 7305658340891777351716) (lf 1810587) (lf 1810587)) (lf 3375437)) (node (node (lf 1279055281468424204) (lf 10403037198) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 4228309039) (lf 7305550241306580729868) (lf 4228309039) (lf 4228309039)) (node (lf 9003074085041038983332) (lf 7305793459875714990136) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 7822131135164449013776))) (node (node (node (lf 84122371432581) (lf 8855211861385427648542) (lf 84122371432581) (lf 84122371432581)) (node (lf 130304812884133) (lf 1062939682415673380) (lf 130304812884133) (lf 130304812884133)) (node (lf 7315431437) (lf 127553281785876) (lf 7315431437) (lf 7315431437)) (lf 17248952557)) (node (node (lf 1225005488064806924) (lf 7896161322331974303790) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 99517816152213) (lf 1044953871208480856) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441649815) (lf 15570108464) (lf 119311441649815) (lf 119311441649815)) (lf 3490065)) (node (node (lf 100615985488007) (lf 698136016694919176) (lf 100615985488007) (lf 100615985488007)) (node (lf 105565532897432) (lf 8560027915313891016712) (lf 105565532897432) (lf 105565532897432)) (node (lf 794719) (lf 7969885242734605287460) (lf 794719) (lf 794719)) (lf 3359067)) (node (node (lf 999903581552459926) (lf 16845537300) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11806492703664705568816) (lf 738667307924226060) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 16577781959) (lf 8707908145663846449220) (lf 16577781959) (lf 16577781959)) (lf 7822230214356251344912)))) (node (node (node (node (lf 1409359877) (lf 85772107743256) (lf 1409359877) (lf 1409359877)) (node (lf 126456052433063) (lf 1130504671606538262) (lf 126456052433063) (lf 126456052433063)) (node (lf 1630279) (lf 8707836057283482812428) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 9445804950002544263272) (lf 1941613) (lf 1941613))) (node (node (lf 1946296333) (lf 7822320294045380313118) (lf 1946296333) (lf 1946296333)) (node (lf 855780147877691534) (lf 1130537658029604902) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12470512451469814947858) (lf 108861718052886) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 2023543)) (node (node (lf 29139004497941) (lf 131953475846196) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424767508519) (lf 6051162634893771505672) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287332425) (lf 135253084520516) (lf 53332287332425) (lf 53332287332425)) (lf 3506477)) (node (node (lf 10330573028832560988180) (lf 1044920334828765192) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1466539) (lf 7969822176946659196936) (lf 1466539) (lf 1466539)) (node (lf 17248821469) (lf 882806686598234160) (lf 17248821469) (lf 17248821469)) (lf 3482023))) (node (node (node (lf 1006706695) (lf 131951596797976) (lf 1006706695) (lf 1006706695)) (node (lf 7046832165) (lf 2056240) (lf 7046832165) (lf 7046832165)) (node (lf 48933166964745) (lf 135249460641806) (lf 48933166964745) (lf 48933166964745)) (lf 7584210991)) (node (node (lf 774704907479523460) (lf 7822230229749414133804) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 4362477613) (lf 138005219033136) (lf 4362477613) (lf 4362477613)) (node (lf 119311307530389) (lf 9076626829067826954262) (lf 119311307530389) (lf 119311307530389)) (lf 208914994790460)) (node (node (lf 117110136316053) (lf 8855392024062220468288) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802505322663) (lf 5534689829625983565832) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311307448473) (lf 130857453863016) (lf 119311307448473) (lf 119311307448473)) (lf 3440961)) (node (node (lf 7969822186296669536392) (lf 137998104920076) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 499757) (lf 9445705818034183798792) (lf 499757) (lf 499757)) (node (lf 7315693637) (lf 1044953867785797680) (lf 7315693637) (lf 7315693637)) (lf 5756068777307456864272))) (node (node (node (lf 13356032135) (lf 8855301932278463594524) (lf 13356032135) (lf 13356032135)) (node (lf 26941055082509) (lf 16846340214) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012101) (lf 7969876223440722624526) (lf 15638012101) (lf 15638012101)) (lf 62129722695729)) (node (node (lf 711647915559436422) (lf 131952938975276) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 16308953267) (lf 1130538759554515012) (lf 16308953267) (lf 16308953267)) (node (lf 48934106488855) (lf 101166210285606) (lf 48934106488855) (lf 48934106488855)) (lf 3293443)) (node (node (lf 87421443301523) (lf 123159530176596) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362543157) (lf 118756383326216) (lf 4362543157) (lf 4362543157)) (node (lf 1826971) (lf 9002758795676143108132) (lf 1826971) (lf 1826971)) (lf 3539277)) (node (node (lf 990878240020267148) (lf 85221681004558) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575599) (lf 91268860657676) (lf 12953575599) (lf 12953575599)) (node (lf 7047274567) (lf 9076770962947600744504) (lf 7047274567) (lf 7047274567)) (lf 7084324422609508073488))) (node (node (node (lf 7379382255801213173892) (lf 7084333437505344225310) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1062944631225090188) (lf 1153059504323035172) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449665551) (lf 140747421515796) (lf 7449665551) (lf 7449665551)) (lf 7852679251)) (node (node (lf 9731956877) (lf 117659421818926) (lf 9731956877) (lf 9731956877)) (node (lf 103916265447573) (lf 1130537661385048152) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116164759) (lf 16509747248) (lf 135804116164759) (lf 135804116164759)) (lf 3424537)) (node (node (lf 7895918115861830975622) (lf 1130485978969063432) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 499755) (lf 6789149491433807593480) (lf 499755) (lf 499755)) (node (lf 778271) (lf 8707836070477622345764) (lf 778271) (lf 778271)) (lf 3375457)) (node (node (lf 3557138469) (lf 85222083657748) (lf 3557138469) (lf 3557138469)) (node (lf 106115624304824) (lf 8707601870102859120652) (lf 106115624304824) (lf 106115624304824)) (node (lf 1908841) (lf 9003074065242245660740) (lf 1908841) (lf 1908841)) (lf 100065222246416)))) (node (node (node (node (lf 9463472261) (lf 7084360455804573614104) (lf 9463472261) (lf 9463472261)) (node (lf 3288653861) (lf 1130522263792844822) (lf 3288653861) (lf 3288653861)) (node (lf 118210990497927) (lf 9003074034455920082956) (lf 118210990497927) (lf 118210990497927)) (lf 7584194605)) (node (node (lf 86321394720907) (lf 117658348077086) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071961176664227982) (lf 138001057775664) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309215443) (lf 130851950936086) (lf 16309215443) (lf 16309215443)) (lf 135805995245751)) (node (node (lf 83418980840614172431630340) (lf 105565330604086) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104730989123407855638) (lf 7969624018563054534664) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103971162662587912732344344) (lf 129755660517446) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3178801)) (node (node (lf 101715094462613) (lf 1130534357481406472) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056363) (lf 7305793433487435923464) (lf 2056363) (lf 2056363)) (node (lf 1594336947366314084) (lf 1107986671322202160) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3277175))) (node (node (node (lf 2617434119) (lf 86871887822876) (lf 2617434119) (lf 2617434119)) (node (lf 3825606665) (lf 16845930564) (lf 3825606665) (lf 3825606665)) (node (lf 57729259970569) (lf 6789140487533087719438) (lf 57729259970569) (lf 57729259970569)) (lf 1080995317913796782)) (node (node (lf 25840603766799) (lf 98967589650476) (lf 25840603766799) (lf 25840603766799)) (node (lf 62126769446957) (lf 1130512370469748792) (lf 62126769446957) (lf 62126769446957)) (node (lf 134704738771141) (lf 9445705825730765193238) (lf 134704738771141) (lf 134704738771141)) (lf 8657838145)) (node (node (lf 6641530511650192507012) (lf 117660629778496) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653869361651925158) (lf 8559955857719852957704) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008925627905638552) (lf 135255768875116) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3178821)) (node (node (lf 253979) (lf 1130512367516958732) (lf 253979) (lf 253979)) (node (lf 12953559197) (lf 9445777875628221857800) (lf 12953559197) (lf 12953559197)) (node (lf 15638241477) (lf 1071984262045827120) (lf 15638241477) (lf 15638241477)) (lf 5829873768000938803216))) (node (node (node (lf 1677860873) (lf 116558702215196) (lf 1677860873) (lf 1677860873)) (node (lf 90671650296583557193433100) (lf 90170355744804) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128106595131529) (lf 8560262105793049591822) (lf 128106595131529) (lf 128106595131529)) (lf 13577380161132188991536)) (node (node (lf 783713206178758790) (lf 7896026214343152943150) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339638464533) (lf 1044943975603830854) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426780905495) (lf 129753513033766) (lf 65426780905495) (lf 65426780905495)) (lf 3482023)) (node (node (lf 100615985504407) (lf 131955757547606) (lf 100615985504407) (lf 100615985504407)) (node (lf 106115288719541) (lf 134149546344456) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056395) (lf 1044925280483147812) (lf 2056395) (lf 2056395)) (lf 3375445)) (node (node (lf 1302559) (lf 972862741193359374) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 108861046964236) (lf 12819226783) (lf 12819226783)) (node (lf 6912794663) (lf 7969885260326791331908) (lf 6912794663) (lf 6912794663)) (lf 94567664025616))) (node (node (node (lf 900803498022609028) (lf 95668115193886) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1433647) (lf 1130504672680280102) (lf 1433647) (lf 1433647)) (node (lf 1504262754990080014) (lf 1098959680723877908) (lf 1504262754990080014) (lf 1504262754990080014)) (lf 16577880243)) (node (node (lf 1204243) (lf 1425454) (lf 1204243) (lf 1204243)) (node (lf 103915996881045) (lf 1130534363923857512) (lf 103915996881045) (lf 103915996881045)) (node (lf 8191327264458147414166) (lf 118759604551736) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3473693)) (node (node (lf 7896026205551422750854) (lf 747682759421771784) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 417835) (lf 9002758780282980319240) (lf 417835) (lf 417835)) (node (lf 1843297) (lf 882796790993518630) (lf 1843297) (lf 1843297)) (lf 3490145)) (node (node (lf 98967590576260) (lf 1130512368053829652) (lf 98967590576260) (lf 98967590576260)) (node (lf 140750441922744) (lf 972854491231944716) (lf 140750441922744) (lf 140750441922744)) (node (lf 131957033582820) (lf 8781623065464292442182) (lf 131957033582820) (lf 131957033582820)) (lf 105562780467216))))) (node (node (node (node (node (lf 1138821) (lf 117657408552976) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 10403102742) (lf 1368103) (lf 1368103)) (node (lf 117111478853765) (lf 7305793435686459179020) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449976939) (lf 9445777909713082318918) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476787339) (lf 98966650126366) (lf 11476787339) (lf 11476787339)) (node (lf 91276186993368266130636814) (lf 972868789379727398) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16107962568) (lf 8560117993903508357140) (lf 16107962568) (lf 16107962568)) (lf 13724904574675183108148)) (node (node (lf 14161191059) (lf 105565196386356) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 1130537662727225452) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777753) (lf 140749837434936) (lf 1777753) (lf 1777753)) (lf 3440927)) (node (node (lf 31337759301641) (lf 1130504670667014152) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548459) (lf 972852292208689160) (lf 1548459) (lf 1548459)) (node (lf 193522637217886) (lf 1107976775717486630) (lf 193522637217886) (lf 193522637217886)) (lf 3309923))) (node (node (node (lf 11074117765) (lf 7822284261949826400280) (lf 11074117765) (lf 11074117765)) (node (lf 3288653833) (lf 1130537656955863062) (lf 3288653833) (lf 3288653833)) (node (lf 1035945575462789254) (lf 107761669537806) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 131957302051044)) (node (node (lf 95118293082253) (lf 1294366) (lf 95118293082253) (lf 95118293082253)) (node (lf 62125695688749) (lf 138003205521456) (lf 62125695688749) (lf 62125695688749)) (node (lf 64327403610181) (lf 747680004737122326) (lf 64327403610181) (lf 64327403610181)) (lf 1112522164304265398)) (node (node (lf 117108525670547) (lf 117659958689846) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091735) (lf 639585917098639368) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441764553) (lf 127557845188696) (lf 119311441764553) (lf 119311441764553)) (lf 3359031)) (node (node (lf 101715094446217) (lf 698139315498287116) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362575917) (lf 9445615746041636225032) (lf 4362575917) (lf 4362575917)) (node (lf 1990887) (lf 1071964470836232240) (lf 1990887) (lf 1990887)) (lf 3391869))) (node (node (node (lf 11208302727) (lf 95667980976156) (lf 11208302727) (lf 11208302727)) (node (lf 11745468587) (lf 16846225512) (lf 11745468587) (lf 11745468587)) (node (lf 110514274869385) (lf 882783596853985294) (lf 110514274869385) (lf 110514274869385)) (lf 62129856946281)) (node (node (lf 96216999387275) (lf 105564659515436) (lf 96216999387275) (lf 96216999387275)) (node (lf 62126769446929) (lf 1130512371275055172) (lf 62126769446929) (lf 62126769446929)) (node (lf 8117540287063797563540) (lf 108862657576996) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 17248813248)) (node (node (lf 7822230220957885309060) (lf 1572928) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515577) (lf 9445408580458776805384) (lf 1515577) (lf 1515577)) (node (lf 1810643) (lf 140753863966836) (lf 1810643) (lf 1810643)) (lf 3211591)) (node (node (lf 1286173) (lf 1130533258238197772) (lf 1286173) (lf 1286173)) (node (lf 4362592311) (lf 6051171644292049518604) (lf 4362592311) (lf 4362592311)) (node (lf 16443547845) (lf 1153051255569743920) (lf 16443547845) (lf 16443547845)) (lf 6346391609265000529936))) (node (node (node (lf 84122371432583) (lf 131951865233436) (lf 84122371432583) (lf 84122371432583)) (node (lf 95119232770189) (lf 891802896575283236) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560262138234951729288) (lf 101165002326036) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 17248952559)) (node (node (lf 26939175837705) (lf 105564793733166) (lf 26939175837705) (lf 26939175837705)) (node (lf 93091568025198314593337364) (lf 1130537660177088582) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122610110881991) (lf 13153894448) (lf 122610110881991) (lf 122610110881991)) (lf 3375377)) (node (node (lf 100615985488019) (lf 1966192) (lf 100615985488019) (lf 100615985488019)) (node (lf 105565532897460) (lf 6789140484234552836104) (lf 105565532897460) (lf 105565532897460)) (node (lf 14832803997) (lf 8707691955289546227748) (lf 14832803997) (lf 14832803997)) (lf 3211609)) (node (node (lf 86441664369572064459407374) (lf 1107970730014720014) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 96718788228421268288241712) (lf 135249326424076) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16577847527) (lf 8560262135479863541828) (lf 16577847527) (lf 16577847527)) (lf 8855220860888101011472)))) (node (node (node (node (lf 1204363) (lf 1179664) (lf 1204363) (lf 1204363)) (node (lf 127005875364007) (lf 1130494776001740822) (lf 127005875364007) (lf 127005875364007)) (node (lf 125357748953220) (lf 8560181039900245147660) (lf 125357748953220) (lf 125357748953220)) (node (lf 16040943819) (lf 9076843038133824847960) (lf 16040943819) (lf 16040943819))) (node (node (lf 1155085) (lf 8855301933377975222302) (lf 1155085) (lf 1155085)) (node (lf 105015105872015) (lf 1130533259983028262) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728595) (lf 90170020102166) (lf 1728595) (lf 1728595)) (lf 1103514964915290292)) (node (node (lf 7748434236364146507923) (lf 117659824472116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 5239505895649074839560) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348809) (lf 129755526299716) (lf 53332287348809) (lf 53332287348809)) (lf 3326247)) (node (node (lf 48929945329673) (lf 1130512367248523272) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564843) (lf 1098953083654111240) (lf 1564843) (lf 1564843)) (node (lf 17248821471) (lf 8707908129171172032550) (lf 17248821471) (lf 17248821471)) (lf 3285391))) (node (node (node (lf 13221798021) (lf 7896161310237346398232) (lf 13221798021) (lf 13221798021)) (node (lf 7046750217) (lf 11141341222) (lf 7046750217) (lf 7046750217)) (node (lf 57729259987013) (lf 129751902421006) (lf 57729259987013) (lf 57729259987013)) (lf 131957302001836)) (node (node (lf 774698310208405636) (lf 8855220876281263800364) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35737416622097) (lf 130852286480432) (lf 35737416622097) (lf 35737416622097)) (node (lf 12544308436063486623812) (lf 1153003976569258006) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 8658002029)) (node (node (lf 117108525703317) (lf 1490998) (lf 117108525703317) (lf 117108525703317)) (node (lf 135802102669463) (lf 7969633025762309292040) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441666201) (lf 135254426697816) (lf 119311441666201) (lf 119311441666201)) (lf 3350935)) (node (node (lf 828746454143238280) (lf 1130493675819008012) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4094074909) (lf 9445624753240890982408) (lf 4094074909) (lf 4094074909)) (node (lf 7315726437) (lf 1062958370958917680) (lf 7315726437) (lf 7315726437)) (lf 3506557))) (node (node (node (lf 13355835527) (lf 100066027552796) (lf 13355835527) (lf 13355835527)) (node (lf 15772016811) (lf 16846274670) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906183) (lf 8560117990604973473806) (lf 128107668906183) (lf 128107668906183)) (lf 62129856913457)) (node (node (lf 96217938911371) (lf 116559775957036) (lf 96217938911371) (lf 96217938911371)) (node (lf 12148170899) (lf 1130533261996294212) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834291348) (lf 135250937036836) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3195139)) (node (node (lf 47832447000599) (lf 1638472) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362543159) (lf 101164197019656) (lf 4362543159) (lf 4362543159)) (node (lf 1827027) (lf 7969741127546529169444) (lf 1827027) (lf 1827027)) (lf 3391821)) (node (node (lf 103914386137229) (lf 16845488142) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228309023) (lf 7969633027961332547596) (lf 4228309023) (lf 4228309023)) (node (lf 1892455) (lf 7969885253729721565240) (lf 1892455) (lf 1892455)) (lf 86871082516496))) (node (node (node (lf 110511187370117) (lf 94568603549726) (lf 110511187370117) (lf 110511187370117)) (node (lf 130303739076749) (lf 1130533259848810532) (lf 130303739076749) (lf 130303739076749)) (node (lf 22281027652) (lf 129752305074196) (lf 22281027652) (lf 22281027652)) (lf 17248952553)) (node (node (lf 1225005488064806920) (lf 116559910174766) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 134702322573477) (lf 1130531064315183192) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804250415255) (lf 15838576688) (lf 135804250415255) (lf 135804250415255)) (lf 3522833)) (node (node (lf 118208171532423) (lf 1130481580922486792) (lf 118208171532423) (lf 118208171532423)) (node (lf 105565532881048) (lf 8707601867903835865096) (lf 105565532881048) (lf 105565532881048)) (node (lf 6510338079) (lf 8560181053094384680996) (lf 6510338079) (lf 6510338079)) (lf 3391835)) (node (node (lf 999903581552459918) (lf 738675560972320788) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11806492703664571351088) (lf 7305649320498383061004) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 16577781927) (lf 8781695121958818873412) (lf 16577781927) (lf 16577781927)) (lf 8264952072126085890064)))) (node (node (node (node (lf 4630585349) (lf 6420241640352802766872) (lf 4630585349) (lf 4630585349)) (node (lf 126455515504774) (lf 1130511268676403222) (lf 126455515504774) (lf 126455515504774)) (node (lf 5839069255) (lf 8707908114877520871436) (lf 5839069255) (lf 5839069255)) (node (lf 893035) (lf 9445804952201567518828) (lf 893035) (lf 893035))) (node (node (lf 3020038157) (lf 7896107270340352737310) (lf 3020038157) (lf 3020038157)) (node (lf 1071961176664260774) (lf 1130538757541249062) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430150867) (lf 118757322850326) (lf 14430150867) (lf 14430150867)) (lf 65427854778423)) (node (node (lf 46731190542357) (lf 131953475846196) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424767508503) (lf 630578717843881992) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287332377) (lf 140750642741316) (lf 53332287332377) (lf 53332287332377)) (lf 3522861)) (node (node (lf 10330573028832560988168) (lf 1130531058946473992) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1466523) (lf 8560117987306438590472) (lf 1466523) (lf 1466523)) (node (lf 17248821465) (lf 972878680487821360) (lf 17248821465) (lf 17248821465)) (lf 3178869))) (node (node (node (lf 4764803079) (lf 1245208) (lf 4764803079) (lf 4764803079)) (node (lf 3825508361) (lf 12349300792) (lf 3825508361) (lf 3825508361)) (node (lf 57729259986953) (lf 140747018862606) (lf 57729259986953) (lf 57729259986953)) (lf 132507192090799)) (node (node (lf 1171471) (lf 7896017206044386557996) (lf 1171471) (lf 1171471)) (node (lf 3288702993) (lf 140754333728816) (lf 3288702993) (lf 3288702993)) (node (lf 134704470319301) (lf 9445561710542689075222) (lf 134704470319301) (lf 134704470319301)) (lf 2105473)) (node (node (lf 99516339626117) (lf 116561118134336) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802505322647) (lf 81372987424776) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709622395033) (lf 134155988795496) (lf 123709622395033) (lf 123709622395033)) (lf 3506497)) (node (node (lf 972878684850667656) (lf 828747552983023628) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 499741) (lf 8707908112678497615880) (lf 499741) (lf 499741)) (node (lf 7852564549) (lf 1062968266563715120) (lf 7852564549) (lf 7852564549)) (lf 6641512492847125954576))) (node (node (node (lf 7305658333200028598407) (lf 105563585773596) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926672416805) (lf 17181139072) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490495625) (lf 8560172033800502018062) (lf 13490495625) (lf 13490495625)) (lf 70926084186161)) (node (node (lf 783705509597364358) (lf 131952938975276) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1089971177462849682) (lf 1153059506470518852) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 65426915254295) (lf 108862791794726) (lf 65426915254295) (lf 65426915254295)) (lf 3318163)) (node (node (lf 100615582834835) (lf 131955623329876) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953542169) (lf 127552476479496) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728715) (lf 828752495148138532) (lf 1728715) (lf 1728715)) (lf 3359055)) (node (node (lf 990895282651873428) (lf 137998239137806) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953575583) (lf 9395634188) (lf 12953575583) (lf 12953575583)) (node (lf 7047274535) (lf 9445705844422462865464) (lf 7047274535) (lf 7047274535)) (lf 7822194185559232315408))) (node (node (node (lf 900799099506311300) (lf 7379481342685233922078) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1062952877763674252) (lf 91269867372582) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 183625824583750) (lf 9002758786880050085908) (lf 183625824583750) (lf 183625824583750)) (lf 16577896691)) (node (node (lf 9731956873) (lf 123156980039726) (lf 9731956873) (lf 9731956873)) (node (lf 101716973625493) (lf 1130538760896692312) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653068487) (lf 17180917808) (lf 135804653068487) (lf 135804653068487)) (lf 3375389)) (node (node (lf 7896026205551489900690) (lf 10402988040) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 499739) (lf 7969741112153366380552) (lf 499739) (lf 499739)) (node (lf 15101321431) (lf 8707908128071660404772) (lf 15101321431) (lf 15101321431)) (lf 3408225)) (node (node (lf 99517413499013) (lf 137998641790996) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620231151800) (lf 747674507178983436) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7584161865) (lf 9445804930211334963268) (lf 7584161865) (lf 7584161865)) (lf 7822284257551779889168)))) (node (node (node (node (lf 10000343173) (lf 98966247473176) (lf 10000343173) (lf 10000343173)) (node (lf 3825524773) (lf 1044920335768289302) (lf 3825524773) (lf 3825524773)) (node (lf 127008023044231) (lf 81373390077966) (lf 127008023044231) (lf 127008023044231)) (lf 893029)) (node (node (lf 95117487743115) (lf 117658348077086) (lf 95117487743115) (lf 95117487743115)) (node (lf 8781505959233624260750) (lf 138001863180336) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 134150485868566) (lf 14430134419) (lf 14430134419)) (lf 135805189939383)) (node (node (lf 86321931657363) (lf 7896107283534492270646) (lf 86321931657363) (lf 86321931657363)) (node (lf 101717107957927) (lf 8559919828922833928200) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691760790363645214744) (lf 130855172161606) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3375413)) (node (node (lf 119307280507029) (lf 1130537656016338952) (lf 119307280507029) (lf 119307280507029)) (node (lf 2056347) (lf 7969876220142187741192) (lf 2056347) (lf 2056347)) (node (lf 1892581) (lf 891820483057057840) (lf 1892581) (lf 1892581)) (lf 3449251))) (node (node (node (lf 4764917767) (lf 86871887822876) (lf 4764917767) (lf 4764917767)) (node (lf 7046897713) (lf 16845946950) (lf 7046897713) (lf 7046897713)) (node (lf 57730333745161) (lf 8560027918612425900046) (lf 57730333745161) (lf 57730333745161)) (lf 131957436268718)) (node (node (lf 2080514063) (lf 7084369473998944649260) (lf 2080514063) (lf 2080514063)) (node (lf 62125695672337) (lf 1130522266074546232) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311307415701) (lf 9076843001849941131286) (lf 119311307415701) (lf 119311307415701)) (lf 70926084087873)) (node (node (lf 7822122132367603810436) (lf 123158187999296) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076653869361651925142) (lf 9445399573259522048008) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 977398781112287384) (lf 140753327095916) (lf 977398781112287384) (lf 977398781112287384)) (lf 3195205)) (node (node (lf 1286299) (lf 1130522263121756172) (lf 1286299) (lf 1286299)) (node (lf 12685058221) (lf 8781713103371979554824) (lf 12685058221) (lf 12685058221)) (node (lf 15638241445) (lf 1099005860212703280) (lf 15638241445) (lf 15638241445)) (lf 6641530507245635469328))) (node (node (node (lf 40133852274697) (lf 117658213859356) (lf 40133852274697) (lf 40133852274697)) (node (lf 90673421184014633310388236) (lf 137999715532836) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15638143177) (lf 82473304375316) (lf 15638143177) (lf 15638143177)) (lf 132507192107241)) (node (node (lf 1187857) (lf 100067235512366) (lf 1187857) (lf 1187857)) (node (lf 64325255864357) (lf 1130531063107223622) (lf 64325255864357) (lf 64325255864357)) (node (lf 103366625961301253300994070) (lf 130853024677926) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3514795)) (node (node (lf 118208171548823) (lf 1753174) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107974297) (lf 135249057988616) (lf 101717107974297) (lf 101717107974297)) (node (lf 1663131) (lf 1062939679261065252) (lf 1663131) (lf 1663131)) (lf 3424597)) (node (node (lf 10551816850382935736334) (lf 1130522263255973902) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 864796144030826654) (lf 118756651761676) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16040927463) (lf 8560181070686570725444) (lf 16040927463) (lf 16040927463)) (lf 94567664025616))) (node (node (node (lf 1006739467) (lf 95668115193886) (lf 1006739467) (lf 1006739467)) (node (lf 26941189316623) (lf 882796796832153638) (lf 26941189316623) (lf 26941189316623)) (node (lf 16175079625) (lf 1153002877057630228) (lf 16175079625) (lf 16175079625)) (lf 16309182643)) (node (node (lf 1543675923) (lf 100067638165556) (lf 1543675923) (lf 1543675923)) (node (lf 134702859460773) (lf 1130537662458789992) (lf 134702859460773) (lf 134702859460773)) (node (lf 9076798002144061571222) (lf 127555697705016) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3490077)) (node (node (lf 1253401) (lf 1130494775062216712) (lf 1253401) (lf 1253401)) (node (lf 352283) (lf 9445480638052814864392) (lf 352283) (lf 352283)) (node (lf 70925010329689) (lf 972868784883105830) (lf 70925010329689) (lf 70925010329689)) (lf 3514795)) (node (node (lf 125356406571173) (lf 1130522263658627092) (lf 125356406571173) (lf 125356406571173)) (node (lf 140750441906360) (lf 1044912086343614476) (lf 140750441906360) (lf 140750441906360)) (node (lf 1080992019110461640) (lf 8707908146763358076998) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 7822320286348798918672))))))
set_option maxRecDepth 524288 in
private def p27098 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d760d38f6889ef13dc7ae44b5896a15827b8c05309f2109a7b7c049084920c628a88309edb16dc25686869ed706a47b4c01f00f13d262de84bf1e911cae3d9872b0701147e0c784ab0a3d1d960d4801f00e91d163a287a10eca147a3b5c5e308a21092267c19b00f1132e2658547099d1bce379872f0ed53d9e2b381d49ecb17842fe4f63872a0a527b0c5fd0f4716ac127863705351cfe1e9833b070a0fd217ac029081d0bae17a82eb0741148e39f84a90f461d9c2914f5f86420e827aec4f10ac13d6e0b281b69eb300dc7a3433186620cd41d047858f461e142ce47418c6a259a36bc6d70e813d5e00780b29eab0cb410c4eb9802e101232fc19d1d7118f632f85df0c793d4e32f8ea09e873d0c3134f518dda1c127a7c24f07413d360e781448a07005c2814f49805a3d227a5c5e51d893d2622c84109e8f176c26984189e8b16a432144e989d213942b04f438b521a22281c5b7094e1012280c5010a9e140a74ec0551d393d0624b84fe9e7f12a4202445b8b8e12f422d4f3d8bb6137420c4f3b83463ce60228078868717b4024842686830d041c683429e6f007407986a89e6b16ec3004f33801200140b94f31800a05d2797c46500f50c3e027842486170c3c1c2830a9cff015473f4f2d82be15ec27f4f2b825e159c264479b89d6108234cc59d0d321e143d1879a9e5311542de85fa82f705ec633818f19f905ee0c6819318d505de0bd800d02ed3c9e7938f29199608dc67f4f298476090c6624f2796ae2d3c11c8b489e4b351c66882e318e93c8e01381fc9e430f2c2b78ece8d27207c1ad89048d1b040c09e462f8d26168c346462b8c5e16843154f1f88c2166278ec0971daa18841308f1b8f5a1c4e3ca87128e2f1cec38b4f198b96081278bc4b90ac102ae04080aa9e2b19dc34543298cee171c34541ef87120e0c2bc81ee86470ca419183a09e270f6419d4f11820605d2787c10302851aa604080ae8d4b1a942d386a89e13049c7844f0d8bde086a785c3d51d1d1ca63cf87289e13159c1f74f078d461a8419c84fc9e0b0cbc27e41d9837e0762781c08101593c060e281bf01593bfe24c86809dfb020406a4efb8492004277cc3d507e93bde02084189deb0b341d04ef38bd616aa778c10b09ca1282777c5eb1ddb011c10b4eeb801a003c06a4ee9848e0a5216ecac305ba28123afc79f0ebd116e22d8ee780461042772c5ab0d5619ec2b04ee38bbe17f23d3c3c907cd1b6e3d386db1dc31ddc2c24edf8f421d1276ecedd1dbe336c10e8cca9dbf08d41148cc09dbb330c676822319a53b6e0228074816b177c2fd40b18162001c05a478387b61e0a767cecf0b093b660de83cf0296078a76bc1bd07a2030c0f24ed5876a18843594ed3875615ac768c5871d9f0fac71bc77d0efe1cda0f6c1c103d90ffe30c8e368397250435d8962828f06ec2c284ab039505060a08009028d0ff601085c905f2080a03ec3ff07060ff203dc07d000a01ea368c02d08191b3e00186d10d9d3b36307846a9d9702140574ec980a63b2237ac79f0de93b2627c8e8c9d8f16f42054ec586560862761c5bb0bf93b0616a83a09d7f112c75ec5e3084d3aee01681429d73040c0bc4eb7805e004275ac5c308151e6612382708daf1b5c3cc4eb38b9600bc2074eb189da11242114eaf88963ab62f184249d5712a44154ea9820a0e82046c1c501191da63c787689d4f022406a4e958bd21c2e2f882968dc31c2c2c386e10f011c0e74a87029d4b11e4751c6dd0e113a86304863a9d3f3a0c3d24e9d8be2109274dc5ef04313a6608181729c4b15947124e978786075a3abc7571d2b1ecc3ba4e938272049c0084e91824604cc0084e8f848e0a6a0ebc56703ad3a362f684289d1739f42c34e898be210a2743c5f104353a161de83fa9cf706fc73d47118e223a0e3d987568de31e3c3784e758cee1a2228ece750a393a063d1873e9cff17c410c47598dda1dda36ec6dd0eb139f671a87769cf70ef40ec4e798776395273bc51f1ceb1cfc3d187669ce71cfc3d1878c9ce31c843cf87aa9cdf34cc3258d349cdb091c14b4e6b8bc217ea734c5bb0d16169c2fd46058b3e1a8a301c6030b3e1812733c5a70b5218ea732c59f0b4218ea731c6ff0f5d398604786151ca9397e2f386a29cbb01745a64e5b87760fd272cc3631c4d395e1a28395053d395612382769ca7010c03b800701a9394602580d4863b0f1c18e46f98e661bb63d486f88dbf1b7c3764e4f877e09c2711c0d103dd1e4e1da8e228cbb1e4c32e4e4d859a392e12383bf074139260dd81ca9c8f04440ca4e459c6a1cca721c3c1025a0fba720c1d903aa0f040a14e3f8412334a18ec2cb06391e4609a81b88f0707040ae81ec8e1b16ec2fd46418b8e104231fc7a10e19036e31f85a50c81036606c800b01b51ce637087388d9b1b343c1859c8e371e5438d471992420d24485428985121e443d987189c7b040c0084e3b838207ba71cc497099138de32d86b30f271e4c71ac7a90f4d38ce02180d49c6306f416383cb07d60794717c7311c5b1ecc3814e2b811e09da714c3850679389e1dc83f49c4b0f0c0ec46ff8dbe1bfa711c1bb0126073407686f90f521ba2710c09b012a1f7270fc56d0b0d075e0df812f03ad0fbe0df81d687db0fbc1b883ec9c3b06ec1d481ca9c3706f42b783cb03c53866309839b0ac1) (q (ReplayFast.packedGroup 6 0xee482e437386e60c6a84fc05104250b6e2e281fe850f082414341c985b60722827c563209d427612282a704c1426e31086b4a1331a143944f13841a3c4a311c6250c4616aa7e0c3d31f81425e1d886850d6142561e180a703a6047c09580671df641fa849c0a5013e0042848ce450d65423e2b28e2507de0094050811f00211ca61d88e710d611c1e3948706a11b171c207508b8bd60852844c56507dd42061e19080a10f126c087508584423602841c20d01960a52840c565207541fe05381d304ee09c4095907aa0fb09c483dc5c5040541e61db86150d6541de1dd905ca0eb125c27e50738d060c22838c0a703a541be2428966a0db15dc2968598a0ab01340084ea39d4611ea3c1c5790f053a961ee905483cf15d40a884171d4a079a835c1151c9141a631385a50bf539c673882e6a0cf0c34832c39504e5418e1c78272a0c3188481f8ed4a0bf04ec1f7505d87aa0fea82dc5651f454166165872aa09f15dc8275057875a026c08d81c8a0ab03343ce50538a6641462b18598a09f14942cc504d8bca0852825c7510df941262f68f6ea08f1cbc3d750458b9207fa821c46b0ac141063108ed5013640fe3d6903d8ea211ca81dc0a703b140e613890378496189a81ac4c9098a40ce0168e18a063170434585a90c4d389e1e9835d1c4d40be01581fca05b16fc0ff502b8aca39ea814c56503b1409e029842287f30f4c1b083f8a04b025c05e82a520470794810c0ed203f1bac384501d8b7e3af6010820088a3114475e41d1804a05140df81d10ac138f60258e3ca037041416b4293809a0a4a80cc04f1ddd405e33285fe912f12b444b50158b96114c17a44bb809a12ea809c0250f660512808c3bd07e9005600a843b1e7d403e01382008823172c2084f298cca3ca27fbc02b1fed40362bd8e3aa017001410150098cf20b5a7a6c0251e99401e10b829104313b160288ec4a00b00ac2e483030405400e014840ca003172c01784129fff0f4c72c4ffd82060bdc0a14411805e1042273c4e709c2158225fc4bf0da13fee2de845505e93fe623985438ea2150a222c5bd08893fde2df8ff585ee080a7f9c0531d593fb62f18fec9fe316fc3004fef88be180a7f6c44b061d113e2f1844f0c013fae0288fd2888b11142074edb8be2085a135c2f304d5068e0d18eda9fd317241014fe7859a0f6419f4fe58a8a13fa7f1c59f08493f862cf82009fbf0efc72a4fdd82b2043a7edc045034201e27ecc021008e3f4a7ebc5bf040109ae13581fc9fab008413a4fd38bca16fc7e8c219042e080c14882009f9f172c1014fcd87760fd47e5c38f04ed3f26011845700ed3f1e2e582009f8b3df426a87448d9f03fc03f80190d9d3f0e02281a100e51b3e3678f7c8ed700840fe46f180921daa149c2930bd6086a25dc2930de112d625d84b49efb00fc7be4fc186c20fd27dfc3d307ed3ef62c286d30eed3eee16683049f7317bc10b4eff85aa3bfa7dbc24f0b553ed63c685f89f6716943134e739ce617e27d8c3d707f53ebe251853c9f5b39947714f538bbe3d4a7d5c5b90bf93e7e7a384d31f3d3ea61c381d89f4f0bec26245238a461cea48fc563098d225e2db84049113222444b814b123d22260a7814d11113e962f086009f470ef41f74fa187ae07a27cfc7490ed214827cec08501593e6e167810e9f03011c03b478f8f1e35946a582291aad3c762bc81ea9e0f01242114ebd80923af2769c0231caf16f42074e4187b2395a711c0851d9938662e1840e8f67027400840b59cca02d23d4ce671f0d1e86360807c8f3f0f6c3cec5791c751e562b281d48f1f1e3c6ae82251aa11e3e116823f1a911bc62f5821680071bc400147898be2109a3c3c5ef1e0d1dfe35e8ed28efb06fc7204773876a3c723b8c6ad1c31077e0de81de83cb06f40f241cd837607320e4c1bb03910c761a4831c83cf06f40f341e3837a078a0f0c1bd03c11dbe1ee8e228e7710e47c047018e761c02377c73b0ddd1d863bf877c8ea71dfc3b0472f8efe1d4a36cc72f0db11b9639786e48dab1dcc36a47518f2a1d42375c7950dd51c863cf87208da71ea436943818f520e023a7c7a90e9d1cb63d9872c8e4f1ecc393476d8f1e1e7224ac7a1092916763c4859c8eb71e1c2ce45438ee2150a396c76d0a851b4e3b78542892b1d6c24a43818e5a0e02001c6d300051b5636a80028db31b640014f67837e3d9a7ccc5e908413cbe0d68f2e9eb310d47ac4eff8d563bfa76bc5751dad396e1ea8e5a9d63014c7584e25837e3892087c1c3021d1a06355868083a706fc0e941d5837e07520edc1bf03b5184e356861283d707040f541f1838207c20f4c1c103d13e5e1db86b08de701443794f718bda3dc27a5c0511e953a1e02a8e869f2b125c27d427b82aa004213ac275070e09ea7c9c6470bf13e462f684249f03006c7c04f8b80923bbe2f484249c9b170c17a429187b23932146c0471dde17ac14682911f153e3e0238f548e1f1cbc3874f8d8a8e13ea7c5c2191f130c7c1d04f878bce1a8274dc08901ad1bce19c8e9a8d9f1b3c3a341538de6054a7c2c32d1f0717bc10a479b8bda1e6a7c0c5b31e7d3a2602a8e889e2f041c2b044c389863c5a786c05106723c327bfc5c11ce93df626a84189ef70cb473f4f79865639fa7bbc0850ac13dd602784289eab17bc7aa4f738c1615827b4c6090c4d) (ReplayFast.packedGroup 6 0x6ca4b8c19b00e509be2e2826f040101a64dc8a2f008e01a45198971131126e60348a37044a28ca3b8c5b90bca2682034c9b900d21dc4038806f1e0218a23b8c77100da43aa3b8c77100ed26e603481a1035a01ac02180470092282c2aa855b09fa0e6c1c883970b723d4c7d2829f068a26cc51789b913b22ba45718ad9050a0c6426b88dc9373293423a89dd13ce135418c89269367272c4dc8a1880d301a44d98043008e01240228a0d1422272c50c8229143e3d4c4dcc475144526ce314801d21d501a603480050ee3007431446cf88ba3b4a034c6cf01f218a403480470ee2282a417c82f14751b3e34081490aaa15342ad807b00e610ac2308463089a00cc021804709fa26e426389f313de1714100826f0d9e2b2c5008add105e2bb2367c5d7045227544d98aa515421b3c4fa49ef8ab615342638555029213f44f78a6514ce20bc534822315d9299e56e822314cd29965328223159527be500822313dd27ce2ad854d098e15540a484fd150e2a0c53f89f3105f13542548185105d3e9e1cd8389037e071405680b1004e09ca7b0c0f9003a01da76dc1bf0161113e2df844e9d6f0bdc2644e218a6e14b421040dd800a0372548c3b70d6529ee55782271521298671783e8948b015476d4a2b9c421f0a505ca33148a08a451749a9935229dc1208a8a9353089c1178aa8823b08f453d4003800604724d0c66b0bf9266e3148a331352038c07389cd008625da340c5c30046115c20746298c5243ac0108681146608d45154681948a18a4340866b1323118c301498d8b7218024c4ca2b046228da31ec6090c7925c601090ea91db05940da4629941629145308a330d020e6c1c485b90cd618a41388f610bfa266c0e281c31d6e0e6c1c885e50bc61784875897d052e00ac1408fef12e226844c689890aaa15342ad899109f6131c25484d311d93d865198f6114c23e9c2f285e321e13e9e5198f61073629841c8829b0d0219ac2dc8fa7042e43c61138a91150611d44e84fa7889617fa7b0c6810cd616e453081c507360e440e080dd1e533a8414b47f987120e441fa42bd857a1f9c3ea82a70ff11f9e15182b10fb50af63e987e7057a1f8a314c6810cd616e431485a50bf93a862f285fc94c3282c5308a4495733b7c268841894e7198c7504a619ea61a02385c39b072207140e080dd0e160c3a505ca33048225da4e4c5e90c7527162948426883300dc20c49c18c123bca4dcc1c3037e15342ad813f1f4e04f24d6c1c3038213b40ba49a783ee09c24b4c5c308a7114c20748b58cd63fba3b8c66b0c051a065198a4907120e6c13b90eb0ee21a044bb88b5004611b451d48b592d2008c010801f138a26b411a89c1116a177c23186650e1922d64d389ad13720e242a683970ab6272418684cd11691a064d490eb0d0209042368acb005e26de1198a6a93631954522468184661a024c2c5df1e511a06340805921da070c0e28eb7044e11b453f4681847a1dc42ef825907120e6c13b83910976085c4c285bf0d0216a47b0498587120e6c13b85550ab629847a58f55141629cc3328fef14d213fc26b88d08d03070c0e28eb70b7e3bcc55c83970ab63d54340477187120e6c13b855f0aaa0e442a6855b0ee226c414b89850466090411e90f1072e156c4d689c1136e16fc2f28f5521ed43c62a6855f21d615542ad877107360e444d88297130a08cc120823d21ea0e2413b90f108da2b2a878d0f1157311b455c50f18bca0e5c2ad8f5521e216fc87bc5ab0d03439c34050f5872e156c0178a6b21f629824c2c39b072226c414b854d0aaa157c2ad877121d60e5c87b90f9080243d411a8231132a261487dc5e50b7a3d542d5868108aa3cd287cd0f712d211b44c450f787360e444d8829b01ee07140e0839b072226c406a829a916b12b417188b4a1eb43d4017802312f543d64c4802114c943a61958f32936326c48748a2aa1e715bc86350e9a1d226c48768233046a085c2f28994a1d326a487589b1004643a4878c46d14c943a60118235043a11b45658a7f14db179410b49b1838a070c75b90eb004229b44b482271362085c2f28241138129b62368989044e29fc10b85e504822b2a4e2ca6d21d22712536c25504b229b2877c3cb07d143b6876821d046625f2876ca5b044e25ea875c1c3038a0042874c25713593d1e0a681e08e8b134c3a28f46a1cf0be40ff50e581360732825c09b039a412c23950e38b86170426250e18d5a183c2b050df8ace022404085610716076286ec16902de0042293c4970a4e131a86dc24d053503c615b805d01e143661ed857b02e207b286bc56b12791a3e2d3859f0d1d43561ed815d03d11d8e2bd815f03d51b7636e8762a1a715ec0af81eca1a30f6c0b681e8a19f43143ac8584a19b15b486290cb8eb2161a377c6ef0f0143262ab855109fd431e0f282658e06161212fc26506ea097a85dc529217543161d980930399224e2b78892a137182c235450d892214342584d53a07e426a14ecb6f1aee08bc6a94299853a0e3c14c50c3825e3d9a853c3c1214d430636d8ed4a17f124439650bd894e252a85dc12f098d42e60b181b6a16f159472150b587aa0a5a859c245054a1dca858c6b700f942be08f90ad893e043a855c3bd1f8142a602682128f133dc43c4833ca14f04b40e95073822241ca852c3d51cb1428e106836aa143))) (q (q (ReplayFast.packedGroup 6 0x441c130517d809605ca8bdc3d71c7545e62bd817103e145de2f686a2a2db17bc351515187ae39626c0c2391b012d8e5ba8b6304722de27dcccaf1f720cfa12ec5590a96131a049c6fd01260914389825ca27f45445a78cd5045e33fa842c14903291be637c83e89abb458400e913e96cb2d946ae908517112d965b2822f04763522789c3a9022e39225b9c1611e250ba61df82e922d92d965b2822316e5143608b850ca2eb104c800802904e144e61df81f7227105be2bd816f03e145362f0914d0d4545ce2a880a1011945c61db89e6a2df08f412082271b152dfe5bf8b9104522ef288ac3b7222932be166833a98ff31fc0c08caea2db09a41d0516b8cda09d28b4c1ed009638ea8b3c3bf026e02a40e9516580e6458400f81d2a2c7334c611828519e1458600e8072a2bf45744c3823f132d45764c18a9d04862aaa8adc04502e5456654e8a790456260a8abc39504e12ca600e807496472c8c594823916614556799804500e5454e8a98237045633028a9cb4b043e2d228a8d151045a08ac5ab515199b6090c5a5514f9a5234ac3238d26a29b168c2fe514b85da0e8265ecdd7197a061c5da5149808a05e28a3c00902f145160238fb8a2870a6c14a85eb2283011c10c4c4b97fa2e1c0708c4aa27f002c056513d89561ac2725c3dd1c952bb63128aeca27701ec5a65139815209c24a6c94d0a3225527abc5671ead3e0e7c18e87042601442805137878e0d441f45135817e15d403f51338d8e33da898c3ab0d6144be3638a58a25b0d7c4c450ffa1fe279a895cf5113cd44a61d489e6a24f151c27e51258052131a891c043009606c2890c1a503d9447e71683cb1f8d447674e8500a237058c20e8500a233083c73651179cc62a1a88ace350dda2a1c359808f0c2a3f7a889c6ad04960e8213dc15b04f51c5602180768dbf1b7c38a511182aa421a717ce2f03c5443e02280769e5714a424b8f2aa21b0f440f2510b83860b3c72550f581a243d2884c2091b05411e76a90471e99441e38986fca20b07dc78151038d120c22880c125026e004287fc6f907d543f61858a6b099543ee71781e49e9b18847a650f9a1ba07b287bc209069e35ea87ac0cf002143c609080108daf1b5c44b50ed860e0c24873c02b0401439614b90730535437e1f7906b03b142ee7db83a0a12b0f2c05f807ea11f009c7eb4f55809a3d52839c04d043141ae01280aea0bf07641f780250d51415637c83ec8ee70aec3b942d185a20e82353c5a30b3e1a9a755ceab0619412e1d0824b0b553db61df8f6ca07738bc1f25025801e05e280fc67b0b55402602382129f8f02fc2ba81e49f2707dc13a4f6d84e63d9617483a09eaf04ec0ed4a5b8ace296a7a6c09708e5310e3108c4281db025c0764f478e720fa27a1c14b03bd1dce1d58ed50ee61ec41bd873907d53cfe1ed83a09e7b092c3094a7b878229ea78cc1510ae6078a32ec6190cba3c0630c86b29da70d6c1f64eab872a09e2621c09704c11cbe3978714987704b41e081da964b0f041f74aed877e07e4123827295d3025c07846378c6e18e42d541e7879e079a571c3d120492b7650890948ee310ec3b84ad9837e437a565c3b32095148e21c8522955f171c20549d58ba227523f3c2af0fcd2aa624b90ba954b15cc7a34aa1875e41aa54dc01b1e7d2a2e1d990e4950f0edc0e649d9809227624d6c05313592a0e2e490e68a0710ec28148978036225a53fc3c3207529ee2b3905e94ef16fc101426b804e09aa01fc03f1e7929ce1eb879c8edf07043b749dd877a075a178c2f113b929ae0178fc694d300bc78c4a6787ae434a532c5790a66166252eceb31c9a09c252dc3ef03b202047494a4d8272076a51bc3b70dda38d472490731f2d288e08b8a1f876e3922278c5ed09e2109a50cc3c3211d284605390a6941b052c70d4a0b8ad61612500c38f070609ca03fc1e5203e03ba00cc3c103ad000e03f8019000527d62b9814d03c527ce288858893df0a5c14d808120a9279e04a81cc93c300940e78f571e992776082900893b311347b0426d8b8a09b410049d58b5e3e4a4e8c0450206066c0bc49cb93962744120822f1881274662682271885272e5928b2704522cc24dbcb25043a2c8a4d9cc3b1882088459349a1829a053c445482f8386071413747bf8b823d0a3dbc5970d851ed601480b28ee3063c75545558aaa1edc08b87be8aab046c08c87b484df009c008411d8d723a2c35940699492047403489a90aaa09bc3148055023a01a42aa826f0c5226a4026882f0482278456e84750ee22bea417c11d00d226a42aa826f0c52013455089d508ea2abc3b8c5eb14e515562aa8aa9047629722aac241136d01a60348976872f10ac759411d823a16e43358f64823b0474034877104de25dc314805100a6012c7a98a7b072e11d4550822715050e5e4ea822713a10476034877104de25dc314811d1422089c5068f5300aa01344d9411d916a26841cb83910bca0d142aa87710b7209bc3148005040601a44bb811d05f23fdc2ad85e30a0a153426489cb06c640044f98227154227d44178aa4939706c41b6411d9396047453b49cb844e08ac54d426f804e09ba3b8c0690ee226e24d0c5b9134126e68768a7714ba08844c0497b937225ec4ca46d78dae3db24dcc9b91516088453549b9845e08ec52d497b92fa088c4bd498982ca) (ReplayFast.packedGroup 6 0x1be25b5cb6b16ed4a1e1e788dea50b0f241e388de9063146c4185283801e04fa940c00b000a02ca37cc6f903990b3e09082cea4ff15bc2b5889ea48702f4921527d879627d2715ca37150e0e54715510d817a443293dd171108949e62f885aaa4af1ddc2c3522ba456495c59080e7178949de41b926d8a36253a625cc4b179f49b459780e7179d49d637984faa4e7368c2188dac9a9f353c206525f9bba497a938c3a91da1497e5cf925f176149be5c48b83085e2e12213c59f084d49b607180e5163949ae2ab8549099149a615288c8a35b0abc15d88b2a20b0efc139910504ed457e1178a78a2bb457c8ae4f5787823d5a832c0ad03ee41948d64d5b96d6356a933cb4d19da08bc6694f3f83823cfa8afd15f047a09045605101a2020fba932c273004e02b26f3c08f075207326eecddd1bce10c46fc525f885e2ea26eec437087a3772435c86b0582497a6adcd97170e08dc6ad42cf893e0b3a8b7ceb308161b442e3830aa1db43b42d386889d5716ec2df83069aff1f7c3f582a30ff9353e0178eaa972f226c284889c96f3257c284895a96ef356c6bf8221170d2dd68b78b77045208fc5ba4b77a2de2de41128b9696d7353c5bb821d16d5353e11982271a9d498e1d590eea4c33c3427d4839812a20e20f0c56f0dc207827eec5c51d790b3e1678fdc99bf0bdc66f525f8f8e0ad443540d3800e0014069504b877e412a92ec8c71516215a878c02521e1419e1df9066a4b7007c8788078a4b3007c186488b9116224292bc0e501c62c4a92acfa70c5143ee0248f65804201da6b2c70303c509962b7826503c535461e590fa96db008438a42f385e63d925b1c1b105ee06da121cb6d04863544111823b16c5090e5b68243045a2d8a6a8cb67045e352a5b6cb6d1aa2087c11b8b629aa3362c1108b9696db35946a8822b16d93aae1df8029005a3aaa929c395070e0c32920d241127549462d384a0a49f145c28d894aa49b400418647d58b7e3e923e9c7d30fa9337e75982f909950a0e141827f19bd1f8e3b085868fab1f5445582b70fc51f4e16087d28f97169c2cf86888f931f24160924c8f931f2415487caa49b0aac43a524b97fa096c6ad52498ade0f2c923c5870e060792435c86b056e1f2a445c34f111549164148517126d490e1e890f2a483142449b51858a8e043a863c56f0796431a881c3090cee4614881523f8a2e25423e9c2a9056a1f4a91ec5111275409600590249aa718841da8d528fab0aac15087d4a477159c53f5239801a00140a2507b84ee00ac83d5237823646ec8e35201876e1bb471a8a870d66023c90052359e4640bc0e9523387420c7c14a5231825e076a718c3ab1c6148be2e4868a9553159c554522d8ace0762914c0a90256074a199c333245148ae5eb8b4d01c2308a8c6c0072319407e003800501a9313e0108072987f407c2b04b239646090c61f4c3d987a313c11d8b229eab3d542805229821219f633e82d6a44f084c8048051035d48961e983fa8f4f0eac1a490971c8a1e9a911c36100f948860b18043036d43e62bd90f8927f0d5449f4d89845e3622526c567078602a4526521f801a050a90ec1f519852f665ec8f2319890b9e1d282e6a4370eac359521380521aa2738ce71242548665c38b8908662e1290bc49f021e0e642b04ee58bda3b928eec59f23b91d962308764a42b01640cb521387621ad2908c007001e050a907ce651ed148361de8fb09c631aec718505586ae4154550512ba2563f1a81dc3492075482e3268ceca41309c430492078b8a189a902ccef19e2191c6765203801e003406b52018c2a09d233cc6790d1546fe1db91bea3ff009409e51fd8cfe127c16b51fb8d6e41da8f4c93f23d224a28fcc3d91cd947de2268074a3eb003c00480aca3e7003c05647298d0a046439450ff875243fa8f8c3b11e01398e8e38e63212d47be1ab86f9154147762d0864291f3477447c401d803a02b28f6c3d723d70eec1fd51e98692244a495c3c71255479e1c391a2a3cb02fc55251e381622f5a8f0c6770d45477e2f185aaa3bb18d44b1517987b645e28c3d1870df5472e1db91caa3b7126c24c82d68157009405551d984e217148e851d7848e39548eac27323a7009c53b51d18042080a8e7c5bb0bfa169c34551cd8b7e09d261fc237187d472e3768e351c920b847cb51c98bca41ca8e3c3af023639228e2c11b2131470e1e383e89cc30edc3768e351cc1470600f813ca37f45c47318f009e330f3c78c51bd8b3e1a2a730ca871cc21aca7e7c02f1f9d46ee37d872105c946e62dd868aa36f0f541fb51b58012003403951b384ee09cc8d8c0271fd146be22684fca35b009c0128304a35713a467551a99ea22a2a8a3d1a1228e02ba8d3c5eb0c7509861d38260a34b001409f51a385360a5c0268efca343002c00280aea33f465c0108304929b25344194ef987723be28cec99f0d5e26628cdc5bf0b760c2a8ccd01d061518b62e0862c9c670a5c14c824d1c651c1e028829886371c1c18d5197860a46141004f1b9e36098a7a7c6ad1e9d05b60b68167002146568c9805105290b4635582d0a3270a6c14a91918bd608628c7cb571696088c5a4518d800a035a8c5c49f0ac146261d383eaa30f1bd40ca500fa30a403c1825185860a172418451838c5633ba79fc2cd1e7d460604b862104bd45fe00f813ea20f)) (q (ReplayFast.packedGroup 6 0x19ac02c8ff10bca0e5c1fb8aad22b21abc9608ab287ef1794113823d151e29f435792c115290e5e54c8227156d03f62df870f072e03f44cc43978b7e118c80e827f06122db42eb4309873a0e2c18440fd8b7e10542a9854b0ab2262c07e8397133e180c2fe845f0bc213144c984fb13460f8e25384d312a10e5e2df86ab200a3fbc19ec25d0d1103f64c5866f08da25ac07e91d283f317842d540fd934a03f417c919c81fb26944c1838b0726261c1fb83e3128d00ee1c9839908560e5c01d80fd0b7e3acc56d8fa5256e13ac0fc859d15ae179495a845b0e1e2664357899f25820cf495c89868e1f1ab4335862688b700ec2158eb309d603f41cb8adb03f22b5c2df86ad0862116c56987e10c4e1c3a3f0c66b0e1f1abc567445b88563acc27592c108b516762158ff101f913ae07e85bf0d5a1aac27585e50b5513ae01d842b1d660e5c4c792b5044e2a8a0fcc59703f1116e2188a9f047a2aea13fc5df202d07e633786c281fb291c1cb92a680770e5c215839d0716008401d80fd14ee07f47e782030b8a07e456f92a904fe01ec184c0f904ed09fe0238a85035a08b455e41f981fa3f3c0108a770076011c215859d01f201ec51e842f085a2aac57781ad03f103f61cb842b073a0e2c07e807b01f228fc13f842f147a29ac3408276805f00bc535427f872e00ec0218047008a03f4215807b01f228fc1ce838b04fe288480e82770d02285c21688b5143909fe5188a3f07260e7414a86ad0d56154c1cc855904fe278c4eb85bf0b5617842ef83450a0a27a446e89e484ff28fc35686ab148e16fc2d585df09d503f61c9803b0086154c02281f1008e0e5c356839d0d560e6403380fd13b62a1450d830915be16fc2d582951546178413f834515d60c643f080bf10e50c2601d8397008e2a141168abd035a1c3a07ec03b008e03f4219842f08b60d1c116838b07322a2454081a90611116e1c583990e1e06b40d48abb0613116c184470f872e10ac2a5855925524abc20883fd1d6d03f601d804301fa291c2ef85d7939e13ae23a8a4e83f32a341128ac081fb0e4c1ce803b0086011c14a80670d5a1aac2d585bf03f22aac72c87d2807710ac0108077073a157401d8f610bad00ee010842b00f205fc03b8397073a0e2c1c983990ab2004407e84eb1ec203dc2ce82d924b6043c0d08157233e464c13b92270d0200ec5538abf044a2a2201dc70f150a26f44ed8ac713fa00ec25480028e1f10b45408a9f044a2aea2cec39d071607f410185c504ed13ae79d8f6b021d0e5e2758397147913ae356839d0aba1aac1cf85530726152c1cc92cd087a13ac93c8ee50b5617a42ce8053009e01244ba8345053e25bc4bf89a3133a0c6414288de8b3b4b3421e84eb24f210ac21c859d12fe08a44c1459da4f20e742ae83990ab2008487d82010b3a3cec7b5810f0022424c2ebc0f7011916765538229151113ae9668439087a10ac019c5c90b8a167c2d9830f1fc600cc0298055009225d44bf89931332267c4b785d7257e267430382850b3a13ac4d1459d8ce60c642ce870f04154b3e1ce855d0716276403c808d04ee004416781fca59b4b2452352cb85b201e40bf839d0aba0e642ac80f701f2278c4e1808d0076004492d80fd021e280c0018f3b09522bba964c5bf23bd49e635686ab24f14b1e30b8784a58b1aac2f786a09ffb00ac7fe44eb8d5613aa8bbc6ab22ed4b0e217889689d717b427586a0a02b16cc21e8eb8805f00bc1ce838b20294b0635582f9245d4afe356839d072617a480c82950c85405680a896904ed1c6638c8930a3bf1ab435591dea57b064c52152bb897a1a2246ec31909ba237295cc315125d2b5e56b843113494ade4d18aeb08622b5295ac97f150a10c454052b387260fd43624adba566264c56d843115914ace959898b086a2b1a959c42d0876263a958c4fd0d494abe55f84331579237614088dca55b193455b52ab89da409a954d2a9085e10cc56452a995b610e456352a7947e10ac2178eb314794a960cd8f0ea543167c3504c1b8baa175c5424c038b6616c45694bd58cca2f542428c1a97ab300c24280b116264a8424280b117aa2f5a951c561001611aa5eac485016208a45ea52a188fe12140588bd71eca08d45e94bf184ae2fc27b2c0471ec9306e0588be0983316442734c178b8e38e2601c4850cce198c33280b12542306c60b8bff046608f45f98c0315061abc60c52a184822f5a94fc6190239406e1de81d28d37134c2ed869a85db0bb480d529d85c21b5a660d18f047608bc660529b879615bc768461b876a186c08e5299817e49220a3c7330e6e1bb471a8761028e3e5a8d8c57907ae07b2645c36f067d005e00b85b508092ed617c91b0899f011400f84ce967f322c5da8191167d322e0c9818d19153bde02180748bbb177477b5297998a33541108b4ea52b2e0c2168b84a5270ef491652918aee41d2947c23d046e357a8d2c00d234943e61eb90f8a1c7052c1e7826483b715940ed4e398ac6149471c4f73a1c6189c3568f729ea3287c7a881e2a51b0eec7e052738bc61082751c0c31d4530f61d78e4896472c8c61e500ba4e610f421b8d9e842b0854109859f20154a2e0fe81ff000a167c10c470ba0321c2a888c123222129962b18a64a51316ec750507f873601a430a838904ed2dde1e1907e8f13014c3c446f98752) (ReplayFast.packedGroup 6 0x1a6c188831722822aec2cf83f68bbb13542a984150a0e156427d895087c7154c20a803f0a0e15642a584c50a3e13ec010839d07260f8c2ed8a2909a616722edc0471f860cac07b9193201116764a88685094e12ac48782f713f50f8e01f85070ab2152c262851f07c608fc2ce43e38aa61054283855909f62b141f18aba8b3b167455a451f8ab210542a9803f0a0e1bcc27e8f8f0bba147c25385da8bbb1bcc7c78a15047e284a2edc4d512a5175e0c58fc4807f00fc3b487b70832118401f801722b9106601d894e80832b0c11f8ab2807f00fc00b92c100822bfc5868419099b2a541148ab2808300fc52a80412582005c20c85d7151a133450183f705ee06ac81785c504161ffc4cb44cd959a152c2ac8111095a13344ad45d7844a28c420cc6ab0bde0cb43514225845228d2105c461061201ea020c03f002e105401d86ab0aa6152c2ac8aef15922bdc2ea92c1098a2bd4112804113fe0fdc2cf86a11e0a1a8a020c4150d5615642a987871512010444b84ad0e7a18fc76f85dd09a21ea43528af30622082c31a8958844b2bbc11287e1159200ec2a5855900420ff42628af5083227fc7ae82f7034e487a20cc6450b66261a112c64515922bbc2d9803b0a961564241846707fa131457a81f9130e27fa0fcc02105ee069c07ed1b5028500fe00b841501fa19142f985d7007e2bbc1128466807f175c2f980fd0c8a176c00b803b258211843668419132e267c2d985f90f1a1e2c7408edf258600fc4b9897507ee06ac7fe84a303f1106607e85f30bae1b3423f85db002e00ec20c83f7035616b434a899d0f1a1e2c7408edf1d7200fc2518ffd14111a561fb85ad03561a5420a803b0aa615644398505144200fc3a38e811f5e3ae2439c3f70b3e3b1454687ff844e2aaa20cc0fd0be6175c36692c108fe176c00b803b0a96156426687ff15fe280c44b873d1dbe00fc20c8a2109a2069429e47ffa582176c2d9899d0f1a3a0401d82410ffe225c55947ff848227da366c03b2582005c5668c030bb619142fc878b1dbe00fc50b81a508c2262c20c84d108fe152c2ac88dd099a14f22ebc5f301fa19142ed80170076152c2ac887325821b345668c030bf21e2c76f803f142e175c4c584190ffe133446ec3f70b3e3b141178a808fff13440d2853e8d9b4b04322801711ba069436684a31ffa1ffc528499d8c8a00ec2fc47ff895a27b2366c6cd0b66005c32288dd034a175c96085db0076152c2ac81f907ee13343ff899f12e6261e73988968fff3ae43ff8ab90e7907e601d859f0b8a3b1441581f9133d20ae2d986730bf21e347409015258e2662366c0170c8a23740d285d72582176c01d854b0ab22bfc4cb85b70ce6261c39e8edf083213444ce87ff099a0fdc2e28af90d9a181c57e86670d5e2c0a3ffc82b0a76017424287fe933b128c2568ffd1405261e2db803b112e3ae450184a31ff92376523803b0bb616cc2fc878b1dbe00fc504487381fa191400b8aef0be608943f0c99304822a9a2f9c0170be62bbc3dbcabf047e2a9a19ec5c906791e1623689c28be717cc3b4c017148d17ce2f980fd0b6619142ed8017007617e43c58edf007e45742eb8a088be7005c566851f957608fc54f40fd81fa1edc521422580422b242d985db0076152c2ac83fd098a2bd42fc878d0f163a0476f92c3007e27fc50e82f7254903f607e80170a3e17cc57e8aab002e0e5c57c86ad044a469c5464225802e089456092c10d5e2bfa2f9c51f01fa1ab42f98af315a21da49038b048ed316cc2ed803b0ca617e43c58edf007e28942eb899d04822ac22f9c5db00761ab406d863b0bd617cc3c58769150216cc2fc865914f11da61ce8393045208bc4c18aa7052a118432fc0f716d917ce01d8edf007e17cc114822f13062a9c2eb8a128be72a2450785d712fe090453c45d78042118479d451f81fa005c3568b0316162adc31d85eb04522a621cbc6ad240d03f61cb80fd12ce193c95643f780563fd207ec3970d2a18c400b841501fa17cc2cf85db0076154c2ac87b7159213ec2d983f70a3e2bc432385f90f1a1e2c7408edf007e2874028832b0cbe27fc44b92c115e9147e356862687ef03f42cf86ad0c4e1edc1cb8ac90b66176c01d8af10c0e27543c583f715ea116e33986cc87ef1edc578847513be2b2407e859f0d560e2c2a58399200a0974348846d137e403c04080f507de41921cbc01701fa167c57787b70d5a2c0c1cb864912cd03f635686ab01fa16aa1cbc62715f103f607e80170b8a259c1fb86470c920e5a1fbc01715f219343db8b08872f1edc58141f9845e2a5207ec5db002e00ec5778ac90b6613ac2e285c915e22bd432386070ce617e43c2878c802f0e5c22f80fd0b7e00ec0fc833d0b3a005c5648af507ee27fc7fb823d157d0fde44b873d1dbe00fc22d8a1c802f0e5c22f81f901fa16fc19e859d0076134c7ac87470e923a043b4823d002e140c28f8abb1fee27ea00bc0fd03f20e5c22f86950b7e0cf42ce823d1eb21d1c740803b15a62b0c00b8ff70952281200bc0170e1e0fda2cec5590a9613142a984150d2a13ec54f8aa707c62aca22dc227047a2a247a58abe83f316fc35686ab03f216fc07e8ab508b613ae35686ab0b55116e2f28227152d0fde2ac854b098a154c20a84fb160e2b3c57883e31a790cf6355900506790e5e07e86030cde)))) (q (q (q (ReplayFast.packedGroup 6 0x3e7a546ca35002e08d45164a898d56171c95d4a6f846a291a4d7c017151226bc5374a8984ae09544e34a85802e0e741c582711c9a260a540c017145926be12c89ae94fb293c52c4a7991ea18d44ae4a4f8cde180a51fc0f9165128f600f8045033601d2514c4970a4a1312513c395070e0c1212fc1f504bd1ece05187b2944b324c5a7818118cd28862e289c0943b20bc3144a1b80123cc250bd267142e2d5c1138cda942f09041148b4a942b0ad41f64a1385820fb2507c4dd1a31281606690d4940703341ee8e8e93ff0e941ab83e8850702dc14140ef858a017407749fd930e0e824fdc3d51cd90a0e141916293ef029c13849e9890615024f2c9e51abe359c11e8b6e93cb27945cc82331b3527969478231171526c6361920c8f1f1e3c4d88231046a08746c549b19362087c6c049e385722d924efc1ad034214024edc6c307f5260e1ce898293af11d461a49d586c21e824e9c01704e126fe6a58d57044e2d9a4d8cd7b044636624d1c3611cb5267e1dc8770933b0eec83191ea860f0c1c5504999856e07d45f64993974e264c5d7451f819a147a4c9c42f1779261e03489b11465260e00b827292ff432c5454975876609640e64971802e0e741c5827292a302fc23d48dd80e2121a43bc18d18c521ce1d4929a90570b348cb407f858201fa3ffc6bd22611d5e3ab85808fcb38dc1f447e18e063b5a3dbc5830eb22a82381c7030b051e3600b8fd08f1707d415a8d568f0f082c6354785855a2d923b8c35d1f7d1db62188b568ed335846aa822716e11d261b1807c8e8f01c40dc4745875644da39ec2cd06ba0f4c19d43078eb216220d5c30d03560c1a387d153252d1bce3108aca8daf38d484b46cd85220dba34dc57709f51a5616390948d23089464b4419883236aa320c57709f918fe1eb900c8c1336bc6ac825b17f5181e1c783f48bf30f5477445f38af217762b285988bb70f7486945d78a8a0fba2eacd27085e342a2e9c2551829173e6d084311b55172e6ee8435087e10ec6ef45af885a10cc5d0459d88722eaa2cdcd0b1a3210c45aa451f87ba38ea266c3dd03d9116e1dc82cd06ba28da224c3b907f5109e88b8a90883336e426e8caa864b0c947c443e381f245821cbc6090c1a0a6a19ec0471eb90c463328ee286130ef482e42f999d62d540728c2a850b402c937427f80461902112c225192a135c691422589aa134c650420b841631a42538c70841712ac2548d128083131c84684c8807f349c675823f19f900be2fb88a2802f005c7e7802f05f200fa017c017005e01042e583f70a96156426490008083005c01fc41908aa115c8ae402f805e005a01dc57d0d8500ce0d68078802f005c01f8615006600ec0208adf159a265c4ec8784808316fc964898f08c6407413f830904162b9201dc033007e005c01d86ad0d5601045638adf0b6a16fc1128ff7258227f457388970e7a16ac2e785df0bc22b94575860708b5089600b8abd044a16fc27542258bca08ac542404180664b24555805922ba089c1888a8c806700cc01f822500821954142833d13050a1601f8285008107e60228970808317d400b8041147e0cf48ae404183f20cf44c1831100810cf62268f8b149d07e601f85af002e00ec4c781f91d021e342fc85d318363e3c5754225802e08941cb4285802e19545514225844a0c44120915e844b01641124033806628d2105c0210c6200ec1ce855307263d9438a8077150a276c14f8045050a1f940f880bf10ed00ce01f8615041600cc0108049089a43ec07b8309259e109c1004033806609044c543118aa615642f88e7f00aa3de419684250852112427f40338416174401f86470b5e185401d846d044a09044b58bb5133e39cc2e8803b112e25cc1fb8033094e20ac4d182291ef625fa019c993089200ca112c5f522b9082e00b8a3e83f3005c563803f0c2a00ec2a5855907fa2b9c44b89fd03f2069c17b84c5041640ba01fc017007608945638ae10b8a2a8c1888adf07c6263c010820305b20cf4572864f047e2af41fe82f715ce00fc4fe43e386222b7c1cbc24115450cf63318396862317143874225a59208945668af90b8a49e45558a8d044e265c0108049089a43ec9658202844b0c4493c85c51d3a11341124311946a01061148a30807f16cc44b86d71d02166c7da4017807e141c00b841500761aac020846706222b344cb8037067a1724802825d14061a443b8818f09520be40da874515822c0411586f315190cf600b8311159a010401f8507082a119c01d854b0ab2131485e8afe86230104188898b04822a7a188c017007e141c02086ab22ba0c442e4900505f209743484311807e141c2ac854b098a005c020841508ce00ec85e899f04822aca112c99904822ab2020c03f0a0e0cf400b8a47007e141c2ac854b098a008401d839d07261754601822515a60c447be8a270082176c2664041844a0102188c03b0e8e3a0454d8a05008207e61fb82f703f21714184902e844b00fc28385590a96131420a8553062208940a484d509fa167401f803b0baa0f8c53e8a81094e175a112c311044a0f8c53e823f14f10f8e1168229153908961128a0f0452284a112c021073a0e4c02281a11f8601e424180f7052a036c11289d308ea2a4a188c03f0baa141c2ac854b098a00ec28f83e31efa1d243b685dd094e12ac56a89fb0ce6) (ReplayFast.packedGroup 6 0xac26540359cfe49d200dc011049a3bec7f08216802b33d400a8d391982345400d843d16be10bc6918049087234bc21580368067175c0f6401b8066006c5af4033802a352c69c401b802a34e401a80331a7a006c670804700ca350400a8d3914a629542e280211fba33d4101878d04da09a411f85f11a0a348c174832508ea40241478c3480cb33d400a8d3914a629541208229046a08fc5af8ce1199e3414010826d051900ce00a8d391982345467a8241045208d411f8b5f19c2333c682803308da2f9a019c3fd1a8a011c0198a5314aa09ac1468d4100ca11346914065802a34e42e880331982345423083e31a5e05fc0d084a71f8a3282019c0151a7200cc6a58b5e8067005469c8033006b333c11a8cf4806700d400d8ce1008e005469c8cc1004233d411f80331a0a34bc1fe8fdb067a0894265820b0a02252201bc2350066008466740359a92006e00a8d39045233d200ac01519c2087401a85df1a82006c5af86f11a4600842318a9713ad00d600d8b5f08c63fc200dc01519c2089c67a401599ea0054667846504662d7a00ac01508ca2d7c5298cf501ce03945f38c35004e01346314015899e11945af8cc11a2a1144639801b19ea00dc61a8035002a1d0c3728065046610c421d8ccf1a46113c697401599ea11945af80150a0634f200ac46516be114463985e51982345452985b5002a34bc22f8f351a8a225c119846d0862333c5f38d23004e01546314037899e11945af8cc11a2a1144639801b14a601347f68d23086200dc03286e31d02225c6a28cad1a7a08cc2368ccf17ce009c63144cf88ca2d7c2288c73031a06046828f4b194111962328be7198234542f28463131a11b469e4465808e118c7b0445188a22d7c45a8ccf1fee2422228c8cb09a2119423184511a5e133c11248cb91963fdc66788b516be118c19e48b5846633d2281ccc11a2a19ac45a92891a5e140c6a248cb91962d7c484cd4f1a09232e4658463099d232e0238a6d0bca45041ec8fe7067e118c00f80470bca4504169801114da294c60d8ccf08ca34bc6608d151f02031c5108cdb082a10b4280890903ea232a6a7c23d19e9352e1208cf4843b08746674cc1998233d26a4ce9d19c100ce11f8032999b110c1874cc1999a333c66082351a71336e74e8d22999b33345af84571d65333666082411a71330667a84550d9e3acc5af8233199d00ce0198d04995b19ac944421d843a33d2223c023088d32ae33280da888f01242238076994f00142114c9586c21a92559c1eb03d215145594c7d801200140bc4c778cce1b22510c3d9070a0b4c16a909314412e56642818117292dde5088b76952b005c54a4c698382392a2d7c4350b5d2b8e2b78ae298cf005c7f54c63802e3f4a0fcc01f03f12a9e2928aa695270eec8db4a298ac628a2232c4651525310e0ce8ffc8b7716ec78a470b809e1c2a60dc0171fb130562268f8a94eb005c53a4c0387b248ca5f6c5bf1d412f4e8129146976b3ad46a74baf87824402174c01705d12e661da8c4285e7005c1794b8fa00a09d25bec49b098d1f963f28584957b2af43ba4b71812a109a5b7c3471e8d27de1e189f6961b0a0c5864b6d8cb234d25b3c3cb20763c62173c34905960b9a5a5c56d1da12c366108c310502308a573c09515cd2c2e1d789e6961312848214afd89663bc257ac3d906892bae331829895cf2c0405e90208e532bac5f18ae715ea2f4a1bccafd06f21ca21f2c2a307c91f8e2bb84fe86331f8c39b43178a2e161218acb09062e0c54654431786320c5c6bd4b099b3a0c5c6564b07854208240fa8d48960315bc8864419844a10623b4cbf7162e08845f6437b8ed20dec6c28221171d29c60668294937f31dc63e822919190f9e4df8b81044235ea1bdc233043a2df2130c7ad0f621c4c39c826106f60f9a2cdca710b352bfe660918f19b608846654afda12e39144ff4af7875e47ba57ac25717ad2bce6a883ec95df062c5aa4aeb95ce333412a8cee95cf096c12c8cc295cb025c04a88448fb7188430c87da95c30a6c4e0829495bf16bc5ce4adba1ea0a6a056c00b000a02b2530d187143d078e53081e29587002c0028ac295af0f743ce447d8ae2105c23e4ad5957a1bda569c14d0a220992568c3dd019a07a2566c10307dd2b2e1e586bd159318845164ac787ba2afa562c075169d2b0e2bc827b019207aa560c5bb1ce929be1de8565205229bc1f74a5b9c7645a452d4a6fa3622adc5394a2d875642441f546db8db6425a510c2471d1e0a5472a8a2104e11dbe2bc876e930738b470d42e3802e28d44c18a2d05c629ba55fc5790f3a38f40f64abd9c5a3b5a55dcea31dad0c5e18b83131b0d0c566568315194d2ae6037806b00212ade04080251c792ad671d8ab387060762558c36f19c92ab602784228007287c0018a86954f15dc7ca4aa38ade35942c14a9d8c162a6e042846a953310942d2846a888b3abc0028444952f03dc38a4a9580563f4a538ca7116a610b45a84a71887610d46844a638046103252fc349238527e62a9855922ee4ac24f8c6ab0a961564345862f0b8e131a4dac62f0652131a45cc6210c3222e2171c6ad0b72189a170c66f0d890b7600b82dd14c629c417089f085bb0b7416f82e313f126be00b89af14be26d412d8aac9527011c7b54a8d8bca450253eca8d14fa291a547c037086a)) (q (ReplayFast.packedGroup 6 0x3474545c584ee1714138503b8ab247f41d0503780223adc0465021893a47f488985aa8ddf2884377501d8a362a8a80bc9470d7e259a80ac6f521093fc67f88d3a8ddf1bbc4a3500d957a387a43ac0bf018221d275cc247077e3f7c13991050ce202b40fb8eb8a01717848f046ef8dde203a5dac40b0b8e2ed27fec49709f6014c7a04ff5878e223273ec615243512362be848c90b7216c28a885c9c97425c73e8e1e8ddf1bbc7258e1e8ddf1bbc4344ff1885e3492796c41104e9306e0af857b18363cb27f5c09510ad3fa60138f029fcf0da47c08d06995b1ddc3c087391959101e20384669fcb008c70c4fe39d2213223b6cfe31fca10bc3b64fe59a3610f45a94fe39a12343421b8b508fdb070c8c547b9804600b40d845558aaa1f043dc81150fd93f8613b827500563bea7eec3c307dd3f6e2b792469fb3183c7e9c08908d53e067c0881f903e2472477c2af11dd3e0640f8f8110453f464828685126d3f1616b85a704313ed67da8aa89f871dd470f4fbf8a8e3f923f8c8030d0a1fc27dad08d1e553ebe2cf85e10826119a7d4cfa910051bbe377880e9f53145c3dd4f9f85820aac474437786ee1b4a7cdc01722953e2e77d808c90433e244128349104132de6eb8cb703122e6a7c4c3511f030d5c47f49b79f9e3fa42624993936e264a7bec54901193dde74e90191cd93d7e007849f20853d760508f3094bf0e9452f4f3182c63cc275bc0a11d6d1bbe3779299128d341641b851712b52d2e41b89ff1231296e02491f68ddf229c7af894714b61bbc8b38b4a8ddf3d7c4a3883721b2296c48c895b125e0e941ab8517078e1bba52dd0d90af60f0c0df84970ace29ec7848a4d1a0a296c56c83ef027a38f41c9804f0ac21414767c46b0b5216943514b4ba1b23ddc9428f5d07563b3c28b8b4b11e13b3e94283ab1d9e237c2b683510fc93b3e1d582af0ada3b3a7aecf5d10353dee1c791691df53dde2bd83dd1c7607b40b490f49ecf14bc88d4f5f914e434c1e28033128e23f47aec3ab16970abc5a54f598c4625c279dc89b0d0a2212798c15900213ba62978011157242e2772c56d0db53b8e13882750b7240da76fc0a1011a15242da4d05949a3412573c2ab15cd1b862b786e116013b461928d870c6e0a5a760c00d000a050a07ec01f01f92bd61078af495e702fc5794eb998c60a6275bc0a900211be61a886f89d4718d423d4e938f520a5a745ce6705ad39d606c8c328eb71d6c2464cad8756472c877403387ba091c1e18daf006632b487a827b22e638ea019c155023e00ca739c3af0399392e3ac91289c8b01140be4e37804606e2718c247077639e413885c507ee3f3c2654e2b815a3bf26f2d0312365377629b848a9b731adc1844daf878648a23adc2470cce19b487282730b3e080a36ac6d50eb536763768e2a9b1f04ac054901a9b170f1c4934d878d563b02563c3cb1139196e2b28ac687ff0f0c6a74289818218d4144437587aa0eec1238f5f1cb50a2630c82b307fe196c1ba83710511361622a84c49b03400c36887949af7165c6854d658782353a68fc3c911e92b6e12383c307ba070457682d1227218dc14d8adb01a2033c885854b175d1cde68f87369ac30ec494f4d598d7a4a624edc3d513b5355e73087769aab42a410980511f4135461ee8ad703da055487a4d4f8aca40a41f780250f1b0f6c3c680810f39352e311826e957715d431a8aba9a930ac41e48ed09a8b38d452a4d419d163b5201bc1fd208a00da69ec637234534e637b87a512ea2a42697c6c10611348e0eb838321a532d60eb90c3070a0e0c051809d1969347e3b08e1e9a2b04b416790a70f66058c03381b087c70f8c3b1812b023e32c2682c57b092e159c0df81eb1c762ad486e83931eed33d61e1907087c7057c869876307c60e341c180c907de46143d94ce18ada430266dc49f02d204947cd4ccf8ada11e2660c15702c21eca65ad111196209ec0f44ab3956632c606480c5002132b61ee90f503d1328665383db0ace07a471d81670aa21ecc4848ca0994f03248684ca19d263d9a63fc3bd07ae296a14ec3d7053a3e8a032c57700c931ce53e856098731084211859f000a103a61ac0530849076e368900303b5306e27e85ed061d2b1e1e18e2501420fbc0548ac697cf103420580051fc52e462d0846a96f7001c2074ab7994e10323aec5650786389455b83ee895f1d742574b678d8247aa5afc5310b31150e2a18470961701c40d84a6d875244aa52ac6191521294e06080bf10f528b64b28a218d7a251a377c56d0fc903c62c486ef01e1275e63f8b9084df091c1c282d304e609bc72a49b7936e37c42188e06936f10f421b8de4931b1d64585411d876e04724a4c3c3014e395240fc81f069a0d44482481f903e0d2441449098f663ea404648cb823e1eca45ac9130d0a255244bc02523e604fa3c6c57902db05b40f646e582ba43540d780c501923a42371c2a5048a3d343978b988baf135c2698cb08ba30934046413d802204f40a180a1245916d61e181d88a070d2c267c2cb2131119668f84d31a5511460668298889f32c465a84d319650f8e0e981d507060a762a281ec851f26dc113823318710a363378a6484470a741118d8f04422eda111c23b04462dea136c3a516cd09ae2ba80bf1c6109a61658380843b1af45164065892e149427f403794d6) (ReplayFast.packedGroup 6 0x229c31f90a90cde03dc50b449583ba125455ec8311035205642890e31029204693b88109153125445348118cea1c7686c88a68ceb23f424acabd0b110b26620883682030b2425286750202125438e43078b121ddc3768a8b10220c1c4544f6d9a6201f42a08a7b06d53d3e2c487771c6a20fc52a88a49baf375c2354cd999d633641408d2a9e8b15f42434f1390a23b7e54588c29da7434427d4e1d9dae20fa41ac8350a2e256246dc8db103528ae5728a2a91b720c4424899f060e236a6c8c56d0b0e1dd47168d9111fa2aee55d88a69baf18441d04d9d9f863a0c2b6883508f618d440d4d9191463b5c47d483191be438c43f482da49e20c44164a45a12229124d9cefb206d0de60e1921686af0d5c1bc48ab851e26ca30bc6bb0c2d1f9e45580df0fcd20964128f829a970f0c88942fd85fa3e6a505c5091415186e2b6861a8397405c0e54d3d87963fd266dc2f312bd197e231865e9957037c6a54c4f9cb6091c1ea907f0776452a130c3a704c1078e1e581e2828f0edc0a3490192e23db2410c3c9079621fa3f0c3c90fd51b561d587e48187288406146878ade1f82061c0c312021a1c40d887f0ade161c3c0873906b6498a30bc619243502661618ed281233e5c3398a871522026404886170c3e1b52061c8210d0e229c0619248843b0ac430c821c84970924125846a917f3b5445f4b4b877e0db42ef490191ce208634388930b0e1dd47168ed711211e5e434904111b11a1e51089470d0e24042b68d4111651bbe1d391368d0f251c34386ef21b24a1486c88af0ada161c41087810e720eac1f446878d0e2404424856d0b0e1ddc3768a8b11651a1e5a5881b109215b42c387771c6a1bb43ba84d1037638747898aa10226486c898872d0c3e19d424a87970d0d2d2e1e4856d0b0e1ddc3c0873910d20ea41f4834716960efc2ef4c3785523b4a480c56d0b0e1e0439c88d9102f0f244804811902e2a2c40849018546462246bc117120122be2bd8cdb115e028c04e8cb121ba07aa457c57b19b6235c55990dd196222ba46bc3c1026e074a462c61911ad22ae46288e5057e22aa462c2b3054a23125f4c097118d2b9e93488e894bb15b46a048af9c760e3c7be8ab48fcf0b1c3f382bb115d0b5612382d48eb7168c2d382470eb64392370c0690dc241fa2efce350bbd29163f487ce85e70bcc40749d98776446a3f4c0c30fd120965228f85065614022efd0791b3915fe743926085f33acc52e827285e71bbc179907705f1123612082271b210be617986ef077615f403e83fb071a0e3c1e283d707a6177c06c8489091a14bc7c188a715ce02fc6c78edf05f23cc455c81a721590be691582f9011e15fc50b9023222e0a3a246c3bb07f60f4c1eb88251f06141c24688a6904b01f41dd83fb07a60dac1eb882508c61184573903b14f63412412c36b15ce451c4128a7b1bad177e37782f307760fec1eb85df19ee350c06c8c3701c603945f48b6113b211d46924ae7914e23f457388688e0745c4434448d891a1c0c627814b11bd313e38192871545310648c830710d1209640d82ab01823104104882493bf44442804951a25217f231ec56d08f5179e2e0830c8bbf0bcc37783bb12a2179c2ef863d0c86092c13b8273222e01f22f3c6ef05e62544627807d07760fe42f38c1513bd313e37782f312a20eec1fc8d3c92a332ac17986ef0776489431880db0bce34f403d8c1512a23574331846104ea14040228c4e92a30bcc377920d22aa14042838951114d34f68458a1692a315bc2c187751d0625422f3ce5f0bce3d125fdc3d31b0d1236381881a863f2e140708bfa85ab083416a8a1d07410bce246831f0dde268c179431f8dde12346a582f3214a299c1ea8247077615f418f901f1dd641948d18f4f05ae168c733875b84061984139431f8776429412383d5232600143ad42f38dde12341ea82470afa352c1798e5b21b2389c01d831f203e419433391a2863f3c2c2fc831f1e9d0bce377848d1a960f5412383bb0afa396c88286c31fd20bcc1688aed1a7a1e62882c48d0dde091c31f803b1fd22b6c33691049fd30dac72d4f7b848e0eec7f44f4f9e9e18e43614f4f87aa091c1dd8f4f074218ec33089709a9701a44cd86e18c2a3e9a16ac2d5041e352a246c6ef0776123433689710dc20364901918d038215ec1eb911b1ef63db41fa46e18dde18fc370514b85e609c28a3c46108be285a370c6b70dc144e616282ab11f544ae2dc91cca253106c2f08500a2370f5c53390d906d60fd2302c5a30c09445e1b191d2a2273c2475b46e1914e1b8447e5111893a1a8a886c497220243d403a51018046007c26350f5808a012483a50d19e1a13f285ec2770b8a189a85cce9d20920d02679cc3319e603945ae5099936a1322810cf33015a408284ac501093a397a7f4ce791fd209ca848c0bf018221fa821d1d504ed40ee6938cd9045233aa33ec3a1207619f427f5021a3e605ca6ebc05d16aa410c5904c898ab6408259fcb3f173632246eb50859fe613ea838c187166d419612383bb20fa39e20bdc17b166e2d3c0c88b549f67167c7d947878ab640ea256c7871a5a12b468545d58baa3462754c1c31d5140e681c8274a0c702b45944c89831e3222821c517018223c2381c56f0e062c02745c3d507763c2c2fc8e8b1cce39947a78ef29d170f5412391931e16))) (q (q (ReplayFast.packedGroup 6 0x29840cb811300b6024263fc92721c6227a40cc819114d310601d894712be2d2e2888e271881206647e895f0ef70f4456946878e6234e48c440ed80ba0d4c0cb40c38572487201dc03b144203b201dc0c3007603b434386b7241a203c434857b95161bf43a88f4c81db03b406182f314ba2062076cb4b0af6030c179803b01da1a1c1d38abc8d0f030c34340eda2f202dc70f877b0dd6236415d80ec9697030c407457b9696030c01d82f30af6236463f90470ff931fe63f8d0519c12d2e06182f315d315b42c387770dda350493d880e93b33f644ec846a818700ec2bd851f01852af62b685870f8e1e041e383511e8d1d3e8a080fa84bf0ae40fa8d5e807720dc453803b14422af201dc0c315d215bc55e86b700760bcc46c8b4b077a46dc12f892f1db21c143a78f4c84bf0d7448c862104bd2d2e46c809701620adc5eb4ae98076203a436c62110d92af655e8e1e95c70f6477a4abd80761ddc71a82f315791f1e6a088c28f7b083c1b543a38f7a026c3e3403b874600ec51049e984220a621d1c3a31c3d20ee1ec81bf0786091c0538e550b8a361c311863722310e8e4f487771c6a20ec1d180c3060e287e1e180a71cfa39524f4c03b107622424ecc24f052d236e06380cb002120ee2b785871076236c4ec87771c6a15bc3ba8e2d1db2185c49649d98076236c2b787751c5a3b6448e48db91b6030c1d189e90ade0f2c4ec4a0d8eee38d455e49e98076251a483c01705a920ee483856f0746030c41d83cb0ade161c4ecc7750eee38b471a81e5016e2af44a4c3d9037e0f0c12380a71292361c2e28ae0920f0e8c01d857d0d8e15f43798a7b248a27a4698451b8dda21645508e61077e241a1d1c03b0746405c28d803b0afa0e8c365c6cb0c5634fc4acc6211189146e01d83a30a3625642be86cb06da287a4acc56f1077236c3ba8e2d1075146e061803b0afa44bc1d186cb14ae27621d1c57d007628b44538959074600ec28d495992b20e8c2be803b141a1b1c50fc88b1a0d28361d1803b0ade15f43638fe711b61dd43bb8e2d1db22d2c4284959874600ec1b6451b8ade161c2b7877512b238b442b8a0d109d0e8e45380c30076287c28d857d145a1b1c68383a3090649b21d1c56f0b0a1dd43bb8e2d0dda0e8c1db8e491516060c70d88c88a37030c01d857d143e28b43638cf7068e2b8c28d8483119a0ad44984ae38afa28b42b785850f021ce43bb86ed07460edc54590ef1191296636386f2943f15f451686c714ae29644ecc2910de70dbc683869386b21a4a01dc9d901860f54379803b1d0927664ec88a68c7f091c50f863e95ab0ef49498f090f65276637980c307aa3a1435b856f0b0e1dd43bb8e2d1c6a3b6449783d520223a1435b83bd13b22af676a88d8943f029c62749f78cce0a624ecc0a7107125663ba87771c5a1bb476c8ede91ff1dd43bb8e2d0dda3b6478948db8ade161a459caa1151622f2454c7750eee38b43768ed9114b2a8447f487d8ade1adc2c187b70eea2464716899f10773b6449746f3818620ec35b907710d21bcc46c487b811e313a41dc0c30f2e15b41dd85870eee39844344839848e1e6483f85c5002e3b4241ac467090d1d0e41a89591dca245a36fc6c323d91b6628a86da87473384422425f812e0adc57486df04bd030e06188fc82031b643a140c3818604041d1883b05e61adc40788d9114e0a941228839241a21a241cc3b30c4220e241dc3a305e6203c57188d890732a2c04d910690370a8490e471d82923d421d1c10107461c0e35c89668747030c08087030e3a206c12286b7114e24bc1eb920d079a0fec43483a3077206ec545891920b21bda40dc70301860404408c6b7114e47b446c47618ade24bc43491a91db11c0e41b80c302021c0c1e8892f02964074241894e8e071adc1e9899f1d0a20dc434891915aa2a8231fc3bd014e27dc83d901a85030dac03e41018c7e411c31f810105e60a04061463f8c7e040417988b08c7f030c080863f21661a1e17988d88c7f0bcc31f82819daa35043d785690ade1d842c48fa90f9e31fc140463f85e61f722bfced50fbd125604b883885031f7482087c2823b1bb4381410181860474080849505020ef443e857d0d863ec208ec101092a0a0408e80c3050204042be86c301b647b467b8d430c5634fc32588fa823b21ec08e883a85030404061857d050226c424a88a685031a1c24a81010186204440d863f016e36741eb857b03da141c28b857d0d86036c4ad8cf71a86125c140857f19c5206e451883d023b18642b6811c9023125408080c30afa1b0c7a7863f1f6202dc1dc8c411b391a1e24a871c8c7b3b544594495820207746c8410189060402164c88723e22292080d277092a030c2be810105923db431e83b91f62236a31ec81103ba2af2164c49501861a1c16483b91f62229a164c68705910c1e76a886e859318f416441018b121ddc71a86ed092a030c7a2864501be0f8426883d3133e3a1440d8811108e06f42b78a8b060e2a4450f8a871f2e48042368eb30da604046d4481ba1b222a224ad277092920462c487790dea21f41eb857b22d207b40b48149102240443d9881b068e391c80d4811908e2764183463d877a16243ba8e830afa229c1eb857b18fe45ec8b481ed02d2150405b87b3199e18f40ec84150c6233642a38ed2892b030c7a28811092a) (ReplayFast.packedGroup 6 0xf0c05382c905050af615e805b0d6e15f48f68a2c857b00ec02d88a712be0534288857d145a1adc43e8aa310d20f14742426f8fce0af210ec3c90439081e15f88c6832b0d747dd416786e2279a0a7ca7b0a7a325c7138176813316948724091849a2b8a02dc05b012200ec1034091829e016c01d8099012209bc4af856b0a2216143ba87790f0238b437a873924fa059c16881950fbe1bbc3fa419587ba144406681e91c7605242a28b2502220b540ca42d190e21bbc44641678ad614442c287810e724a14168835102cd0b46461881711bd09be55e80d1874e0e9445e409181a209bc40780a7012215ac2888fdf0b0a18543bb8e3524350a761ee845a84df09bc40783c3014e02442b5851115a616143c08739053a0a0e8b38a7f03a615140928cb10a3502460538f570786249c4a9809106a2145c8b381d30e8a04440928735202a2aca068c26f1f120342137c3c5078e4a1469e877b0fe9034606881678ad6144436a40d1900e244491d835712a502660a7805b00760264068826f12be15ac28885850eea1e04716873924fa059c3ef835b1429059e45380cd0a3e329c56885450aa2059c4848bae84df02644af856b0a2216143bb87811c6a1ce461b863c81a300ec02d814f0132257c2b585110b0a1dd43bb87811c5a38d439c927d101e034414188a681a318f41e4881713fe22f204cc26f0ad614442c287750eee1e047168e350e7249f406882d10fa230dc04c87eb15b62032168c2c9143e0a72164c0a70786459c2da81d3194e152c0928efb1e7d0a7661b887e81a309bc2b585110b0a1dd4716927d0eee38d414e82c90fa21fcc1d291f10d66034440642c99076252406682c8853b09bc2b585110b0a1dd4716927d0f021ce43bb8e35053a1fcc3f089fe853b0a744ff83c924760d5c478429d814e0f0c2be8887247616d40e986170a8a0b443a1426f900e029c2b6829d04de24447ab8953062e1e0439c8c37013223d441d895c853b347c56380cd129109be18c89fe829f016c01d814f040f257c4f987810e72065a0a7c86900b600ec0a7895f0ad614442c287770dda2a2c46c414f853a09bc4af856b0a2216143ba87811c5a1c9c39c927d06ea0ddc3e2883f1092214412383dd019a0d441e3814f052a470c103837286ef0ea42c28777077e0ddc730928486ef16143c0873906b60fa21bac56b0a220eac2c287810e720f241f482d586a224ba137cf8904de15ac28885850eee1bb416a83c7114a214216ac5850f021ce44ff87e507522132137cd8b04dd0a7614e895f0ad614442c287751c5a49f416a87771c6a0b341ba883f109231a41d586b30c2a25c21bac3a90ad614442c287770dda073404787751c5a49f416a82cd077e0dd41bb83bf048e274c63443778ad6144416a88fc86eb398443f42d58b0a1e0439c8c36853b0f842be8a5884df244457b8860832f0d6c509411391a203c615a918881a31854068405b80b6251a076cea90285034612383db078606fc72a827312e2028416a83a1052a0344137405b80b600ec078895f101e044c2b585110b0a1de437a80ed1c4e24ba076c14f01d9044e2b585110b0a1de437a805d12320d6408981970333053445340f18076203c0cc8a2b053a2184422851101e10a7654386ed0eee27cc4af4199901e336c288856b0b0604743bb41138332065c08881490539016e01d805b02260dd486b893d128a14442c0877706ee11de86088c886ef38d491d89391e0212441bb437586ea15f44d8437580760ef42be89db10310a0e06683748227016c34b81130506216423b8944850721a423d856b0a2216143bc86f50eee1bb401d8283019a2b443cb814918fa409445980b31df203ec1a39214850714444b381bb01b623f42b585850eea3a0c141447b8ad614442c287770dda1bcc43484778ad614442c28d450eed0a0e31a847b08ee3ef405b84d91f42005478682828f2f0f5c3bdc24708b51a5e02d803b24fe1a5c28885850ef61ddc42c8d4512891dee93f8b4b114e14442c287770dda2b4c3bd881511fe22a41b8883110f60732379c8671542389c48b4697a4fe24f4430889f0b0e1dd43bb8e2d0dda3b6455089271c4e244228dc1eb13a203ea1bac3db1c7607a42a2837488b703348ca8ad086eb329c65081670f661df407d801f03a90b461ed8ca703da059c7f0866d090614ec698405b8076016c1ba894707aa3a1416880cd0a3e2b442a28fa31cf6040c3d9805113ed0b461ea9011068e3a141de863f0afa49fc16885110b0a1dd43bb87791c5a38d437a8307029a438c5528195016e04441f785670cce14f43e382990656325a168d27f0b0e1ddc71a863f05a10dd62be803b00b60dd491e86c71a6214f453d86f286eb016c01d881906ea257c2b58511141a16121bac3d7202248340538a7f2476406c2a281ed188645aa168ced511a1016e434805b0076116c1ba90d7247a16143bb86ed154203341ee81c124ba091c747890515da0efc168863686eb116c02d879715a2147c2a980cd07ba07042fc8e8f06ea014431c821888b7016c01d927f08b648f42c287770dda146c92e445b807649fc08989f30eee1bb471a8697060e22cc22d88fe8d2f0eec73041138076257a048d23f18fd016e434803b18821e5c40c86a5125e251c4af814f07ae0eec4f9851107ea00543bb8779068e1a5c3768e350dea)) (q (ReplayFast.packedGroup 6 0x12942c387810e72044a252c3ad1a2a20fc28383470da90ed61d680030b5e0e04852856f094a490449d85850eea1ddc7168e35076912962b783ad000616bc68a85070b0a1ddc71a90a51daa231a1dacf19117d0e061af87c680070e044a8838110860e0446782d9075a05fc1c08949000615bc92b83b70dda38d489e8e4880070f2c1db856f037a161486382650eee1bb471a8e4900061ac425286d287031e5c30d83ad0702429442b83b5113d0e0630d83ad214a0ecc2b785850eee1bb471a86b312ea0e0242dd0411079186e820895310b61f0c241861b10c9254e06f85ae90c334f41f5485f90c2217a49cc95311a116be2d7893912c715bc6a045af8b5e25264a488c692a714244674951804e21ba4a4d0a5075924e62d78835804e0eb485288908b5f009c2d787cf07561f7415a929a8b5f35641f080270b5d1cc61f5911f0e611e5e01388a68e0f1a0c87e41e38ade0eac0f145af912221bc3b987ce8a2b05440f1445180524232185ce7f0b5e0862090c2cd16e6024409042ff80961c1a087ceab0c0102460e28090804f0eb4013810f05df2b440ad8155140a03341ee806d0579043e01383ad15a20bbc0d28a0507ba434c0ad81550a3e15142a780cd021e24e42be82ff15a203341ee80fb057a114435e802910690bfe2be86c71a62465407d824d09061e5c28a42ef875a009c50283dd15a2056c0aa80cd05de06e409882bc85df0eb401389390afa1b1c5b080cd140a0f7486986a5002a2b440cf830b05de289c22d42ef85fe0bbc80780fa861731d46838d47061619cc1158a6b19c6345c73f929d08623492013c93907ba0eb457483c1214e075c72185451c761aa479b802721a615f43638b6119a225245bc8d309293448411b8d06927f0adc16088c692730f7472c83ac8d4f1a9c7d245cb9cfe45042d7c5ef0a01167616282b711a90c5e92f83170b9616bc2ce49179d2a3dd2488c23d048233fa47fc02124b112365bf848d1b12370a47ac18320e10af615e919291e3093c14d48df8c7227a2039c04700e51af674486bd05310c7e18f80e301ca2c6a43bc9df09f91af614a8e671cca17a47db45df848e0efc4d3430790ee2d12134c2691e3107964af85df007623f439581e50e921adc80641e58076079401d836307720c1c41f8e59071a1af470f430785e6387c3bb8e35060d20fe167812d214e027405187b31e62019c0d746e180da1b8235ec777146e20fa0a3c6bd075215bc1e488170d0e1ccc0a38e2d0dda00e470d45df8afa28b42ef88c3a01a23f23acc3b70ade43cc13285850eb2000a2efc72b114d0a861df83ab0eee1e045b785de850f091415082868a2b256c28a894e916701b400848a98fb6460a38ec74700e2044438e81b68f8f0b341e0812d214e33043e348a58756142444fc2b51e41079635b874880730794001c03900063922446c35f02ca1a7c1a085f10a0121fe2d391bc90fb0ab4884472b8e56246233fc67f05ad21ee1da88ba90e3463477b48678f1e1dac89f472b875a1cac8a8894690c3142442e474399ea29fc6d7811f0a921d0a395c8fd07c215f451683e10afa1b1c1548cf6821f390c85380a3013a043a1d6c05b106d0e062be913284a706f41e78f190e0a1bb41c08253150d07261d6809b10c23b543d287af0e561bfc0e448618c42026c78d8ed490770ef491a483983fe4774418c2db205a19c218dc2cb04123c640a8831a82db0f6c0b64827801200140be48239a522d640c78c6e903b31ac62f8189166d2066016840e81bb001c06e4815814a3e4a409c2c312c50dc675a8370901b092c2b04539836606bc03885388fcf06dc17d81b082af05840ab90928fcb167c73290e48fc301440db410f84f6151c2a281ed03d60e340648cb121e2043a3e3d19f035d1f163078ef28f2f4a043cb47b785a210923cbc0b31d2244923bdc0c721b51de61698123210d1dc6791876b01f514d60388535037111467d68f4b08a11c461d9861d01363a8c388909c8ec324fc48943459ec60d123aacc1b0ec51d161238b76853b091c14e4743814e32c4559815b13651cd61618cf68e2f04ac0ea46f5a12603ea379c9510c051bbe7518e9f23e11a3e3478ec2853b281414e46e180ce0042090c1210262004234bc5291f2918f683b862a8bcf168430045838a4a41d22c0c1f700210dfe31082bb012e3d347fc875506fe1c5c5cc453d8ae242fa28dc6e1048e0f541dd883917f638ac8d18c030c723d6228bc6c123d914462b184c889b30d3c411447b870e093486f43e9a03e3bda1abc35708410f962f28298874f0f0459281250f660762134ce2d0e620d3c13443779e16468c80f9064850722bc141437586e61944905437396da33c21b8d00104f10d766758ced0872339a1abcaad05a10d4663284a919d50c5e92f85cb15bd0b56409882702362072168c5e91d3a0a6207fd039072a179a001c0ff00050a8e15183c915910b2675b8e24829f05340a78aa0857b09340084269874e0f241f2414f822a461a02dc2bd00b600ec35b857d145a257c288814f0ad648342be8a2d07ae1adc22482c8829f257c288857d145a236493f88a7029a0b440a788d912be49fc1688919075a229c4af81bd0afa28b435b8e8506120f141e988fd13ea24bc12282690e090b46453857d145a1adc16883b90ee21d82168c511059321a43db89188507) (ReplayFast.packedGroup 6 0xa842b7821d0006099428781e3054208744a388730586259a150c00304ca0a74453426591fa403413288fd03c6229c06d8003251a355449789670e8221f2132c21d00060a8416c81e511fa09942b5889110420aa493842a180060a844a388fd043a0ebc2b681e307d6259a0f1c48303c50a86132888483c7253c001821d03c615b4150850f8776355c2c342a18006078c14e856d043a161c3bb850f0a7224644a383cb054114e688a88848a1f000c14e821d114e32b44a341e383c623f40018265201a229a0f1c1e3097b230c45341e38006078c5338539016e143a0f1c57d0d8e078c86c90d5155a03dc6928b61086210dc21a8d171a7634c47598f491d8e12f479241e3928e078c497450f8ada143a29cc3bb07ae0fd47d0815b02aa068437a450f92be105c2878757199d0876001821d10d22b7405385390e8a03ec05b8fdb07a2120c475800310d2284448c85390ade000c4348e970db2256a29cc003043a21a42418e9714221d0c29c88951c96220a29cc00310d23a5c50887430ada221c36c889a8a6b450c07d421d843a000c2be88690d860e96742838f16ed087600183a50e8628443a2821d1186220444788931ac108761d28003014e08742be9249016e14d210ec3a500061d0c45180030e8a087447e43a590ae219429c83a50ade35821d2c5390afe0e942b683eb109115fe001829d107914e643285390ade161c3bb8e350c2d14e60018265107914d646e80fa82430d7c0904515875e48da1b8d00306e112968d68ae686ab002c1aa43cd8d722592143c3cd050d11de416894c85470f2c151438194220e021f6c0a50bbd079616c81e4821b043433f405b82fe016a1f5c6bf1a910f8e0e18f5e876b17b47d74355801e2422171c38b05c5099614e872a828f432c8b8400391b24104132800313ba21a2089cf23205e29a40fe81ff0ed600dc08980050b3e2712068c0f72285000e00188cf0006392c0a3400392b603440018e4b12c622121a7c34f249609645f8434f9aea174c6db4319a05e1dac0dc426584ca231c13280d112c62242132c26514ba15bc18c814707560d54877426594ba0992177c38323cd0a8e1e888e884d307d4426426581a221ba122c3550f1507261a48514805f00bc44c415d828a070c78b4113806240b43b640d1822609144af80d11a4605740e4856d04d221120e4d0cd0391091646c9047048a0344861808f02261f7c2bf87ad0c4240f2122c265048a15ac089826980061f7c45e898d0b0d099642182458ad625fc43441c9a08e21120aec80f0227034408981c902ba09141a7892682bb0724068856b04ca091417790d5194e057413480c50ef23a44008806d0362141c23b4245848a23f415188d8848b0724502824505df41044604245940a07240688cb5109d0726177872b11fa099446c83cd048a06ec0e442ef85de033407d808f20c223621a7c93d04d34354653815d06c203143bc88b30dc9044e3b180c9018a3a440af85291616044a132c0d1196a21a20f1c73714bd044e24b875481a3256c08980d103c6299c2ed87fd119242cc47441e392be14242b586db0006338445e40d18226000c06881e312be434c2ed90d9078a1cac13291ad07d61b5c399426587c209920f1c1130ad6142424886db03c509963f58d7f0f4e1fd20f1c0030fe60dfc45e411392b6044c1f18b7903c63b9439541e38a3e2b4406685450aa2056c0aa87b312121c5c0084147800622ea089cae912b6044c3958e6310d1044e2b6886903c6044c134814683c721a42ed856d019a0bbc4a381e304ca09a686591c684cb000c4bf88b683c7282c3bb86ed1bce03ea0a3c00314ce243a089c1130a1215b477086ed20ae2362089c003123103c609a853480733edc3094027826201bc0dc40199ef23d2c2334003804e006407882d900061cac42d82d901e200e200cc019075903c600188c2804f0b64001872b03ca15ac0138d4110dd009e01382d90006079426888fd075a044c078814710be24e42849241070209a4491414781e2044c16c800311fa0f4401381e50ad60eb42c282650eee1e040a88e350e72051c42e8843114a215a0a3c381117e205c4604113804e0b6400181e509a20eb41b180f10226141c42f850f0a1204b43a3894a822703c416c83ad000623f41e8802703ca13442be8265029205441a7812d1ffe213a013c2d900061cac453802705b2000c0f2856b09a223f41d6817f07a2078c08985070a1e14244a5814724820d8c38e434f86c614e20f1c2d90006079426889390227000c33a402785b2000c0f2856b09a21cac0788b97004e21ba078c2d9000623f40f284d116f2490c407403980061cac437400380061e5a013d0cf0f9d000e00180f1056a2b2a001c027075a000c00c8842804f236407883a907960b641d68003094605fc01380390a0e1d62078c3ad000600648528857075a429482088c6804f0f2c2b78687004e260a01cc3ad026a1bb438087330f62498c3ff83470e0d009e7168038800703c40018027075a044c1f085af0702222c0f18b9724fe16143c0873907da0ad443741e381e2009c08983e1075a000c2d783811116345428385890f021ce41f6856d094a0ad41e388c0822720d4078c3ad000616bc1c0856f076a0f2c2528113124a03c4505892281e31e0439c80f11181044e1e5856f022605441a781e28227))))) (q (q (q (ReplayFast.packedGroup 6 0x10740358ee901b2079a0acc11f02b206c2130c6692085074e6d783c307de074c7ae8fbe83cf3e1402b41db9e7a16aa0dec3c30066257c0df81e70a5a15dc2b28a1903ae36bc2cc83ef02c61adc08881db048e06f402780432442140427e83470ab20c8c43b859f0bc20ed48ba831705b106f60ed81e70066257c2bb85650a5a166450c81630d8a199c46f81bd0532015443b42538b3211fc36241db83ce0f0c2b283ef022200cc4af85770a5a166435b81d71432094c23f866f03b60984133804f0086488418b834705b3248448584cf1295099e019895f03ce28641e181d70aca0fbc2bb852d0b321adc129847f0cde076c1308a7d0cda18bc0b1800d1c4a06fc3b183df0cfa099c12585cd0ac21274644841f0a0245b402b81a70f1d09860b1852d0f0603644078261034e209484889ca84c303640db8047212230b4610822d1849094e0f385650066257c2bb852d0d8a16620f3c0030066257c51686c703ce3cac45a8d4683cf0f0c3178a4d04a62aa47da80a10652171c7b38679063507260018928806700cc0cfd0b700b502f623f805a806700cc48c407f8af23542019c0bd03921adc18481c90d6e016c05e807f04c211fc0f380330af20f740f68a650be6067c3ca808f04da203c46c895b0ae212441bf426d918e3f446a941e7914e203c4a7892f017e079a130c6b705b2251c4538967101e09b4497407f8392016c3c1834b08fe0984453880f129e15cc1e580bf00c201fa130c05b039202f41a5847f0ff60ebc74b88c703ea0adc13043af89a20d5c49884170c5e3f44690434b928e1aec4b34349848e11ea0e4c05b0392277482d8111069224bc281895a869342ac0e4c0bd0696251c0e4880f125e229c1a48033012e23621a5c05b0f06251c453880f0696256c74b877311b10eb682388c6837b06fc1e18e25014206f20e4c3b10ae60724497426d858e09b21d2c2c7057623521bbc00d1dd6464a130cf4d0e5e460204bc2bb0c42025c1308ed4863b000c46940bd80b642dc05e891885e7000c48940bd91fa02f440786e311b10b9e78e81ed01d70e0c82f40bd817a016c53787830af205fc50c8e971b5e002c1f580b7128e256c07582af101d03ae3428565101e24bc248857107860fbc075811105ce1c7c3928e830e4e1d4c23c831d09aa12c2075c003078616d41f7808f02220b9c38f87230e4a3a0c375875308f203ac54784b085b337742f940bd914e0bcc4108573101e0b64861808f11fa02f4157902285b30b6447e434ba12e447c3d242d985b218bc05e895b0d0a39d2179c2f313ba256c17989dd101e0b6431780d90d0a424461942f391220bcc3fd88e70dc6231a179ce970ff60b643178fd111ce02f473a421d800623da0f1c0bf115505460018954828f000c40440938006250202dc00312c900ee1c181ec8007024c10e80030076203a001c05b106e05440a38093000600cc453415182a20d2a0f0c24707b2361c31b81bd848e0f646c38e6d041e241c311827282a306f40a88093017e387c0f087751d0615ac39684db199d0546049800303c6336a0a3c8fd00b620dc0a3837705e6024c00183bb05563f044978d551c7d051e04981e30006336c4a3815106ed00ee049821d0076257c2b5814710d10dde04981e3101d0d2e049821d101d0bce04984bc81230efc1af809102420b347dd8b730b01030606087cc850f041c0a1403b812600ec179800282a30f24157877e8227091c1bb409394421adc1d689190afa28b40498db9022628848fd8092822721a41a5857b11b1024e51088fd00b620dc16c8093077a044c35b91ed246a0fe446c892f1aaa2c1a049c1130d6e47b41a5886911b20aac0fa83af01264312089c05b06961adc4538837160202f438287090dda1c6c08988d9218a0a1c434892f077a0fe2089c1130d6e0eec66d83f902a224ba1a5c113101d094e2b392308183030443c41f3808a05d20f2cf23205e0752089c6b7022628840f281f31231079685081e483e707cc8588a2083e71c0c1a5803b14420d2c35b9223125e0b2c1a382d9074a21a41d78483076607cc759851504a6256c0888529006e132c83b85c9245e0ff410a85a70c02285a1d9ca210d6e299c45383a510d20ecc46c83bb20ee47ac1c78271011e39cc37b8e2d1dae23f21d9ca210d6e488c49783a510d2120c4a782cb103607d428a895b0a52332447e83d520ba0e1c1d98e7f198e10d42198b49151a332a1d9cedd0cca0a5a1d2ca210d6e0b641d283bd061248d41e888d88697044c4af431b9e6242bc0084253a37630f2089c1130e0505461a5831a8227143c51086b720ee016c51086b70a720544510850f07aa1adc434883711b224bc03e8749076641741a38919070e07d4165845b0a2a229c4ad848304a6253c0898cc28a1f2884287805b0ada4a3441b456d8d6e28841d689191442143c2b686b7125e01f447e8347063515b635b91ed114d143e35b8a210a1e0eb63a483ac8a73488c41b450f8d6e246446c883907a3206c47e431b87a20c6a284c2d50542235a0f4c423204e013c0f443eb84f607aa150c1150232214a134cf070846069602780fa82a309a435b857d145a4834742805b00fa229c1e9883706c624bc4ee83a5123220ec0a8895b11b207d428482a1034a323a150cca5213e06845b542698d6e0c24510426584d2211210ec3ad03c7) (q (ReplayFast.packedGroup 6 0x7dc07f8270819b15ec18e857d0ade19140e583dd019a0704501829d05d2091c7328e6714e227042f5897107660a4412283290c8a0bcc1e89054876719140e5824503920ecc3a7808f0df220da2bec56f012515ee128856f0c8a072c365456f835e09141e6856f0aeb026c28a456f8c8a1b7c18e456d869629f2265c0db099515ae6958b5b0312327229cc36f0d262892294c5d71ba5148e26984d5197d060664d818116b114864d684b083030604637435386b60d4c48e451f8326325a28ec81d0a3a06040c78c968a3b2d540c28b408a2b186481f8a548a1f32c478e44df86be23b2234c39b10190926124809f011a11a485e42e181f203dc72a82e109bd140e033806d01f203dc7c586e0895f14f425744f58b3e43b20b9c49702e63ccc74c83e3098e168420744df85323ecc8a044db892e127c0a144cf889a3dba265c6c90396350a158ce090caa3802064c0c90c8a121a064c6450192132c15882810e823a9406d86031b7911f623e9295170d11f62e7843b086a367a22dd21908b636ac21f8dac88b710d421b8db4819303244a342e98a3e151453f42a7958615e42b288cb025632c455a42818bee253a129c449050105a627a8ecf0ac10326240864504a629cc06290f9236205a486c80c909963a9415391ed0776424c35b8a7d08fa133c7d987bf04360ba4771845b223623fc3c242e987ae0eec1fa81c105d2446a267c3bb102a446a208ceb51e590a9e322860304a6133c7528a73018a43e486c80c9054e102c20880230b3e086c4f188d8899f1914315825314e611f446c80f5135d0a9e322862b04a6299c41b894f1d4a191406d8a7304a646c426580f712b614648a784ed050a0a9c46c4253890229cc05b81af0996094c8f6895f0ae221a438888d884a7132c53980b712be133c8d881490c6a253c129895a899f0f5c0f4895f0d6e29cc06280c9016e46c426584cf02aa1b842998e9103720d8c2b886ef1231133e752864501b6132c31a894f082e165c41b85131bf911f6240856314e6031406485790382436424b856108d62a642d485a50d462a9a129c2530dba11f2265cea511f912f62b18b5e860f45043f0821881c32d645f180e1185d06365128b41031a317a0c8c4bd060e064c0c88b34897b2d0c659818f18c1120e310884088bb117424144b193d625dc0c08a06890707140e080d5009a010c4bb8a33044e28ba1bfc9b906fe001450e447b8d82417223cc629143a0e6c1c480690c2a09cc76d445d819603d4314437f937229dc4d4899512fa08a44c043058732005c182434d869a0b2c3428e70864734045ac818d18dd06be537805a825b0b34019812d078229ec4af8fbb220605944c48341035e14bc7b24209864608241bf445b870a455a228c067042d107622e8ee6875f06441d743fd8aee414a1fcc4391cee1cea1f5cd2709aa346a069cb4d01be334c50b82211986474c53b80d324550f7e53782ba8007000c47c43d18006204a1e4c00311690ece001892a875f000c29143ab800622b21d2c0030a410dfe001891a86ef000c499435d8006240a194c00310650c8e00188e28637000c4b043198a6e06da176c59708cd0206362905b0d85007604080f30039078630a862500d20782170c2472412395216cc0ad1ec10aee2b28e43012d0abe2bc879d15b22afa136c3831f95094e2b884910a16105c26f42458006218a0f1c5651649074e46d80fa82b3000c4b2906f0d7619143628734825f0894507801481d700cc075895e812f044c019895f025e159404b80eb8ec603ac8694097825e1594019895f0a5a025c1298159092e0bb20acc12f0066257c29685770aca166418c866d0cde094c35b81130c5e36040e982d9048a0eac13682bb11762334467868502b1074e31787f110021f7440184030c4237d20accd131a6e10e46964097825e00cc4af852d0aee15942cc86b70226056412981d3063219bc333905f01b20e0c1c382971d3a025c0b28f55036d025e6c08317012d0566097803312be14b42bb85650b320b84097803312be14b42bb85650b321adc089825303a629f46c083190cce203c12282d9245646840ac8097062e0d7474e82af05760a644584159a45605640df8165036206dc0f2812b039e0044041832503c50c66129848a812f1c644988801012e2332129c12f0066257c29685770aca094a16cd04710dd09b61e58730848b2fa41364207874a081c4a141d39e56430c2288aa8825f04bc019895f05b2348c5168244825f00cc4af812f03a60b642b384970a520bb68808fb485b3000c36382d883a700cc4af852f02260c640e9412f8d8e00cc4af812f0a52000c16cc8b50c5e28b46a3412f800600cc4af81b70372059409791e90c5e22d4681424581260d1c16c41d383a6024c12282c119c9091600187ef048a1f6216cc1470582000c13388a083cf365c6cc8d950872079a133c57515e5079e0018d971b32365463c873b095214720e9c0030ec1044e0de8d8f0066257c53383c3037e079c12383d5215641dc83280a11e62099c08982d90eb6198472f897104e6074c17683a085b30f543c38e670d86397c3f14267837a079c83b86b721560f0c1ea82471b1e00cc4af8a67037e14b42978a7d0d860e843ad837705ad079e0de8d8f0066257c533805b0a5a15dc2b28a190b321b04245803312be058c006800b1ece) (ReplayFast.packedGroup 6 0x43da068c35f0259032e12690db011a0a547328e670f89031e1688f6e8133120412380c30d6e02041ea8a7d02e6429404c80f32285026606186b714fa05cc85283d50102091c36087e51cb60eec0688ea503ae11740658f770742043404c80c703620424199869b02f9031e75483f7202609c204cc0c7048e16342c985611fb2026423541d7a102091c8c991952472165c0d8417387aa020412380c30d821f9472d908101a20dac88583ed189e04fc46d89ef2286465441b8f6909622402068c0c30b2e05cc21580d11cb6091c1dd856301861b040eb849705f2131c26282fb1bc9075e06180d1048e1b041ea81c702e610ac06882470776030c36080810c060b8417c831681e701b4079906482e712040b941d39d4227ea0b9c3d501861b04068824702e60eec85280810fca14cc2b186b714fa180c4b3898707423a2c8ed8679018e032c7f1417381a2396c12383bb0ac6030c36086b707aa02042408a7d02e6149424b906f05f2131c26282fb05e239a44fe41c7922e1af20b9cea502ee091c2b186b714fa20dc4448a070742165c17082f90a3a0bac17891db0989048e4d0883681a30344126824f073a0e6c1c3856301863a9404085970b1e11ac2b0849b092e048c0eb86e102e6209c09981b082e702cc0e941238902158c068839b0186163c1ce824f049a11ac2b0849706ae020435283d50d8218ac2cb838707ea3a9441b81770c060dac66f812301f205cc92984b7038e1ca42ea822511a105ce301833d1db9048e1ce839b0a3a130c13140d18ac6030c35b83d51d4a020409184810b2e163c53e82db106e034428e8177232a032c0b942db81861adc2408a7d0b1e165c752808107aa429406881b1037246541f9845d01960e841428109039605f2091c12307aa030c360862b01021f94873825284c70c5c0e342538e5223620e3c88904c5048e1ea8081004a048c56a80b3018e464a091c3d501964a0414a8a7b077a40440eb90a2818702041ea8e8520ee0fec1c382530186071c091813311b6464c9408534838f41dc1ea807d07f6094c06184850c5612043018449205e069c1c38e850da248e44f08285038e0b92061c07d07aa0fec1298387089241dc04080c3232a06840658481090a0a1407a86030c560b6c0e383d50fca07fc172c72911990b6e2428ea505b6413c41387e5081d030e1ea83fb04a60e1c83b80810902121406886030c5606c4296853306ae030c0e382db8fca102a061c481090a180c1ea808107f60e1c068906f089241dc50b928b1216030c46642859d2a1092131cc91191e08d464c425387aa020412941c793260a1483786590cae37fc6f68431176d02061ea8e270102016c0e386b724463a1403e83fb065a0cbc1c3838907160a5c1318577090a1ea2131c29501ee1adc14b82951fb207d441b851d090a0a5c14a8fd91d26138c2c8856083eb050425a9050838f02040e381f504bf168c95041f5838e07343228e2707aa02040fa83f5065a3a4c12381ff0c8a097a0fac64501020f5402d838707120e2c749820f065a01f435085a90b4616542c787a9187e1dec23541c7838e21a40e6864500b60fe47138a550f5e1bfc550883713460d842968165036e1dac12f41cda0de016a0e3c05b2056023c82d811107aa40441a3863f1a5e389c0fa863f00b634bc1de8e27246a097a0a7c4eb2175045e1e6831a8103016c0a7808f07aa098c318877b1c4e132c1b08081022e20dc1db81c7039a1c043d880f505360a647858771070e093c3de847b05b6109c35886150d06120477f86030b561ed42e6414f9c4e132c1a380811d4a045c172852506c220dc283814e85cb389c2658117090a41bc1948e79006e097a131ce270996045c13182e506121214194c62b206238c2184c263090a165c31e42e584c60f5424280f50c563ecc1cb863b1e15098e2408e2709960d840408117106e3a94242906f05ca098c242860304be2a0c759902f0ed600dc0ff81fd1452165c7328a1b13ae2f0c1208e1485cb25c473c83bb048e09cc07a83b3105e300a16dc6b720ee1214131414f914e24640a7895e84c71adc46c891904c6045482282db205e0ca2131c9190186259a08bc08109960b9413181511c4e0f2431781c706c2050408b8c7084c70b9471384cb0c5e02040e383610282098c184811518e10c263178c71022e2432131c263090a389c83b862b0612245445c8cef05722362184c68512b50b962658361106d098e35b8e270102256c731891884bf18ac48c895904be23620fac309122a23543108ed503ea1eac3d687210e260b941be826286130ec443d40818612016c43486b7090229f436084cb0c06163c2ca859707e60d8471381bf2056020404e80a301ea03e4601824f08d6158408384db02860d5c2618575862e253a184c30910d115be242805a8a1321fc79a44cb87b2404443484cb00fa016c36089668997396c03e86b70aea23621fcce27123107d648a81f511a90f461e883f91abe08fc6bb43f9847208c46dd43d19b36376411a8d6687670f64841434587b20d12150c5090542212a08cc11502322172194cc7518de1abc63842f3945200b471c409b81361f5a174cb291fa90a762b2875d21bd09167c6859883ef0d6c3fd41cb8a4a2a9c1999074836b12a41fc40cd8da2103401181b4800715bc32280cd0006132a07fc3bf102a))) (q (q (ReplayFast.packedGroup 6 0x256c08d8c8c8573158c71c8497136a0192156c02f00b609fc2bb80410c060d8c0d3905b06c206840d68347122a219449682cb055a412483a864112ae151c8e286b720d90ab682d886506c624542bb83611e821404317822512ae39fc08d89be84ff00bc020860300b606840d6827f192a0ae4783841705590ae6140906e855b180c4ae8ced055a0ae4479809911a109fe2458041805e069c02d81a106c206b4360858504fe16642a785491e0e010213fc02f00b606b40d086c10b0a3c1c0d383610a8e1524020c04112bd03061c791d904d901062c686a7025d00be02d81a70756010416d83ab0082008c0178077009206840d6895f0b2604ba017c56f005d0106017805b090a069c0d6805b005e0eac0208563123e153c24b85991e0e19bc2c64041875609fc01780410576016c0d081ad034e05fc1a1835f095a12ac268906d01820b64337866d1fbe0de2256c1a7035a010413f834306be0eac02d81a10b0212ae4af8f0707d71a9409743ab817a00ba1a1c62f0416226a13fc02f00b6068478e85090a26080e23f8714805f016c0d08203005e3c7428485130e2900be10189910082016c0d081ad034e00bc6368d2704fe0eac44e83eb09ae0d0c00a427f805e226c25584a91a6e09fc68643519f7e41b2105c20b0959030606c87c918460d44060420380b606840d682030d8a149a1bcc359016216ba101c1a1035a257c101827d889a04ba101c2030d49099e0e281c31571080e4c8835f1f1e01bc12f820184063b72033cbdd08da3472020c26704fa180c133827d0916099c100802300b606b40d3806701f2298c2078eb30082167c2ab849b0dc215fc10b8edc8403080413e82670c0508061008267035a3c1c2c6420184ce016c0d382db035a068402d82670b0209f43018577034e16348248e9d1ede43242cf83790b6a01b428182011db916d613381ad04fa180c2c68e9d21f63b722c6c58d1a36349c2168d0c8b5f2f445ef8be1036a2f6a2cdcd311a2e10e469d459384be103a16dc02305b516362c68433087234222c6cd19085e342a13ec27d0b13016c2c3c485101d0b0e13a87d284fb099c0ee805b034206b40d3834701be0b0c729827d0b0b41b42c0c5471f7e4124320427d89a219bc1d58a63017e09f22b9cc2b185210b461342c381be257c13381dd1e0e394c05f82a11851099e02d847f05760b0c42c8059057601c4133895f101e0b0c43285730d29135e69384d719310b0e02c807102ce203a133c2bb00b606840d683470586149c35b858110ae0b04133458180b2059e04a80bf01d21b9c3748e2d0dda059c7e345278aee3c7c22691268587016c23f80710ff601c402d81a700d6149c402807110160b0c0d6806b1f92069c1a845278ac63f24293454980461034020c56300810c262a483088aff236c2e843ab8aee0eac83a45359b4636b42168db48a4736842198d9e8577016c15d81a701f21e5228ec8e105561fda289c1a100b614242bc81ed07ba463478e450981ee3c72168c38f07060b421f5c3eb193110ae2848edc874b10ac1d2440588561012220c441129d10ee21d894e887b10f44a744398872253a030c061129d142e289894e88d3142c4a74437886e253a21ac435129d10ce219894e886310c44a7442f885e253a216c42d129d10fe21f894e882f148c28e42d59d2a105a157c39d08d104e609c82ae84b3096416a4459817e1fa21f6c4590a690e0661d83ec839715dc0e540d187020342208d00308210f860bf8692854f047c153415987c205621efc0df07bd15f606f82ba860b0e2c182441d8b7a107228dc0810a3515ee04489d888fb13ac825445b8b7a20621d5c56300ca125c71c85ed098e1094002908c856b253c23e8ec708b50aa615a82a9075515467a084972109146628c894e8a47148c65d84dd1c1d04be09786908a6b20dc2998ec68a3b32e46fc84d71c0912de25b880a89b3375c2b042458aee091202fc05f129d132e30c886c892b0b0424a44b78c6a1faa24ac2c5055623920c6c04522921e7c0ba4185837205ec41b4183830a060c0c6410ba4a21252083c10702160cca18bc94f0c060c5a24ac94f0bf6108418b433383620cca1dfca9d08d6022407d435186a2339a0c8c74111f906160c88b95030a062459c42498b36253a0c1c1830316061c59d4079804201247838495077e01dc03c82cf090a092400844959ede167c8e84473929e3fc468b44179d123dd414a42a1882e253a0f0c2470c4a07840678ae082df0f7474a828506ae0c3c0b7425982fe0a8212bc60904b22fbc12b8c1084b3095412c8d7086a70d4c26c882880c7018c4a744278eda253a201cea500b50fe6201894e87db39ec04b42e58a4a15dc72f82e4879b18147d243c9812a11ca1d9d1f523fd0a76611829d19210e8e1d186570ca633b21d1ccf70caa34ea1cbcd4f06ca2d3a19ec4210b4e169419e437d9b4211b46db4359892a0e8a19ec4230016003458443338a3a20da194ca2511ea0632184c5510b310bc61ad835906b90b965538ffd1ddd06f684090b703790b86235860f11e10b6e2078c170819074e1dd91d71ea616e40e942d1a0fa09b20cac3b9032909f60bf8c251856309c61681a7036a307a131c95b0d0a2462112c9150d0a255a0ebc52d036105ce155821c825b09b414a410d8582024a084c08b074103ce13e82a90426) (ReplayFast.packedGroup 6 0x80e7f68665053104b6160893681cb031c41b805f025a03945a7412d818e0d4a072c0df018e01ea071c2c50582250a063c0c7019e0d0c02d80ab0afa098c101828f025a0ff4332866b01ca0c7407182fd080e2e7c2368bb2880f2d44216846d17590bf673f8fed05320bf4595431d81ca12f473f8fed053210ac58740e581ce039418e843b089e3fb45e5431d81ce2f3c6048fed06390ff6101840701ce12a420b83fc895310ec21f8c0a880f080c20384959cfe285a222cba508722ee2203c40707fa2e7c2178ba8825b033c1a1805b015615f41318203051e11140964407880e113c24a4407886610b42034495973a10e45d54445840e0d0c89585ff0bc60acc222844f81ce10ec21a8c06863b10c4606412d81be113c101812d1dd6407c18e82b2882f039c21e8c0887fb304c0738bb0863b081c24a8247063a0ff4203843b0952129c59e8bbb028a401472744079742039c60543fd887e0b9621c8b50825b312c2038b2b08722cc2063c0cf0686016c055857d04c6080c06f8e53025a125422780c70ae504b6067805b015615f41fe805b01be033c729802f068602ac2be8263040604b4331866b05ca12b4804878e85cb19ac06f8e5321f63d94575842b082d04b606f80cf1ca60d0c13a90fb1eca04b42158572840712ac06f82e51d66037c13a82031c3112b63cc83831d1d12ae34083fd1d6609d21fec0df05cb12ac435428f895a098c1a1828f07fa0b9407284c687fb0ff41478343151a1632263cc4b05ca10d40738bcc87fb0a3c256826300b602ac2be80cf01be122c1fe80e308560a645ea812d95d6091c09643fd868615ca172cc4b097a038c596842d16550a3e256805b01560d0c0678e7f05ca10ac14784971e0e49cc4e5428f80b602ac1a18263095a0b9424a80df0fa6033c2158e7f0ac6131c262900504ea19b41fe8f07051d0b9673f87b706ae0a642bb8a291ffa19dc17244ad80b6158c131899b019e037c2568e7f2032013c06c842301aa3a9c2bb8497010e15841c98296895b098c02d80ab0686033c06f8e53058201842568095097b2c6458d842d163912b62be885889570adc0308167108511ee301842684c7016c055857d019e037c715805b015615f406f82d904c5105e20b8c5518b210bc62e4417882e314c21c8c5a882f10b42198c5685fb0fe417e4263882e016c055857d0686033c06f80ad04c5113e16080bf058a223a131c42b0f6e039406f80b104c62d54222cb53085a2d42215c2c110e9105e02d80ab0afa0d0c06f8b21015a105c215843b086a10fc6298ead18ad10ae62a843d086231747568c58882f3fec17a859f084a105c62e843718b1105e21a843f18b5101e21d843f0c06315a131c24705f202b41c1919284a7094c6098c0f085a302a129c253181210bc6064253886610e46034225961a23f2055c25300b602ac3d08406815702ac02d83d516ce101a055c02f00b60f5472c8343015606c4112803704c621fc762805b1cb2101c23f842a84c7158c28884070a9e1b042cc4225815600bc1ea8e590c5e098c1a180cf01be2d7467980e722463bf45f240ab805e08941ea8e5901be067422284170c5e2d7467980e701562f9220bc19d00b60d0c20b444580b60f541a18263082f101c1ea86c108f6413c1c3895f0d4a0b5409742639cb2098a112c05b07aa396406f89dd20b640ac697812b2022044c317802f082e0b14112441781be1aa4679434386860de629b805a8687016c1a183790b2e01f2203c2c512cd0de61a18533035a0d8c1bc40338066257a1efd1eb07760e3c82143ab81b248aa176c0291e050aae61484371859080e80f922a82e70b047e840cf85da0aac0b980cf01be0d0c539918d04050bf606f88ef0a390bb61558173019e0bb43608f9e85db05cc1558783019e037c5328f9f22a2145c5398d550c5e46340fe826306f50afe17e814485672d540738bde854b0afc15282b311a90afe47d82bf11610aae067913884a70aac47e417382e6033e02d80cf0685071e2c6802d1c6d033e1ee8e5900fe002456b80cf0af207b4869876f0f060f7c1d580df082e14dc55c81c70162101c17684290b3e07fc12944079cb240b422a8031033a0fd41c387e51f5a3ca2176c0df0162119c53582538c56094a0e3c2470776074c83b81c70fca0bb42039174882f0f748698579075607a4301859d048e396c1dd912105f216321d5c3dd00b60d0c23f87a10d8239640178a6506f318bc030826316b90d0e1608946863b0b04162893485bf1214301425b84b62d3474e8cc3088a10ec1108d7c84b733a421a842d170616f412d866b20d1096e6748435085a2e0c7fd8cc3171609d421a842d17063fec58b825b0c0626145c6831d1ff62c5c2de866f090a103c5158007000a11d42f980d5164d054e0a983a485b73d2c0c242cb8046103c2cf8f6e82a30fe40a842bb8902032215cc44f0572373c26e8dd48573135429442ad969e33f40c48c92850318bc638427f8aca00cc836895e84fb05fc03d805f162509b631087dc84030b7c48c41a18e1e4134793404184da3a3a017c201008200bc0d081ad12be325413e420180b600bc020847f00d601bc1b181a106c206b418581a70c0a1bcc10041a7889a140208dc4bd08ae153c48f4041805e016c020860304fe0ab41408363034e06b40d082b90c5e416c48c886904c6)) (q (ReplayFast.packedGroup 6 0x8fc68d40c580c62d245ab82351699029e2078426814736cc2178da8813b11d46134093a16e044a021c597025900ee08484d8802737c418e8bbc800706bc001805b037a15e42b280eb054e1e541f780a3013a09ec01d400380b6000c1e08837035e40a40f18d65024a04dc00982e5115e4204658850f12be06340288481090a142c021836d16ea423c7f78d5a8087000c00981e3026e049465888af0a1e063424082e500a629ec29f82b48027000c0f181251aca0f048148837035e010c00980930cb63adc05080a71e3a02dc85480c519ca2d340c3829c814f010c0d78051014e031606381f719aa089c5a740a7835e0d4c67240938026010c00181e3026e35941e090290aca20dc0d781bf01e607240578bd319ca28d45a68085032646aa009c0031aca08a2001c837035e000c00980928007000c41b81af01270dbc0f48ce48007000c0628093014e051a079c7d30d522b5a053c08f035e08cc11e80a701520f22053c23d04661e341b2891114ee3312049c0c500b2000c0d780a70806028c79180930f1a03ca049c4030125031600180c5014e100c0d080938552024a0d0c0a71e46028c20181af0f1a03e4079c3650341031641b81af028e010c06283c307fe0e5c1ad881e818b051c0218565000606bc79191a10fa607245a48ad707ba0d249098209050a109c08b82971e9608c45a74003835e000c0628e250aca010c0f2821d01e609645898b4904aa1f7a12cc8370412018a079c21d018a389400181c900862d34454879520520e0c08180f319ce02f421d843119d63ac4674421d818a000c0218837035e004c72e40c5835e20dc1788003028e004c5584003906e06bc20180c500060bc404982a91561031641b85790aca40a43ca8ab50706031455f801f090208740318b4c843b42043ca85650af22ad4062902907062afc00f848503ca20dc0d7825921b20d9410e42598f2a15942bc8ab5018a40a41c18abf003e1214240802d04d211ea10ec3e106961b146b48233173508262b2893f03ca0dbc23f862b0fb627920f4c1af07c107262b2857905cd05b65c18b85085e2e22088c36f106e0f840318b8081e73aec25c81388087010c02281f922c21e52021c5791e3a07b4021838322c9024e0d7809280070f0c91d8cf514fe029c3a18545106e0a0c760921101e6000c18d83db21b205b4004801f005a3f8433580bd0a7607a42ba40f38506100c3a180a719ea48ec0d78ec104260d941788111039203cc1bb835d04121a141d8834d1b1a18545c740f381e60872114c1af06d9085e21a8433085a2d3467686cf19cd045e332848a8103020433289908103305411482590bd6011c05e84812282085c08b808118ee34fa114cd3319de08a466e42599a1e34cc2178d1c80f33dbc2cf80791d7904b620b812d04b210cc6f044179bd238342178dfa86fb2c9c62384311891096e12d837d17f9101e1fd856c88031adc2ca8c7287fb165c2c643c986de2f621d3c81909860cde2cf8b910016109218ec4311c0d0b962b283a685bf15d470c82908583290451d843b040d02361af82cd011a17441c78387233e066c7dc42b79bb635e411b8bbe85230a4415b8433086e2eca15bcbad087e37ea148cbb71c1a10d46ff428196b2343c2188d1c84fb09f45d98ba308722eda13ec27d1bd210fc6f6427d887a10ec706426d9c5e2182084c1090ac109660968dec83e3120c30e884282d72d542198b5281a3016c2c880d100b605cc41b81f10ac605ac75a8bb50da2400c531882304da28ac13e416b82e620dc0f8816b101e017c03d820796ae0b945aa416b80b605cc41b81f10ac605ac407805f04c6256a0f8c17103c3164402d417180b6158c0b8840b2006298c8b7859f01f633340a8417180b6389c0ed8171090a0d2a0edc2df00b505ae0b9805b0ac60344166854d0a8a151c2c086f102d613ec0a8917f066e1a7c34e8ac1233611f48cc417380b614b40b2835f0b0206da0b8c5950b3505462a2854702e103462b385651c4e034423b8541059a05cc0a886c7145a37aa0b9c3c1155e1b4492641719e0a13ea096c439085a37fa076c24707b20a44076410d8a6a0406291842f087236aa072c0bd0911038e67584d319d102ee31181da81731d948d7401385820adc46382c1021a004c2518f9f018e033c0e0865b0172038c0f082910282212c12c868509460a0205ccf9f0172004c0e080c714461c043d880bb052225c40f0861506962a4205dc013094604347cf80b914461c043d883b70582031c07280bb02e61ad2072ce63120902ee51186fb0ebe196c357850d12be45e405b8a230dfa1bac02e8feb01d102e6067883680270b04049812d0582033c4148f9f127e091c2bc80c7002605bc05c81710b0502e602e895f018e3e7c05c824702de037c06782068173070414881e10ad9004e06390d9018e3e7c49f805d0582033c4af857108fe039400981bb0a62158c32d857907b6070404a91710dee1bf439686eb0ea2123c07484711ee602dc200897103e2247c148868c802706ec2b88013012a45c437b86fd0e5a1bac3a8849301d20f2423880bb0172187c080840483c30f6c1c586ab03c10bf602f82fc83c307844b842fd85422ea2103c07b06de0f841508b9281cb081c32d80e3858a2152063c05b018e11fc07140c7818e0db4072428f95ca2f52131c3f916a1) (ReplayFast.packedGroup 6 0x3b40a7856d0c4a25c207ec05b2102024c08e8836815306f44af40a180b64204049883700b602a407e80a1030e4204049880f0696031c05e81108153016c84080930142061c1b480a901fa196c0c98b3f03163a640bb904f1d81064e02d9081012602840c3836901fa0f0c123819304c244fa0c9c1870d89062e65e8cb70326062c5a3414b80be2d3a054c05b2102024c41b80fd0142061c32d8f8106d202a44af880f169e017c23f81a68153016c84080930142061c1b48f81078615940ec80a9106e0fbc292852b1d82052c40740fd80b6420404983c30aca072403d853101fa0fba0e4c05b0786072405081872102024c32d836522ca01240efcf810349072602d80a10392420404985770396007c26d8a5b09f9072e02d83c32111072602d908101260f0c32d8565159a456a0dec80f034f05dc4a3896702460b1c65441a592be05dc35282b88143016c1e1856501420fba08fc4670ae9047608e811e827b389402d40a180b602840548e248143016c8408093030e0dbc02d83c30aca076405081bf048e0f646c3908101260a5c14a8e3d06820cec1cc82d301da04f402781cb1f0d061e02d83c3048e416c6978e5b030e06948fc8e651ed20fdc13941a580b634bc1e18247030e396c0df82e30649061e02d8e5b2102024c1b541738bd205c62128049034905761e98e291f8105467d98faa8297037c02f8ac4824b10fc6d6411f96822bbc15640b9833602e207bc05b00b2037c1de902b20b61594012805d106e024c13f90b713ba00cc2cb86c10b1e03dc08f808387e200ee3178ecb037e437c315848b010600ea08fc05d106e037c02c80330aca09fc2cb80f70156163c360902b20b60094049811f13ba42dc1de81bf036e058c79880830c5618bc01280df1d960164245803b07260f540e880db093a13cc309814b082616ac10284670bca04920a5c0590b3e086c89f8fd7024b330c11b83e680771e1c2b08399002e00ec27d844b0836110c2e684ea807718141da84eb0d4619ec01d4121a57a28e208ec059055a061c28f40f780660d847ad4097893e1902046c08d012e034436280650a5e059418c81a7228a1cfa068c3610d89025e361808d80ca14bc0b2805b011a0d842938318811b019402d852f02ca023422586410a8e41b2046c05b00ca14bc0b2834b0a4e0d440db832d09190196032811d091215bc3614065823a1adc53e81650aee14b42ca80d100ca00bc85c898920ea190400f808d0aae057404b838113aa400c048c6030b190196068811d0b2a14b435b8a7d02ca06dc0d8835f06c2293c098809700ca48e40488425019b167c1fb8afe812314b40d885770c8215d42ab87b902b901962968165023a06dc1af8131036215dc048806525220bcc514869f084a002c35b8a7d06fe0332068c11d0ade034409286c481a3034408e85950a5a15dc35b8a7d02ca00bc04680f700da42e44c486410aae127c0ae83550dc103460b2852d023a06dc1b080d0823b059408e856f0c06052c2bb852d209e177483683510b0a075c36881710d3e48e4090414b823a15bc243411d823a413c244411d82ca047402d852d04fe41b41a881d7036e05440b9869f2472109208ec165023a016a098c32d22390336368840f1722130a048c05b0a5a15dc04886b714fa05940668563092e01940a590750d3a1a7c78a85bb20923a74212922f0b42002c235897b0ac10486212857481a315bc36240cd955e18bc02d852d01221adc53e81650fce0484896409180b6413c048835f0c5d0246048852d1eb5024629681650b090236068906d02ca0b3c296857706be42e427e85570ab22624098808d111a033477681c8811b0d7c1668b73012200447b08a97011903361af8165217214b433780cd07f904860b2852d0aee0d7c85c84fd0ab614042c28131111a42dc167830106063dfc09081bd13aa15bc33782d9058604320dec35f21721c340e483350662011c2288efb07ea06f20e4c73d0d8906f6137810c829714b42bb835f02ca04d483a90b909bd0496292857702ca0d849488f41036e17b4267411d8a5a1612072c589017e06f405e80e5024a20dc2c4805f0d8207740a5811d01d21b9c71681df0392079428d8a9283cb03943608589024a20dc05e805f037a047407486e71c5a077c0e4899f0dd21bb42b780b117aa01ec4188b15150e09920efc3cf1e85052e0de80bd024a20dc2c4805f03ba047407486e70dd238b43768a871c3a212208ec0e5023a07941e9856f037a2d9c515411d837a049441b8589079e052c0ef811d0e0907960de80bd024a20dc2c4805f0393059c42841bd817a039409288370b12017c0ee856f1a5e036405f807b164106862858519100e15dc82785dd0f81051e2b780bd00f5049607281250ade1b0413f8a2b024a023c07287a1005e0d841b1856f0d8207745b383bb20ee04dc1c780d904e208544e580e50d8241dc2b78458824b15bc092880e826f19ac1ef412d825a330c5e48769047647245ff412d8482089c1198beb178e47245f9412581ca1e841b0856f0d8209fc055812523c61b0483b8458824b03943d08361015600bc2b786c104fe077405e812516ce0eec83b838f05f20364623837d164e2f2421e80ad1d5e3132092c0e50f420d84055856f0d8209fc8f140e58ade0392089c93f227504262488469095d03ce74e8a1681d7)))) (q (q (q (ReplayFast.packedGroup 6 0x34bc02d4209851a016a102d05300b507e6553805a83ef2b5c02d41f39452016a0f8cbd500b507be82d805a83d346c402d41e59832016a0efca7300b50766532805a8397388402d41c9a052016a0ded02b00b506b63ce805a8357413c02d41a98f06016a0d3d08100b5069678e805a832b1e5402d419383de016a0c5c57700b506262c5805a830f149402d416d8a66016a0a7c53100b50536296805a8297158c02d41418af2016a09ec6c100b504e6240805a81d7166402d40918b2e016a03cc59500b501c62c7805a80db159402d403f805e01c40368079007e33ec09c8cfc807f01e4017807101d6016c24280910d9e00fa075c05b00f201c4242813d012233a436780ea827b016c0388485042e10cc04886cf1d6608c466540798de201c4036805b152e3a7403c8edc827310cc2168cf91cae33fa093c1b3005e06c2090c5f502da10dc21e8d9e823304646d0843d170d046621f84391705045630583be822330541658da50c8e369a082c5f5229e09f421f8647088903f67ba8e89053103b62f18e9d061e0a62073c05b0ac626da039c69b00b5005e02d85590a960e4c2a9839f0aba02842cc8401017a120400b80e720be18ac3ce80ed00e6273c525861914a501ce06d862b00e503b602d83930aba0e7c2ac85530a96166420080bd0d5a0e7435582950536399477940e780b6152c0508553073e15742ac8599080202f41714073896e1f6c582401780b6005c2a9839f0aba15642a580a10b32100424080bd00e60344362880f015628d2054d1b91b0901ce02d8553073e15742ac854b0142166420080bd2565005e02d8553073e15742ac854b0142166420084810152039c2268017060a007c2a983930ab207e403984fd195e0fac4af401780b6154c1cf855d0ab2152c05085990802039c22b84630152120405e8017073246d4076830d04ba1b143e5819522823b72076c2fb098a45fa073c0a1106e290c4bc8a8102420624504823b0442291c7a58a308153016c2ae839f0ab2154c2a580a10b3220dc2008481015203b407e89ed076625e44d580e7146903f6521818f12f103b602d855d073e15642a9854b0142166441b8401090202f400b839d089a03b407e827100b615741cf85590aa6152c2cc84010902357207ec62b149622e40f8811513d903b602d88370aa6152c00b839d073e0e4c2ac83b30282470400f8f73001e040c04b8279157e257c08883590996271a054c05b0aa60e7c2ae85590a9602842cc8401090202f42a58559015227c44f684c90aa902a600b839d073e154c2a58559076605047b982790fb6292a050c05b0b2e0e4c1fd80fd00b6028405480ed0ada121408c8105002e0e74831812681fb03f44bc410581fa02a408281ad12f104164bc805b0a6618bc0d482dd123103f602d80a1015203b42cb8393080e016c09c853300b203f405080a901da0e74242880f068604141b88a9f087a2aaa082c80f0162041209cc83700b6028405480ed0b2e0e4c02f83fb0233016c2c3856c81fb016c05080a901da165c1c98139080d03b602d853708c214c42408837028203b44f6805d0aa903b64b98119123102a602d80a90a6e1184240883712f2017440740a980b6005c1cc80a9027a052c24280ed035603f20a5c05b0b2e0e4c203413d8152180c09cc05b0142005c1ce84850cd609cc058880f00c22b944b540ed80b62a240508017073a1aac242813904e2203c05689710c461f2c2998525106e108c02f80ec8273052c02d84850142165c338828f101d02a602d8597002e0e741c9839902723dac1868305035a04f451f83fb04e215b40a58a8901523054338414b8d5a18b209ec05b13221214797413980b60e4c0508597002e0e741fd856d090a02b4407812784e2041657289aa8153016c0508597002e0e741c98f6b060a06b451f83fb04e215b4242880f15ca26f44e1842f13750286093805b0b2e028405490b7020a20da050c0a100b5049e02d859714ea29f4230845f134a08ec581410580b602a485b8597020a203c02f807b12f104161c980bd07f60d2a054c05b0a960fbc2cb83930ab202a413f81050272049c2928531106e04f40f9805b04fe03f641b80fd101d04f602d81050a4a257c1c9854b07de156409c8111114d04763318224820b016c2cb80a904fe152c0ec83ef004a154c1c98f0f03da0414295862f12be20dc5288f3b02230534504410580b6152c1f78597015209fc7608765106e18bc52887f101fb017c4bc40ed931e265c217898a8153016c2cb80a1872612042428e850ad901562b084b5050d011e02d856507860fbc02d80ed0142061c84080930cb60dbc05480471cfe077a023c3c3048e03f41ec8ea9008e0152054c05b01fa011c1e1824701520f6475482c88153016c8408093030e0dbc32d80ed008e3e0402d908101260f0c2b281d91a9614fc05e80a881fb016c8408093030e0dbc32d80ed008e3c44050839907264b1419f8f811471015675b813c808f016c840809303963b040c380a1041a3e041b2804700aa03b432d8837034a14c40a5880e81db016c1e1856507de016c0509081012603b4002805500a23b0426d85250c8103b602d82c900b602840c3908101260f0c0df8009001a46d424f8105024e040c088821907b2322c19680ed0a5603f2088c05b0aee17bc2f8850481db091c10c83d91b0e) (ReplayFast.packedGroup 6 0x86a034c13903b60294034855b0ab205ac07c80f50ade04e40618837019a02442138eb109ce3a7421084231f320d5c2d3800d161a128425a8181074623ea009c6570caa004a066c16b01f204e410d80ea818701a40b580f90ade04e406180eb020e047c08580ff01ba409c06680d1036d037609c816b01f2047c74e84f300ca0ccc0db80dd06cd03fe09c816b01f2047c74e81070232125c2798333036e037407f9012823305ac07c811f020e04e42508423204e2774066928d2501042e2d18499093a042a061c16b01f215bc09c80910232169c0e581050696399c06181cd03220dca08cc14d02da05ac07c8139094200342118426820b3494125842f086e2e9a052c0a5016715bc09c8602814b04e42b78fb302d603e40528421084d029609c80f301d601a42ad855902d603e40f2842680d304e413280690c2a04e4132826701d606fc0e2856f014a02cc362816b01f215bc09c8099039a036c082860300d204643258afa814b01a42b780a512b1099e09c826507120e442b7809107f60d2c52b426584f2158405080ea82d704e417a90031d6600a472685a102962a6c0b58189096609942b080a187160282132c1bf07120e6c13290ea82d704e413380f902d603e409c8ffb04ce2d5c69384351a35099e17a85a11536167c7268eb32006109461c818b0356125c13c81bf07120e6c132c27325010936318914f0192191c6d684351711027e09c816d013d092e5de84311be109161c88e5906fd08fe2908836847b126c29f421f800e426a102c3e3000e1df20f6c1c1034a07b40278aad07ba3a6c27340f38cda03ca0c7cdb5170e10dc6d54115840a081a079c09100e21854301821f01e6122c7d9809f00d20454212842104f2014c24b80ff050606da08cc1191b4636d421d8b8881e720dc10f8603012203cc5ab8d27031e08148198c6c8473286c19940f38122087c0b5860301e5087e30180911fca3ecc7b7858c8437081c102843f087a086a102cd27087634320e3cd2709a6346a0b5c16b087e10dc68c41b59a6a34ac21f8b5a81830e0c06041538316052c88640b98f221f2a024c4570172054c1ea8a67029a000420a803f0092172c7194153805e01bc0008415029a05944c490ab00b63be40a24049a12a0912022c2b10c9e192c6ff403d8872193c6f9401b9286202c87f88648003006c00040398b5618dc01c401b84960534022804900d60194102858c8003092c017814d02fe0004037801f0366006c01e8c83190232143788439190d00f6268803d19f206d467e403d807a13e467d403d99fe1bc45278230803700bc000806f00ca008400d8e7f0de21e3a00dc021198e01bc032801b151a087c66b401b805e01bc0a681c68003053401f8077089a118c0008d1b049634240bf84d1029a00bc125819b003634640da823f18f5006e6e68dcf1ba206d464140018496053401f807708c6113405c802f02fe06cc11c9005007a006c0008cfa8037053401f8077089a09142ac854700b6140401781b304ce172c19a801b06620afc0e78380807b00f46ef85b71c0500f62d985b11bc500062688cd7045a377c6fc8cb91c0600f418984a7074a054c3b380011d02101211cc14d007e01dc231844d049600bc11e824d047235346b7822d1ac508e60a6803f00ee1134017823904f509360a6844d00b62ae4122855904ca140401781b3017a118c13380b90b9645141268331050a173431589a30d890a16180862e84f7053401f8077089a118c68d423d829a1134122849d0496118c05c827b050a377c6fc8689047a380a142c44d005e08e611c8cfa84f705342268245093a092c05c8d6b1ada1a246b9823d894e256a05cc18b029a00fc0a5849721ea440411e80b900ed092e0c5814d007e092c87a8fc8849740040a6803f088e331c125814d007e111c0178cfa849710740a6803f088e08e468d42058a0217840c5887683fb291445541a7879629b20ced1bf1079056624b823c82af1ca43ee40ff829a058c0939239034e03fc00281fc81ff053404f8e9d1db9037601f819d16c63b72066c03f013e049c0db8e7f019a1082064c291229e19543258e01086a2ee204fc03f023e3acc793803f023e3acc2b78285082203fc03880c9013e0b7c14887b9081200a47b48fb31d8a189c07d90390c1a0e0c0ac829701ba09ec4a1409f8822052c5428eb30c2a09d417a809f0b8e2e440ab81270972130c157838905f1055e30a8275033a055c8338366819300fc07f8071023e0a14208814b150a0d840e683f301920be41cd824b055e130c24b8127104e186416f40ff850a00fc08f8eb301fe18544ce828681ff00fc08f8411040a153c0a5856f05be0a440998029206a03fc81842878ade056430c8944850b00fc2b7862b052218640e6428386c61b12088c3f908d2342a04bc4390221016e04b805a84ff275402d41a18342016a13dc2bb00b5024e049805a84f3100402d40438086016a0ebc1d700b509be1fe805a84cb149c02d411b8236016a130c27f00b509762c2805a84b34a4402d425586a2016a122c64100b509062a4805a847b247c02d423787da016a0c6c18d00b508ce184805a8463091402d40998132016a0fac1f500b5030e061805a845341b402d41e383c6016a03fc07f00b508962be805a8443145c02d421d8cb6016a10dcd7b00b508563c6805a841b)) (q (ReplayFast.packedGroup 6 0x5340a58497098a02f4032818b013a402c2a8409d829a02f404e81590026096451e811e813b05340ac81350296125c262887f017a01940c58f6f084a0b0400581631ffa27e478a8b9109ed019e1508067013904061ac81f0815f3f74057819481ff07140df81c3047e469400840fb829604a45be40b9a39e3b0c1b180b881f30eec1fd838f01f2410c09b815081f30eec1fd83d3071e01f483b801306c620dc07d80ff01f202f4335807b04ee09cc81082f7066503e67d68603229a2644225823102ee03e207fc1ef1fee2804335815081f73fbc03e80131e5e02d41b1883708be03945da889b0fa2017c13140f58246327c3578ca28133026407a40f98ad604bc53c409981f20eec04c83d508ba091c8d180fb1ea6475a07dc24707aa3be47a9890081f30eec07a8099048e407c1388c4f14ed03d600980d8809b013406a40df8a7e02d6009816d029e03740c4816d029e004c03d80c9106e061c4af8979029602d421392ab03da06645a040b582da053c009807b030e257c93980b481bb018c03087ba819305b40a7801300f6061c4af883700c630e405ac2a116a5020613a82570fb900260408b590012347421b8d32814b05340b6900301f10026040828116b202040048d1d086a34a2004c00902fe08da004cf490b7a004c52484530012001411b8ec703020c8c052818702f23d2c50d8327035a15ec8c640a383c206242b080a515fa168c20540818102028c5ac843d1a65028e527809f01be49cc0c585e3061e3ab452480e1014603ac27080b38146002c13285e708d5028e03680ac813f004c40740818102027c5248d0f012f025c61c409f95f22b3c2de91de810302045d185f51d663a7411140819a1e027c61c808109da12fc0c0409f9a1e10fc0408c3903162bc45248823074e1b42040cc39087e02045788a49012f062c5f3814b092e158419b840f000e001454c4081906e05b40a68ab680a7087c4b4404581fe063a009c0130296014c09c8097008a105413490490002062c0c384971e82440479c4045812e07342b7813901021b3c0118681081e0114732803c808b025c04086cf039a1a04048809f229e04e49028045086639ba04fc0810272025c01180a3081d020609c8081016609ba040c56f0272180c09c81cd0232027c04b856f241e020204fc1cd074602d40e6856f0272180c08640978272076c02980fb0192025c04f811e8193004c029813901ea09a438585a51fa6034204fc09701ba004a04bc097039a04e404f859f0b7a170c07a80c9012200f204fc09700a603ec00981cd0ade04e440c840f000e001404f8fd31532426c2d281010122180c01ec03d021a0452080d26b0e1a032204fc0530272103c002862900122064009856f01a230e405286030666025c009814b039a04e404f8175028203ac07980c9836a093414840a5829606242598264812f014c07d856f0272180c25d80971d663b72051c56f1cc9025e2b7810b0149004e2b781390c06004a021cce9042e33aa01ec101021a36ea009c139008600f4064840b00a6004c6dd8bff08da368a009c013008600f40e6810b1cdd004e09c80c908161634021803d0272032420581cd0122025c08080a300262edc6f684311bfd04060868e130ca23842051c091027203242058043039a0e8c0404097807a33b2021c0c9008607341ba803d027203cc69d403d8272032420581cd0ade00f430a80f31f66010c0b880f50146193c09240438ade3da201ec1cd027200f4021808104fa024408581210cb20412021c1cd0272194c32a80430216028a021c1390122042c080403d839a04e401e810d0c8e19540488da70872453a01ec1cd02720454048804304fa453c01e8096822b045470b864f1b8d045632c864d1b8903260e6856f1cca0324059810d0b3e04e40b5811502e319643268dc51d6a369c21e842f171a3dbc6d8411582d607342b78e65019202cc0868115027234d42cf85ad0ca237046dd85d90b8236fc33986330d32134415084211b5905ae06480b31a7607342b78e65019202cc086859f027205ac3278dc71d6a03d4051416b839a15bc73280c9016604342cf81391c2e3ad407a81259bee10bc705410d821a049432386551b9504960868e150c96370a086c6490cae194c6de40c98ade39942cf81cd0272024407980f50192180c086914e822b15bc73285a10b3e168c0e680530272180c092809101e6453c07a8115021b010c086864b0caa01142168dee824b05ac09c856f1cca16842d181cd00a604542b781390c0615bc7328124822b3ad420680c900120454061416b8b3e03d2092c1cd027204661ba847281933b1c53180c90569045627184a0816b15bc09c80b48217014c09c8172820f30a42178c2c813b344404e8d0881ff03fc21a812481ff2e142198b8881f3102c20685a30b42002425080c281eb014c09c817081bb014c09c818704d2109a068c18b0296125c13240c383120784003800508d618a413240538272014c0c4816b01f2062c06180cda4e60922061c053031205ac07c813900d1014e0b580f90ade04e402981e10c0601a61038115087a10fc68540538ade04e40348e2300a60244301816b01f204e40618d3b16c210f468b40c386ea0732052c13908f5014e07c816b0ade04e418b8233153616942d080f9010a05ac2b781391532108402990c91cd6) (ReplayFast.packedGroup 6 0x2f4021800d000a002474e804f15d600c429f8ec1027e1df407f81e509c2107c7118038806306ac1ab4009801e020402c8013001200c4056922b101d00c600580430062155c766846b2136169401c80b51d8100e60df8005001a07840c48091017a010c009813b0efa02cc3384031837e0014006800b03c2062405080bd0086004c13284b500aa14fc3be84e9093a41ac02b8aed042218dc05d4009800a07840c480a1001e01640218013001200c401c81bf00aa0f04571836d06a63394063880e80730624050800f0086004c8d284b51956203a018c39b069212d48d240098016004c02681890122003c0408059017a426c004803107b215ea018c46b0b4a16a42ab8e5100861a8c282895f0a7e130407a400f80c2020402c8043106e02f401c818903c2029400784b104ca00c40058ecd08d616842d280870c02109a043ce9d009e0a62018c0390312029405e81e10102010c41b800f09620994194805900263a9c0188e9d0f363bbc720836c8063004c01c8189014a02f40f08081008620dc00784b104ca3a9c043803100c2016421381170cd60a646318040801f0294009800f007207840c4803100c2020402c80bd2556109c08b866b05fe49541328ea70532319c7ce8041a45601040ab40a5808600e405e80b50a7e12747788043010220dc0528328815f127c11e40a58ab600e40508059014a02f4021801301ba044c40740a580861b341b640878026003c01c8091006201840408059017a3c0c3db8427022e19ac08a400f807207840c480a1006202040218837002606fc05781d503c6002c00780850ac214e4272817480730164040806100720294021801305fe031406a8eeb22fa021c1ec829706560612062c03900b2020403080a505fe02f414c87b705b6047a052c0bd0cca18e461a811e807302041994031810200c419980430062004c80f800500c2020402c883702f643a405e87b70532199408f40318026407c002800700b202f4021818903c202940188f3309ca0f64170847904c900c60528189014200e4009901f00c2020402c8043106e02f419480c507b2010c41b84b1000a1edc1a2850506de083c803849d03c602c43d181fb00610316021836c814b010c05e80de8073004c80f80070102016402180bd0072037c0f08189008620dc05e84e309de0ca4258826508d63b342d485a50c221a8c1ec832d053d00e6009901f00c2020402c8043106e02f4052803903063ccc19c8f71023e045c14c40398026407c0028061010201640218039065e3cca01cc0bd002604142ab84f1093a047c08b866b00720a640988604814b02040218238811f142c17e880e80c3010c05e8eb3010220dc06280bd008619bc763845b1cae03240d5823880b3229c05e8043106e027c02f80e505460164252913480b301641e1809f212203941518043106e02f402f8fc70e121bac074808f0391016602c80131489016602c801301b202f402189cf139a025c61380a5178a02b48318eaf00c210f461640a5817a27344e78097184e3a74236811d185d016602c80a50026036402180bd1852041c1508806820f30a40668b21055610d4763818718550336531818702a50296052801301b202f40218bc51852309c83184311641029600980d9014901660408058814b02f4613846d020e19ac61740818086051a030c96d12de02f404b842508463abc59585a516622a6c21c81e5165d016605e8043106e017c00980d9148a2c82021c0bd00b2004c019804302da0244030880710060fe424885710f8606ec29e81090a861d343f88a2b08de2ed43578d1680c3010c1a18061014207840c4816d00b20294655833d19ce33b42178ce880c3004c02c804312be17d40b68507006601843e18803037615c4150849107f21b4c3a5844080c30164021895f24e60d0c1508ce8808701644af80cd00c2010c009866b1d663fec02c927305420202066c0610086395c00380131d8e082400280d51d6619ac7fd82750d9e0164939803314560a8418f8bcc813b0a846d5406784ea0272021c1190086004c13f80ab101d010e08c804300c219943358059002600cc06682d90242033402c801300660b6403092730cca19ac0888e5300cd044600980cd00b200cc16c804300c2199433581a9041207dc1ee8a8d0cbe39b439481110fad0486067893f1ca60102021c05900c249cc0098121101e033c021412181b229142b9411980b201849398042819b01640668060822b3e9c05882471d720bbc821406180b20184086cc391e0e01a2030c05912be163402c801300c2008c207825f221e04ba085ca630b19018602c895f0542027c08f8eb300c22da45d58235008900e631b83e5007104160c584fd1f2213fa04ec34f0fb90166009880f017a016404e81050816167c2068005000e400c5318065029a004c0c5842510ee057c728922a820b02f435b8a7d00b201940a6818b029632ac04b825903f203b63028b7b02d102760d580bd00b2102c2cf840d000a109405e806500b2102c302814d0461016604e80bd00b20534034409d80b2053405e8001082a163202cc09d017a0534009866f04c203b412e815f03361bc41188ac100b2004c105880f1136059c43440ed829a02f4124814d017a004c33782610cca19ac04e8eaf1fe603b4056825503ae06dc3ea923906c609d43e9825a813b))) (q (q (ReplayFast.packedGroup 6 0x4021860300020534002814b001e125c2258455015201cc33b81f2800b004c01580010086118c002800d06c20d8c0a6818b00da06f41de82610126020a015c0010086118c006836306c200ac0028a770d1e299c018837b016e026478187f1145604b40558b16805717947a582192472075a002c043000200341b1836108c605345338005005640b480f80311e960c2a018c1fd1f5a0a62015c043000200341b1868f08c605340e988251f5a00ac3f884b71b2637241138bc080570534412800106c60d842318a670156034a006c00108c605340dc80310bca0034015870e801b000401885e508c600347eb870e801b000401885e50086118c5338e5b01320032018c001008617f42df814d08c606dc0b283070e1d009e07084b68003053401a803f0002024c0de91a103de066c017819f21560c2c4334001806a010c0008065011a05940244001806a00bc0208001082a053401881b300b6007c0138144806300d4020802f00720534268817f033600ec055803103cd01060008415029a062c0a5800f092e1a5c12c819b213100ee0a6803f101d00e622b8a62806b027c01a836300723f3c1b080ab19862d3411d8cec807300d41b0814d092a047a01ac029007205340db81650372040c009801714ce062c021803500da06f41de80930256417c765803b03a20f54279811f148a400459140358206062c0a2802d0056047c2798035048500e60a681b702ca06e40998497031600d4073870e80530d8c013cef90047004c01380230086036c0ef8a451861009e0218190801f05b409a800f024e00a41b180f10f22009c0358fc901f60564020928d007101061b183b9105600e68a88e448053004c014814b00861b14114403199d6319467683af19cd006e4968943078e006a014c95f029605b40218135033e00a440786a5018e00544a3896710d20ea401881b903620d1c0a4803903b203ac69e834b0ad209b40ce403987521adc50987330dda279a018c00f02da11340714029801e04d40b6804306be1b1408d87908047454406c400f80860022006c0db148a06445998c5104563112005c0030013004c2454003817a010c41b80630012000c00580bd0062003c08680bd008620dc009800f12be142c018800b0012050401c814b01d619b4014800d00461632006c1411dee01d40f5800d031900a60048141017a010c009811f008a3acc02082ed23ea02b4014821502f207aa020c2b300cd00e641b850b02162d52007c00f001202f40e08017012e00c40058043002601ec03440178716005a007c0090062002c0e080bd0086004c01c80cd001e002486c8141038202f40a580d103f241d42ae80ec801f10448018a2b001d00e605e858c8063002c00480bd0cde00c486c8039079a08c201cc009017a3fcc7f681a4806302f40218837002600c44af850b24e6002c00481410cd6027401c808f10e2007432f84cd00ce3bdc02582e915ca2f7a01cc1f71f3e203a005c0090282070405e804303c2002c1328039008207ac05a8ef0808307840048141017a070400582650062010c05e8039015e00240a08837002601ec05a853f1de24364266836d231a04fc1944039893a126429f400b812202f4026809f0012004c0d68193071e002c3358081245602c40429264801702f4004814103d64aac0488013001619c4029909b084e001c0d1400b801202f40a081eb255607dc2ab81e10382010c00990e11c463b3432180c30016167c03a80a68063002405e8013027a077c1eb83fb071600c40208039009b02247e98fd9213616842d286010ce101061eb813d07f60e2c2248221016205040e08043106e03ac119814b03ea155403d8b3b1622146404d81a0806300241eb813d07f60e2c1c3814122d2004c0ef81e900fa010c05e8031022e3fcc7a590b501ae21c48c680891cae092401cc00903d2070405e804303c213a406f403180120f5c09e83fb07160e1c22480130442077c0f480bd008600c4955803900f6109a01cc00907ae04f41fd838b03be07a40e080bd0146014c7ec8670806302c40a081c101d608cc2a381f500622b94007403190e209040b7858c801f2c7c58e896b086610e458d80971631002602c800907aa0394106813d008620dc05e801320ee4174058835902021f441c3805f05360fa458940098012003c0308081017a0922007c00900c2020402c80bd00d202f474e8202801302d401c8013008600c400481e10312028400780610102016405e853f112e1fb409f901f0056013421381170cd60102026c0bd1d3a3abc57f40398026010c0188009001e01840408059017a157c75380b5112e00e42138a99000e4a0a01cc0bd0026045c3358299152a0102018c0b5001207840078059002600e401280311d9602145d7804680630164021800f007200940df80a103c2062402a81cf00260d24571836d00b2020400780a1001206fc00981e1069200e477e80250086062402a80bd0a7e1fb40e78ae300c200c415e838d136613d408784268073002402180bd0a7e016400981e1069206fc0c480a1001e01840e483830782484431780d50072099402a849d00560134331829a809b0a6c33285cd0c6d00e60098009001e010c0e483c1242203541c182e100b100c60df81e10312028405e8043084a07942d28a9915360812004c1e101220284007808100b2) (ReplayFast.packedGroup 5 0xbc03e8043001a03cc7e6800f00323f041c28bd7054a2dcc03b400f8002001401f8033145500360038001000a00fc019802f001a003c231801114560eec06083f4802300340078005005e010c008862b006e2f5c01183d0801b003400a8005005e010c0088ebd0c560064713862f17ae008c6028c1d04022fd2011c8b9133200aa00cc0430c5602ac600861912cd0046002806b000200fc017807d0d6e00cc02183bb1cb63f04109913900210056002802f000200fc0198a2b0776396c1fa802305a100360028001007e00bc03e86b70066010c2cf800d01560c1c0088a2b0776181c2e2401197f22fdc4b38869045a0062006c00500863f0471383bb0c5e1dac31584630b99001e002803f0086115c2454005805200c400380051f9e2bfa002c005005200c40038043002e00340e081e903be0f5c0ad8155052635548398fc500fe0a2c7d9802d074206e41f98026801b00a40008e89000a1a940188fcf0002001c0098033000a010c0068015036100161b0807d00e200c41b081b92156389c01681b70206051425c814b02c200447e083bb14d20e2c3fc801303520f4c02184c31ee602c475380cb01b60eac3ed80048063001c08f80011d1200c41b0873f1d920572018c007023e00047448013008600c41ea82d5048e396412789c9101e03f4055859f03fe2d92018c001000e047c74480130086036c4b3880f03220b146de8b8d045e360a013c03d12cd00564af880f15fe0054028919112ce21a40e384650c9a46fa006c0070002257c097810302fa014457f4007800e004c2a3854f01d61adc2fa800d06c2009a006c0070026151c2a780eb0d6e17d400683bb1f82009e013880e801b00340dc870f0b7e439a006c0430c56004c0008033016206dc4af8bed00a23afc006880f002a1ca4071802b858a2352003c0010086001c1e981a906c2004c0db803302c23f0403e87f907160eec058807900e2158440783ab1d4e032c1704027800200cc02180ab12ce21a400cc3b70cb9001e0138079004e010c00c85fd0b4a00ac72c8ea100e2010c0098017048a15847e9846b03be001c53b8030805700041c8839307e20f5c0dc81b7020605f403c80712545006602180270172180c2cf85a10b7a16fc009801700f201c401a84c5000200cc72c8019048a15847e9846b0116077c14a81fc80330c1c00c82192472049a013c043002600ac2df803507f6009c1c387e5209900d602183d507ae413406c8030805701f4021801306c63a8401383d507ae03e406c902d03f9009e03e8001002600cc1b183fb077602c4816880f015628ac3b4400d8bc20004021825f0bf9001601382b68003)) (q (ReplayFast.packedGroup 4 0x4400381a9019e006c8df8868800f027c00180071fd6215c28a8942800f027c003826b0339001e04f800310ca069c4514005813e000c00e801f000a06bc10e800f0d8a18ac3b988c51a7d00160018005013e007400f806d02fe005c00386c501d6002c230805d16c1001e0018005002601b41a481bf03de06f41de83d507ea468c0128ea907420bac7338e651c46050c023868b05ae015426191a103e6459400a8321000d007e006809f051223f200ec003003a259c04f8289237e211a00ec003013e004c4348095002e14545b891712082185437688d50e66091c00e89430776396c73c8f7b195602b478585f91806464200ec197013d006600180130c5602c45158be2802b0c4408f401180020892007c21d07590016002800d8006259a002c013101e003c002800d017e00448f287090dd603ba008c18b12bd003e0018013001a203c4a3826b12cd00360a088a68013000c1a5400787b210a474682d5072a2bd2002c83700030004021837900110006002803f101e001c0008005007e00bc03e895f0d6e00cc02191f5016200741dd8e5b03be3f0435280ab1c8a10647438315125a46fc4274007800e0004002803f005e01f40198043001a01bc010801f0c0603cc13a81b314560004002802f0032094c1e98fc1070a1e22006c005007e) (ReplayFast.packedGroup 2 0x9001a000c002800104a2187400c40018002000c4084005835e229a001c01111b2000c00086b70016001400388688017002c74283c5001d00460ee8abb00021adc83b88fc80130024000400fa26a027a005c0f7013d001e3c9809e800b02fc04f4003858a027a000c0030026027c00288370002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27098 : (runProg 6 (evenMask 217) (s27098,get4 s27098 0) p27098).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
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
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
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
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h39 h60 h63 h80 h84 h88 h102 h103 h104 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4725 u60 60) u63 63) u124 124) u127 127)
  have u81 := (R (R (R (R Z4726 u60 60) u63 63) u124 124) u127 127)
  have u33 := (R (R (R (R Z4727 u60 60) u63 63) u124 124) u127 127)
  have u97 := (R (R (R (R Z4728 u60 60) u63 63) u124 124) u127 127)
  have u20 := (R (R (R (R (R Z5416 u60 60) u63 63) u84 84) u124 124) u127 127)
  have u38 := (R (R (R (R (R Z5815 u60 60) u63 63) u102 102) u124 124) u127 127)
  have u62 := (R (R (R (R (R Z5872 u60 60) u63 63) u124 124) u126 126) u127 127)
  have u37 := (R u45 (R u39 (R u38 Z1873 38) 39) 45)
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s27098 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4865 u60 60) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z932 u81 81) u84 84),Z6210,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1712,(R Z6977 u88 88),Z1712,Z1712⟩,⟨(R (R Z2678 u84 84) u124 124),Z7783,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z221 65),Z5236,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1155,Z6412,Z1155,Z1155⟩,⟨(R u104 Z2074 104),Z7238,(R u104 Z2074 104),(R u104 Z2074 104)⟩,Z2942⟩,⟨⟨(R u1 Z415 1),Z5601,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1352,Z6668,Z1352,Z1352⟩,⟨Z2239,(R (R Z7439 u16 16) u80 80),Z2239,Z2239⟩,Z3458⟩,⟨⟨Z567,(R Z5982 u88 88),Z567,Z567⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z6818 u88 88),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R Z2456 u40 40) u46 46),(R Z7572 u88 88),(R (R Z2456 u40 40) u46 46),(R (R Z2456 u40 40) u46 46)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4990 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z992 20),Z6272,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z7069 u16 16) u80 80),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u62 (R u38 Z2754 38) 62)⟩,⟨⟨Z281,(R (R Z5304 u60 60) u124 124),Z281,Z281⟩,⟨(R u20 Z1202 20),(R Z6458 u88 88),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R Z2133 u97 97),(R (R Z7305 u16 16) u80 80),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z488,(R (R Z5669 u60 60) u124 124),Z488,Z488⟩,⟨Z1389,(R (R Z6733 u16 16) u80 80),Z1389,Z1389⟩,⟨(R Z2267 u60 60),(R (R Z7458 u16 16) u80 80),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3566⟩,⟨⟨Z599,Z6022,Z599,Z599⟩,⟨(R u93 Z1499 93),Z6842,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2507 113),(R Z7645 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5098,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z1008 20),(R (R Z6322 u16 16) u80 80),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R Z1839 u40 40),(R Z7095 u88 88),(R Z1839 u40 40),(R Z1839 u40 40)⟩,(R (R Z2838 u103 103) u127 127)⟩,⟨⟨(R u39 Z310 39),(R (R Z5451 u60 60) u124 124),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u20 Z1218 20),Z6512,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2178,(R (R Z7398 u16 16) u80 80),Z2178,Z2178⟩,Z3310⟩,⟨⟨Z508,(R (R Z5746 u63 63) u127 127),Z508,Z508⟩,⟨Z1410,(R (R Z6764 u16 16) u80 80),Z1410,Z1410⟩,⟨(R Z2294 u124 124),(R (R Z7484 u16 16) u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3639⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6078,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1532 93),Z6878,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2553 113),(R Z7676 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z4761⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z5182 u63 63) u127 127),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1119,Z6358,Z1119,Z1119⟩,⟨(R u104 Z1862 104),Z7177,(R u104 Z1862 104),(R u104 Z1862 104)⟩,Z2868⟩,⟨⟨Z354,Z5535,Z354,Z354⟩,⟨Z1323,Z6584,Z1323,Z1323⟩,⟨Z2217,(R (R Z7421 u16 16) u80 80),Z2217,Z2217⟩,Z3339⟩,⟨⟨Z546,(R (R Z5863 u60 60) u124 124),Z546,Z546⟩,⟨Z1445,(R (R Z6792 u16 16) u80 80),Z1445,Z1445⟩,⟨(R u109 Z2328 109),(R Z7509 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3713⟩,⟨⟨(R Z746 u16 16),Z6146,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1606,(R (R Z6940 u16 16) u80 80),Z1606,Z1606⟩,⟨(R u113 Z2603 113),Z7736,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z4814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4895 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z941 20),(R (R Z6236 u16 16) u80 80),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1758,Z6994,Z1758,Z1758⟩,⟨(R u113 Z2708 113),Z7787,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z233 65),Z5248,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1172,Z6424,Z1172,Z1172⟩,⟨(R u104 (R (R Z2078 u102 102) u103 103) 104),Z7247,(R u104 (R (R Z2078 u102 102) u103 103) 104),(R u104 (R (R Z2078 u102 102) u103 103) 104)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R u65 Z446 65),Z5611,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1356,Z6688,Z1356,Z1356⟩,⟨Z2243,(R (R Z7444 u16 16) u80 80),Z2243,Z2243⟩,Z3464⟩,⟨⟨Z574,Z5990,Z574,Z574⟩,⟨(R u93 Z1487 93),(R Z6823 u88 88),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u46 46),(R Z7577 u88 88),(R (R (R Z2461 u16 16) u40 40) u46 46),(R (R (R Z2461 u16 16) u40 40) u46 46)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5009 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z996 20),Z6288,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z7073 u16 16) u80 80),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R Z2783 u102 102)⟩,⟨⟨Z290,Z5418,Z290,Z290⟩,⟨(R u20 Z1206 20),(R Z6470 u88 88),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2151,(R Z7332 u88 88),Z2151,Z2151⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z495,(R (R Z5699 u60 60) u124 124),Z495,Z495⟩,⟨Z1393,Z6737,Z1393,Z1393⟩,⟨Z2272,(R (R Z7469 u16 16) u80 80),Z2272,Z2272⟩,Z3575⟩,⟨⟨Z606,(R (R Z6042 u16 16) u80 80),Z606,Z606⟩,⟨(R u29 Z1503 29),Z6849,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2515 113),(R Z7651 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5114 u63 63) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1076 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 Z1849 104),(R Z7109 u88 88),(R u104 Z1849 104),(R u104 Z1849 104)⟩,Z2842⟩,⟨⟨Z331,(R (R Z5463 u63 63) u127 127),Z331,Z331⟩,⟨Z1225,Z6544,Z1225,Z1225⟩,⟨Z2185,(R (R Z7404 u16 16) u80 80),Z2185,Z2185⟩,(R (R Z3314 u126 126) u127 127)⟩,⟨⟨Z512,Z5768,Z512,Z512⟩,⟨Z1414,(R (R Z6779 u16 16) u80 80),Z1414,Z1414⟩,⟨(R u109 Z2315 109),(R Z7489 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3647⟩,⟨⟨(R Z692 u16 16),Z6090,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1555 29),(R Z6889 u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2557 113),(R Z7682 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z4770⟩⟩,⟨⟨⟨Z174,(R (R (R (R Z5191 u60 60) u63 63) u124 124) u127 127),Z174,Z174⟩,⟨Z1128,Z6374,Z1128,Z1128⟩,⟨(R u109 Z1917 109),(R (R Z7192 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2877⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z5541 u63 63) u127 127),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1335,Z6594,Z1335,Z1335⟩,⟨Z2222,(R (R (R Z7425 u16 16) u80 80) u88 88),Z2222,Z2222⟩,Z3393⟩,⟨⟨Z551,Z5954,Z551,Z551⟩,⟨(R Z1462 u124 124),Z6797,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2382,Z7521,Z2382,Z2382⟩,Z3729⟩,⟨⟨(R Z771 u80 80),Z6164,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1629 u16 16),(R (R Z6945 u16 16) u80 80),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2613 113),Z7749,(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R (R Z4823 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z4907,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z981,(R Z6246 u88 88),Z981,Z981⟩,⟨(R Z1762 u97 97),Z7004,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2726 113),Z7833,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u38 Z256 38),(R (R Z5265 u60 60) u124 124),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1192,Z6434,Z1192,Z1192⟩,⟨(R u45 Z2084 45),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z2997 u126 126)⟩,⟨⟨Z459,(R (R Z5642 u63 63) u127 127),Z459,Z459⟩,⟨Z1360,Z6714,Z1360,Z1360⟩,⟨Z2249,(R (R Z7449 u16 16) u80 80),Z2249,Z2249⟩,Z3527⟩,⟨⟨Z581,Z6002,Z581,Z581⟩,⟨(R u93 Z1491 93),(R Z6828 u88 88),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u104 Z2472 104),Z7622,(R u104 Z2472 104),(R u104 Z2472 104)⟩,Z3826⟩⟩,⟨⟨⟨Z87,(R (R Z5039 u60 60) u124 124),Z87,Z87⟩,⟨(R u20 Z1000 20),(R (R Z6300 u16 16) u80 80),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1822,(R (R Z7078 u16 16) u80 80),Z1822,Z1822⟩,Z2787⟩,⟨⟨(R Z297 u102 102),(R (R Z5428 u60 60) u124 124),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1210,(R Z6480 u88 88),Z1210,Z1210⟩,⟨(R Z2159 u46 46),Z7344,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u62 (R (R Z3181 u46 46) u61 61) 62)⟩,⟨⟨Z499,(R (R Z5714 u60 60) u124 124),Z499,Z499⟩,⟨Z1401,Z6742,Z1401,Z1401⟩,⟨Z2279,(R (R Z7473 u16 16) u80 80),Z2279,Z2279⟩,Z3614⟩,⟨⟨(R Z613 u80 80),Z6050,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6863,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2524 49),(R Z7656 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5137 u63 63) u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1095,(R (R Z6340 u16 16) u80 80),Z1095,Z1095⟩,⟨Z1854,Z7124,Z1854,Z1854⟩,Z2849⟩,⟨⟨Z343,(R (R Z5496 u60 60) u124 124),Z343,Z343⟩,⟨(R u93 Z1287 93),Z6556,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2189,(R (R Z7410 u16 16) u80 80),Z2189,Z2189⟩,Z3320⟩,⟨⟨Z531,(R (R Z5840 u60 60) u124 124),Z531,Z531⟩,⟨Z1419,(R (R Z6783 u16 16) u80 80),Z1419,Z1419⟩,⟨(R u109 Z2319 109),Z7495,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3675⟩,⟨⟨Z715,Z6118,Z715,Z715⟩,⟨(R u29 Z1567 29),(R (R Z6902 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2576 49),Z7699,(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R (R Z4783 u63 63) u127 127)⟩⟩,⟨⟨⟨Z185,(R (R Z5221 u63 63) u127 127),Z185,Z185⟩,⟨(R Z1142 u88 88),Z6392,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R (R u38 (R Z1946 u37 37) 38) u40 40) u46 46),(R (R Z7199 u16 16) u80 80),(R (R (R u38 (R Z1946 u37 37) 38) u40 40) u46 46),(R (R (R u38 (R Z1946 u37 37) 38) u40 40) u46 46)⟩,(R Z2888 u88 88)⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (R Z5571 u63 63) u127 127),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1343,Z6636,Z1343,Z1343⟩,⟨Z2229,(R (R (R Z7430 u16 16) u80 80) u88 88),Z2229,Z2229⟩,Z3417⟩,⟨⟨Z557,Z5962,Z557,Z557⟩,⟨(R u29 Z1468 29),Z6803,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7534,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3738⟩,⟨⟨Z776,Z6180,Z776,Z776⟩,⟨Z1639,Z6952,Z1639,Z1639⟩,⟨(R u113 Z2617 113),Z7758,(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R (R Z4835 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4963 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z986 u81 81) u84 84),Z6258,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R Z1789 u33 33),Z7024,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u62 (R u38 Z2748 38) 62)⟩,⟨⟨(R u38 Z265 38),(R (R Z5274 u60 60) u124 124),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨(R Z1197 u88 88),Z6448,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2115 109),(R (R Z7301 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R (R Z3020 u60 60) u63 63)⟩,⟨⟨Z475,(R (R (R (R Z5651 u60 60) u63 63) u124 124) u127 127),Z475,Z475⟩,⟨Z1380,Z6721,Z1380,Z1380⟩,⟨Z2257,(R (R Z7454 u16 16) u80 80),Z2257,Z2257⟩,Z3536⟩,⟨⟨(R Z591 u16 16),Z6012,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1495 93),Z6834,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2484 u80 80),(R Z7637 u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5058,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z1004 20),(R (R Z6308 u16 16) u80 80),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1832,Z7082,Z1832,Z1832⟩,Z2820⟩,⟨⟨(R u39 Z304 39),Z5439,(R u39 Z304 39),(R u39 Z304 39)⟩,⟨(R u20 Z1214 20),Z6494,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2171,Z7364,Z2171,Z2171⟩,(R u62 Z3278 62)⟩,⟨⟨Z503,(R (R Z5737 u63 63) u127 127),Z503,Z503⟩,⟨Z1406,Z6753,Z1406,Z1406⟩,⟨(R Z2289 u124 124),(R (R Z7477 u16 16) u80 80),(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3619⟩,⟨⟨(R Z617 u80 80),Z6062,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1527 93),Z6870,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2549 113),(R Z7671 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z4744⟩⟩,⟨⟨⟨Z141,(R (R Z5147 u63 63) u127 127),Z141,Z141⟩,⟨Z1111,(R (R Z6348 u16 16) u80 80),Z1111,Z1111⟩,⟨Z1858,Z7138,Z1858,Z1858⟩,Z2858⟩,⟨⟨(R Z350 u103 103),(R (R (R (R Z5507 u60 60) u63 63) u124 124) u127 127),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1307,Z6574,Z1307,Z1307⟩,⟨Z2203,(R (R Z7416 u16 16) u80 80),Z2203,Z2203⟩,Z3327⟩,⟨⟨Z542,(R (R Z5849 u63 63) u127 127),Z542,Z542⟩,⟨(R u20 Z1427 20),(R (R Z6788 u16 16) u80 80),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2323 109),(R Z7503 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3684⟩,⟨⟨(R Z721 u80 80),Z6134,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z6935 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2586 49),Z7718,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z4808⟩⟩,⟨⟨⟨(R Z191 u84 84),Z5228,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1146,(R Z6404 u88 88),Z1146,Z1146⟩,⟨(R (R u39 (R Z1999 u37 37) 39) u40 40),(R Z7227 u88 88),(R (R u39 (R Z1999 u37 37) 39) u40 40),(R (R u39 (R Z1999 u37 37) 39) u40 40)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u104 Z392 104),(R (R Z5580 u63 63) u127 127),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1348,Z6656,Z1348,Z1348⟩,⟨Z2235,(R (R Z7434 u16 16) u80 80),Z2235,Z2235⟩,Z3452⟩,⟨⟨Z562,(R (R Z5972 u16 16) u80 80),Z562,Z562⟩,⟨(R u29 Z1473 29),Z6812,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2412 109),Z7557,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3760⟩,⟨⟨Z927,Z6192,Z927,Z927⟩,⟨(R Z1655 u80 80),(R Z6971 u88 88),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2649 u60 60),Z7776,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z4855⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4886 u60 60) u124 124),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z933 u81 81) u84 84),Z6212,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R u38 Z1723 38),Z6986,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R (R Z2679 u84 84) u124 124),Z7784,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z226 65),Z5237,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1158,Z6414,Z1158,Z1158⟩,⟨(R u104 Z2075 104),Z7239,(R u104 Z2075 104),(R u104 Z2075 104)⟩,Z2946⟩,⟨⟨(R u65 Z434 65),Z5603,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1353,Z6672,Z1353,Z1353⟩,⟨Z2240,(R (R Z7441 u16 16) u80 80),Z2240,Z2240⟩,Z3460⟩,⟨⟨Z568,(R Z5984 u88 88),Z568,Z568⟩,⟨(R u93 Z1484 93),(R Z6819 u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u46 46),(R Z7574 u88 88),(R (R (R Z2457 u16 16) u40 40) u46 46),(R (R (R Z2457 u16 16) u40 40) u46 46)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4999 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z993 20),Z6278,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R (R Z7070 u16 16) u80 80) u88 88),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,Z2764⟩,⟨⟨Z284,(R (R Z5307 u60 60) u124 124),Z284,Z284⟩,⟨Z1203,(R Z6460 u88 88),Z1203,Z1203⟩,⟨Z2136,(R (R Z7306 u16 16) u80 80),Z2136,Z2136⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z489,(R (R Z5690 u60 60) u124 124),Z489,Z489⟩,⟨Z1390,Z6734,Z1390,Z1390⟩,⟨(R Z2268 u60 60),(R (R Z7459 u16 16) u80 80),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3568⟩,⟨⟨Z600,Z6024,Z600,Z600⟩,⟨Z1500,Z6843,Z1500,Z1500⟩,⟨(R u113 Z2508 113),(R Z7646 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5099 u60 60) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z1009 20),(R (R Z6324 u16 16) u80 80),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u104 Z1845 104),Z7101,(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨(R u39 Z320 39),(R (R Z5453 u63 63) u127 127),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u20 Z1219 20),Z6524,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2180,(R (R (R Z7399 u16 16) u80 80) u88 88),Z2180,Z2180⟩,(R (R (R Z3311 u124 124) u126 126) u127 127)⟩,⟨⟨Z509,(R (R Z5747 u60 60) u124 124),Z509,Z509⟩,⟨Z1411,Z6768,Z1411,Z1411⟩,⟨(R (R (R u45 (R Z2312 u37 37) 45) u46 46) u61 61),(R (R Z7485 u16 16) u80 80),(R (R (R u45 (R Z2312 u37 37) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u37 37) 45) u46 46) u61 61)⟩,Z3641⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6080,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1534 93),Z6880,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2554 113),(R Z7677 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R (R Z4765 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z5184 u60 60) u124 124),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1120,Z6360,Z1120,Z1120⟩,⟨(R u104 Z1863 104),Z7181,(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R u104 Z2869 104)⟩,⟨⟨Z356,Z5537,Z356,Z356⟩,⟨Z1327,Z6586,Z1327,Z1327⟩,⟨Z2218,(R (R Z7422 u16 16) u80 80),Z2218,Z2218⟩,Z3352⟩,⟨⟨Z547,(R (R Z5865 u63 63) u127 127),Z547,Z547⟩,⟨Z1451,Z6793,Z1451,Z1451⟩,⟨(R u109 Z2356 109),Z7513,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3721⟩,⟨⟨(R Z747 u16 16),Z6148,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1624,(R (R Z6941 u16 16) u80 80),Z1624,Z1624⟩,⟨(R u113 Z2604 113),Z7738,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z4815⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4898 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z962 u17 17),Z6238,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R (R Z1759 u97 97) u102 102),Z6995,(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨(R u113 Z2713 113),Z7793,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z5255 u60 60) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1186,Z6426,Z1186,Z1186⟩,⟨(R u104 (R (R Z2079 u102 102) u103 103) 104),Z7277,(R u104 (R (R Z2079 u102 102) u103 103) 104),(R u104 (R (R Z2079 u102 102) u103 103) 104)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R u65 Z447 65),(R (R Z5614 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1357,Z6700,Z1357,Z1357⟩,⟨Z2244,(R (R Z7446 u16 16) u80 80),Z2244,Z2244⟩,Z3467⟩,⟨⟨Z575,Z5992,Z575,Z575⟩,⟨(R u93 Z1488 93),(R Z6824 u88 88),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u104 Z2466 104),Z7582,(R u104 Z2466 104),(R u104 Z2466 104)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5014,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z997 20),(R (R Z6294 u16 16) u80 80),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1818,(R (R Z7075 u16 16) u80 80),Z1818,Z1818⟩,(R (R Z2784 u102 102) u126 126)⟩,⟨⟨Z294,Z5420,Z294,Z294⟩,⟨(R u20 Z1207 20),(R Z6472 u88 88),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2152,(R Z7336 u88 88),Z2152,Z2152⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z496,(R (R Z5701 u63 63) u127 127),Z496,Z496⟩,⟨Z1394,Z6738,Z1394,Z1394⟩,⟨Z2273,(R (R Z7470 u16 16) u80 80),Z2273,Z2273⟩,Z3589⟩,⟨⟨Z607,(R (R Z6044 u16 16) u80 80),Z607,Z607⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6850,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7653 u88 88),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5116,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1077 93),(R (R Z6332 u16 16) u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z1850 104),(R Z7111 u88 88),(R u104 Z1850 104),(R u104 Z1850 104)⟩,Z2844⟩,⟨⟨Z332,Z5467,Z332,Z332⟩,⟨(R u29 Z1255 29),Z6546,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2186,(R (R Z7405 u16 16) u80 80),Z2186,Z2186⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z518,(R (R Z5771 u60 60) u124 124),Z518,Z518⟩,⟨(R u20 Z1415 20),(R (R Z6780 u16 16) u80 80),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2316 109),Z7490,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3653⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z6106,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u29 Z1556 29),Z6891,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2558 113),(R Z7684 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z4773⟩⟩,⟨⟨⟨Z176,Z5211,Z176,Z176⟩,⟨Z1138,Z6378,Z1138,Z1138⟩,⟨(R (R (R Z1920 u97 97) u102 102) u103 103),(R (R Z7195 u16 16) u80 80),(R (R (R Z1920 u97 97) u102 102) u103 103),(R (R (R Z1920 u97 97) u102 102) u103 103)⟩,(R u104 Z2878 104)⟩,⟨⟨(R Z376 u40 40),(R (R Z5548 u60 60) u124 124),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1336,Z6596,Z1336,Z1336⟩,⟨Z2223,(R (R (R Z7427 u16 16) u80 80) u88 88),Z2223,Z2223⟩,Z3395⟩,⟨⟨Z554,Z5956,Z554,Z554⟩,⟨(R (R Z1463 u84 84) u124 124),Z6799,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2383 45),Z7522,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3732⟩,⟨⟨(R Z772 u80 80),(R (R Z6174 u16 16) u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1630 u16 16),Z6946,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2614 113),Z7753,(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R (R Z4825 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4910,Z35,Z35⟩,⟨(R (R Z983 u81 81) u84 84),(R Z6248 u88 88),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R (R Z1763 u97 97) u102 102),Z7016,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨Z2731,Z7836,Z2731,Z2731⟩⟩,⟨⟨Z261,(R (R Z5267 u63 63) u127 127),Z261,Z261⟩,⟨Z1193,Z6436,Z1193,Z1193⟩,⟨(R u45 Z2096 45),(R (R Z7296 u16 16) u80 80),(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z460,(R (R Z5644 u60 60) u124 124),Z460,Z460⟩,⟨Z1368,(R (R Z6716 u16 16) u80 80),Z1368,Z1368⟩,⟨Z2251,(R (R Z7450 u16 16) u80 80),Z2251,Z2251⟩,Z3531⟩,⟨⟨Z585,Z6004,Z585,Z585⟩,⟨(R u93 Z1492 93),Z6830,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2473,Z7627,Z2473,Z2473⟩,Z3827⟩⟩,⟨⟨⟨Z88,(R (R Z5048 u60 60) u124 124),Z88,Z88⟩,⟨(R u20 Z1001 20),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1826,(R (R Z7079 u16 16) u80 80),Z1826,Z1826⟩,(R u39 Z2790 39)⟩,⟨⟨(R Z298 u102 102),(R (R Z5430 u63 63) u127 127),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1211,(R Z6484 u88 88),Z1211,Z1211⟩,⟨Z2164,Z7346,Z2164,Z2164⟩,(R u62 (R (R Z3182 u46 46) u61 61) 62)⟩,⟨⟨Z500,Z5733,Z500,Z500⟩,⟨Z1402,Z6744,Z1402,Z1402⟩,⟨Z2281,(R (R Z7474 u16 16) u80 80),Z2281,Z2281⟩,Z3615⟩,⟨⟨(R Z614 u80 80),(R Z6054 u88 88),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1508 29),Z6864,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2525 49),(R Z7659 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5141,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1098,(R (R Z6342 u16 16) u80 80),Z1098,Z1098⟩,⟨(R u104 Z1855 104),Z7128,(R u104 Z1855 104),(R u104 Z1855 104)⟩,Z2851⟩,⟨⟨Z347,(R (R Z5500 u60 60) u124 124),Z347,Z347⟩,⟨(R u93 Z1292 93),Z6560,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2197,(R (R (R Z7411 u16 16) u80 80) u88 88),Z2197,Z2197⟩,Z3323⟩,⟨⟨Z536,(R (R Z5842 u63 63) u127 127),Z536,Z536⟩,⟨(R u20 Z1421 20),(R (R Z6784 u16 16) u80 80),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 Z2320 109),Z7496,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3677⟩,⟨⟨(R Z718 u80 80),Z6120,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1580 93),(R (R Z6932 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2577 49),Z7703,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z4799⟩⟩,⟨⟨⟨(R Z188 u84 84),Z5223,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1143 u88 88),Z6394,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R (R u38 (R Z1948 u37 37) 38) u40 40) u46 46),(R (R Z7200 u16 16) u80 80),(R (R (R u38 (R Z1948 u37 37) 38) u40 40) u46 46),(R (R (R u38 (R Z1948 u37 37) 38) u40 40) u46 46)⟩,(R u49 Z2895 49)⟩,⟨⟨Z380,(R (R Z5574 u60 60) u124 124),Z380,Z380⟩,⟨Z1344,Z6640,Z1344,Z1344⟩,⟨Z2230,(R (R (R Z7431 u16 16) u80 80) u88 88),Z2230,Z2230⟩,Z3430⟩,⟨⟨Z559,Z5964,Z559,Z559⟩,⟨(R u29 Z1469 29),(R Z6806 u88 88),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2395 45),Z7536,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3756⟩,⟨⟨Z883,Z6182,Z883,Z883⟩,⟨Z1645,Z6953,Z1645,Z1645⟩,⟨Z2626,Z7759,Z2626,Z2626⟩,(R (R Z4837 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z4978 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z988 u81 81),Z6260,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1799,Z7026,Z1799,Z1799⟩,(R u62 Z2749 62)⟩,⟨⟨(R u38 Z267 38),(R (R Z5295 u60 60) u124 124),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1198 u88 88),(R Z6450 u88 88),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2116 109),(R (R Z7302 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z3023 u60 60)⟩,⟨⟨Z478,Z5658,Z478,Z478⟩,⟨Z1381,Z6722,Z1381,Z1381⟩,⟨Z2260,(R (R Z7455 u16 16) u80 80),Z2260,Z2260⟩,Z3540⟩,⟨⟨Z593,Z6014,Z593,Z593⟩,⟨(R u93 Z1496 93),Z6838,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2496 49),(R Z7638 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3852⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5059,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 Z1005 20),(R (R Z6310 u16 16) u80 80),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1833,(R Z7083 u88 88),Z1833,Z1833⟩,(R (R Z2834 u103 103) u127 127)⟩,⟨⟨(R u39 Z307 39),(R (R Z5440 u60 60) u124 124),(R u39 Z307 39),(R u39 Z307 39)⟩,⟨Z1215,Z6496,Z1215,Z1215⟩,⟨Z2175,Z7377,Z2175,Z2175⟩,(R u62 Z3279 62)⟩,⟨⟨Z504,(R (R Z5740 u60 60) u124 124),Z504,Z504⟩,⟨Z1407,Z6757,Z1407,Z1407⟩,⟨Z2290,(R (R Z7478 u16 16) u80 80),Z2290,Z2290⟩,Z3620⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6064,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1528 93),Z6871,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2550 113),(R Z7673 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R (R Z4748 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u20 Z149 20),(R (R Z5154 u60 60) u124 124),(R u20 Z149 20),(R u20 Z149 20)⟩,⟨Z1114,Z6350,Z1114,Z1114⟩,⟨Z1859,Z7139,Z1859,Z1859⟩,(R Z2864 u40 40)⟩,⟨⟨(R Z351 u103 103),(R (R Z5520 u63 63) u127 127),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1315,Z6576,Z1315,Z1315⟩,⟨Z2204,(R (R Z7417 u16 16) u80 80),Z2204,Z2204⟩,Z3331⟩,⟨⟨Z543,(R (R (R (R Z5851 u60 60) u63 63) u124 124) u127 127),Z543,Z543⟩,⟨(R u20 Z1430 20),(R (R Z6789 u16 16) u80 80),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2324 109),(R Z7505 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3697⟩,⟨⟨Z722,Z6136,Z722,Z722⟩,⟨(R u93 Z1591 93),(R (R Z6936 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2589 49),Z7723,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z4809⟩⟩,⟨⟨⟨(R Z192 u84 84),Z5231,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1147 u88 88),Z6406,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R u39 (R Z2001 u37 37) 39) u40 40),(R Z7229 u88 88),(R (R u39 (R Z2001 u37 37) 39) u40 40),(R (R u39 (R Z2001 u37 37) 39) u40 40)⟩,(R u113 Z2933 113)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z5581 u60 60) u124 124),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1349,Z6658,Z1349,Z1349⟩,⟨Z2236,(R (R Z7435 u16 16) u80 80),Z2236,Z2236⟩,Z3454⟩,⟨⟨Z563,Z5974,Z563,Z563⟩,⟨(R u29 Z1474 29),Z6813,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2421 109),(R Z7567 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3761⟩,⟨⟨Z929,Z6196,Z929,Z929⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6973 u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R Z2675 u124 124),Z7777,(R Z2675 u124 124),(R Z2675 u124 124)⟩,(R (R Z4856 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4888 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z934 u81 81),Z6224,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1736 u33 33),Z6987,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R (R Z2680 u84 84) u124 124),Z7785,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z5244 u60 60) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1167,Z6416,Z1167,Z1167⟩,⟨(R u104 Z2076 104),Z7241,(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u62 Z2965 62)⟩,⟨⟨(R u65 Z440 65),(R (R Z5605 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1354,Z6676,Z1354,Z1354⟩,⟨Z2241,(R (R Z7442 u16 16) u80 80),Z2241,Z2241⟩,Z3462⟩,⟨⟨Z569,Z5986,Z569,Z569⟩,⟨(R u93 Z1485 93),(R Z6820 u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2458 u16 16) u46 46),(R Z7575 u88 88),(R (R Z2458 u16 16) u46 46),(R (R Z2458 u16 16) u46 46)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5001 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z994 20),Z6280,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z7071 u16 16) u80 80),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,Z2773⟩,⟨⟨Z285,(R (R Z5309 u63 63) u127 127),Z285,Z285⟩,⟨Z1204,(R Z6466 u88 88),Z1204,Z1204⟩,⟨Z2146,Z7313,Z2146,Z2146⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z491,(R (R Z5695 u60 60) u124 124),Z491,Z491⟩,⟨Z1391,Z6735,Z1391,Z1391⟩,⟨Z2269,(R (R Z7460 u16 16) u80 80),Z2269,Z2269⟩,Z3569⟩,⟨⟨Z601,Z6028,Z601,Z601⟩,⟨(R u29 Z1501 29),Z6844,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2511 113),(R Z7647 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5101 u63 63) u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1044 29),(R (R Z6326 u16 16) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1847,Z7103,Z1847,Z1847⟩,Z2840⟩,⟨⟨Z328,Z5460,Z328,Z328⟩,⟨(R u20 Z1220 20),Z6528,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2183,(R (R Z7400 u16 16) u80 80),Z2183,Z2183⟩,(R (R (R Z3312 u124 124) u126 126) u127 127)⟩,⟨⟨Z510,(R (R Z5749 u63 63) u127 127),Z510,Z510⟩,⟨Z1412,Z6772,Z1412,Z1412⟩,⟨(R u109 Z2313 109),(R (R Z7486 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3642⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6082,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1553,(R (R Z6886 u16 16) u80 80),Z1553,Z1553⟩,⟨(R u113 Z2555 113),(R Z7678 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R (R Z4767 u63 63) u127 127)⟩⟩,⟨⟨⟨Z163,(R (R Z5187 u60 60) u124 124),Z163,Z163⟩,⟨Z1121,Z6362,Z1121,Z1121⟩,⟨Z1864,(R (R (R Z7190 u16 16) u80 80) u88 88),Z1864,Z1864⟩,(R u104 Z2872 104)⟩,⟨⟨Z359,Z5538,Z359,Z359⟩,⟨Z1328,Z6588,Z1328,Z1328⟩,⟨Z2219,(R (R (R Z7423 u16 16) u80 80) u88 88),Z2219,Z2219⟩,Z3359⟩,⟨⟨Z548,(R (R (R (R Z5867 u60 60) u63 63) u124 124) u127 127),Z548,Z548⟩,⟨(R Z1460 u84 84),(R Z6794 u88 88),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2359 109),Z7516,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3725⟩,⟨⟨(R Z748 u16 16),Z6156,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1627 u16 16),(R (R Z6943 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2605 113),Z7740,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4900 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z979,Z6242,Z979,Z979⟩,⟨(R (R Z1760 u97 97) u102 102),Z7002,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨(R u113 Z2714 113),Z7818,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z244,(R (R Z5257 u63 63) u127 127),Z244,Z244⟩,⟨Z1187,Z6428,Z1187,Z1187⟩,⟨(R u104 (R (R Z2080 u102 102) u103 103) 104),Z7280,(R u104 (R (R Z2080 u102 102) u103 103) 104),(R u104 (R (R Z2080 u102 102) u103 103) 104)⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨(R u65 Z452 65),(R (R Z5635 u60 60) u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1358,Z6704,Z1358,Z1358⟩,⟨Z2246,(R (R Z7447 u16 16) u80 80),Z2246,Z2246⟩,Z3498⟩,⟨⟨Z579,Z5994,Z579,Z579⟩,⟨(R u93 Z1489 93),(R Z6825 u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2467,Z7585,Z2467,Z2467⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5018 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z998 20),(R (R Z6296 u16 16) u80 80),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1820,(R (R Z7076 u16 16) u80 80),Z1820,Z1820⟩,(R (R Z2785 u102 102) u126 126)⟩,⟨⟨(R Z295 u102 102),Z5426,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u20 Z1208 20),(R Z6476 u88 88),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2156,(R Z7341 u88 88),Z2156,Z2156⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z497,(R (R Z5702 u60 60) u124 124),Z497,Z497⟩,⟨Z1395,Z6739,Z1395,Z1395⟩,⟨Z2275,(R (R Z7471 u16 16) u80 80),Z2275,Z2275⟩,Z3591⟩,⟨⟨Z611,Z6046,Z611,Z611⟩,⟨(R u29 Z1505 29),Z6851,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2522,(R Z7654 u88 88),Z2522,Z2522⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5126 u63 63) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1082 93),(R (R Z6334 u16 16) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 Z1851 104),(R Z7112 u88 88),(R u104 Z1851 104),(R u104 Z1851 104)⟩,Z2845⟩,⟨⟨Z334,(R (R Z5470 u60 60) u124 124),Z334,Z334⟩,⟨(R u93 Z1281 93),Z6548,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2187,(R (R Z7406 u16 16) u80 80),Z2187,Z2187⟩,Z3318⟩,⟨⟨Z519,(R (R Z5780 u60 60) u124 124),Z519,Z519⟩,⟨Z1416,(R (R (R Z6781 u16 16) u80 80) u88 88),Z1416,Z1416⟩,⟨(R u109 Z2317 109),Z7492,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3671⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R (R Z6110 u16 16) u80 80),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u29 Z1564 29),Z6892,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2574,Z7688,Z2574,Z2574⟩,Z4777⟩⟩,⟨⟨⟨Z178,Z5218,Z178,Z178⟩,⟨Z1139,Z6382,Z1139,Z1139⟩,⟨(R u38 Z1943 38),(R (R Z7196 u16 16) u80 80),(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R u104 Z2880 104)⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z5566,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1341,Z6630,Z1341,Z1341⟩,⟨Z2224,(R (R (R Z7428 u16 16) u80 80) u88 88),Z2224,Z2224⟩,Z3397⟩,⟨⟨Z555,Z5958,Z555,Z555⟩,⟨(R (R Z1464 u84 84) u124 124),Z6800,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7532,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3733⟩,⟨⟨(R Z773 u80 80),(R (R Z6176 u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1631 u16 16),(R Z6947 u88 88),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2615 113),Z7754,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4920 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z984 u81 81) u84 84),Z6252,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1765,Z7017,Z1765,Z1765⟩,⟨Z2734,Z7839,Z2734,Z2734⟩⟩,⟨⟨(R u38 Z262 38),Z5270,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R Z1195 u88 88),Z6440,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2107 u33 33),(R (R Z7298 u16 16) u80 80),(R Z2107 u33 33),(R Z2107 u33 33)⟩,Z2999⟩,⟨⟨Z471,(R (R Z5647 u60 60) u124 124),Z471,Z471⟩,⟨Z1369,Z6717,Z1369,Z1369⟩,⟨Z2253,(R (R Z7451 u16 16) u80 80),Z2253,Z2253⟩,Z3533⟩,⟨⟨(R Z588 u16 16),Z6006,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1493 93),Z6832,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u104 Z2475 104),(R Z7633 u88 88),(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5053 u63 63) u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z1002 20),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1827,(R (R Z7080 u16 16) u80 80),Z1827,Z1827⟩,(R u39 Z2797 39)⟩,⟨⟨(R Z299 u102 102),Z5436,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u20 Z1212 20),(R Z6488 u88 88),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2166,Z7351,Z2166,Z2166⟩,(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩,⟨⟨Z501,Z5734,Z501,Z501⟩,⟨Z1404,Z6748,Z1404,Z1404⟩,⟨Z2283,(R (R Z7475 u16 16) u80 80),Z2283,Z2283⟩,Z3616⟩,⟨⟨Z615,(R Z6056 u88 88),Z615,Z615⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6868,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2528 49),(R Z7667 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z4733⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5144,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1107,(R (R Z6344 u16 16) u80 80),Z1107,Z1107⟩,⟨(R u104 Z1856 104),Z7130,(R u104 Z1856 104),(R u104 Z1856 104)⟩,Z2853⟩,⟨⟨(R Z348 u103 103),(R (R Z5503 u60 60) u124 124),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1293 93),Z6564,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2198,(R (R Z7412 u16 16) u80 80),Z2198,Z2198⟩,Z3325⟩,⟨⟨Z539,(R (R Z5844 u60 60) u124 124),Z539,Z539⟩,⟨(R u20 Z1424 20),(R (R Z6786 u16 16) u80 80),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2321 109),Z7498,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3679⟩,⟨⟨(R Z719 u80 80),(R Z6122 u88 88),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1581 93),(R (R Z6933 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2578 49),Z7716,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z4802⟩⟩,⟨⟨⟨Z189,Z5224,Z189,Z189⟩,⟨(R Z1144 u88 88),Z6400,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u39 Z1996 39),(R (R Z7201 u16 16) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u49 Z2901 49)⟩,⟨⟨(R u104 Z383 104),(R (R Z5576 u63 63) u127 127),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1345,Z6644,Z1345,Z1345⟩,⟨Z2231,(R (R (R Z7432 u16 16) u80 80) u88 88),Z2231,Z2231⟩,Z3434⟩,⟨⟨Z560,Z5968,Z560,Z560⟩,⟨(R u29 Z1470 29),Z6807,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z7547,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3758⟩,⟨⟨(R u20 Z894 20),(R Z6186 u88 88),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6954,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2628,Z7760,Z2628,Z2628⟩,(R (R Z4848 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4980,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z990 20),Z6268,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1800,Z7028,Z1800,Z1800⟩,(R u38 Z2750 38)⟩,⟨⟨Z275,(R (R Z5300 u60 60) u124 124),Z275,Z275⟩,⟨(R Z1199 u88 88),(R Z6452 u88 88),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2121 109),(R (R Z7303 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3041⟩,⟨⟨Z483,(R (R Z5660 u60 60) u124 124),Z483,Z483⟩,⟨Z1383,Z6724,Z1383,Z1383⟩,⟨Z2264,(R (R Z7456 u16 16) u80 80),Z2264,Z2264⟩,Z3545⟩,⟨⟨Z594,Z6016,Z594,Z594⟩,⟨(R u93 Z1497 93),Z6839,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z7641 u88 88),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5070 u60 60) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u20 Z1006 20),(R (R Z6312 u16 16) u80 80),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1834,Z7084,Z1834,Z1834⟩,(R Z2836 u103 103)⟩,⟨⟨Z308,(R (R Z5442 u63 63) u127 127),Z308,Z308⟩,⟨Z1216,Z6500,Z1216,Z1216⟩,⟨Z2176,Z7382,Z2176,Z2176⟩,(R u62 Z3280 62)⟩,⟨⟨Z506,(R (R Z5742 u63 63) u127 127),Z506,Z506⟩,⟨Z1408,Z6758,Z1408,Z1408⟩,⟨(R Z2291 u124 124),(R (R Z7481 u16 16) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3632⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6068,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1529 93),Z6873,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2551 113),(R Z7674 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z4751⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z5175 u60 60) u124 124),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1116,(R Z6354 u88 88),Z1116,Z1116⟩,⟨Z1860,Z7152,Z1860,Z1860⟩,(R Z2866 u40 40)⟩,⟨⟨(R Z352 u103 103),Z5526,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1321,Z6578,Z1321,Z1321⟩,⟨Z2209,(R (R Z7418 u16 16) u80 80),Z2209,Z2209⟩,Z3335⟩,⟨⟨Z544,(R (R Z5859 u63 63) u127 127),Z544,Z544⟩,⟨Z1440,(R (R Z6790 u16 16) u80 80),Z1440,Z1440⟩,⟨(R u109 Z2325 109),(R Z7506 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3707⟩,⟨⟨Z724,Z6142,Z724,Z724⟩,⟨(R u93 Z1593 93),(R (R Z6937 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2591 49),Z7734,(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R (R Z4810 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z193 u84 84),(R (R Z5232 u60 60) u124 124),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1148,Z6408,Z1148,Z1148⟩,⟨(R (R u39 Z2002 39) u40 40),(R Z7235 u88 88),(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,(R u113 Z2934 113)⟩,⟨⟨Z406,(R (R (R (R Z5585 u60 60) u63 63) u124 124) u127 127),Z406,Z406⟩,⟨Z1350,Z6660,Z1350,Z1350⟩,⟨Z2237,(R (R Z7437 u16 16) u80 80),Z2237,Z2237⟩,Z3455⟩,⟨⟨Z564,Z5978,Z564,Z564⟩,⟨(R u29 Z1477 29),Z6815,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2435,(R Z7568 u88 88),Z2435,Z2435⟩,Z3762⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z6200,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6975 u88 88),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R (R Z2676 u84 84) u124 124),Z7778,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,(R (R Z4858 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4891 u60 60) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z936,(R (R Z6234 u16 16) u80 80),Z936,Z936⟩,⟨Z1753,Z6992,Z1753,Z1753⟩,⟨(R u49 Z2682 49),Z7786,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z5246 u63 63) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1169,Z6422,Z1169,Z1169⟩,⟨(R u104 (R (R Z2077 u102 102) u103 103) 104),Z7242,(R u104 (R (R Z2077 u102 102) u103 103) 104),(R u104 (R (R Z2077 u102 102) u103 103) 104)⟩,(R Z2970 u60 60)⟩,⟨⟨(R u65 Z441 65),(R (R Z5607 u63 63) u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1355,Z6680,Z1355,Z1355⟩,⟨Z2242,(R (R Z7443 u16 16) u80 80),Z2242,Z2242⟩,Z3463⟩,⟨⟨Z573,Z5988,Z573,Z573⟩,⟨(R u93 Z1486 93),(R Z6822 u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u46 46),(R Z7576 u88 88),(R (R (R Z2459 u16 16) u40 40) u46 46),(R (R (R Z2459 u16 16) u40 40) u46 46)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5005,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z995 20),Z6284,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1815 u97 97),(R (R Z7072 u16 16) u80 80),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R (R Z2781 u102 102) u126 126)⟩,⟨⟨Z287,(R (R (R (R Z5311 u60 60) u63 63) u124 124) u127 127),Z287,Z287⟩,⟨Z1205,(R Z6468 u88 88),Z1205,Z1205⟩,⟨Z2150,(R Z7320 u88 88),Z2150,Z2150⟩,(R Z3049 u124 124)⟩,⟨⟨Z492,(R (R Z5697 u63 63) u127 127),Z492,Z492⟩,⟨Z1392,(R Z6736 u88 88),Z1392,Z1392⟩,⟨Z2270,(R (R Z7468 u16 16) u80 80),Z2270,Z2270⟩,Z3572⟩,⟨⟨Z605,Z6034,Z605,Z605⟩,⟨(R u29 Z1502 29),Z6847,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2512 113),(R Z7648 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5112 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1070 93),(R (R Z6328 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1848,(R Z7108 u88 88),Z1848,Z1848⟩,Z2841⟩,⟨⟨Z329,(R (R Z5461 u60 60) u124 124),Z329,Z329⟩,⟨Z1221,Z6536,Z1221,Z1221⟩,⟨Z2184,(R (R Z7402 u16 16) u80 80),Z2184,Z2184⟩,(R (R (R Z3313 u124 124) u126 126) u127 127)⟩,⟨⟨Z511,(R (R (R (R Z5751 u60 60) u63 63) u124 124) u127 127),Z511,Z511⟩,⟨Z1413,Z6778,Z1413,Z1413⟩,⟨(R u109 Z2314 109),(R (R Z7487 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3644⟩,⟨⟨Z671,Z6084,Z671,Z671⟩,⟨(R u29 Z1554 29),Z6887,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2556 113),(R Z7681 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z4769⟩⟩,⟨⟨⟨Z172,(R (R Z5189 u63 63) u127 127),Z172,Z172⟩,⟨Z1127,Z6366,Z1127,Z1127⟩,⟨Z1868,(R (R Z7191 u16 16) u80 80),Z1868,Z1868⟩,(R u104 Z2874 104)⟩,⟨⟨Z365,(R (R Z5539 u60 60) u124 124),Z365,Z365⟩,⟨Z1330,Z6592,Z1330,Z1330⟩,⟨Z2220,(R (R (R Z7424 u16 16) u80 80) u88 88),Z2220,Z2220⟩,Z3392⟩,⟨⟨Z550,(R (R (R (R Z5870 u60 60) u63 63) u124 124) u127 127),Z550,Z550⟩,⟨(R (R Z1461 u84 84) u124 124),Z6795,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2362 109),Z7517,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3726⟩,⟨⟨Z750,Z6162,Z750,Z750⟩,⟨Z1628,(R (R Z6944 u16 16) u80 80),Z1628,Z1628⟩,⟨(R u113 Z2612 113),Z7748,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z4902 u60 60) u63 63) u124 124) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z980,Z6244,Z980,Z980⟩,⟨(R (R Z1761 u97 97) u102 102),Z7003,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨(R u113 Z2719 113),Z7821,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z247,Z5264,Z247,Z247⟩,⟨Z1191,Z6432,Z1191,Z1191⟩,⟨Z2083,(R (R Z7293 u16 16) u80 80),Z2083,Z2083⟩,(R Z2996 u124 124)⟩,⟨⟨Z455,(R (R Z5640 u60 60) u124 124),Z455,Z455⟩,⟨Z1359,Z6713,Z1359,Z1359⟩,⟨Z2247,(R (R Z7448 u16 16) u80 80),Z2247,Z2247⟩,Z3506⟩,⟨⟨Z580,Z5996,Z580,Z580⟩,⟨(R u93 Z1490 93),(R Z6826 u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u104 Z2469 104),Z7618,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5036,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z999 20),(R (R Z6298 u16 16) u80 80),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1821,(R (R Z7077 u16 16) u80 80),Z1821,Z1821⟩,(R (R Z2786 u102 102) u126 126)⟩,⟨⟨(R Z296 u102 102),Z5427,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1209,(R Z6478 u88 88),Z1209,Z1209⟩,⟨(R Z2157 u46 46),(R Z7342 u88 88),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u62 Z3169 62)⟩,⟨⟨Z498,(R (R (R (R Z5706 u60 60) u63 63) u124 124) u127 127),Z498,Z498⟩,⟨Z1396,Z6741,Z1396,Z1396⟩,⟨Z2277,(R (R Z7472 u16 16) u80 80),Z2277,Z2277⟩,Z3613⟩,⟨⟨(R Z612 u80 80),Z6048,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1506 29),Z6855,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2523 49),(R Z7655 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5135 u60 60) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1083 93),(R (R Z6336 u16 16) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1852,Z7122,Z1852,Z1852⟩,Z2847⟩,⟨⟨Z340,(R (R Z5491 u60 60) u124 124),Z340,Z340⟩,⟨(R u93 Z1286 93),Z6552,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2188,(R (R Z7409 u16 16) u80 80),Z2188,Z2188⟩,Z3319⟩,⟨⟨Z522,(R (R (R (R Z5787 u60 60) u63 63) u124 124) u127 127),Z522,Z522⟩,⟨(R u20 Z1418 20),(R (R Z6782 u16 16) u80 80),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2318 109),Z7494,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3672⟩,⟨⟨Z714,(R (R Z6112 u16 16) u80 80),Z714,Z714⟩,⟨(R u29 Z1565 29),Z6894,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2575,Z7698,Z2575,Z2575⟩,(R (R Z4781 u60 60) u124 124)⟩⟩,⟨⟨⟨Z182,(R (R Z5219 u60 60) u124 124),Z182,Z182⟩,⟨Z1140,Z6384,Z1140,Z1140⟩,⟨(R (R (R u38 (R Z1945 u37 37) 38) u40 40) u46 46),(R (R Z7197 u16 16) u80 80),(R (R (R u38 (R Z1945 u37 37) 38) u40 40) u46 46),(R (R (R u38 (R Z1945 u37 37) 38) u40 40) u46 46)⟩,(R u104 Z2883 104)⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R (R Z5569 u60 60) u124 124),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1342,Z6632,Z1342,Z1342⟩,⟨Z2225,(R (R (R Z7429 u16 16) u80 80) u88 88),Z2225,Z2225⟩,Z3399⟩,⟨⟨Z556,Z5960,Z556,Z556⟩,⟨(R (R Z1465 u84 84) u124 124),Z6801,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2386 45),Z7533,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3735⟩,⟨⟨(R Z774 u80 80),Z6178,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1632 u16 16),Z6950,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2616 113),Z7755,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4952,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z985 u81 81) u84 84),Z6256,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R u39 Z1770 39),Z7022,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u62 (R u38 Z2742 38) 62),Z7845,(R u62 (R u38 Z2742 38) 62),(R u62 (R u38 Z2742 38) 62)⟩⟩,⟨⟨(R u38 Z263 38),Z5271,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R Z1196 u88 88),Z6444,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2110 109),(R (R Z7300 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3019⟩,⟨⟨Z472,(R (R Z5649 u63 63) u127 127),Z472,Z472⟩,⟨Z1370,(R Z6719 u88 88),Z1370,Z1370⟩,⟨Z2255,(R (R Z7452 u16 16) u80 80),Z2255,Z2255⟩,Z3534⟩,⟨⟨(R Z590 u16 16),Z6008,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1494 93),Z6833,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u104 Z2478 104),(R Z7636 u88 88),(R u104 Z2478 104),(R u104 Z2478 104)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R (R Z5055 u60 60) u63 63) u124 124) u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z1003 20),(R (R Z6306 u16 16) u80 80),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1828,(R (R Z7081 u16 16) u80 80),Z1828,Z1828⟩,Z2817⟩,⟨⟨Z300,Z5437,Z300,Z300⟩,⟨(R u20 Z1213 20),(R Z6492 u88 88),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2170,Z7352,Z2170,Z2170⟩,Z3264⟩,⟨⟨Z502,(R (R Z5735 u60 60) u124 124),Z502,Z502⟩,⟨Z1405,(R (R Z6749 u16 16) u80 80),Z1405,Z1405⟩,⟨Z2286,(R (R Z7476 u16 16) u80 80),Z2286,Z2286⟩,Z3618⟩,⟨⟨(R Z616 u80 80),Z6058,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6869,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2530 49),(R Z7668 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z4738⟩⟩,⟨⟨⟨Z139,(R (R Z5145 u60 60) u124 124),Z139,Z139⟩,⟨Z1108,(R (R Z6346 u16 16) u80 80),Z1108,Z1108⟩,⟨(R u104 Z1857 104),Z7131,(R u104 Z1857 104),(R u104 Z1857 104)⟩,Z2855⟩,⟨⟨(R Z349 u103 103),(R (R Z5505 u63 63) u127 127),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R Z1304 u81 81),Z6568,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2199,(R (R Z7414 u16 16) u80 80),Z2199,Z2199⟩,Z3326⟩,⟨⟨Z541,(R (R Z5847 u60 60) u124 124),Z541,Z541⟩,⟨Z1425,(R (R Z6787 u16 16) u80 80),Z1425,Z1425⟩,⟨(R u109 Z2322 109),(R Z7501 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3680⟩,⟨⟨(R Z720 u80 80),(R Z6124 u88 88),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1582 93),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2579 49),Z7717,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z4806⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5225,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1145 u88 88),(R Z6402 u88 88),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R u39 (R Z1998 u37 37) 39) u40 40),Z7224,(R (R u39 (R Z1998 u37 37) 39) u40 40),(R (R u39 (R Z1998 u37 37) 39) u40 40)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u104 Z386 104),(R (R Z5578 u60 60) u124 124),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1347,Z6648,Z1347,Z1347⟩,⟨Z2232,(R (R (R Z7433 u16 16) u80 80) u88 88),Z2232,Z2232⟩,Z3451⟩,⟨⟨Z561,(R (R Z5970 u16 16) u80 80),Z561,Z561⟩,⟨(R u29 Z1471 29),Z6811,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2409 109),Z7552,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3759⟩,⟨⟨Z926,(R Z6188 u88 88),Z926,Z926⟩,⟨(R Z1654 u88 88),(R Z6959 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u20 Z2647 20),Z7765,(R u20 Z2647 20),(R u20 Z2647 20)⟩,Z4852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z4988 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z991 20),Z6270,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1811,(R (R Z7038 u16 16) u80 80),Z1811,Z1811⟩,(R u62 (R u38 Z2751 38) 62)⟩,⟨⟨Z276,(R (R Z5302 u63 63) u127 127),Z276,Z276⟩,⟨Z1200,(R Z6456 u88 88),Z1200,Z1200⟩,⟨(R u109 Z2122 109),(R (R Z7304 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3045⟩,⟨⟨Z486,Z5666,Z486,Z486⟩,⟨Z1388,Z6725,Z1388,Z1388⟩,⟨(R Z2266 u60 60),(R (R Z7457 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3563⟩,⟨⟨Z595,Z6020,Z595,Z595⟩,⟨(R u93 Z1498 93),Z6841,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2506 113),(R Z7643 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5072 u63 63) u127 127),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z1007 20),(R (R Z6316 u16 16) u80 80),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1838,Z7089,Z1838,Z1838⟩,(R (R Z2837 u103 103) u127 127)⟩,⟨⟨(R u39 Z309 39),Z5443,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1217,Z6508,Z1217,Z1217⟩,⟨Z2177,Z7386,Z2177,Z2177⟩,Z3284⟩,⟨⟨Z507,(R (R Z5744 u60 60) u124 124),Z507,Z507⟩,⟨Z1409,Z6763,Z1409,Z1409⟩,⟨(R Z2292 u124 124),(R (R Z7482 u16 16) u80 80),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3633⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6076,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1531 93),Z6874,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2552 113),(R Z7675 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z4755⟩⟩,⟨⟨⟨Z159,(R (R Z5180 u60 60) u124 124),Z159,Z159⟩,⟨Z1118,(R Z6356 u88 88),Z1118,Z1118⟩,⟨(R u104 Z1861 104),(R (R Z7173 u16 16) u80 80),(R u104 Z1861 104),(R u104 Z1861 104)⟩,Z2867⟩,⟨⟨Z353,(R (R Z5531 u63 63) u127 127),Z353,Z353⟩,⟨Z1322,Z6580,Z1322,Z1322⟩,⟨Z2211,(R (R Z7419 u16 16) u80 80),Z2211,Z2211⟩,Z3337⟩,⟨⟨Z545,(R (R (R (R Z5861 u60 60) u63 63) u124 124) u127 127),Z545,Z545⟩,⟨Z1442,(R (R Z6791 u16 16) u80 80),Z1442,Z1442⟩,⟨(R u109 Z2326 109),(R Z7507 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3710⟩,⟨⟨(R Z745 u16 16),Z6144,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1604 u127 127),(R (R Z6939 u16 16) u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2602 113),Z7735,(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R (R Z4812 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5234 u63 63) u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1154,Z6410,Z1154,Z1154⟩,⟨(R u104 Z2073 104),(R Z7237 u88 88),(R u104 Z2073 104),(R u104 Z2073 104)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u1 Z408 1),(R (R Z5597 u63 63) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1351,Z6664,Z1351,Z1351⟩,⟨Z2238,(R (R Z7438 u16 16) u80 80),Z2238,Z2238⟩,Z3456⟩,⟨⟨Z565,Z5980,Z565,Z565⟩,⟨(R u29 Z1480 29),Z6817,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨Z2441,(R Z7571 u88 88),Z2441,Z2441⟩,Z3763⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z6208,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6976 u88 88),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R Z2677 u84 84),Z7782,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z4861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27098 ok27098)
