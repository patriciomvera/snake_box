import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s22035 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138549069316126) (lf 57349) (lf 57349)) (node (lf 8560118005452542083208) (lf 1359910) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 7584096273) (lf 1711436585663037532)) (node (node (lf 9597722763) (lf 7896071254737473241142) (lf 9597722763) (lf 9597722763)) (node (lf 99517816152213) (lf 127556503011396) (lf 99517816152213) (lf 99517816152213)) (lf 123709622493385) (lf 3473729)) (node (node (lf 5704687637) (lf 81372987424776) (lf 5704687637) (lf 5704687637)) (lf 1564851) (lf 16443580645) (lf 85771570872336)) (node (node (lf 104464276177038) (lf 8781325797102559870990) (lf 104464276177038) (lf 104464276177038)) (lf 12027736550504451858438) (lf 139104396091565) (lf 105563585773596))) (node (node (node (lf 9463472261) (lf 131952670539816) (lf 9463472261) (lf 9463472261)) (node (lf 95119232770189) (lf 130854232637496) (lf 95119232770189) (lf 95119232770189)) (lf 102762974726248130400632852) (lf 16913400000)) (node (node (lf 9731940485) (lf 138550679928886) (lf 9731940485) (lf 9731940485)) (node (lf 9002857885867424645268) (lf 134156257230956) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 8389402717) (lf 3293521)) (node (node (lf 2080563207) (lf 108860778528776) (lf 2080563207) (lf 2080563207)) (lf 12953559213) (lf 7986798631) (lf 7822230214356251344912)) (node (node (lf 810742502202318980) (lf 82473304375316) (lf 810742502202318980) (lf 810742502202318980)) (lf 7047028807) (lf 1080995317913796782) (lf 138548935098396))) (node (node (node (lf 2617434119) (lf 123156845821996) (lf 2617434119) (lf 2617434119)) (node (lf 11142328850567594852390) (lf 91270471270436) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 65426915254343) (lf 3408153)) (node (node (lf 96217938927759) (lf 1638472) (lf 96217938927759) (lf 96217938927759)) (node (lf 100617327796375) (lf 9076689904751377694788) (lf 100617327796375) (lf 100617327796375)) (lf 6510338135) (lf 3309929)) (node (node (lf 963870386419851398) (lf 107761266884616) (lf 963870386419851398) (lf 963870386419851398)) (lf 4228243487) (lf 108807456308923179341512744) (lf 138548129792016)) (node (node (lf 100617059360903) (lf 8707691946493453205524) (lf 100617059360903) (lf 100617059360903)) (lf 128106595147973) (lf 16577880275) (lf 7084369466302363254814))) (node (node (node (lf 4899086345) (lf 105565196386356) (lf 4899086345) (lf 4899086345)) (node (lf 3691421747) (lf 108862791794726) (lf 3691421747) (lf 3691421747)) (lf 9076798002144061571270) (lf 3211559)) (node (node (lf 79724123619464) (lf 117661971955796) (lf 79724123619464) (lf 79724123619464)) (lf 4362543145) (lf 1925349) (lf 3219847)) (node (node (lf 1279055281468375052) (lf 8707754990291166740488) (lf 1279055281468375052) (lf 1279055281468375052)) (lf 175926223011896) (lf 16040943819) (lf 7822194192156302082076)) (node (node (lf 57728185999397) (lf 101165136543766) (lf 57728185999397) (lf 57728185999397)) (lf 1663115) (lf 1135041812513849524) (lf 8265042151815214858270)))) (node (node (node (node (lf 1204357) (lf 98967321215016) (lf 1204357) (lf 1204357)) (node (lf 3154485291) (lf 1507384) (lf 3154485291) (lf 3154485291)) (lf 1513271053890682896) (lf 16980549869)) (node (node (lf 13624270987) (lf 7896107283534492270646) (lf 13624270987) (lf 13624270987)) (node (lf 103916265447573) (lf 118760544075846) (lf 103916265447573) (lf 103916265447573)) (lf 123159866671304) (lf 3178821)) (node (node (lf 117110136283283) (lf 82472499068936) (lf 117110136283283) (lf 117110136283283)) (lf 1548349) (lf 15906676933) (lf 6715326490739862650896)) (node (node (lf 999903581552427150) (lf 127552879132686) (lf 999903581552427150) (lf 999903581552427150)) (lf 127008023044231) (lf 15906676909) (lf 9298059818845317169180))) (node (node (node (lf 10000375941) (lf 98967589650476) (lf 10000375941) (lf 10000375941)) (node (lf 130304812884133) (lf 129755526299716) (lf 130304812884133) (lf 130304812884133)) (lf 121510599237781) (lf 138554573062336)) (node (node (lf 95118293049477) (lf 117660629778496) (lf 95118293049477) (lf 95118293049477)) (node (lf 65424633159703) (lf 9002893914660080746552) (lf 65424633159703) (lf 65424633159703)) (lf 8389369885) (lf 3490135)) (node (node (lf 47832447049751) (lf 130851011411976) (lf 47832447049751) (lf 47832447049751)) (lf 12685058205) (lf 15638257863) (lf 105562780467216)) (node (node (lf 1026919682631049348) (lf 101165002326036) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 57729259986953) (lf 1974385) (lf 7084324430306089467934))) (node (node (node (lf 10134560903) (lf 105564793733166) (lf 10134560903) (lf 10134560903)) (node (lf 131403384971407) (lf 101166076067876) (lf 131403384971407) (lf 131403384971407)) (lf 103366625961301253300994070) (lf 3391773)) (node (node (lf 711647915559436422) (lf 138551887888456) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 9076653869361651925142) (lf 8560262136579375169606) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6376054815) (lf 3309933)) (node (node (lf 3825393673) (lf 129751499767816) (lf 3825393673) (lf 3825393673)) (lf 12953575599) (lf 132506789388489) (lf 7084261378811794538524)) (node (node (lf 1035927981531660455) (lf 1228822) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 128106595147913) (lf 68727329415253) (lf 8855256897381701435422))) (node (node (node (lf 92918464454791) (lf 117659824472116) (lf 92918464454791) (lf 92918464454791)) (node (lf 12148170899) (lf 130853024677926) (lf 12148170899) (lf 12148170899)) (lf 9076798002144061472918) (lf 3359023)) (node (node (lf 1543675923) (lf 123159664394326) (lf 1543675923) (lf 1543675923)) (lf 106115288703145) (lf 1990891) (lf 3441021)) (node (node (lf 103364630315148) (lf 9076770936559321677832) (lf 103364630315148) (lf 103364630315148)) (lf 1459212463588810756) (lf 68726792478765) (lf 6715425576528734748700)) (node (node (lf 92919941079177) (lf 135249997512726) (lf 92919941079177) (lf 92919941079177)) (lf 15906611397) (lf 7986798679) (lf 117658348077086)))) (node (node (node (node (lf 80273610948740) (lf 109962437656616) (lf 80273610948740) (lf 80273610948740)) (node (lf 11745452171) (lf 1900648) (lf 11745452171) (lf 11745452171)) (lf 16309199059) (lf 210014640521278)) (node (node (lf 9887652990688889487364) (lf 117659958689846) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915996881045) (lf 134153707094086) (lf 103915996881045) (lf 103915996881045)) (lf 1810643) (lf 3162439)) (node (node (lf 117110136283269) (lf 7969669054559328321544) (lf 117110136283269) (lf 117110136283269)) (lf 8389140541) (lf 15369543845) (lf 92368640737296)) (node (node (lf 55528894341157) (lf 107761669537806) (lf 55528894341157) (lf 55528894341157)) (lf 1035945575462789254) (lf 7584210991) (lf 138548935098396))) (node (node (node (lf 13221666949) (lf 9298023798844391161900) (lf 13221666949) (lf 13221666949)) (node (lf 1062944631225090188) (lf 129755660517446) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 134704470204565) (lf 3449251)) (node (node (lf 6346382602072256233604) (lf 7896161332227578953792) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101717107957927) (lf 9076770962947600744504) (lf 101717107957927) (lf 101717107957927)) (lf 15101304989) (lf 3440993)) (node (node (lf 100615985488007) (lf 7969732104954111623176) (lf 100615985488007) (lf 100615985488007)) (lf 16980091037) (lf 16040911015) (lf 116557896908816)) (node (node (lf 10847144912192706764806) (lf 134150351650836) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 57730333745221) (lf 132507192107241) (lf 8855220868584682405918))) (node (node (node (lf 11208351879) (lf 1425454) (lf 11208351879) (lf 11208351879)) (node (lf 131404458745999) (lf 130852890460196) (lf 131404458745999) (lf 131404458745999)) (lf 122610110881943) (lf 3359007)) (node (node (lf 783713206178758790) (lf 138552693194836) (lf 783713206178758790) (lf 783713206178758790)) (lf 1515577) (lf 14967038111) (lf 3482023)) (node (node (lf 5972860937) (lf 7969822176946659196936) (lf 5972860937) (lf 5972860937)) (lf 12819226783) (lf 1080992019110461640) (lf 7895918118056491204636)) (node (node (lf 1384489) (lf 118757322850326) (lf 1384489) (lf 1384489)) (lf 128107668906121) (lf 139104664576181) (lf 7822284265248361283614))) (node (node (node (lf 110510650499205) (lf 116560312827956) (lf 110510650499205) (lf 110510650499205)) (node (lf 16308920467) (lf 8560181054193896308774) (lf 16308920467) (lf 16308920467)) (lf 5973401685) (lf 3408183)) (node (node (lf 12013723795) (lf 138554572243056) (lf 12013723795) (lf 12013723795)) (lf 105565532897448) (lf 7047258181) (lf 3359103)) (node (node (lf 990895282651824268) (lf 78074720927756) (lf 990895282651824268) (lf 990895282651824268)) (lf 15369576645) (lf 132507057873069) (lf 9297969746852769595420)) (node (node (lf 128104447402121) (lf 9076626829067826954262) (lf 128104447402121) (lf 128104447402121)) (lf 120959836651660) (lf 135805189939383) (lf 7896161313535881281566)))) (node (node (node (node (lf 2483134469) (lf 8855392010868080934952) (lf 2483134469) (lf 2483134469)) (node (lf 59926403964941) (lf 107764488110136) (lf 59926403964941) (lf 59926403964941)) (lf 16309182611) (lf 16980517057)) (node (node (lf 10537246859) (lf 116560447045686) (lf 10537246859) (lf 10537246859)) (node (lf 9002857885867424759972) (lf 129757942218856) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1728715) (lf 3342663)) (node (node (lf 954862087049461892) (lf 91268592222216) (lf 954862087049461892) (lf 954862087049461892)) (lf 4094009373) (lf 7986864231) (lf 9297933711458680799248)) (node (node (lf 95119098552453) (lf 7969885230639977381902) (lf 95119098552453) (lf 95119098552453)) (lf 48933166964805) (lf 132507192090799) (lf 8855401011470265925660))) (node (node (node (lf 2617319431) (lf 1409068) (lf 2617319431) (lf 2617319431)) (node (lf 1433647) (lf 130856380121176) (lf 1433647) (lf 1433647)) (lf 9002984002601856041108) (lf 3211529)) (node (node (lf 87420906365067) (lf 117660629778496) (lf 87420906365067) (lf 87420906365067)) (node (lf 105015777091735) (lf 8781713129760258621496) (lf 105015777091735) (lf 105015777091735)) (lf 2072797) (lf 3195235)) (node (node (lf 819742003734659206) (lf 6789149491433807593480) (lf 819742003734659206) (lf 819742003734659206)) (lf 4362592287) (lf 9076870068535266164902) (lf 116557896908816)) (node (node (lf 127005338443943) (lf 127553281785876) (lf 127005338443943) (lf 127005338443943)) (lf 5973286921) (lf 132507124990184) (lf 7822230222052832739358))) (node (node (node (lf 13356032135) (lf 9297978767246163886132) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664260750) (lf 9002839860469435924516) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 118211661586583) (lf 3490079)) (node (node (lf 1140957193) (lf 1835104) (lf 1140957193) (lf 1140957193)) (lf 3825655849) (lf 15101305049) (lf 3277175)) (node (node (lf 10330573028832359645192) (lf 8560172030501967134728) (lf 10330573028832359645192) (lf 10330573028832359645192)) (lf 1441187619047702584) (lf 7449976939) (lf 6641584557038233780252)) (node (node (lf 31338833174537) (lf 90170020102166) (lf 31338833174537) (lf 31338833174537)) (lf 8560262138234951729288) (lf 139104664330421) (lf 9298023791147809767454))) (node (node (node (lf 900799099506311300) (lf 9298167918430513791028) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 93089501971846011145191444) (lf 127555697705016) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 6510288969) (lf 3391803)) (node (node (lf 1220629) (lf 78074452492296) (lf 1220629) (lf 1220629)) (lf 1414164371881738282) (lf 7315693605) (lf 3473791)) (node (node (lf 1288081174635470862) (lf 127552744914956) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 15369674949) (lf 139104396091621) (lf 7896026204447548293148)) (node (node (lf 128105521160329) (lf 1343524) (lf 128105521160329) (lf 128105521160329)) (lf 129757137633420) (lf 1112522164304265398) (lf 8855401012569777553438))))) (node (node (node (node (node (lf 1161938600137375748) (lf 94569274638376) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1044936279962468488) (lf 101166210285606) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 184725470445640) (lf 1711436585662906428)) (node (node (lf 11476770955) (lf 105565330604086) (lf 11476770955) (lf 11476770955)) (node (lf 134702322573477) (lf 129755526299716) (lf 134702322573477) (lf 134702322573477)) (lf 123159866687700) (lf 3506497)) (node (node (lf 46732801187861) (lf 6789068426640514777096) (lf 46732801187861) (lf 46732801187861)) (lf 1564843) (lf 15638241477) (lf 7822122127965194256400)) (node (node (lf 122056462221454) (lf 9076473702282449567758) (lf 122056462221454) (lf 122056462221454)) (lf 127008023060679) (lf 16175177901) (lf 9298023790048298139676))) (node (node (node (lf 10000343173) (lf 9298239969427482083368) (lf 10000343173) (lf 10000343173)) (node (lf 130303739125925) (lf 108864805060676) (lf 130303739125925) (lf 130303739125925)) (lf 119311307530437) (lf 16913268928)) (node (node (lf 95118293082253) (lf 109964048269376) (lf 95118293082253) (lf 95118293082253)) (node (lf 1499191) (lf 135255903092846) (lf 1499191) (lf 1499191)) (lf 6510321693) (lf 3391829)) (node (node (lf 3691241495) (lf 118756383326216) (lf 3691241495) (lf 3691241495)) (lf 12953559197) (lf 6912794663) (lf 98965710602256)) (node (node (lf 1026919682631073957) (lf 6789077440436839301140) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 4899528713) (lf 131957436268718) (lf 92369580261406))) (node (node (node (lf 4764917767) (lf 131952938975276) (lf 4764917767) (lf 4764917767)) (node (lf 11142328850567594852366) (lf 6789149506826970382372) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 48934106488855) (lf 3424537)) (node (node (lf 96217938911371) (lf 138551887888456) (lf 96217938911371) (lf 96217938911371)) (node (lf 135801968320663) (lf 8560262135479863541828) (lf 135801968320663) (lf 135801968320663)) (lf 794719) (lf 3342697)) (node (node (lf 1543675913) (lf 108860778528776) (lf 1543675913) (lf 1543675913)) (lf 516143) (lf 132506789404873) (lf 6198817663272125448220)) (node (node (lf 127005875364007) (lf 9003074038853966594068) (lf 127005875364007) (lf 127005875364007)) (lf 110514274869385) (lf 16577880243) (lf 7379517371482252951582))) (node (node (node (lf 40134926016521) (lf 109963242962996) (lf 40134926016521) (lf 40134926016521)) (node (lf 7717953587) (lf 118758396592166) (lf 7717953587) (lf 7717953587)) (lf 8191327264458147414166) (lf 3309863)) (node (node (lf 9731948684) (lf 9298122900026426048596) (lf 9731948684) (lf 9731948684)) (lf 106115288719541) (lf 1990885) (lf 3375485)) (node (node (lf 1279072875734867988) (lf 8560262102494514708488) (lf 1279072875734867988) (lf 1279072875734867988)) (lf 12953575609) (lf 16040943787) (lf 94568469331996)) (node (node (lf 57727112224777) (lf 118757322850326) (lf 57727112224777) (lf 57727112224777)) (lf 15906463941) (lf 1103514964915290292) (lf 109961766567966)))) (node (node (node (node (lf 1138823) (lf 100066832859176) (lf 1138823) (lf 1138823)) (node (lf 11745468587) (lf 1605700) (lf 11745468587) (lf 11745468587)) (lf 1513271053890682896) (lf 16980484285)) (node (node (lf 909820592747806859) (lf 8265042165009354391606) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 101716973625493) (lf 127556637229126) (lf 101716973625493) (lf 101716973625493)) (lf 761939) (lf 3195205)) (node (node (lf 99516339626117) (lf 6051207670890045292552) (lf 99516339626117) (lf 99516339626117)) (lf 4362575925) (lf 15906676901) (lf 86871082516496)) (node (node (lf 1351717) (lf 90169483231246) (lf 1351717) (lf 1351717)) (lf 126458200129735) (lf 16980484269) (lf 116558702215196))) (node (node (node (lf 11074117765) (lf 7084369473998944649260) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 134153572876356) (lf 130303739076749) (lf 130303739076749)) (lf 134704738771141) (lf 3162371)) (node (node (lf 10537246853) (lf 131954281152576) (lf 10537246853) (lf 10537246853)) (node (lf 93696104730989123407855638) (lf 7969885253729721565240) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15101305045) (lf 3318163)) (node (node (lf 100615985488019) (lf 6125057697579801018376) (lf 100615985488019) (lf 100615985488019)) (lf 16980091061) (lf 15638257831) (lf 105562780467216)) (node (node (lf 1368103) (lf 108861583835156) (lf 1368103) (lf 1368103)) (lf 5973286981) (lf 7584211053) (lf 94568603549726))) (node (node (node (lf 11208302727) (lf 109962840309806) (lf 11208302727) (lf 11208302727)) (node (lf 105015105872015) (lf 118758262374436) (lf 105015105872015) (lf 105015105872015)) (lf 103367511432038939215151126) (lf 3440925)) (node (node (lf 783705509597364358) (lf 117661971955796) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9076626847213796245654) (lf 8781623065464292442182) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 778271) (lf 3162479)) (node (node (lf 5972877321) (lf 130851011411976) (lf 5972877321) (lf 5972877321)) (lf 12953575583) (lf 132506789388457) (lf 7379409283991684235292)) (node (node (lf 1035923583082487942) (lf 101165136543766) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 128107668906181) (lf 68727329169461) (lf 100066161770526))) (node (node (node (lf 110510650499207) (lf 131953475846196) (lf 110510650499207) (lf 110510650499207)) (node (lf 16308936883) (lf 134151559610406) (lf 16308936883) (lf 16308936883)) (lf 9076798001593970114710) (lf 3457327)) (node (node (lf 10134659219) (lf 131955757547606) (lf 10134659219) (lf 10134659219)) (lf 864792845495992488) (lf 133056612319460) (lf 3473789)) (node (node (lf 120956816359564) (lf 8707908112678497615880) (lf 120956816359564) (lf 120956816359564)) (lf 1459221259681832964) (lf 68727060930605) (lf 7084360458003596869660)) (node (node (lf 128104447402149) (lf 7305739397988488773654) (lf 128104447402149) (lf 128104447402149)) (lf 14832672909) (lf 7986667575) (lf 131951999451166)))) (node (node (node (node (lf 2483101701) (lf 131952670539816) (lf 2483101701) (lf 2483101701)) (node (lf 15772016811) (lf 1933420) (lf 15772016811) (lf 15772016811)) (lf 14295916691) (lf 210014103650366)) (node (node (lf 86321394720907) (lf 131953610063926) (lf 86321394720907) (lf 86321394720907)) (node (lf 134702859460757) (lf 127557845188696) (lf 134702859460757) (lf 134702859460757)) (lf 1810635) (lf 3211591)) (node (node (lf 810733704834072708) (lf 8707538817509052563464) (lf 810733704834072708) (lf 810733704834072708)) (lf 4094074925) (lf 9003074085041038983332) (lf 8855193839290336739344)) (node (node (lf 10773348927599102173188) (lf 108861181181966) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 126458200121478) (lf 7449960495) (lf 8855392004271011168284))) (node (node (node (lf 13221798021) (lf 109962706092076) (lf 13221798021) (lf 13221798021)) (node (lf 1062952877763674252) (lf 135253218738246) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 9003002018649834406084) (lf 3514795)) (node (node (lf 1171471) (lf 116561118134336) (lf 1171471) (lf 1171471)) (node (lf 101717107957911) (lf 8707908139066776682552) (lf 101717107957911) (lf 101717107957911)) (lf 1810645) (lf 3490145)) (node (node (lf 118208171532423) (lf 8560027915313891016712) (lf 118208171532423) (lf 118208171532423)) (lf 1564735) (lf 16577781959) (lf 131951059927056)) (node (node (lf 10847144912193109417990) (lf 8707601874500905631764) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 48933166948361) (lf 16175194349) (lf 95668115193886))) (node (node (node (lf 13355835527) (lf 138550143057966) (lf 13355835527) (lf 13355835527)) (node (lf 855780147877691534) (lf 134151425392676) (lf 855780147877691534) (lf 855780147877691534)) (lf 135804250415303) (lf 3408159)) (node (node (lf 1187857) (lf 131955757547606) (lf 1187857) (lf 1187857)) (lf 35737953558581) (lf 1843297) (lf 3277173)) (node (node (lf 5973155861) (lf 8560117987306438590472) (lf 5973155861) (lf 5973155861)) (lf 864796144030826654) (lf 1080992019110461608) (lf 8855148809891132719132)) (node (node (lf 31338833174565) (lf 127553416003606) (lf 31338833174565) (lf 31338833174565)) (lf 1044953874296258756) (lf 134706483601589) (lf 7896071241543333707806))) (node (node (node (lf 110512261111941) (lf 9298113875234985246772) (lf 110512261111941) (lf 110512261111941)) (node (lf 1089971177462849682) (lf 8707908129171172032550) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 6510288983) (lf 3424567)) (node (node (lf 14161207443) (lf 76974940848136) (lf 14161207443) (lf 14161207443)) (lf 105565532881064) (lf 7047258149) (lf 3383707)) (node (node (lf 1288063580368977934) (lf 1146892) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 13490495621) (lf 16980484331) (lf 7084369465202851627036)) (node (node (lf 101716168319113) (lf 9076870023447705403414) (lf 101716168319113) (lf 101716168319113)) (lf 129755929673868) (lf 135805928259798) (lf 8855392005370522796062)))) (node (node (node (node (lf 4630618117) (lf 116559507521576) (lf 4630618117) (lf 4630618117)) (node (lf 59926403915789) (lf 108863999754296) (lf 59926403915789) (lf 59926403915789)) (lf 1089988771796639890) (lf 16980385985)) (node (node (lf 11610988683) (lf 8855401025763917086774) (lf 11610988683) (lf 11610988683)) (node (lf 9002857885867424759956) (lf 130857453863016) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 122060556353738) (lf 3178833)) (node (node (lf 954862087519248516) (lf 1114120) (lf 954862087519248516) (lf 954862087519248516)) (lf 8389107757) (lf 7449927751) (lf 95667175669776)) (node (node (lf 99517413499013) (lf 8781541969884674048014) (lf 99517413499013) (lf 99517413499013)) (lf 57729259987013) (lf 132507192058031) (lf 117658213859356))) (node (node (node (lf 4764803079) (lf 138550008840236) (lf 4764803079) (lf 4764803079)) (node (lf 61026049810447) (lf 129757942218856) (lf 61026049810447) (lf 61026049810447)) (lf 9003002017000365523092) (lf 3326217)) (node (node (lf 96216999387275) (lf 131954281152576) (lf 96216999387275) (lf 96216999387275)) (node (lf 101717107859607) (lf 7969885260326791331908) (lf 101717107859607) (lf 101717107859607)) (lf 1810589) (lf 3260771)) (node (node (lf 963857191810515078) (lf 8560036922513145774088) (lf 963857191810515078) (lf 963857191810515078)) (lf 532543) (lf 1908841) (lf 117657408552976)) (node (node (lf 100616656707719) (lf 130851816718356) (lf 100616656707719) (lf 100616656707719)) (lf 7047028745) (lf 7986913395) (lf 8855247890182446678046))) (node (node (node (lf 1122313) (lf 105565196386356) (lf 1122313) (lf 1122313)) (node (lf 1071961176664227982) (lf 8707908128071660404772) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 135804653068487) (lf 3195173)) (node (node (lf 79724190736521) (lf 1966192) (lf 79724190736521) (lf 79724190736521)) (lf 35737953542185) (lf 123709958095064) (lf 3342711)) (node (node (lf 1261056277933637640) (lf 8707745983091911983112) (lf 1261056277933637640) (lf 1261056277933637640)) (lf 1441187619047702584) (lf 16040960235) (lf 7822176177757792567324)) (node (node (lf 57728185999399) (lf 6789140491931134230550) (lf 57728185999399) (lf 57728185999399)) (lf 1044953874296258696) (lf 134705544077493) (lf 109961766567966))) (node (node (node (lf 900812293645844612) (lf 131953475846196) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 101716973740197) (lf 129754720993336) (lf 101716973740197) (lf 101716973740197)) (lf 123709622509781) (lf 3350935)) (node (node (lf 1946329107) (lf 8707502788712033533960) (lf 1946329107) (lf 1946329107)) (lf 1564861) (lf 7852564549) (lf 3506559)) (node (node (lf 10551960982613777367054) (lf 9002839847275296391180) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 14295801989) (lf 16175177957) (lf 100066027552796)) (node (node (lf 828755251310133384) (lf 101166076067876) (lf 828755251310133384) (lf 828755251310133384)) (lf 7584096329) (lf 135805122822326) (lf 117658348077086))))) (node (node (node (node (node (lf 1106053) (lf 95668786282536) (lf 1106053) (lf 1106053)) (node (lf 1044936279962452104) (lf 107763280150566) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 184724396507152) (lf 1711436585126035516)) (node (node (lf 13624254603) (lf 9298023804341949300790) (lf 13624254603) (lf 13624254603)) (node (lf 134702322573461) (lf 130855037943876) (lf 134702322573461) (lf 134702322573461)) (lf 119311374647496) (lf 3522881)) (node (node (lf 99516339626131) (lf 7969660047360073564168) (lf 99516339626131) (lf 99516339626131)) (lf 1466539) (lf 15638241445) (lf 85771570872336)) (node (node (lf 122058542669974) (lf 1163278) (lf 122058542669974) (lf 122058542669974)) (lf 118210990497927) (lf 16980484325) (lf 109961632350236))) (node (node (node (lf 11074084997) (lf 138549740404776) (lf 11074084997) (lf 11074084997)) (node (lf 130303739125901) (lf 118760409858116) (lf 130303739125901) (lf 130303739125901)) (lf 119311307530389) (lf 138554573062336)) (node (node (lf 10537279629) (lf 109964048269376) (lf 10537279629) (lf 10537279629)) (node (lf 65424633258023) (lf 7305793459875714990136) (lf 65424633258023) (lf 65424633258023)) (lf 8389369941) (lf 3424597)) (node (node (lf 5838725143) (lf 127552476479496) (lf 5838725143) (lf 5838725143)) (lf 16980123837) (lf 16040927463) (lf 100065222246416)) (node (node (lf 1026915284316102788) (lf 7969669061156398088212) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 57730333745223) (lf 131957436235950) (lf 92369580261406))) (node (node (node (lf 4765048839) (lf 138550008840236) (lf 4765048839) (lf 4765048839)) (node (lf 96218744414351) (lf 8560036937906308562980) (lf 96218744414351) (lf 96218744414351)) (lf 65426915254295) (lf 3490073)) (node (node (lf 96217938911367) (lf 117661166649416) (lf 96217938911367) (lf 96217938911367)) (node (lf 7010591510958326464662) (lf 8781623064364780814404) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6510338079) (lf 3178861)) (node (node (lf 3825393685) (lf 118756383326216) (lf 3825393685) (lf 3825393685)) (lf 516127) (lf 132506789404841) (lf 6641539521041959993372)) (node (node (lf 127005338427527) (lf 90170020102166) (lf 127005338427527) (lf 127005338427527)) (lf 128107668906183) (lf 1108019665060905138) (lf 100066161770526))) (node (node (node (lf 4899282953) (lf 109963242962996) (lf 4899282953) (lf 4899282953)) (node (lf 11289920813158069854226) (lf 127554489745446) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 9076798002144061571222) (lf 3326247)) (node (node (lf 9731948680) (lf 131955623329876) (lf 9731948680) (lf 9731948680)) (lf 101717107974313) (lf 1925351) (lf 3391869)) (node (node (lf 1279072875734867980) (lf 8707836055084459556872) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 12953559225) (lf 1071986469458493610) (lf 9297933718055750565916)) (node (node (lf 57728185999369) (lf 127553416003606) (lf 57728185999369) (lf 57728185999369)) (lf 13624713357) (lf 1135041811574325428) (lf 9298059819944828796958)))) (node (node (node (node (lf 1204359) (lf 105564391079976) (lf 1204359) (lf 1204359)) (node (lf 11611234443) (lf 1622086) (lf 11611234443) (lf 11611234443)) (lf 5839167571) (lf 1139544861982818492)) (node (node (lf 1155085) (lf 109963377180726) (lf 1155085) (lf 1155085)) (node (lf 134702591025317) (lf 129755660517446) (lf 134702591025317) (lf 134702591025317)) (lf 778323) (lf 3227973)) (node (node (lf 117108525670533) (lf 82472499068936) (lf 117108525670533) (lf 117108525670533)) (lf 4362575917) (lf 16443547845) (lf 86871082516496)) (node (node (lf 29140078370853) (lf 91268994875406) (lf 29140078370853) (lf 29140078370853)) (lf 117661167575174) (lf 9298240007368016167084) (lf 131951865233436))) (node (node (node (lf 13221601413) (lf 100067101294636) (lf 13221601413) (lf 13221601413)) (node (lf 846771849111306380) (lf 118760544075846) (lf 846771849111306380) (lf 846771849111306380)) (lf 119311307415701) (lf 3293443)) (node (node (lf 11610988677) (lf 1572928) (lf 11610988677) (lf 11610988677)) (node (lf 93696104703966975552176150) (lf 8560181064089500958776) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1843421) (lf 3375457)) (node (node (lf 118208171532435) (lf 90169080578056) (lf 118208171532435) (lf 118208171532435)) (lf 12684992669) (lf 16577847527) (lf 109960827043856)) (node (node (lf 30239724216359) (lf 118757188632596) (lf 30239724216359) (lf 30239724216359)) (lf 7047028805) (lf 7584211049) (lf 95668115193886))) (node (node (node (lf 13355786375) (lf 117659421818926) (lf 13355786375) (lf 13355786375)) (node (lf 131404458746023) (lf 127554355527716) (lf 131404458746023) (lf 131404458746023)) (lf 119311441748167) (lf 3490077)) (node (node (lf 783713206245908618) (lf 131955623329876) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 9076653869361651826838) (lf 9076843028238220197958) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15101321431) (lf 3211631)) (node (node (lf 5973155863) (lf 134149546344456) (lf 5973155863) (lf 5973155863)) (lf 12819292335) (lf 128108474212521) (lf 86871887822876)) (node (node (lf 1035927981128999046) (lf 107762206408726) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 119310502109321) (lf 13724904574675183108148) (lf 9297978755151535980574))) (node (node (node (lf 110512261111943) (lf 1474612) (lf 110512261111943) (lf 110512261111943)) (node (lf 12282388627) (lf 135251071254566) (lf 12282388627) (lf 12282388627)) (lf 1777753) (lf 3277107)) (node (node (lf 12013707411) (lf 138552827412566) (lf 12013707411) (lf 12013707411)) (lf 105565532897460) (lf 1876069) (lf 3506557)) (node (node (lf 120958896808084) (lf 8781713103371979554824) (lf 120958896808084) (lf 120958896808084)) (lf 1459221260487139332) (lf 13429788193594314408036) (lf 98966515908636)) (node (node (lf 101716168335497) (lf 7969822184643240591382) (lf 101716168335497) (lf 101716168335497)) (lf 15906414733) (lf 13798700558169410289718) (lf 1294366)))) (node (node (node (node (lf 4630585349) (lf 1376296) (lf 4630585349) (lf 4630585349)) (node (lf 1053937981860438154) (lf 1949806) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 16309215443) (lf 1720439936224313406)) (node (node (lf 95117487743115) (lf 1490998) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702322458773) (lf 130856380121176) (lf 134702322458773) (lf 134702322458773)) (lf 1827027) (lf 3227975)) (node (node (lf 954848892909928580) (lf 9076473698983914684424) (lf 954848892909928580) (lf 954848892909928580)) (lf 4094074909) (lf 1892455) (lf 92368640737296)) (node (node (lf 10773348927599370608644) (lf 127552879132686) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 1646665) (lf 7449927727) (lf 116558702215196))) (node (node (node (lf 7231862348606289805445) (lf 116559775957036) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8707709974640019669132) (lf 127557845188696) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 8117540287063797563540) (lf 3547567)) (node (node (lf 25840603766799) (lf 9298113881832055013440) (lf 25840603766799) (lf 25840603766799)) (node (lf 135802102669491) (lf 8781695115361749106744) (lf 135802102669491) (lf 135802102669491)) (lf 16980353237) (lf 3514795)) (node (node (lf 118209782210711) (lf 8707601867903835865096) (lf 118209782210711) (lf 118209782210711)) (lf 4362592311) (lf 16577781927) (lf 1179664)) (node (node (lf 100617059377319) (lf 107762072190996) (lf 100617059377319) (lf 100617059377319)) (lf 57729259970569) (lf 16175194345) (lf 7084360459103108497438))) (node (node (node (lf 11208417415) (lf 131953073193006) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664260774) (lf 7969822192339821985828) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 119311441649815) (lf 3440927)) (node (node (lf 1140973581) (lf 1753174) (lf 1140973581) (lf 1140973581)) (lf 3825655861) (lf 1585320401457348696) (lf 3211639)) (node (node (lf 5973155849) (lf 7305793433487435923464) (lf 5973155849) (lf 5973155849)) (lf 1581121) (lf 1080992019110232232) (lf 86871887822876)) (node (node (lf 22542605918217) (lf 130851950936086) (lf 22542605918217) (lf 22542605918217)) (lf 972888033719779464) (lf 139104664461525) (lf 8855301933377975222302))) (node (node (node (lf 110512261177481) (lf 117659824472116) (lf 110512261177481) (lf 110512261177481)) (node (lf 1482805) (lf 107764488110136) (lf 1482805) (lf 1482805)) (lf 5973401673) (lf 3506487)) (node (node (lf 14161436819) (lf 8707493781512778776584) (lf 14161436819) (lf 14161436819)) (lf 516157) (lf 7852630117) (lf 3408255)) (node (node (lf 1288081172555022350) (lf 101164465455116) (lf 1288081172555022350) (lf 1288081172555022350)) (lf 125908377215173) (lf 139104127639725) (lf 7379517370382741323804)) (node (node (lf 128105521160357) (lf 9076897045045469675542) (lf 128105521160357) (lf 128105521160357)) (lf 129757137682572) (lf 135805928259766) (lf 116558836432926)))) (node (node (node (node (lf 2483200005) (lf 117659019165736) (lf 2483200005) (lf 2483200005)) (node (lf 11068532865973856059428) (lf 118759604551736) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 1744981) (lf 16175079617)) (node (node (lf 86321394720901) (lf 117659958689846) (lf 86321394720901) (lf 86321394720901)) (node (lf 9002839869819446395028) (lf 134155988795496) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1810525) (lf 3211601)) (node (node (lf 1237015) (lf 101164197019656) (lf 1237015) (lf 1237015)) (lf 8389107741) (lf 7449927719) (lf 8855220860888101011472)) (node (node (lf 125906229502117) (lf 9076689875064563744782) (lf 125906229502117) (lf 125906229502117)) (lf 40136939708425) (lf 131957436268774) (lf 123155772080156))) (node (node (node (lf 1543626759) (lf 116559775957036) (lf 1543626759) (lf 1543626759)) (node (lf 61026049777679) (lf 134155988795496) (lf 61026049777679) (lf 61026049777679)) (lf 9003002018649834291348) (lf 3178765)) (node (node (lf 87420906365063) (lf 138551351017536) (lf 87420906365063) (lf 87420906365063)) (node (lf 135802102669479) (lf 8560181070686570725444) (lf 135802102669479) (lf 135802102669479)) (lf 16980353181) (lf 3309923)) (node (node (lf 963870386419851410) (lf 8707610875103090622472) (lf 963870386419851410) (lf 963870386419851410)) (lf 4228309023) (lf 62129453998121) (lf 123154966773776)) (node (node (lf 127005875314855) (lf 134150351650836) (lf 127005875314855) (lf 127005875314855)) (lf 57730333745161) (lf 16577896691) (lf 98966650126366))) (node (node (node (lf 2751537159) (lf 7822284277342989189172) (lf 2751537159) (lf 2751537159)) (node (lf 8781505959233624260750) (lf 101166210285606) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 122609976533143) (lf 3309861)) (node (node (lf 79724123619464) (lf 138554572243056) (lf 79724123619464) (lf 79724123619464)) (lf 4362543157) (lf 1594336947366314084) (lf 3449251)) (node (node (lf 1261056277933621256) (lf 7969885227341442498568) (lf 1261056277933621256) (lf 1261056277933621256)) (lf 175926223028284) (lf 15906726091) (lf 8855193845887406506012)) (node (node (lf 57727112241161) (lf 7969732112650693017622) (lf 57727112241161) (lf 57727112241161)) (lf 1044953874296242312) (lf 1135041812513980628) (lf 7822320294045380313118))) (node (node (node (lf 900812294115631238) (lf 138550545711156) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 101716973740181) (lf 130854232637496) (lf 101716973740181) (lf 101716973740181)) (lf 119311441764553) (lf 3375425)) (node (node (lf 3557007381) (lf 5534689829625983565832) (lf 3557007381) (lf 3557007381)) (lf 1548467) (lf 6778560549) (lf 3539327)) (node (node (lf 105014031999119) (lf 7305586271203111387150) (lf 105014031999119) (lf 105014031999119)) (lf 1026937276696404100) (lf 132507057823917) (lf 9297978754052024352796)) (node (node (lf 1044936279962468516) (lf 118758262374436) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 6510157841) (lf 1112522164304265398) (lf 9298122870339612098590))))) (node (node (node (node (node (lf 1138821) (lf 7822230227550390878248) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 127554489745446) (lf 1400875) (lf 1400875)) (lf 184725470248976) (lf 14020088509751603462204)) (node (node (lf 11476787339) (lf 109963377180726) (lf 11476787339) (lf 11476787339)) (node (lf 103916265447589) (lf 135253084520516) (lf 103916265447589) (lf 103916265447589)) (lf 123159866687688) (lf 3547567)) (node (node (lf 117108525670547) (lf 9002677715489687502856) (lf 117108525670547) (lf 117108525670547)) (lf 104466222563498) (lf 16443613413) (lf 9297861653864642740240)) (node (node (lf 122058542669966) (lf 118756785979406) (lf 122058542669966) (lf 122058542669966)) (lf 127007083520135) (lf 139104127590573) (lf 109961632350236))) (node (node (node (lf 13221568645) (lf 8264952087519248678956) (lf 13221568645) (lf 13221568645)) (node (lf 103915460010125) (lf 127556503011396) (lf 103915460010125) (lf 103915460010125)) (lf 117112149942421) (lf 16107962560)) (node (node (lf 11611021453) (lf 116561118134336) (lf 11611021453) (lf 11611021453)) (node (lf 65424633258007) (lf 8560172056890246201400) (lf 65424633258007) (lf 65424633258007)) (lf 6241820701) (lf 3424599)) (node (node (lf 5838921751) (lf 129751499767816) (lf 5838921751) (lf 5838921751)) (lf 12685058221) (lf 16577798375) (lf 100065222246416)) (node (node (lf 1026919682362613892) (lf 1212436) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 48933166964745) (lf 131407344877742) (lf 9297915704756752678942))) (node (node (node (lf 9597689991) (lf 7084369475098456277038) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971431) (lf 8707610890496253411364) (lf 131403384971431) (lf 131403384971431)) (lf 65426780905495) (lf 3375389)) (node (node (lf 6420178585566483398790) (lf 123158724870216) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9076653869361651925158) (lf 9076843027138708570180) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 778327) (lf 3195245)) (node (node (lf 5972877333) (lf 127552476479496) (lf 5972877333) (lf 5972877333)) (lf 12953575607) (lf 128108608430249) (lf 6715326497336932417564)) (node (node (lf 819750800968704134) (lf 91269531746326) (lf 819750800968704134) (lf 819750800968704134)) (lf 119310502125705) (lf 2007157) (lf 7896026205547059920926))) (node (node (node (lf 79791760605864921497911300) (lf 116560312827956) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12282405043) (lf 129753513033766) (lf 12282405043) (lf 12282405043)) (lf 9076770979996205891734) (lf 3457325)) (node (node (lf 9731932296) (lf 138552693194836) (lf 9731932296) (lf 9731932296)) (lf 106115288719529) (lf 1990887) (lf 3416479)) (node (node (lf 10478164998020038557708) (lf 8781623031379431981064) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 106115624304824) (lf 1941613) (lf 95667980976156)) (node (node (lf 101716168335525) (lf 129752439291926) (lf 101716168335525) (lf 101716168335525)) (lf 15906463885) (lf 2023543) (lf 116558836432926)))) (node (node (node (node (lf 1204363) (lf 109962437656616) (lf 1204363) (lf 1204363)) (node (lf 15772000427) (lf 1769560) (lf 15772000427) (lf 15772000427)) (lf 14430150867) (lf 210014640652350)) (node (node (lf 24740957921293) (lf 116560447045686) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702591025301) (lf 130855172161606) (lf 134702591025301) (lf 134702591025301)) (lf 1827037) (lf 3293509)) (node (node (lf 117110136348821) (lf 6789077433839769534472) (lf 117110136348821) (lf 117110136348821)) (lf 4362575901) (lf 16443547813) (lf 6715371526736136437776)) (node (node (lf 29140078338053) (lf 101164599672846) (lf 29140078338053) (lf 29140078338053)) (lf 126457260597382) (lf 1957999) (lf 1277980))) (node (node (node (lf 11074183301) (lf 105564659515436) (lf 11074183301) (lf 11074183301)) (node (lf 1062952877763674276) (lf 127556637229126) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 134704738771093) (lf 3416479)) (node (node (lf 11611119757) (lf 138551351017536) (lf 11611119757) (lf 11611119757)) (node (lf 93696104730989123407757334) (lf 9076689898154307928120) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16980386013) (lf 3408225)) (node (node (lf 118209782145171) (lf 6789140484234552836104) (lf 118209782145171) (lf 118209782145171)) (lf 16980091053) (lf 16040911047) (lf 109960827043856)) (node (node (lf 10847144912193109426215) (lf 127553281785876) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 4899512329) (lf 7584194665) (lf 7895990176750040891422))) (node (node (node (lf 10134610055) (lf 131953073193006) (lf 10134610055) (lf 10134610055)) (node (lf 131403384938639) (lf 129753378816036) (lf 131403384938639) (lf 131403384938639)) (lf 119311441748119) (lf 3522845)) (node (node (lf 783713206245908614) (lf 1736788) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 9076653868811560468630) (lf 8781695132953935151192) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101321375) (lf 3285391)) (node (node (lf 3825377289) (lf 135249057988616) (lf 3825377289) (lf 3825377289)) (lf 12819292319) (lf 132506789159081) (lf 7822131141761518780444)) (node (node (lf 1035927981531652230) (lf 108861718052886) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 128106595131529) (lf 139104664576213) (lf 105563719991326))) (node (node (node (lf 92918464454789) (lf 138550545711156) (lf 92918464454789) (lf 92918464454789)) (node (lf 16308953267) (lf 8560118003799113007142) (lf 16308953267) (lf 16308953267)) (lf 53332287348821) (lf 3424565)) (node (node (lf 14161191059) (lf 131956428636256) (lf 14161191059) (lf 14161191059)) (lf 101717040857256) (lf 7315726437) (lf 3539325)) (node (node (lf 120958896808076) (lf 9003074032256896827400) (lf 120958896808076) (lf 120958896808076)) (lf 14295834821) (lf 16175177963) (lf 98966515908636)) (node (node (lf 128105521160359) (lf 9002839852772854530070) (lf 128105521160359) (lf 128105521160359)) (lf 129757137682628) (lf 135805995245751) (lf 138549069316126)))) (node (node (node (node (lf 1409392645) (lf 138549740404776) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 2015350) (lf 1417261) (lf 1417261)) (lf 14430134419) (lf 16980517089)) (node (node (lf 9731940491) (lf 138550679928886) (lf 9731940491) (lf 9731940491)) (node (lf 6936804533563976614036) (lf 135254426697816) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1827019) (lf 3293511)) (node (node (lf 954862087519248530) (lf 90169080578056) (lf 954862087519248530) (lf 954862087519248530)) (lf 8389107765) (lf 7047274567) (lf 94567664025616)) (node (node (lf 99517413531813) (lf 130851414065166) (lf 99517413531813) (lf 99517413531813)) (lf 4899528773) (lf 13503521126143666995246) (lf 9298113862040845713436))) (node (node (node (lf 1006706695) (lf 131952938975276) (lf 1006706695) (lf 1006706695)) (node (lf 1062952877763625100) (lf 129756868477016) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 9003002018649834406036) (lf 3178761)) (node (node (lf 25840603750411) (lf 8855401031261475225664) (lf 25840603750411) (lf 25840603750411)) (node (lf 105015777091751) (lf 9003056044246666379320) (lf 105015777091751) (lf 105015777091751)) (lf 14832803997) (lf 3539297)) (node (node (lf 118209782145159) (lf 91268592222216) (lf 118209782145159) (lf 118209782145159)) (lf 4362592303) (lf 15503777959) (lf 138548129792016)) (node (node (lf 96218610196615) (lf 108861583835156) (lf 96218610196615) (lf 96218610196615)) (lf 7047159881) (lf 16175177961) (lf 98966650126366))) (node (node (node (lf 13355901063) (lf 100067638165556) (lf 13355901063) (lf 13355901063)) (node (lf 1071952929991475342) (lf 8560118002699601379364) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 135804116164807) (lf 3473695)) (node (node (lf 1140973577) (lf 138552827412566) (lf 1140973577) (lf 1140973577)) (lf 4362543159) (lf 15101321433) (lf 3252619)) (node (node (lf 1261056277933637652) (lf 7969876220142187741192) (lf 1261056277933637652) (lf 1261056277933637652)) (lf 1441187619047702584) (lf 1080992018976014504) (lf 9297870667660967264284)) (node (node (lf 57727112241189) (lf 135249997512726) (lf 57727112241189) (lf 57727112241189)) (lf 1044945627757707400) (lf 139104664461493) (lf 105563719991326))) (node (node (node (lf 756683911430455428) (lf 9298122882434240004148) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 64325255864357) (lf 108863999754296) (lf 64325255864357) (lf 64325255864357)) (lf 6510288981) (lf 3359035)) (node (node (lf 945853788350218387) (lf 78074452492296) (lf 945853788350218387) (lf 945853788350218387)) (lf 516147) (lf 7315693637) (lf 3441023)) (node (node (lf 1288081174635470870) (lf 129751768203276) (lf 1288081174635470870) (lf 1288081174635470870)) (lf 117111478853765) (lf 15906726061) (lf 100066027552796)) (node (node (lf 128104447385737) (lf 91270471270436) (lf 128104447385737) (lf 128104447385737)) (lf 1062970471896088716) (lf 135805928128694) (lf 9298113863140357341214)))) (node (node (node (node (lf 4630814725) (lf 123156577386536) (lf 4630814725) (lf 4630814725)) (node (lf 11068532865973856059404) (lf 127555697705016) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 64327403610133) (lf 16913400032)) (node (node (lf 95117487743109) (lf 131953610063926) (lf 95117487743109) (lf 95117487743109)) (node (lf 9002857884217955877012) (lf 130857722298476) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 6510321749) (lf 3244369)) (node (node (lf 2080563219) (lf 107761266884616) (lf 2080563219) (lf 2080563219)) (lf 12953559221) (lf 7986798663) (lf 95667175669776)) (node (node (lf 125906229436549) (lf 9076770939857856561166) (lf 125906229436549) (lf 125906229436549)) (lf 5973286983) (lf 1080995317913796782) (lf 131951865233436))) (node (node (node (lf 4764852231) (lf 9298113870836938735660) (lf 4764852231) (lf 4764852231)) (node (lf 11142112669538808283150) (lf 135255768875116) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 1761367) (lf 3375385)) (node (node (lf 96216999387271) (lf 131954818023496) (lf 96216999387271) (lf 96216999387271)) (node (lf 135802102669463) (lf 8707755023276515573828) (lf 135802102669463) (lf 135802102669463)) (lf 1826911) (lf 3211625)) (node (node (lf 963870385950048390) (lf 101164197019656) (lf 963870385950048390) (lf 963870385950048390)) (lf 516151) (lf 13282160193960349040712) (lf 131951059927056)) (node (node (lf 127004935774343) (lf 7969822183543728963604) (lf 127004935774343) (lf 127004935774343)) (lf 119310502125765) (lf 16443662515) (lf 9297969747952281223198))) (node (node (node (lf 2751602697) (lf 7896071253637961613364) (lf 2751602697) (lf 2751602697)) (node (lf 1466419) (lf 107763280150566) (lf 1466419) (lf 1466419)) (lf 135804653068439) (lf 3162407)) (node (node (lf 79724123619464) (lf 2064508) (lf 79724123619464) (lf 79724123619464)) (lf 3825639465) (lf 1892581) (lf 3187075)) (node (node (lf 1286173) (lf 8560181037701221892104) (lf 1286173) (lf 1286173)) (lf 175926223028280) (lf 15906726059) (lf 92369446043676)) (node (node (lf 31338833158153) (lf 91269531746326) (lf 31338833158153) (lf 31338833158153)) (lf 1925323) (lf 1135041812513980596) (lf 7896107270340352737310))) (node (node (node (lf 900812294115631236) (lf 7822284278442500816950) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 134702591025331) (lf 135252279214136) (lf 134702591025331) (lf 134702591025331)) (lf 123709622509769) (lf 3408193)) (node (node (lf 5704491029) (lf 81372987424776) (lf 5704491029) (lf 5704491029)) (lf 1548459) (lf 15906709733) (lf 6641530507245635469328)) (node (node (lf 122606218043535) (lf 7969669057857863204878) (lf 122606218043535) (lf 122606218043535)) (lf 1468229558448218118) (lf 16980517101) (lf 7822284264148849655836)) (node (node (lf 1044928033423917192) (lf 127554355527716) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 7583899665) (lf 2072701) (lf 131951999451166))))))
set_option maxRecDepth 524288 in
private def p22035 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7b40258bb50a62091c1268c4a8c77012c0f6863a8ccb19ec3324b9581d62e5400880a5097631361f083f498970734624c2b1060d311e29685f2988b009c1e68c04988701dc00380ca96c70b0c5b14c41857a0bc2375c4bb0dd505062998140987f1abc351c6e70d4530f658a835696a701645a94c3b86560c1a61cc5370d8530de15d8b48983b021424d46c380a60e4a31dc5351839116e31d86c30a81115e22d8456986b109424d46e1896610da363c6e10d8d3056011807a8de7140c2168c148cef1bcc33b82f8983f14a460f4c338b7a17ca618c52907920e3a36dc5ed0db6199221ec02300ed10e621c8491087930be25b816a985b149c2a94c2b860a094a614c2ff04a5309e1a382c505fa0d9a144c28904fa0c1a612c2b3060d3046608869698470fac1f2849a983f140c60f445788ae126a610c6090c411b6e33d86da8d731b8435c84dc8dcb182437285dc983f0f042a84c1d857a073260dc5b10a4a168260cc6490ca51a8610983068d171a8434541b18a420aa40d84c158062305260bc52303612e1e2958b86982b0f2c1be4c13800a1434215837c8d272d2c3494c118d56198a607c49707dd167e274859e889f1144227849a981b163427485dc88d3182c183446788ce12542344b6580b22d92605c40f08c930262de850d09d5301e286842b174d3016024807a859b14cc026839085970b2c18082cc9807002400281389803001409d4bff83f20f4403e42a180a60e3a14ec2a105fa0a725fec61117f72b9c0bb4bf989562fde26684da969301645a4414188a60e2a09ec141001a04f216dc2db17dd2fd65fa8bf713fe077c50f4bf783c607944fd4bf5924a24740f0891697e700ac0d04bf1867213145c64bef85c221825f6cbed135a28740a289d097db2fb44d4814d13412fb60a981471395044e075811295fb172c3ca45e58956120426d45e18bca138c2f046eb801e026457e46d18dd6199e368866697d714440d44be98ab6167a5f3c08101612f962de850d0bbd2f8e2d385b897c30bec5efc4cf030d2f761a78351039d2f6e1a682c497b303ac09d4bd789be13842cf4af995f2090a361c67b0d852f562848b3a97a716f45954bd181d604622fdc10f053517de2fb84e70bf52c3e587849a979b041c5e64bcf86922d62155c2ab0dee19ce36e8672979b12dc0b64bcb899e136a5e4c4110b892f1e04080c8978b09f40894bc3841a004231bc03b0c6d2f065718112977f0d241b34bbd8a460dfa369c6cf0da52eee1338306977300c408a4a71807200ec5384bb781e6113c20d4bb583da14c45d9c04b03952ec60f9822c975f108c5d346a18dc218e234dc6ab0d411a465d0869a8c6f0dfc03386910dbe18da5d6c00d001e03225d5c20b04a52ea620087108d4b1b743524ba7879a2e96013837c974714942a946e5890218a2317c6e50c5e1abc26a4ba18dbe1a425cfc9f91422075c5004b9d809201e25cdc5250aa12e6629884ea972f13c41d6836a972b03ac08a4b8d971a13525c9c4b306de0fc25c8c33d024605da5bdc33716f52e3e2ea85cf09d52e361ae811b8d661ad43414117889618c432a407f822e002408d407d80fe001403e4b8b801e003426880c897131bc435646438dba190a5c3c2bb03de07325c2c52b03992e0e2808552970312cc1fa4b7f84ce0b1a5bec03102312dee188835c96f3003c09d4b7781d604fa5bac03300212dce207849a96e3082c11646cb8dbe1b2a347c6ab0d1d196e370865a96df14a41c74b6d81da0c1a354c08901911946354865096d714bc29b825496bf2d7c3284b698b1e09625b3c55b0b392d9629b838e96c714d40e64b6181d604e25afc6f30d592d76086810700212d6e27485de96b3082c12c4b57896610d25aac53307252d4e29b839296a314dc0e74b4f881e10ea5a6c4ad07e12d2e370868a969314dc0e64b478c921aba354c6f30dc51a9e35a86a88c6318c43534b4589762d0e191816e8cbb1a3c355865c96830c8458f4ad989762b6259fc4bd167d1afe34586e10d7d2cfe198816e967b2cc459dc55b0b192ce6296859c966f082c12a4b358a4e15422abc5010bbe139c2a845558aaa137c2ab4b3389ce13a42ce4b3189be13842ce4b2f86be1bb2596c08d0ace2c7a595c52d0be92ca602f891a964f0d143e14b0786322c1a592c6f10dc52c8e190836684bb0b3c182825c964302ac0b74b1f841608ca58ec3e109352c6e17f825496330cbc2c5860c962f013c0644b158cfe1926373864886b32bfc1ac4b13832e0c9c1164b11818a061a587c0f303092c36206844a961703e42e38436961315ac10f4b07895215ac3024b0584ce2c0e1058327060d2c06254816295ff2bcc33f4afd82de05ac1948118835b06b45004afb8952180a32fc50d06f9169636f865e8b47168c27285a4819f02d44c240cd819a002c06746858dfa0d6431ac6350d092be630986f90cd71b4433546698de619a257bc0eb00212bd6207843695e71b9c3724af1808e0322577c17915db19f4575c6f30ca12ba60bc8ae78df6196635a86588de31bcc3784ae5811a08ca571c2e915c30c7c1b34adf864e08ba56ec35d15b71bc4379867c95b302bc196816e8c9b13143f64633866e0d86187835d011e1a0c0b2835f8c66193217ac36105ea0d7a56bc4a3061e058a56ac4c5067205da569c3df07dd2b4616b833506bd) (ReplayFast.packedGroup 6 0xda634583689b4b14ac6d24b5b96b6163231bc51b0c6d36960f785529b4707ac2a944f1969613c222dc03b08b536862d9852d16cd367e2978b669733156c5cc4d9d833608b26cdc36b0d16019a6ccc4c51ad1365e29581ca9b2b0ce41ad4d9380ea07fa0bac12502e9364629b80591949363e2b7857b09d5363625b80890935362e2518d009b132cfc0148a469b0f04b409980109b0b15fc25c840f08fa0dbc6b8843315a62e3a6c1c46708d6103c2444d818ba2175c2754d7f869e134409a81849afb139c26f85e29af70f741ea8529072535e6251808e9aef0d3c09881809aeb128c0478b4709a935ce0b8865f07e535c62a1838307a535be286865f06fa35b605581709ad7126424b84649ad305e45afcb5f09a9023e18c808f02c9359e0da82569acb10b41f84d5b80d2039252dc40d08e21082523c4bd1ab5087e186821e84b724d452d81dd148d095e12d830304ad087e104821e9ac706d41654d61869a06d46afcc5304a935760528b3e9ab70cc40b64adb95b618426acc0a502d5355e20b80f68dd301440e346a58d4a1ba26aac5911aa70d1426586129aa3142c0d24d1381f2344a0dbc1b703820bba5b4c0b316d1353e28581a29a9b06d412a4d4b8a1e142c3064d49814a2d12352c6a5084115c62be857109d5351e19d86109a8b0c5c2e5860288971a9c2254d4385ce0d9a6a0c4ad09b5025604f80949a7f14ac2a84d3d8b22184a04ac095002134ee0cb81fa9a73099c14d4d37814e162c6884d35892e0fd2699c50906f934c62f3811d059534be57f86049a5b12641fa4d2b814e039a339c6730ca934a629881c89a3f0cb468f4d278de2184a692c41301ed348e0ea8a649a43070405f82529a3f12c46744d1d8a16069a68dc31d0952159c3024d19832e345468bc609045d34560cb82988147028c59f4d138b8e0a6a688cc6507e9343e02380d099db07cc6764d0d8b06342e053823299e70d446794d09868a2ba43084d078a660e2a682c61b11e1340e2f588ea9a0303f40b14cff86ce0c0c1174cfd821e05b267dc34904b133e62588c7299ef17ac3084cf5892a10ca0b3c10302cd33ce0608bde99e3030412c4cef8a560722676c02500f51a9e35386fa99d7143c0d14ce9814605ba320c6490c81339e1a382e315c1339621785e099c700bc0d04ce1823a179c1644cdf836a094a5a1c4b116853376258816e99b7015c1c64cd9804a069235ec3c90d79335e0278af69877178c2ee8267187532560288c9499ab014c5824c9380a2324a669c32306cd167e273859e977b00ac0d2469386d61a4c5de4cc58a223312668c4d1030d333e2828ba2999b07ac0d34ccb8b7e09ca652c51100663292664c02f0a1e0a540d3445b8a2e0ea400984f308b5158e2b18214998f13a427085e2998b00cc1be445b88b6019a278c4f106d5197e018865e994f07ac6534cc38516069a660c4fd06d515961ef8564997f099c1644cbd8a520a8265dc1d10aa932e602a8ca68c7b14dc0e54227850e089a048c04b00f5000e001863d012132de28781a6996b099c1a682c899670c9c58f4cb1814e0fca657c505034932b61a48ae29957125426d4227844e0682654c443073e0e02637c52518dd329e2958505194b07340e581a70cf60692651c511034d32861908367060608ca64fc511034932760248076993700940d04c31809a30c264cc32907f312ec0b643f387e6124c1fc4c978b0616e234ac51707421a5264ac24f0a62073a649c24f0d9d15062a0801a986b0d3c16445c38832170c07b4429885230d235fc4f10d7e006a112c2250abe020a648c5ad14a1323e1338296991b11cc39d4c8b84de2f22644c21309d5321e348837e990b158c041c08304291afe35f853e99072cc45d14c818a4a13fc2d8855298ff12ec639489189fe154a3f4c7e90246224263ec64915ad31ee17f816e98f314bc1c94c77895a0fba444c10901ed006e00d8b968fbf31dc3ef8123111131de09381250f8531d617d82ce98e70c8c0b64c7186960602637c5b50aa129262938c328daf1b5c5244c6d897605aa635c4b318d310d4633c49907e1319624b84da98c719b43464c61899e060a32fc4310cbd317e026838c8d7b013435e4c5d87c2022a12ec34d04b9316e18282ce982f125c1f845418d7e150234ac37f0d2a19b42034bc58a2e0dfa2a0c4f10a812e6e5de8c11182d2c8630e8554962316d42aa409381260042584cb3117351b9e5998c468dcb1bd45798b068dbf0d3c5ef46dd8a4a2d9a36cc4b102d51b5e52681db14811b3e29881ca872314dc1c846bd8a520e4235dc5070dc91ad618d8b0885b70d5416d46b381da2f12355c4bb16411a1e1a88b108c9f1a1c327469f8d6a1aca322c6b50c8918b6355862c8d2f1aac34b466f8dba19ba17cc6e705f1099636782648cf31b3c36c466d8dae1a7a001c6df0005137635e84dc8c571aec26e42f98cf20be2132c66d04c9000e31580028c5b18b40014c0d8c12141c6064c5989d2163262bc52f071531562588bca97f311ec5fc4c17808a305a5dec04517792c8e1a48b2295f70c7457d4b6380aa2d8a5c3c055170d2d4602c8b50963312e458c4c53860a0c0c1634c5185de0c7c1784c3783da30da11bc285060d08c611882ff046d313e1e1838e989701341c94bb5801e02c2582c52f071d0b361e38453059919ee1a68b04849b)) (q (ReplayFast.packedGroup 6 0x17ac30a4ecb881e11f4764c4b306de10ca763c4ff0aa63b16272858c854f1bc4153858f1aa50a9e19e8aeb0de236cc15380b30cee081c12c4131826204ac00842a7867e132c6ef82a702ed3b0e29881cc96e712cc5b94ec1800a032a75fc00700ed158e04385629d7b3a2c010800b0161087e10f8eb69be312ec1948df09d77103c1f6843a9d73105c24d4eb7861a0d7275ac65502af190c0ab4e2b99fa0ca425d86ab0dd638ac6f64a5b8b8e03e452d4ce189960d1457586f119c13ace14b850f053537de1338df69c670a642858e329d63389c1834eaf80460452756c4b90afe1832334c4b90c1909061a1866904813aae19d835c9d53013c09c4ea7808e01da752c4d103113a8e57f835c9c0b2bfc57d4243868616441214a658696061a4c7c4d1026a06224c5c35f0df524ee0f08a6491f323e44c781df131524e67028306925724e449581e112753a1e743891d1406077450f4e9d823a055a08bc4c9022d1906320815c9a47129c74e4a41897a291c147860c925b24b45268d23128d24b649681dd03c62902750c5430b713a7e253830f1d3b03fc0b14e9b808e012c1294283860a0a0c1174e93864e09ec749492d925a075c49b4e9980be252a5fec5e7023a2ff274bce950ca92c0618e8b0097f70d142658bfb1aa52b9e1a28ae6858b099c1624e958c86056a742c08d1d093a4e11183069d23061402781869d1f01dc745802302d13a365008985047a2852745c02100ed3a26182822c9cfb008403c4df3896e37ca4fbc41b093504a6264834519ee04a45fd4919868239f248bc91703be07644fb49179232074c48b4e879d0e076c0ec89249d0f281c0f2891885030a041834c43808e310a742c35f1b9d3a0e024813e95cf082c1298b370166163c5738db29d03096412985311cff012c0e64e7d8b220a94573cae71aa539ee2638d3c9cf3300c64e4e7786a22c0a6f5c57d1bd52c362388b0c9ceb02bc7334dfd896e37f2739c4cb172139c619a82d706b539be09981829cdb0c443014e6b8b46285229fc3950a7d17f629685fc9cd302347334235864e08d414b4e67832e08c2732c5830461087e333821e9a330cac68c4ce19bbe33840bb4b699aa62da46d94e638b0608ba730cb2f1b9d34d62478d349c27083c18342a58996384a120c2a50481397e05781689cbb03344c24e5b8952181272cc25f0ced395e1a081789cab2bcc3024e5384d22c0a728c4a9063a39440b14e39818a38e26f8c10b1ad915ee2bd8df09ca32cbc57d4e4f830e02047064e4d80aa072a725c5dd05353926082810b002105ce57681729c8f2c541ae4e078966381a722caed06b9390e1b783f28bf70ca42fd4e419b0e061271fc3e11c1938f60468dce9c770c1417f82989c73030c0084e37830a2c3c09f4e29842638a271ac26b0b8938ce14c829b005e0692322c6450d0538c613480109c5f12cc1b78df50865375e0258dd6811f0c6c254808f165e1812716cdb7053d38ae08280109c53095470e82589c4f0f7c1f082149c4b00b41ee4e2399120c1a657c02b195d38860158be69c3f014c1ec4e1d80a2073270dcb1505e919ce33982ac9c3325cc06a89849c2f03644b94e1584d60c1a709c0b502f117e627184df0bf138061938e009c2306741184e0f9b522e42706c185030e013c0654e0b801e04fa625c3dd18960f4a704c04b038d381e1b783ee9c0b021c10a4e03833608c2700c22f1bff09ec1834dfd821e05c26f1c4b71bc537ee10785649bf30cb405782329bef0d3c1834cfd865233f26fac49907dd37ce193810f015e05c2047c4a9011d37c61b885129bdf2c1c2548b2f011d1ae617082f4846b0c1411a45c98b921ae261ac267186937b6194816c9bd70c9c0ce8d73841608ba2ccc5990b3613aa69bc4bb1ae51a4e1ff8692997312bc69b41eb83d632e22a0c3ad0a811bae00386ea9a7b0d0c69e4dc780b2371a6dac03b1b69356e05f8d5a82eb13240ba4d0989963422680c3151a0134561938d149953010c654445b83c6116a6efc4cb1bbd33de19f8cf69b9f0c746e74cc1803e33026a2c4a51a8937a60248bd899d30cb46744cfd896e33f2666c5051999089e01582269bcf0d2c5ef42f78a160bda665c2851995327e0198c9e872301641c84beb80662faa6f2c34515d61bc42658ddf02ee179c08e84649bc705b40b7808116b9378608681709bbf0d143084d13863a12a43248af302c6344c57d4ddd894a03fc18e816297b706d45ed4cf7898e33da6edc3ef07e61264046843b01f205826b7c4bb1add376626184d49baf011c12b4dd589d609ac5814dd38372166c59b460f8982128c26a4117822e05da152c6f10c1e0a9433b4dd1899204940bb4b27867e2c9a5c4c4d51712184266fc34d19bd373e25481649b9b11044bf4dcb897605ba6e4c5eb11890bde015822b03510abe1f183e909350ab615782f70559371e29b839309a22f765ee8184999703b46654dc58a1608a40d24dc380922dda4c6c8f9132a07744c64dc1824a049c3e54dbf809e03426dec1ef1b4d36ee2db8c0c8dff040407f86fe9b6f00ac6db4da789fe369a6dcc02901bd36de285822b034936d61ce837e9b67132c0bc4db1800a03426d7cc6306d536b602880d09b5712a418e86049b532bb41ad463d80b218f2340c67f06ad199e33386809b4f16dc2a94c1b8ab6306a345c52b0aa5) (q (ReplayFast.packedGroup 6 0x3eae5128a2d073a248a7d4c351030d3e9e2568bca9f433e845804fa586a206127d1c33b06b53e865978daa9f3f171c07c8e509cc30234712ce611b552a5e0108e2493c72a5c22389e298930adc62448078ab6157c12c475b820203f43ad4759900e03fc3ac4f9d80963052519cf9d146a0e8451649d793ae273c2228a3293af110c22089d69f3b0edc1cf8a2e9f3712ac26d4f9986ce0c9430f4f97942207845044359863a0d646d54f958786317a35fc5170d7d3e4e01f8bc4998700bc66141598c860562363c025009a01ea2e4c6c70b9215b217bc2f701cd3e467278e169f1f227c16b88ba9f1b115466d4daf89be17ca205c4f71b5e102a5eec2bb17b9319e2598c67087536e60118db89f17133c1a581849f1307a47454efd851a3bf2364c0a507e50db61b686c89d57011c03c4a0393f6280c0ea891c832b007c0ca4adb8676131c56d8eaa9e7f0c8c79f4f878932124c219468f83be293a1b6c68f06d93e1625984329de700347794f83814e08c2720c34b1c810cf6091833d12552bd6255847b15e930665808c1902ed3e066808c191ba10aae13082aa9eff0c442b58d2f1d6d1c1625187049efb14a41c545658ae615922eac5850baa1832352cd450b961a927bdc0511b2d05ee1a2817a9ef30d0c53146d58daa17b27b3c30f1ecd362e18a8d8a9e3f09c478f4d2786523924718829e908f0cfc42349638986349c26a495792ae0eb44b14f778636180a7bac31902c9262e4c58ad69ecf0c647b34e55862239526e4cdc911193d7e2818f5e9ce702d47394f7386723742689c05517b12b966898dcf060a2b9272bc0b51cad3dc6005800501612d8e5b184609ebb2aec4ab8f5d12c53dbe24c8493086d3db6195860c9a4f349c35642f582360bd27b5c0ef02293da625e860c810f021c18347898942128c3c44f67863a20c26fec3291bf91cbe23c872e9113104c4444f65923628440ee8a00979309ac5e44f638b023baa7b0ce4902d93d7e016837c8beb17d42354ac9861e059255dcabb15860e745644f5d8736257255dc3a9076a2aea755c3111d553d6e66283f29eb304742334f578a02141414c4f558a060df2520c32b14813d4e250849f11693d462f588b89e9f0c3c186876285070c9c1414b89865636043064a6389862e22525ca4b14c607544a24ef781420042444c269111137fe2858cd89793174c5e44b5f88e611e44624a6f822201da52bcc9f086a0a5421947978942128c24f8796948b0b941024a4386020bec14f497180460a7a4a9c30f061a0c443b248f785f60a5a479c8f701aa035c47948f792e2036447b49339dee2612495c4c516be05da143c2871bfd076e49981db12a6075c0f1892a83b724cc0f281db1255254e49781dd148524ce499895303a6077c495495394de07544a9493394ae29140ec89329e9b11e4408450d8a1a17727a5c30505fe0a7a70bce1712353d26027805105893d1e71883069e8b01340724ea386223a8c7364f4388ee1fd2792c0a51b953ace23b88b282f336a40bc4e73868236626b4c4c5067235a2725ceb31c95382e23988e188ee23826a7c00b1c1519be64f8d4f17e60fca13cc261062a03f4739866f04f1396e18e864915e6373c72d808d1e4905a65f98ce302d13d0627f8b3a9e7f12dc0b7427385ce0ba41394f3d809e04ea79dc50b03513aa65f581a90a160fba063c0c71d513afe0238ebf01913b060038ec09e73001c00280c89e6f3bfc7414f35804a01da063c00f001a031a0b3c315094e059a72fc68519ed39062688e409bc30cb472f4b2d86420d2459640a9896e0cb40548de08c2b0cfc30a42a586860a92605c4d118153cce0c689f89e630c443024f2f928a3c5e4a383a5128538fe24b8e3e9bf3137c78b431384120c4c17c4bfd8b0637e2303c3170c0d2f6e1a681b5068a132c5ed8bfd058d3cb616e8e1b1a013cae19783068bc714342f14f29801e00340654be596ae2f9421b4f278966126c1f2843a9e4b159c1184f238b7e177a772c3451dc93c861a68b369da70cec7694f1f8832171278ec271060d2da657586f116d1350e1a38d428c2b131c30a4f1b82062cbc6a24f1985ba30f46804f1789c2169a0ccc199015a08c278ac07f01fe26a2155c12705553c4e2de85f4931f0d3c4c74f11869a06d41738f110cb21bec6ef8d530bce163c6af4f1185ce0d142658db302ee02cc08e8cdf060a2f6a787c1570c95158e124856285570cfc2f582ab19ed2d6e2838b5a9e0f142c7834f0d84162c7c1178f0b80563c2628281a69e0f00940d34b2d84162cb437a865316d13c162958e1c82070c54253810302c52cb618e84a90c922bcc5964b69868a2da2781c4df0bbd2cb66e78b2d0c093c063248162994700cc651466f8cde195277fc009001a01da77ec02b196d3bee75686269df3339c3134ef781ae246a10ec30d04393bd62ad85310b393bce00281149de316ac53e4eef84b209540288bc69ddb132c1a281769dd70cac2ec84b50c1936ce1a28db29dd30dec0888b5695c30d445704ed19da2009414b4cc1872a330258acb151d553b9e27385529dcb0d6c5768e729dc70c7c5df4ee187060f6a76fc2110132317276ec58f0166095a76dc47d081e3b661b78b569daf141c2c64ed580aa095a769c6850c252ba66a9834509962ba2768c2971d660692767c047178d3b36285858c8c2b) (ReplayFast.packedGroup 6 0x18162e386050ace38ba83acad309d541ce1888d94a0e3171c765506f80be0b7c0ae506d863e2eea835c84f016a1faa834c221050d3a162e38f769c5b3bac2ec8e2c977b099c69c829f05ca2ef217cc33b04120c3417c42db85b61d6a14dc267053531a62598e5115f603e43768e8518d11a962b984ea891b11dc6a286a50dda123434f8fb085ab0b5416b88608c1b12bc3064c7b812631ec0455067899e41960988184a0c7029419884bd0afe3ab475d8d3507ea34dc24c8d6b077e11aa830d051180927ae222844113d527c64f589f1088227b2696c4911a59417e06d8e8a8abb141c2ae84ea8363366c0d24041808206c282ec03320a5277e4ef81d713c9364e269862295f30d0c57c4a738a9e364a4b5c3a3002618da12dc25b20ba29cc0ea896aa0bb078c0eb893ca0b70ca47924ad197222bb456842438412090a698c6f115d6132c0bb8d311bbd4166207847b08c9415e1a88f2a8873327c017843896c72d245b14bf788fe2fda0cdc19b1c613c8e101802503f92fa6298824f17d109fe13f8f22818f09b46ab4087809e021c0634ca780b2329a043c0cb02fa021a82ac1f300f53da61988f68a0a70a3465b50518012001409f42b185760ac407b504f9b162d1c80b4b8d99460fca56ac30f171926fe187867d0cfe2bac3248ad5028e058a4a8c9bf0286254275dc57f0d9112d625a8eba96f70c2c5bd43a5874e0e92155c2d505553e260258f889e8316c47a05019804632727eac4d120313e761a38fd49f2707b47ce4f6187423e4a2eac4b90ba9065627e819482f7132c0bd4dfb8aee37ea71bce911c6d376e2598dda843f0cdc10f45c586523d8213cc2d504f109be13785c499933324118504d89461d7a825c40110254126250882497fb082c5fe4fbb9f761352685c32f0b16342a732c0a71cc9395672a867ea08f13f401c4aef81b608b206ac30f067213141ae80d515dd35ce1978d72a08b0a3c1765043869a0b3a0b0c30f02c12bd62e38af4a08313346a0502f85ca40ba81fc2991f3e0a5a7cdc4cf030933d67cd84ab19e940de3248d8a92ef40dc4bb821b843625ca81ec4c5172138162508e6c86b738141ad4c3d861e30f474f4edd9b663b746a94af581f22bd281dc6f10c27130c3094fb188ee3fea535c3d503f20f4a529c4bd1f61278e2508f7693af131472b49c38846308a4e0c9d713c525365298a6b03aa25324d9c9c1138609dc4d9500b81fa269a7d5c321060d0ece1d98faa9a2312b46884aff8676351457f8fdc8d031324092900a85f30be43404f19862a3c6281cc34719a540de509821b843627e281ac5290d8540ce396903187fa0fec399502f836a2dfa816c401106d40ae12c8b9904a540a62c5861ea04f10043f54955874a2552812ce3904b1408e6d48176a04312ac1b78b4d0902126421a41e983d239fa722c3391c8a395a2b2c2130ac9407e09284731255407623984d49adb0c8c2588cdd1ada05b280dc4c11ff5406620b812d08c9405e239860e9adb3e2c8028de69a5f0c44697835c987f0cc425e810d1ad918be261849f0c5e3512210cc3f084140561058253163e3f94116464582ba19141ad501395d62b52808c33b201f0c2c2548f18a01b133c5ef8cd70309402e19c8eb59d6a05da585c64915e62c045858602a0130cec5315007857638226cdc22304520c1a5e2c3a108061a445e24039802a0ebc01c8d9aa00b02040148cd6a007061c17d816e9d77176475d8eeaa003327c6ff83f29fff12bc267833102da33746c48bdf030a020466b416181fa0b7470d81609ffb014c1c64ffb893e13527fcc45d08b20aba627c04d189d0ece1d989210732247a1d9c3b3074e288a7fbc42d16f93f3e25084c31f9d3fd66bf84848d4b12943524ee585ae3b927f8c4ff1fe13fce29581f11cfd3fc62db858c812307b40484695807e1a527f7c02700f52136426859111a53fb629385f29fd70aa444e4fbd80462e72723c339061e128c723816496f70b747de42a596f62bb41524fe9860a0bfc14b4ef7812e3bda049c09d01253f9e4e5891d028626a23adc80905ba20323acc75b0eb13f962858b9886d300541b48066980300246004fe384ce33827dfc33b098612847df4fe18b163baa7d1c4a31bb2046c7d14c7d98fa1aba5acc0c106a22d627eec30b1fb93f7e57586f115aa280c6a34fdd85ba0d6a678c35119e13f6e1888bf09f5313447d44fa3861e3e8a7ecc4d30c4d3f5e2238a0c92770d1c49d4fd585c62dfa59bc4c31a7929761a48b3692770b8c65f468f94f61a3c4a446d7868a37420e9c6d714ba074c49d4fd38632348a7e8c4c31ae93f3e31786049f9b029c1f84fcb894a103408086a494bb29740eb8a789f930f4424246bf872e1afa126c32104993ea60608fa89f8f0ce475b4fc5866e0d727e1c34512c5093655d824d16453f0619c830f06b926960a789a49f7f0c445c64fbd9ee62bb46ca46419a4603fc3204fbb82360d6a7dcc4b308753ede032815c9f6b02946fe4d738b0235ca7d9c4bb014a05c27d8c33102e13ebe18f8fae9ab312ec6ac429b86560a6a1cec39d12493ebe13382e3053539c61888e709f5b0d0c4b14a03823a179c2334917922e280a67fc4cd08c1278e4f18a8899a313342314bab8696334255ec32119fd2aee1a48baa92bf2aec1d383bd07662af21d2c399074a25621d8c3b112bd)))) (q (q (ReplayFast.packedGroup 6 0x9e25d8ca0f07a60dbc85744638b0600843d18363193a2ec42da83d10a920f3c2a18dfb09d610545e083c908c52f062478c0e97632e7c64b90691bf2069a402d06b13091e8e0258076819f03545d5806d100a033c3d14b278b16332458c480f87b60f542818ba28f8b03543e280cd06961344036807d1f211f16036807d126517d61fe880e8317138c26f85f480db01b4390818b01aa0c841b3854f0c320ccc56c8583192e163c13c847d1c0e0dbc85a83df0b4d09e63cb90af12c5062e06a832100da0d9c1a5834706060c04269861f1a32062a0ccc47d0331062e56c858b045e062c13c4789819a24ca2f7c5f10595170e03f85c28ae3009c011843484df128c3d04199971e0e0c2a383d880e7105403940c7825e031a039c5ef04dd01b606a8073033201b423e8363219a035430c847d08da0b9c5d5893317fe2b6464b858f07fa1e24593896280e70664036847d073901b60cc80d506c60c847e286191762134c244854f064211b417482e7175624cc036807303e6160c56c8c970ae208bc03f87970b1e0c146ab811d17f6258c19f87c497633b040668f2909a23a447278bc31762385a0ccd0cb081e03547e28ad906c60ba417381990a9e410c0668e19152e160c64b8ecb1db2381c5e981131ad5066686580d51f8a2b641b190cd081e18641b182e91266160c259819900f20034024804d17822f9423350cd9d8203342688e911c9e01e470b50cba15e283a821c32109a22eac0c2812d1f2201cc0f990431b0e02041165027869613440c28e410112113a13cc401204e21ac3c6827911253c7678e85769d6733f475950c9816a1fb26d4c3391b52275a06ac0d51159431e7d88b471bb937d61e9802707b518a62488df4880f0e54203435d8a66149c1ed40d586ba03543144f858bb63e1206ac4d301aa3d8c311462986ba03547f084d30c51066e0cd822c86bb4324187833b06ba19fc3248e9f119d3f1620088da89bb12e45c440d58e6a22b456c878f01aa2b64863878f10da137420088db1b0a432a26ec30f0802233c78d88db0206137432488510cfe3f1206ac0d50fd9432e7cf88de9e37233c78d88dea1932b643c74f9f9d963e7c76d50c78e421cd2862d0370d5d42ce24f87949c7738ec40050578942128c3c1477f8946127c3bf503186f602b41f9472187fa23021dac20b20ad0e768188401117d0e6e39083b507360e721daca2f076a2482390ca23144e0ea448f46ff882a15da2b8d0b30136004216ac6ff0e0603f439042358ae213ac0ce8234846708cc16a888284670b541194c5b826e04bc008423385ba215a118c2310466079c62d50c385ae2252860c861117a172c45950bd8e721d042e587228c5f42f431750bf8b1e258a85ec4770e7118be3a087230c5e1ce22c4c267059d15de2c4857709d542ce8598010a17717c485cc5ef09d542de7848ca307b142d61c1854707a5211e19d8343108d1236080848c9f0b0de47c250b397863172858c02314a542be23b88cea15b0b7423b8fbaa0870c0c7488bc29fff13441a88187030a04b471c4e3b8fea172c3de4dd3870a0f5268bcfe91a2e0a72589c197162608c43048e3a82330034002811891d3382c4744d7384ce32de0e190428b7f0dbc24083d48a1f0d447ff4017802e094a26ecb191ae6143c197857f163e00ac1058deb06a232dc7958dd30b7e16640c8cdfb09d5046e08d8dd8831f063c0c884dca123104c848458780be0b7c0ad45758b0e15d427550ab8dce0952854cd03113531662718c588483090437146d186e60fca35acb070da21ad2592c59115f118b65928d4489bb18b426e4ae58c922b92369c34b19a517362e686d30c5519e60cb8ade8bdb17b433c862aa04b0ce43fd47c786721f1a3d7c339066e1eba5dacbb5027530961a48321041630945914607894a172c3034deb86a2160c193820b1bd632cc70a80ad0b32394c8124c1981fe3062853c1f900f942961e985331895428e1948cdca14312a4680509f8b0602bc721509d84da38e284dce530cf604fa84cc3371e313dbe5a286ab179a0264098907c9c8f0dbc2438f6e9c1f0b5c70747c7866a1f1a302c6050c05035606a8e4682d305a479950978de2377c2f38aeb1dda047416581c119c209b460e50959c16120c50746e98dd2071c02a8c7099bb12c466e816d005240fe1a7906701022f7a738ca47200a2cfa69ec34705ce334a675c327032e099c81f4add86762b7469e42c18cfe39c2074c2c1002f03c402a813e8007192418e84a9160205940748017000510e60d08ceb08712f6e13382e517b5424e0b489f8a123041c76c508f860633827f1c34705c63f8a846c28d15bd422e83f81868b83118c2e08466a1030d2c2689081175542162638ed2a10713446c381889cab39547ee4d6f866242146b7908314a5307604c80ab0021140628084ff1ed1060e268840f096e060c8018c1d1b0d42261048af8a10f0cec7ee50858062197c6998f68a0f710bc83d508387da3da2840d005030941fe05e80b9002141f61a88e39030131ee6bb834f096e06040c3812b092e024c63d8c2e9aef02f46bb507b8862289283cc4a109a930be5ae8c2ea0b302f482c507787be13aa6b2cd59014a359282cc0b916ba356257acaf30c922c0457a8afa9f0f133482c4e2f854617dc2f58a1698d30dbc63485c71c5e3e1c2b38e611725) (q (ReplayFast.packedGroup 6 0x28c456834b19ce2b8c3748895035a205256ac4d30c3d1cb67cf872c8da3100439a40a3814621b22c0c0a70b063d6c73240a38146214211ac4b9046915f603780e6846b1764775840f055e2d3a10fc0bd20fe3bdc368420f9dee039a0c4c12b1111028e10f8db91cd22b547b180a31c060cdc2c081bf1ec60cac05384b9163239946868cb10afa399c69a8b270ba20a0c14683f50606083c1be8235093206242a18e0b192d3bee59b889f19ee1e62734c3551fb12b5656a8e691aba130c7a78add0f3d39a656a84c3061e2b7446d4ad595aa35743c74ad5898615fc7758337215e2b5264bd0bf192d262e25184c312c63b4c30981531315213e200884e843f2144436821f0e692b267348ac89ceb10043c6421f843e36e4036835509a6189c2698f63212918ce0108be6843f36e4319821f107212dc341869f1cea127c4674e75a15e376210fceeb1bfa159c046821f107118ce1aa84d31cb2380c3c786331071396619585d91df5380e25190b29b730d546c94d79907635e43c84db1867e2282572cae50d5d2b562518ad49b37160c73a4a5b9f62233219ac4c1066a0c4425082d714b534ee7d88866971b029c2c18b8d1cc934666dc81129a2f39646704d15814a038a674c33909523dfa63ac4bb19d1060e82c818297030d3c8324b7987e62e041bc907692af25644ab4b1385fa31d24acc3ab076e0ee44ac4b0d809e2de46df49ad935a26840a588fe8d4f015c09d4615800e36c2197c07100d6004214cc4970309083619780a70b162c7c58c8e651a1a0c14181820d196200cc30a905319460a6407380e3198a01ac0684615865e343410680a70b162c7c07380e300d203422bacb0d0d4e18520c4cf2b031208346c3418981ee41fc0c441bf813e380a08ac0a3065e065c1748b131a2e027c0df8269022906fe1748d1906062b8a08ac1151dd617645898d15012a09ac0348575037e34ea14cc32f0bb23bac6cd82989a63075c53441bb95d6423c6988db3037602cc77b8c5d00212c362638b0c826f04dc0979012a1af2e3c7564eb99d723bda86ac3f317d625da869cef71a9543461a78d770302434407140dd97e6326c06e4f5785c6099c7ab85530d16149c7ce50d182563bda867c5d91d952ce61098b389cbf0dbc6bd4d4b87e60fd41bd83e10021199e2c284dc843b082425b8667043930ae16b8e5e897b30ac167402f866212f46a5802e86030c04865c30504d640aa72fc33b1cbd423e182908e9e8b35f45c14b0b863a2c2a6f6cf391d550b4e865838a81270ca46f68105012605ba130c2d304c20be2342c6851a8d0a861c782a11e8943361798bbb05e1432e7fe90ca92ab3d744af8954a19714bc5b28256a0e70f7429483d4849b09345e74f3185a241ca680c11d1f0d30be0928c2f1a01112e2508f30867f11cc261833f0bd6112c2458a62a193128c2f44bed827a2fb2225ccf7024e112a787c635210d31ee1088010985f03f478747c1824e04943e04b0d824e17ac586409d9aee31ec05c8de3185e2d7417e809d012604c46924d618b1e358280ec4c120390b1617282c4a1770c9c6fb50b585c6323a384c127024a1c22858c1e71a393ca61088bba94b711cc7dd429784ce0b940cb829714b63452315cf2910410996132862a889717ac2254f519ea2220a6c4cd8917a2291a2f4c345203d17362f485cca0db33dc3e550678682407a707c67d1d6d1b562dd85c90da931f619c8e0e873b0c3c25184c506720e7426a8fbb18fa24aa82fc07501cd07a60f480dca027024c64e4bbb869a2eea5dec1c303720bba5c4c0bb017e004256bc8af091a229a2bcc331069a099c18382110d4212f40e181c11712360464e8e490af22ef21cec30f15ae0e746ca8647029a404a56bcad7061e0e740a98d94a08f008403d4bef8eb60b7c5f750438f4a06343d54f3f86463cfc5e68092a0670d941834f599f622d1c7e94e1196ca3d622bec57d1c2140be23c87e2a053246c811c9a70286272280dc479118131f60a28c7c9c5b0cac71649bf83aa411a0d8c50b03610e7625189be85230e74819428185220a02803c46f20350b6e1aa82daa0070d1c8364fdf869e419a717c43f1c5d3f2e2388fca9f5b01b446a4fab808e417a7c8c20b19bd3e260f690069e530d3481743339646082c1a483210665172627a85c886b70c3c1ad4e918672408a73cc4c31fbd18de1d186368f630cdc19c87b09cb712841888fba9c9f128c1878fba9c270c9c72d8ae5032e0bc26fcc32715c935ae35b8635107212de19b8eb6830712dc2688183013a400a68dc7330b221c6a664c591115532767248a52805f06a4017802b14a5303e01090b097ff176421d4ae595e62b925e1c32104ce41b47098bc3026e42ec65f40cf819e3d92572cd1b15c92f962c88fac97a70c846a1406d80da1cd25d8c20b18911f1625983790869118e1b983d684f34324428422f84f2154a06acbc3045901b606a806d09a6118c5a080ad04160c8411783491ffe3bbc3e2824f06922b9c3f647c595763e2449945c18692082c7d544638b0640a2199c2870459033e79a8b9e80db01b406a80cf019a13441a58c431f2109e61c1852708cd033e06a80cf00da1f141908e1912662eac200880508c60d9c1a383330b0618647458e79009a09e42da83d10a920f3c2a18dfb17821704275427995b2325c2c78bb108fa) (ReplayFast.packedGroup 6 0xc7c0b783690cf11a1e6e78f750e310da685786190f2e0da46ec467984ea000c2fd8fa911a917ee36888da8adb11f476d811b0ad9175e857849c8adb0424008449d898639d4382848986d213521b6cbab026d00d6146803486d31abc32488cf0f1e3f4c41c4335865615fc75685d70ba216642b282570b7214ac6c0430384a62ccc598852f19110a5e060835104160c9c5ac80a71c2a40520f5c20b064e36720cbc21118b904de46a8fd909a604dc311417189ee15641b6856c826f09d400184d106a2134c0c380c30d0e3ffc72c90af06563ab413a80030bae17442cc85651b0214542698e590afe17fc2d48009047204dc51b8a390ab205c42b686c50d96165a0b8c4f709f228945ba89fc826f3a84244411b881e3ba208bc9a51221000e001813710a2028c239831f087e134c0cb8341024a374483386590916128425186fb022e179c14b834705c6046c49d8f9d1a72300402a813b001e3d1c0b885d90c3e1e846f981ea82e30b8c13384a3093a0c7c0b8861918e61ba20b8c49d0f2e37840b84297832e419c25082970c3236c214bc29719fa0d046e886590df6419c251843f1df50a5e1a08dd10cb21bec833849f1cf623920f5c2e304ce0c7c6fe810f1be217ec04c8c8f20063214112821509ca30cc49d8f9d03d616e20cbcce7067e1f2a0b8c1711c9613a404141379fb2000c42880a308e613041b48777066e0a5c09290671ba20e7424584a10cae1954575866b0c6219f422484b70d7241241818cfd026e160c0cb86791cca081c38383fd016a2b4411fcb9b047d0c0e83383031b361e5a14bc3690eee0cdc23984c1052e33f4687901d0d5e1adc32486350d721ea42c183350eca1d5219ac7a715921d5a14bc3690eee0cdc23984c10f06407435786b70c921a8c31a86b90f522b6414b87f70eca1d3a14bc3271d3e1d5c3a18335052e1d1a3d4c36920a61dde3eb90671b72415a1b4c32b1d5a17641b48ad90fda380c833436986563ab42ec8369066e1ddc8338dd1093e2bac33e84b710791dde1958ead0bb20da482986830d3e401c3fa43698fae419c18cc49f11650c0e1a08dd115d61ab433e9067200e12847a984b7107d0a0e3ea88310fa109be01d8368837f1ea43e88fd30e91046e07c8341098210fc833812509163ad408b82d10bce32fc6898b7e8007000c46a411589a611b44748b5f18d223b2001c11b15ca213c6a480030c3206fc08a847902c7058c46f4115898a045425084d5067a1ab47f18894822b09bc26284d5067a045435641bf8c3242bc70184c509aa1ab419e81bf1fc6223a0dfc4c509aa1abc32486ad067a04547f18ddd0eed04567f18896800721446a480d3022a000c857847902c7230c3c740038942131426a86ad1fc60cf400141159a92058c08a88df1fc242ba08acd4902c620d40538d490682131458c8fe10b16342c08a8b270bae0a0c7018f83037e0c0c26a892b051a1ab408e86f11aae2f0c19e8d551125058e41b88df08da2b54857878f0dea103c2ec84a30c921b8407c8163063220e241bc837106b237441a8790906f35e4867883709461e141fd878c906f0cf426284d50d5a0d045f2878d106e224c1048319068e0b8c68b4d79898a380c26a86ad0d5e1bc432486e91aaa20e47e988cc95ab355446d40039126000c3bb48c39f3e2302427c11b10a22b5442886191c9e230c39b84a1109e1cbc76d8f9f021e1c02427c4c509aa213c7a148c38c3201b42628e570ca6192474284a107fa35e4461810f1db53a162628e570ca62bcc32484b3081e18640368e7307fa11b4742810f1af22c2c3c74e85881e3b6c37088c31d0a20ca727c8511c9e1cd27a1c33d0e49393e30c8d6ba0ca42bc7394ad595aa35ac722d0cf052135ae6b5849f119a24643984d6ba15e39cc68d8fc28ba711b47a185d3205d2b9605187ec906b128c5f247eb8b221faa3b2ce4f05a22b9208dc11b11a904de1ce8764823722b408d8fd910a2028c269862309a6396441a8137041a380c85784c51ad6135241ac06d215e131483a849f0e6239141868834a0eb39cc39a4f5986060bec6868fac82373f6442880a302361fea687c4a109461d5a64ec0e701c6011c03d411b8236364a32fc0e31a1e039a08dc7d70afe3bac7a1865f023622d6251849f0e9d046e45a820d0235197e2bf8eeb0fae04dc7ac8385893e1fd209bc32b1d5a12e42bf8ebb041a02947d9865f1a6a0fd4142849907c20f7c7588c9d09ba0d4c1c285f1026e11aa7accf43116b01b408dc11b20a520c624f8be48f07128424f87f6807b20c445a8f590f05000e2518341098a24ac6cc84d5007a02dc3578af3160e000a832c4a1093e2342829c3371d6e1eaa816c30d1c8935c63ff84010e152b961938ae520f11b562b486d483770d140dd484f9fc61ab22e9c4b306de103c7658d711f0a174c6c790748e3b088c11083f28e371c6c427871c8e37100438d40a381462142781c4e71e0507ce0f98d2a813b027482c810703023a0c06f40a3814621b2809c59110d53dfe0e98c9b1d0d3cee0fe8f231e753d8e4158fd310fd3d6e259864915e62c046e78afb1b5603e404685c70ace0fd4723c4990966391c21d4ec988da3b245af4e75a05a35d473a4f2b8bd61dea733c31b0ec536e6250849f19fa22d264bc5eb0e4d1ba659b879e82df12ec639908102dd06b626990948147))) (q (ReplayFast.packedGroup 6 0x1b547e7410595e6192413a8781026e20ba01ec115021e044401e8cfd06320cf4082403d821e00f42518780807b045419e85e9007904de1328dcf043236aa01ec115021e044413a8003007a0ca467e8c99020a127c7a9887f11623ab42b68579069a099c2e8828f026e388a082cc99020a37c41a28275000624ac6cc8a63023a02cc2f38edf002208d41c2c34d0382162211ac335110900f608784d3006a04541a284c5021e044413a8003007a1dfc2bf84d51256258c53186af023a163c2f386490aca08d46b984dc837f070c2c44115822a043c00b8fbf0fad045600b811519fa0e142618017021e135435b86350fae1eac19d8eb6822b043c00b84d3022a39644004115898622d426a86af0c9206fc3aa8e9f0fe9043e08a848708e611e446a90af021e3b6c460448799ce121c24484a1067a22521d2c5690a3217243668596822b339c25a847908da122424384a10222186485781150ec61dec3c3831b207a19443024115896611e4239846d094204542078f9f16160e9444644b599ce09d40018349090e122426284a109aa1ab43788aeb0d5e0cf41a28b691dda354c6ef8207023e1dec132c51915e62bec2dd8af3063a36ac57d867709ea15641324489802e1fb2243c1110877186446f43a58ca640f214bcaed1f8d08d67b18772826f17c45bf411189a63be42698627091209d400181370116005c2698235027a22241488b5f022108d613a8003026e3b8c65683490912134c2078235087611b47a685551f0a175c30f84b505123e4c12280e48117084405d83e1012e022a148c32f01ca039c05f8ef6822304f444480350c3e17dc18f8349195a3b8c77585d5179215cc275829702220a241088011017e0e940e280e50a4a175c035881d090e0a4214bc5d9027a222472382971dd638b477b80bf219508d613a800309a608d46568626846b09d400184d3091204dc7da8017006a187c18f83491dc6175486782d10aaa08d444484b501f204441448211002202fc072805b1f26175c2618667209a1352333c6b10c86057225ad0cf0bb212cc25a8b4f06f6327c7a580e708a33a6c03d4235a19e300c602823516c202fc07242358bb2103c11a84510dc10e9605f83a4891342bc00b813720b61fb42628e030911183e05985e71a11180674080e48baf2e7c66c8f648adb137c2708666893b2b4c2ce443b9d960a3c76d43b1975a3cf209bc1370762134c00b803519ce235409e89c9024a35c21d8c13709a6391430f413789a604dc31342919b82274209bc1370bae09d40018df1002e2eb41488349063e0b8c7a48c7b17750a4600b84d30c3e39c44e48d710246227c2008724826f09d40018cad09a6187c25c827500060d2418f83b10cd216148658e3305c60c1c10885d71be217145a281a507da04dc12b868b00b2071473f83d7052104de5d18247173e04da1d8c4d30c3e18241d88a410bad0ec6269827500060d247cc43a599f6095c0e28c88833f04440cf8f4a86db0cec4c543699e021aba181cf5d12aa257c1d283b085330dbc1e941ad96d61b0a0c3c9691222111c4ae4181804a25c20abc0c106a23a94099812d21063bdc0cb413f84ae094c2928c88826f2ea48258712802f04dc269801719ce00d200bc13709a6005c01ace590c45005e09b8cfd002e09d40018deb006a10fc1a8831f06ce186465682d103020304062813f02ae2d7c507415786de35ec75e8a6f18d504fe13a8003026e005c30c8cad06a20c7c1b382d10302030467e8deb006a10fc2698487027e3af479b8299172504fe00b8035087e134c243846d04ea000c09b8619195a0d4418f836705a2060406280c3018233f46f584c1030e2f9c71c8e171c86222438285b702ae135412286ad1eca1bc409f4187826e00d421f84d3090e0dbc00b846d04ea000c30c8cad06a212cc8288111030a12545e0843b0ace16dc2e383d716a63d940d64181806a10fc67e82750006005c6f584c106a2061c0c08495092e0474828830301ca016c0248dc300f63b6423683690c1e13542508e2f0ef90da674a86b0860710fc6a7905119fa134c79b80b111e6323414bca0f1726121a0d6c4c1209213543578af30c02205a0bfc5470a9a13aa08dcb530606095a00bc4d30c4e09d400184d3002e046c1a881370966222471c811106f6061424a8bff0c3d04fe67b870e823731c400bc275000604fc18f8035087e09d4001835109a6046c571829719ce187c8288017026e17647758d51053e370c0724157863e3d1c8019050827f03140bf8035087e0d442698ce716ee04fc09b861f096617647238b0e826f00d421f81ac823709d40018cad063e00d4260843f04ea000c1a884d3026e33f408d82d105c6299463884950c3e17dc08e90511a9e3cdc2ec8eeb1fc217540588d511c6a3b2481588f3060a1c1414f84d501f2055c3584137806a10fc13a800306a2134c2418e0b026e0b8c6388f3705220da484d8e2b09390da602a8057101e095a09bc2751dc6000a08dc27515c2000a00bc305002d00d646a813704ea000c656836909a209d4001836d018603142b681370cf23ea418f816f06a201f40c280c3018a15b425986191f5201b46c3811b06f611b401a808d0d46130c382870109aa2d1c34346a387fa20cc7e887848beb17d4388403581860c7c6c38bbf022200d45a7436984ea000c09b8fa900da) (q (ReplayFast.packedGroup 6 0x17a446a4107820e1db408fc48d0f15041e2508d49016e219c42d84771fb502de24688ce815302a405b88df073a186445640b7800621b46c586470de22b52054c78f0682131405a80031a92029416d82350182086445788d710de103c11f830b210e0b74772867d1d223b4c0bc88970de20474090811f0b2a164c05b823b1bbe19dc2f38263015220ec0c7821d0ace1b2469a8de508d610b45b28b131f6502a63788ddf0bce03040528583065a37840548b8d1eb2041c11881ba846b0b6c26280b5000608d417a847d047e0fec185848b15ba23721fdc86b07f6218a245c0b5014a294c07c8341098a0c2c16e8add02f222fc05984790c8a016c070447d91a6165c43442f580062dec092901317f508d66a482f508fa08fc11a447d9a9222a217acd49024a33245fd42db8682131405a800305b60bd4210844911a24194437846f861642b2224c0a50afe3aec1988a531d5a04640188d7d198e2e546049062884302d40608003119621a424f842085eb352445642db898a000c16d82f510d6000c59b86fb0d3e34ea17ac4c506160b7456e82f514b50b6e6a488a71992127c23b8fc28433029410c423f814a11f20f4c6190ead044635b863520a61f3a05ac7ed02220b6c05a873503d2214c22488d50ece3e7c1fe884a83d31cd411f8fad03d2235211fc23f089312842f4423f8e6a275c57586ad202e0b6c3c880b590a202d47d688d50e6a07a64eb865315e60b6c08883fd11be128441c8f7720e2230205acad9002e0b6c23780b510fa12840f440b593ae04a41fe86550c62190c32b866b016a0d04262847320ce049424584a10892161c4228209047d11be2e982db85b621420b8c01f02e10b6e23786190e6a000c45682db10d9044642881111ad60444001862e822311bc25b87350bb6186442884c513ae2bac35690af1ce63fec25181108bb73eb442889d715d61ab480388ce896f11bc2bf8f690b8e176c39a88510c3213144eb8aeb215e19f43568ffb107212dc45345db9f5a378407c840d119d11be3f6871b08de246446d446f8e3e1ccc2c88e6a88430b7418584c30f5e23847dd440d893e401c206846f084117663c7885109464262189c31304be3ac223ecb9307c23b6c23e836f21220cbc6e98b5c8baf1284326828d11aa13547cf901a8ba71c7c83384a10e8109e613c873489833cac3cd436d8c96190c8374337809204ea16dc30b05ba36a20b5cbf319c605aa142cb9f102108de16e83371cb504de2c58cb081830a140608137046e352423984c1094213543568aeb002e218400b8f730f7908de1428473098204dc25084d50d5e005c21f84d30ede3d6c8638870826f04dc05282850182005c0f4849f10fa21c410cc57f1d763da42188a5283d3005c2f487bc826f0a140608017026e18643df90c90ee104de14280c1002e04dc3da90c90ed504de14280c1002e1dbc1ce87bc81830a1405180170182174c23984c103d2128426a86ad0d5e1bc432490d101c638f409b41e9850a028c00b80c103d218648688e2f10b107a60f48285043107a614280a303d2005c2e984730ede3d3c251833f1f460db4804885705a208dc16d4285887e11cc2ec8fcb0942130426a86b70c6a175c1428d490bd2421c3eb4285a10e3524453809d9e4a0bec6ac80a50139037e79283091ab203e405282dd050a0cec24f864500b6037c82c88d08bb3413c2ec86191a921e822ecc4d30bae357431145d7a09e1e3a2cdcf0f0f0107a6060835116b2082c0538e6508963e442cd81e904a5174e0608d148b93029468a804701cd165e1858adc8af302f463885738092039211ac235115515a626f84e117c5112e2c18e650896029c659451983a23dfa25ac4b31a95122625990d2890f0d346af4483863e3d5a21cca570871112e5c6866e833f176c0cf41eb813e07aa0b7c32302dd000e13a800286d30d3484b4335a04e2eaa18dcb65173d0c662ea836f20e6154c1ee430d8fd61eb214ac18d0a7a27fa149c4c506d21352148d06d0ff50a3e42c812910ed0a162618284851b21b46a288ce850b0cec7dd42378bce358211ac3fb1145086600b8860826f33dc3b4411581160a42088c761093e1dfc8168702821f1f3467b87fc820b377c7768edd0bce3842036c423055d00f60278ed4806b0a4c11b4017806a0c9c13a80030416005c269803d1a1a160c0368adf020a188c1058349050e3b8a082c20b0b062b7c1938ead1fc219ec146829509062fb201ec03504ea000c269861f0416189c58c858b211a3b8a01ac03519fa42bc01e4035820a00f4087811109a6005c23b8473022a0e7401a8794822b174c3fd4105807a043c759810f007a11cc23b847909a61e0445988b9114a39647cf88bc807b0454262803d067204142509079067a407c3578af30896381427a900912c614642dd85590bd9041601e8115021e044413a8003020a0ca467e8c99026e127c19c88e7107a3ab41868285051e3b9444c834d19c2383a09bc10f04ea000c0888115007a041464c8339067a40246b4892b0bce02cc08e8edf1c920e1419a88a0820b0e7426981051c0639643d04105873a131426a86b70c6a0ce475b8762807b0454262803d094213543578af30d5a2bac19e810f022216a413a8003068a17a44b18a631dda36cc2f38519023a047c059810519fa326476f8e49070a20ac43f831b13c6) (ReplayFast.packedGroup 6 0xc642e7832f01d603b4711822f07060a62061c0c10c3217ea060c8ad005e128c79640b5814e2d0203cc4c300f200be017878e80f3128c86284d4805f00bc00b886c805f000c05a82dd023e01e406184c30676421c33e867f0d061bc4579869f1a8e179c01784a11cb639b480e846d0b8e2354605840f02662d74370402f805e237a03cc1070fd900be00180fb17fa02d418582dd06aa005c269802f0986421c769867d0b1e1bc42b28d470bce047c10c8c3f0222058c46a8d8501820d4406184d12106361c09080c51b060bb403c8b6516de08040ed85f4818303ec08f816311aa361405a84c305ba0c2c769858f002e000c5fe802f06623ab42bf85ff0b52041c81780c082c703ec00180b509860b741858ed30b1e047c00b8bfd005e0cc4756857f0bfe16a423980c082430d4409881c304ba4274167411f816a130c84386830d3e3ec446740c381863b7a083c10701f6000c26280b506160b7419c817901663b7c6ca867d16f60d5446a8ed30b1e364c1988ead148e15942178b5d02220e2473c41118662435a083c0b5098a0b741858d950d061a7c7d88c7d111e02d416e830b1b2a19f42628ed30b1e0ce40bc80b306aa005c00184d3020e2cfc31141079ace0bcc1b440fb9cd202d645680b511aa05bc08387ec816b03ec05a810702221284456800308e60aac80e86b10c861f2c19184bb18e61b4c3558bcd01f20b4474e907c81f702d40838111091a22b444c833f11aa05bc3fa40b5820e044424688ad000603ec5fe8017023e02d409083232086424a090cd3d1159047e26987f502de4252083c111062e1234456800301f618641a4811f0242233c2508003112a0cf415383fd08da1b8c0834121823e000c4568111062e12346a483490e7212840018727067a0a9c236872f0dc6181208fc00301f622b45fe8323002e3c4441c81691029044607d843b115903ee46d8401030622b2060ca47085e107483d89fd146e05c451c40b586463dba054c55b15a5028e71787ca8007214405480c10c3203ec001847311aa11e40b190ae800703ec00180b50146034c261878f209e35d47d6883881f7030400180a9016a028c25d816f18e6235407c84730c3203ec80e84a111bd03ee15586b10c8641bc44a8d3d102903067e280b48153000c05180a90bb222b2054cfd90006028c05480c108da11cc23c88d501f622b418590870cfe2bcc083c8df1182128430240fb9b0a2302060c0030146030426188ad046e237a060c0a91fb202d406983430986000c05183310afe30fc75680c111aa3eb4268840f1b0a2dcc1ef83e1171e361c45690870cfa1bc430883fd0bce20cc605846b04c234dc2178389110e031c60e40c19fb20cc42bf80a9016a0d0c00180a305560ff445688c1112a421c84f8e07069e19fc1898838815342bc2618003014602a4832812109a902a67ec80b501a6130c00180a304ea0cc475685c7198e02a446a8fad01823ec441c88a704c20b7444782f9069e263c12f89388183000c05186b70c6a421c45640a98152233a05ac1070006028c08880b5031e186407d811f096615e40608343098606ec2518d8b09aa191c23686f10c22179c46a840f17563f5483f8ef70ae2039a0ddc18f0f1d041e00180a3031e041c357411f8c32130c3cb811f215e135208fc6af0c92362c08f879081f7130c38280fb0376407426a873b08f21c04396873683771abc3248d8b0e0103ee26180fb1b1619243578fb10e61063e05a81839a921cd205ac003014602d44569087020e19fa06fcb6f0b7102d600180b5013a1cd205ac003014602d46ae8121215e000c6ae84c30146135425080df1ea5048635b8635210e2b5a05ac343098602d2088c003014604443c78d8b0c8e1bc459b88da822304442d18d491a362852088c0030146044409086e90b361bf2090c3430946362c78c8647199240ea088c4d30222357431241118686000c0518d1b0c261bf431a90870e5503ee383848d0e0502d639c849f08de1caa054c101081902760c1809c800702a43d980a900061edc05a8003031e0444060812101f602a43aa418f8152000c3de80fb0152063c3e790870cfe19246c5874c831f02a408886190fdd044607d834301520c3430986f5020f40dc3c740fb800602a43de80b5014a352407d8343098602a408384a10fae08dc72a84790ace390c3ed410781f6130c05480b5020e35243e7410786160b74769830d04321fba07dc0a9000603ec3db848d0fcd03ee26180a9016a000c07d88b5020e063c3df87b908ee3ec45f287bb0c320834088418f8686130c6c58f190c8e192437886af166e3ec43f987d10c321fda083c8b50686130c3a2874f08ee11bc5f2874903d21d4a07dc0a9016a000c6a480fb0f7e1ee43da849f08ee2f943dd8449084103ee6a4834309861f9c24f847708de03ec14184490fb103ee1a184c301f61fc423787d281f70d0c26180c108e60a0c5f2846f0fe502a642884c500060d0405484a1020e0c742f490c7119e063c4348f9f10c611e4149896309aa0cf47bc8d9901f61ab4357823b04c9063e08380a9000612842f481219b16192432786af0dde175a083c78f016a000c0548107094217a46a4812110d2216c11f831117e211e44314121816a02946a480030152041c2508341062e048420788ad17e2421c72a846d0cfa159c69a8de48243))))) (q (q (q (ReplayFast.packedGroup 6 0x2fdc637417b99ce05ec6a4876e82f702a46798ce702f61ef2100c61d015105ee06085e719ce02a430d817b1bbe1bd4579861d10f62c1c43e417b99ce05ec105882882f703040bd82bd0692183c129417b8152186c67980c119ce2c8c30e87b7105221ec2f38ddf0dca21f206ecf9713f5030605480dd0c3633cc06082e719ce0d24400817b06422ec4573417b904a21f40c68f331089059654c85ab1535037667987ed02f602341a482010b1e339c06082e70342057c254831d02ca191c3278aeb0dde078412c8257179e03741098bbd0c3a389430185670b8e0bd4645855509d60de428941e1816636ca0bdcce701820b9c0d0815f02f611b423d848119e60782120ccf30fd905ee0af8343172612ac06082e702f6100c1c480e68403057c0d082410402159c73082c98bca125c5c9424182be0bd4164420199ce030417381a102be05ec5fc82d3095633cc10081e10c3a100c2aa838904810b2667380c105ce06840af8cf317f20b4c30e855504023444050817b03c201ec120c0e5048202cc57487e282f702fc2b9817a8403057c5fc8ce701820b9c0d08cf308da07820f4c4af0151078616881e110121ef443a8865024a019417c41e185a21fb407e84a9214230bc325881d118a190c18b41b79036172c404415f8342057c673807f036e402c43841b782be01fc07f89a6834335243c7418d83422fcc01280e682f7030467381b7017e122a060c34d19a61e3c06080a90c3a236a060c0c1177e0bfc67d80b3069a0bf4164811d19e20c9459188df0fda05ec3298af3160e20e2060c493093a0d346698ce7177e0bf41928321058e0b240da81c3049e03740f08d190182107c0c681e9040221ec2b58a1313f23d047cb418d85be27ec4d4818d01fa1d8a20fc0dd0b6a127a0f0c0dd0c3a12b407280e30042346403d89f916662d9c5988c8305320bd42ef83cd03c2200c404882510421d7c2b5848c83c3078423e84a10b5e2a4c54e841f1371128643d818d1085078653d8a4f03c22a6224fcf9713f112761a68d208927091c629448d81fa26ca245c34d0979087600d8c63043911f641e818d10e111e607e81010f290cfe43d80fd067d11de2d58a1488e711cc1d08397158d11ce56083ad15990556239815513b6052c4974155829a0554485447393ba29540a4893088df161435244498aa641cc2aa443b85c222ea217c42f157216bc55a442f8b5616b4559442186ae1e32206c56107e900de01b8c87081509061208f1688170e8c11743578f620c3c1ab867f0c923a7c4664409878e317a202ca391252052c4ea4403892232aa16bc2d71019100614f826705e10ff65fc8bf706f90fee4f58aae877b0f2c2aa43a9980e2c620ccc07f03310e9e4e38a07140a0eb43ef439d85c20b6444142d785c20b5c40543898ae201ea1b6c15513a10da64d68369028605444e843699246051c484435ba0fe31821a1c49318c90d062568c171a810cfe43d81010f250cb619d868484873cbc120c24115120ef45454241874e0ea45494207840e05bc6f380b9040e3e2c09680bd067a33cc2d485a31dee2fe4720828d0afa039c60a878f119e164407f89ba840f379c05c80bd01663e2c30d828d06960cf419f832d1f4e164412180a706420d9c073832f00e201d41e6812b07e60bbc2b38f47040e0d04476879b113a0c741208daa8683131c592424391aa233c73d86f50df22bcc3358243108a0d046a2882886831644263857521122be4416820720050cfe30d828d067a0cfc46a88df0f1e39ec37a8af3160e36ac41c856704c50cfe46a8de7017a186c146833d11be1e3c73d86f515e62c1c6d588390ace029c8188ca11f064154073433d99e62142196c4cf0bc908d6188833b098e0b8461e83591da60d6c11a8ada86330d147c0431785be3eda189c0fd06da2c0217cc4cb068a3a5c0bb42f59c0e125c2f242db89be3b12153cfe71212053c4d04117854e045c0aa815311f90a9e48789ed02a2268a14ccb6709390a5609281270f910a4e60787a282d70a2c0b5428d9ada02a2141c3211cc5099617e8e8884c7029c1f98cc51f050986053858307e5097e1e78ba484630ebc118423f83da1e8a0dfc34d0be206fa11dc15f1e2908de2648125183108d62ac85bb09ea1732001c003178908c6001840a845f000c202421d8006102210cc0031115083600187e08403000c41341e9800621e20edc003080506ee00188ee83370d142658af50dea194c6ef81770bce34020ccc2f30eb61d644d4418f80ae01241eb4183808e387a05dc0bb18b61b9a0bcc07f018e12120b8c007000a07ac068416f88fe41020b4c59902c7322412c4157899e2f7c6c6900c826714146d1412180061e7208fc05318f104462568fcc820f0dbc70386090865041614688de81f7255c4ac83bb075e2b0a076c003118d03163168dde818723c441288c9052a2112060c003103d02de00188408153000c46c407980061cf2017ccc91091005e1058327033639da001c01710da000c03c846d018200bc05480b7096631a46c580fd0c8e394457586f10b8e2d7c2078105086e10cc0188157205d02de05b80a98152237a060c0a900f200bc23988d5215e237c7cf87210e5d02a606080c30c32000c192834900f211b401790af209e11e446a88c1018a12e41b78ecb00ea06640548564818b17540458edb1d96) (ReplayFast.packedGroup 6 0x4b46c38e39032d04e615d8055039a04e482f8bad11e601e2076c1b9170e03b45b2824281db2d9407681ab02f613446a041ab84320aec02a817b0356047416881f30bce117c106823f0f863bb432c86fb1bbd08fe16882ad0ce219d432486591dda136c25784ab0fca37743ee4219857601540fd81cd03ce05ec0d5811d05a208fc6018b61027207cc00785e7041a08643a582490ee9086667c82ed1e26349a106c20d043209262658673172108fe0548c550f0d07ee0dc817b170e0aec02a8ee10a6e14d412181f309a2118424881fa8427100c05441fb89a2136c07641f3827203cc23084cd01d906e60bd82bb03da06e45b181eb899a02a20dcc2bb00aa07b40bd8f8901e604e40dc82bb00aa03cc09c817b1f1230dc5c38df51b0e022c11f41b99f5201f20bdcb53170e06e41ed817b057617dc6e48a1683730aec0f68e831f1204f477f819f99e602a20bdcb8705760e5412181ed20c105d603b807d009a0f4a084c3211e1a320427f810882db0c7c85a410382062cbc303411b89621b640b68e7d008e2f82087c87b11e2172c47240bd89a202f473740c18642082c591810f014e07cc1164029816a0d24014820b164603041778e5303d62e2430040c181820e540148d5b1a562c8c1058321049a33b4577410f964602d417780a7066504263458a5c818300a45918d1f04160c841a4861b016a04245fc80c0821312ac2408403060e042421a8ccb19e904261ba83770d6609fc21b40c199e60422014ccf3016a2fe409e80c1090200a4087831680530d2401482ff06ce02d467e8f3f1ab60bba087c0c109022fe408d8c5f0c3a0d2401482ff06ce0304240811b02aa135c5fc80b519e604f42fb861b021e038c010809104ae2cc40ba8473074e27246e08fea82eb2ebc611410f89020554124810e82ab07e42aa410f81b60914059805b17f217dc1688213060a33cc29c810f171201bc1778bc9033e13aa087c46d17f204f42fb8d2501f210b423981550982159c0ae8fa10c7e23b457586f102ea043a08dc0c109022fe41698a0d0746246a060cbf900520bfc30e861b19e602d406080e5017e378c124817b05a604241218555195a046a0bdcbf91cbd046e2018bf9027a17dc255839505a6090c2ab843701f2285c20280a10b56094a060c40309562fe405a8cf3069200a417f836704221874060807503f20b4c5198109827a0c5a060c571027a0bbc21c888917120044197811b0096155451982848143340c44f4029816a2fe42fb80290c3a0d2430d8cf3018232b45e4813d111204240508ef717123a6c0724109822a12ac0738e9b02f612241f88c6705b61572060c0b517f217dc0148cf90c3a0d2430d80c12042039c0dc84130212285c86a89a7098203f441441b9851e0a42060c0290c3a0d2430d80a1018204541478b8905220392060cbf9016a33cc09e80290c3a0d2430d84131a4a0bf4138836702120bbc0fd82f50182135c16980db03710a4674d817b1dee12245ad8c66851f022c6ad826f9dee15f400841fb8dc21f142ef41b9827a3c9c611855703f504265ad86e11f72135c15740298692186c67980b501f235240458bf90052008c74d8011021206e42b382538bee285c2608fa111da200445082ab051d06e61a48e9b004612ac30e82f5056a01ec0aa80db04a609640dc81f1053210b40f0ca33118105561f9842d1a2100a65fc841d069233cc05a80d301ca039c05f9005035a00a477b810902aa10b424081e119c606a40e8850507361f7c48489cd04de273a0f0c0b517f235242fb80e702aa135c072848108520f9c30e80bf1dee0d245b68365021200a40698cf3200a06b421681fb16420c5430d81d1063209dc260830919ca376c32386f119e60a4457581e0863317dc50b90a9052a24244e789c512d6275213bca3f040b16ac55141fb87360c5a0aac0e5017e039c77b80ef021200a41a48bf9035a4014255861d0c3602d46a083431d522db41b2815507da2d6c219415597f22f0417a843106f207ec2aa8155040a09dc64a8e871012202c155881c84ef09dc1218864840b128441041fb840a34fc0fd43178fbe272218acc95166231bc0d481fc836f06dc41242b596d60e3a120c4791051068601680e682f7009c22840c184a607b407240bb95fa1e8205ac0a90c3633cc06085e7016a02ec40088ed02bf377c37d86590dad02ee06080a9016a031405d8240818b138c6d740bb816a02ec2d48349018202a40af80c506ce0af4855820b0c36084c2c682b5057e0684254817b062a179c17380bf0912104c07b80f9062d03162d480c519ce03041a480a90c360c940bd82ff064242ac0e182bd0be6138c62c855303461b9c13bc42f018609dc54e85af154103160608349036a350c17f90aa8187324452640bb8152068425480b502f633cc10088eb06321ffa05acd4902f602a430d80c10bce0e2405a87a11bbe1bd45798d4517f21e5205ac389018a0d2406080b501762c8c15e8ae6817716a40bd80a90c36339c25680bb0cde2fdc2aa80c2816b0e2406280c10bce02d437a8dde816b02a45798b071b56159c5fc817b1a8a02d441e4389848202a2062c0a902f633cc06085e717f2187468287ff018a2392192cf0318650c5e6ef8f010de90b9e1298b3904ad02ee05484ad01820d240da82e71a86309c17f8cdf1a9a02ec3738b311e46)) (q (ReplayFast.packedGroup 6 0x406474586d887ef133c6308185008e0bec74743eb8aaa01e42a8438987d63ae21afca8f150a0e2454a428198022e72114cbc70d520fda104cb090c42183417d8b1a82cf14842dd83fa82c3137c15040798a9601e446d4121923e0e6c51140b78746249a046ca0b06f2283203cc5050a0613fc03c816107e61b247c1808d02ce0484712856b016d059e03c816109fe140c36485051f060fcc04685ff0f1e20e458382090dda08a4428835f091200a41a48ae3119e059c43641618a9a0e9c39a40798a9a0e9c0b0828100f2186c39b428182c21534282850309fe152c26f83f30d923e0c054861b05422cc424981f10502095c746885282c315341d387350a0613fc46f88ad1aba15b41f9878f10da02340b04493892616ac54283a31295124e24983790736256a249cabf07462582248ca0f072e2832246c7d302462202244c8df0f1e1fb441c8ce91159100620082f288431084455447588ea247c1d0892488eb0d9423a447f923a0e8c50c447d92ce0d941d1839b159e2b1460f8aca88eb0e8c51344738962024a1b4cef300ae0da2232cd0718ae336c12e4461899a2d245b18cd088bf0b9414e421f843e133c6a0834f1aee0614242812b0911100e201881c843f133c1a78bdf030a04ac10f40ff90e603fc3b8445d88ba289c1bc8a2e88bb0e841cc8a2288b3287c50c854112e9115e1f0865e88a32c3407244498b7a178a222c34904160c845e78a5d1dde3ce458f822d050e42c2221cd590b922d72104c2090d69110617d8c288877283c2208a0c88730d341058e9a886f10dc21c8445088e266221ccdcd12f910de4ce899f0886260a218c05b126510be2da8256885303342d18e8d10a1107e4928399124110760698788881702240408b4c84cb008401282648163084410580b0880717ac40543ff9212111c490439f872e0e7c4a143fd86fe1a4420341ed83da1a2a065c0cd0196013c7c543fb80820aa436d43e98d2208ba1f1c00506f90f761cc8a2c87b7317c7fe80e487af2884494814913a90f564f883d51556111c55843d588860fea0c3c39d030d0eee3298aeb1bf219f479843b9923a28740a589ca83db07b40f781fa82eb05d407d43b798023dc45da40839c4e020c1fa43b3993e31dc6db8b4c80e701cc23743af9c363a7a1d6c63d19de38240e7431d863a399a1d5c79f117621ec47580fd0d010e561ca873e875309e472e439587521c52033c39500cd08be1ca822e86d70e541b54381872a0e021bfc39506fd0ea629e88c080c7018c46043a787fe23021d1c3af11810e861d688c0873f0ee4460439d88ea23021cdc3a311810e661d088c0872f0e7c4604389873223021bcc39711810d961dd88c085230edc4604157852229e204fc09f1e7100061d08000806f0e8c01b410d821a055a0b8c1711e7108761d6821c867b035c2054231802a08c2140c0db0c6504ce295813284bf140c12f4207840e02a2114c33d015107a630b80a883cf07a47b641bb98be3df407d412f8756230208bca7b0b5e29e2057c1e313a5018603088c080b316e40b2873e806700cc0578537189e01640728078806700cc653812f049e045c2dc816503760166288803300b214dc0c8839282cb0de40b24191895a0ff208bc5370d860fa46c8812f048a092c057803316ca0efc0f385110a6e313c7fc8117092a064414081a904523c72140c2690502355a08bc3e907c6126c20a857717d60a0408b412f815e36440f3803316ca14dc2888b51025e0d941c483e31872115c1cd84d1186a126c37f81a887370e2406683ed1b22417c5b243898a2236445b280af025e0d941df85370d862d4429b83891a5a34d41fa846507be42e21c4c0590102371c0684365895a0fac1b2412f96a214dc1c4812f0d850e2601980af16ca364429b8059002202041c48c4d1ff21b0a1c4c4ad06cb417c03c419180b200445c4808900f20dd424d40af8a6e313c70b80d3006614dc02c851106ca020400880af1c4206446118b8b0725064620b8419023e0642057c36507d6016404080af0b8a2faa1bcc5ad0b5e2a7a1bbc99501ae251a1bac53700b213341c943658a6e313c49943259b82243a18cc06f00d2004218bc5f7054f028450b414580923a0c36f813a822f045c0a282a6832f0024006807a81ab065c5084095812a035209bcd2b015232e41d48136862b35f41c741f7879e07da0a3c8db0b22214208bc11712a2051c0a58902861b112407d430787aa0ecc46043038a6e14ac0e742fd861a049442642f5801e0034068409f813e2dc430a42dd8c3602a207dc0fb07ba230216bca5105a7252c0ea8a68856b1f5409288b6855b10ec4104145828a05340a48904855711dc50942918b5a29f20fbc1f70aa9076e2848ba68003076c001869d000213c2147c3390c89037e58280de84e309c41c64285992e1cea13fcd41015109c663c8ea10725094e1068a08849b11fc0544249890202a2121cfa7015108fe6f380a884330d445ef80a8841b0e7416b406580ca23020fdc3db048623020f9c05718f1073e1eb839b118106e618188c08357108c31441978b5a28520bdc2e519d504b619d8fdd0cfa1bc416e84cb16f6377c0968e908273129c1b0412d823a179c7c388d481db04b40bd8b87037203b41ed845d1a8104b615d8b87037203b41ed817b08b211741ee805503f6073c1b98c230272) (q (ReplayFast.packedGroup 6 0x9241268a13002601d41e883cd0156040416e82f317de045a080c5e1020216bc54e410182ca163c02d81b710da0b7c08f82071c7604042b585cb196220f2080c8ed11ce354c092810102b21bda08fc2f3022d02ae00983d100ea0934124811f0b7207a4100858f10da2fbc46a814311ce22cc8088b7b0f2a02ac3fa41439f9622f41859084823f004c03a887b023e0b7c410411f849211b4126801300ea019c16e810f0bc20f34035811f05de02d41a3839707e632c45698ef7010609b4819411f81a62aa42bc8a5919620632033c2f317de019c47280ab04761e7a033c8e5117621ec08087ff0d022352009c24901ce064c03380130286284c12480d3023e356419f823101a626d41df83cb194628344dc845b13f1047e009811f05e62fbc504411f80ce039c0728081049a081c811813d016a36fa033c0130286284c12482a9023e06ac63f82ab1906019a0d5c2f3051d053e2f0810f120d004e009891a823f356419f88fe80cf24044a385af067d004e12481ab0026050c12489a7029e28240fa84d50521004e0e88143142609244fc82a90026356419f89a6802713e400980e5049a034c155811f141a00ec033863916960dac26a83cb14150aa6073824903250a466ac833e81ff11e407f428f97de247212dcae91c75050e0a1824900fe093414788d4828716a450980d30286240411889b5077e0f2c4db89b908b6096c4fc41439426246c10085a901a6050c0a789c9141208c417982ed0576282c539825b9a562faa11ec17f040506ae0738193814a01fa0b3c1d513f1006600c839b124d006600c8a30828300b47aa81ab184502de26b847f1386039a00cc0b700322a645148f7d16de00142928f5480330d944ad80190522259200cc14108f6331449a84f308aa244c2298a3f089a07ac21f853b184623d45b28019127a096c02086610cb6064c13a816712de304c18a4141872224f47fe88fb1f1a050462b8913147e25b4154823d112a1194428438d871a0e2c26f83e284df0e7c2e48c5f092213d41cf85c918be124413745d59e762c4c17645d3a18622b22dfc5bf0ef1173e1a682e6861f0c3c74845cd85e616241784491873e172435e84908b9307ac13f44138826308a1cfc3970b920e7a2b8c39716ae15c457b45c989b207ac1ed45c79d1a21522e2c52907d516fe09381230ea116f651d8399146116ee2098484889f126c22780f30b6b051483f83368b3737a46e180230b2f0d3c095908a813f027c5154595943e0e8450c409f874228f204ac09f0129164e2d68a848b0f16dc59a4585a0d61cfa2bfc3430ae515f653381d5129115e6203857598c6330209cc8cf10721e3c09c88ac88170e5c58e43dd874e204a097c12f07ba2892054c40b0151087e10f80a888c3118405442c9859202a204ec09d015111ce23980a8841f083c0544209841202a2147c28f01510ece1d980a88197032c054437586ea02a20b7c16f015105160a280a8825b04b4054457398ee02a208dc11b015100a601480a88ac3428c054435b86b602a21a0c341015106460c880a886870d0c054419b833602a2088c1110151143e28780a88abf40fc05445599fbe02a22abcaf5015115465fb80a88a9b3444054454b9f1602a22a0cc61015114f662a80a88a4b2fe4054452197c202a228ecbcb0151144e2f280a889b72d3405444d789ae02a223dc47b015112ae25580a8899f133c05444d989b602a2256c4d901510e5e25680a8825f0e5c0978a2289eb0e5c1488a2e8813102408f80e489e32fbc1798156881b02a429884ad1732103427543f18152316c1f844d5942616bc50844d38d862d4c12b44d181a627e4505891b137e2802266c51b06fd01b60368d32899316b469844c7928624dc02285230365131605484ad0a4a306c56985a0898702a42568525053112f667f80a8897702a467c82e305a902ee05d886c89730b8439443d987b223520c1c183178d12de0268c7887b304f46e089e083730f640dc44b38b7e02a2258cb53039d12be6088380894f157c12a44a38a3a01141bf44a183a63c1c74342f785ee07fa24ec0fb0927327c496439f873e25141cd8a888913297c0ea89408903068422e447f83423d521eec3791459068601381a084df0f7451a40b9817209ba213c12513950ee607d84ff0619026616c87ca80a702a4030816f00a60a3409e88d51b822722029d03905c6018402d8cf91686034c14680991266032408c80530b7d0db602d83b902920db21fdcbcf1dea2aea1f4cc7f0d562f421bfc3e906fd0fde05286eb0cbd0fc620b8cd0861323cc02c4073981a01ca14bcb650bde0e3a03cc55500f22cd20bbc339052e05da086c5f702190be609282f8846f0d1411b420f869e35dc8688f9b017204ac197820e851f120421f80d30b5211b4792905b1aba02746a480a51ab21724184905f01ce03e45ec82f300b60f341e885e117de0a3c71d8aa9156e08744bd428f8bc20a3c09290c113dd0cc602981ce85f70fb407d42eb962201e4637410d850a285a055c0a9051a02ac66e80eb85e2094a055c28d065203ac055903f05d6094a075c32918da0bec267818501d604341988be105fe02741fb8ad909760a341f88d7f02de0bac106847e813b0294792809d1ab2039c17d86eb00464032086cb7d084e04321f8c3f307e20f7c7f88e3f035a073a1fbc3f70092) (ReplayFast.packedGroup 6 0xf1c13f8375173d00ae012802b0222009413f8375125906761cb819c82230c6c1e08529072e0744088819d89d62b4c2b7855282230f141e0803389fe15fa015c24d16a624b2012c1d1004a0c6c1d9839f00663d92012c1d106360ecc088819d09be0e0c1c38cc3005636dc26d849907c2069c07d802500ee33641978f07048609a407b8e93057204f20d3c537078e3d92015ccc307e615cc314802b07c2069c0d2801104f641a407b82b9045a0bc20cec1d106360e941d98111072e13ac28583f31782089c26c83c7049a0e4c361819d16a60eec38e8abb21990eee28583f303a2089c1dd419d863607441cb83b302220e94275850b07e62f0426c824d0d860e4c1e382270c7a06741ddc66f051603941fc8f70833b074428583f3074a029c0ce82f3040208fc4c685a102ca16121d2c39707490ece1cb85290782141427583a587be2b4c6db84da82230c6c08883c7049a2d4c743411183a209fc1a183751d0e0ecc02683c302223cd21d0c4eb1bf6069218dcb650742074418d86c71ec90e8e066827913190c6e18d83a1813a17121cfc04d07370f0c7f7439185ba25341c88b2921790e4608781d11eca0d8464182aa86c3224469582da829727240a58a0e865b10ec50b410390f6208c3ae810310310c467c682828593106c20542c193822352051c0a30ff5050e08085c508e9023e40188250ebe050c04742a598be078211ac279086d066e64d871503133ccc391417b828e28520a1c825104215ac401412d89c63b9a08dc5e1217a2a72082c279132d02e63c685910ecd027610081e911be22b419d809d0f1e403c05c881505c21ae411a8c3d0cfe23542ab88ce8173080445681e911be02743c784a9067602e439a83611072403c436817b112a384c16040b9840222b419d81e911be02743c7900f10da041446780b9107204b43f683bb023504b6255851d001211ec0bd812c817308040f488df115a02743c78105119e12ac19d900f10da383c575811b0fda1474004847b017204b646a8e2f1129046e6e8819b11a902e60c48d7701724342082c8ad06222c54691409d83d2237c10088ad013a04144678aff20b621b2082c143013b07a446f8201115a0c4404e87ed0e6a046c08288ce82370804456809d0fda07a446f82a510a20c44772889509960cec2d484a515fe21b45ed867b102a20e41708ea31a5e0cb41d28ed2820b33f4096886c813b07a446f8201115a0cec18884cf0a7a027439a8ad910723adc33f8af30592041428980610236246a164c46d115a0cec2b08c99112a174c07c8c2b0c8a235412680608287050c05282c904dd0e268128c3c868b0d1461e411b8236008c7de8eab0a810b7e20a841109090b0e20b85ba85230f4413f42038156121208ac2df05c2283c42f847110b900b6016824d08f63d7c148402d805a045409e86f307961214004842b08bd0456016813d022a29140044115805a0454242402d805a133c072820320fd045626b8451022a080e0798c22837b04f41c482490012135c1728203072201540de82c3039e04ec5e4841316f10e260738c010736073c1c480a703490e6e09e8c01014e06945a9839585ca080a1c4c389049a02ac1cb83e5072a04f41728203036a11421cac4cf043e03940be8e3687131214148c4550522073a1bdc3c7079a0f442d48bef1432287c4ba86bf14350de67b3864086cb37043f44359849a2d4a0dbc1b70eb226f2199c43112190be61ba839300ae0b3a144c28900fd035e48880d712fd0a5666d81fa84e709cc50b4283883e0e6c1b28a2e824f049c24687c70b7e30f41ac88e2824f049c3e081250e8e0cec61e87f484e73f5c4e441f183e237b412b4123852a226c09187f884830d3c2cb81848477273c1cc89d281ff0cfc07f856b048108b61a5813c83ef24cc0d5409583ee033405380948417002426b84ad049a27da0fbc095064203041a4820b1dde07dc1168c811e1908b610583491dc6320470041f781820d2404a820b1dde17045d68b2303ea09cc1418b32812b0c8404a80c11682082c79c85b7045a0ccc66686dd14b9025619080cd05ea197c073800b0112025410081f7022106ae09e8709050a346c4f94195998219740ca40c980a20322032c0650476311418a8455083d019603282f903550c5600484848617385c02c42f98476311400480e7005a0df42718bb70553135c611429187ca07ac072804f071108ee7c6845c821b00247fa82f080c712e438a40098012092411d8249001201f4031891f08f6092408083a11efa2492031c249001211ec236842309ae2354031820106f6102c11d8291021a156438a870d0e560b8417c42918492002426b807d1386385a031c29104920aa403183dc85530a44004824900ca1c42148c0090492155403e892509ae0024124807d072a11ec12489c3073223cc7fe8920851f0e9c46d423b80ca06ae03087148327168c373848a801309240c9800909ae038c4e1808c801309240c980090aaa06ac2408c9c8357135c06d89c3039d00260048249032606ac06d8047193a12d40d085b708b906ae26b80e71386064c12481008013064c12484d70012065c64e84130201064e124818d88f60f6a0acc0e501c60134823411f85e2083408f837907422ab20a1c4ab1aca0f84221412183420df208fcaa707322a92080c12106f20e8c4a140ab88da)))) (q (q (ReplayFast.packedGroup 6 0x5c1cb86bb1b6e0f9c31084d7001211b4305849b0b463dac07a829f09e2019a05ac45709b5008618a8020806707442aa81d104be0f441a0803307a2005c0e8825f009200941cb8fab09b2084c5e08c2d1b6e0894054806b014e025c77b8d97016a04f46f4857101e236ec06e80eb9b4e0ae423482da81bb0a741638347022a282205ac1d1004a01241e88033185a0b02054ceff11aa0cdc11a403387a2074412f803280930e5c0f5804909b101de2a18549033901260e8804904be00941e8808c8097076c2b48ba6809317240e88009049a009422e8cc51fde012c5cf402184de01f200bc1d1002e008402480a900ee0f3404840778152005c0e8804900ee112c64f802102c609bc1b8859905e216e46c781c3173d02a600b81d1009201dc2258c9f0116067c0108027004a058c0e9804b00f600441e683710b3216e46c7853503860834054813d07aa2352054c41708c101de0248021002e009c0e8816300ee327404880dc80ef01240458017004e07440128163079a0dc4197807702de03ac05a815701c602a45cf80ed0581055e0248017079a074407582d102de02d4012816300ee03541b7819f00423eac052825701da270446588b707121e62048c027032e09bc03d8c9d01222e240048c13014a11047578cc5080103ae05a8017079a07441a180770092022c1978371004e00940b180eb07da038c24f80a9874202a4125853881d707441cb83f501bb029c64f849e816b012400b802103a2058c05a8b9f193e04dc31040b580ee005c1b880210a6a13ac2b2862080ef0124045832f002e0f34013802500ee105c1f88b2b097901de024808b065e005c0cf81d102c601dc09e834d015227e405a82bb1f2d02d60e880170092022c197819f00ee04f41a681690153328c7298c9e80ef005c1e680250582005c1b881d10092022c1978163072e14b42fe84eb16ce0d3413683df07ea1a847d580a70882327c31d849e8093005c01381d1004a01f43d180771d4e0f341b88257009216640b788d51382173c2fe4021802e009c0e880210052080405a837d015201ea05ac01703a200840608201016a0b740cf834902c60dc40b7813d0bee00ac26a836880572f542c682db1c5100861a48017004e0744012807d0f4601dc75383cd0402012417384670581005e0e8802502c60e5c13483d3001209340158017040200847d58047044e0fcc5a2843d0a960b7479b8c2519ce303416d829901aa0cfc08789bc81532cc46eb4021802e080400b834903a200940b1826907a609340158021100e02a46eb8259179e3cd421e8e8b05ba3b5c7a58e1903361c5a054c01705ba0744012801702c609a41e9824d0056008401ac3fb167900860e88eff047e0cdc1a4839707e623540108e8b0f46375c74d8abb088202c41008c7f06ce064c0b58dc113be27e200bc02b04d200940e8816307a6093400b83f300423eac74587a304ae063c01a8c47091500d6178820d14f229d453b81170001005e01581d102c600d406e80eb1f56011c054822706a2005c0ab82ff065609542d98b3c82af00940e8816304d20f4c01a802b01d6011c79a81d3087a0024122840081d70744012816304d20f4c01a80dd0056002422080eb05e2099c0ab80770302091628386090bb9055e0e88269004a058c1e9824d006a03ac178825701ba063c623838481d700d412b8441005609a401281d102c60f4c12681d31bfe36dc79a8439202a08341a883d881bb074417984a0806b09a401281d102c60f4c126802b11aa00d406e81d102c600ac02582f31e6a127a06ec04b087a3cd406e829d1fd2141c815830111ed037631d82f1057609ca01ac1d10056012c74584db092e1e8c003843d1e6a09a4012816307a6093400480c919260914125803501ba0bc40e18bdc81bb0a74283855d1876177429a820d03d2055c0508a7e806b07441798bef01b900ae01281d102c609a41e9803500560294792905b1a9235743648c7501c631441bd851905b63872015c269004a07440b183d3049a067c01a813d00d6022c197807101a600240758349040217dc15882ef1c620c7431480f705160a244fc802b048e05941b4c123014227a2015c02b045f3304346866d045d0c7601281d102c609a41e98035049a030410082dd033e04f403880d31aa20b6c73f8b6706ca276408884c913c90ac6060820105ba07440048ee30406146416d8e7e81d70744075803583a209a4045832f00e200940b183d3001211b402d834d016a09b401a81b119621b240558cd90ada027414842ad863a254c45e429183a21354148403583a2058c01a8b9e82d3058c5cf4035869a0744134808b065e00940b183d30012070c1b48fab13f20ab40b4857b1b1e07a42f086290b72091c01a82b11f2d0ab60e883691f56070c1cb8299016a0d34134802503a2058c1e9824d0012096464486210ada11bc1014291855a0a421b4c1c3016a0fcc6c7846f0c410a4647283790f3d09a60e8802508ba058e0b1825f879e097c03e800904dd058e134822d0522095c7f9852b069a058a148cfab07e6136c24b8291063716dc2aa426989fe2f041f98fab04d2012c12b8b110a92130a134c021052201ea116c5990985089e0548af08423095c1a68255060a084458b8cb683af0da41c941a78b262a02088c57900572a040eb8a5e804b0444012831b0056) (q (ReplayFast.packedGroup 6 0x15b4345809b028e252a00cc1d10aaa09341de80190002009401b84830bee320c01d801f06060eb45c28f05112200f411f88d51b820174142805f1219017613b80171229007e00f805d00be253a00fc0a1050a017c4a585ab003d00ee0e88555049a00dc24185f7077a006400080d31a560394782805d014200ec16e8ec680bb27e4536894f137e2a1a01dc001017a15f4527403783a2155400082dd006e0d84055403783a200247a282dd00ba3b1c01b8555049a235401d83bd00320004012809900fe0e4403b8b8700be0ffc50b409983a200240008397051a31fc08c82291266062438b407783a2002485e82d5137901760e8810900123d1400c800115b201fc1c88f7b12660b544d3403783a20ef400c8001122e0c0c4488abd03a215541de80010032245c18188910ae60f84347824d00123d1416e803b00ba0a341918cd307d203241a38933006d01760e8800900fe03fc4d3403b83a215541268fec806f235414290bd0e1227d2013c13d03a2002446a832505b2026444c877b046e228200cc03b006e07446db8019026600ec013800101cd006601d81d1000201742db80188077159c2828001004a074403b83bd0aaa154c0998ba300760fcc12685271e1632bc10280a70106120c52e8285028e3a6203bc00900ba3314080405d879601da01dc50503a20ef42aa855302660fcc126852701063c2c24182a6806f00040e88019079601dc1f98133195e029c013c0ed002e03b4000802503a216a407a8027006e2a345338019153200ec1de850517460fcc5418a9f1dfa00542668aa109f61a4a013c001004a07440138e870aaa017c02e80b903b229842668a68806f07446db850b0002009466180370346327c13d81cf0aaa224426d82db05ba026c1788e2701d6408a01bc1d11b6e0024000858b006e0ef464084db07c218846958a5d00be032c68d823f020900de2bb851503a236dc0008025039e29c45458979198a328c74980d9099a00dc54d898d04a2168a07ac5a901da000401281d10a76077474381cf14ce417464f8ca3163203d474940ed83a2002400089491b6e03b46628c9f19460f2c2c182230b163a1c14380f586c61882076c0250002250c0e881cf01da01dc08040ed926e01140e8855501da252c70b84cc803f16a40e780ed03a215544fc82d7091213f4660801f0d122e842be88910a2a03d44a189370d26128a07ac1d51b6a2982076c1d119022e8c4a48a670a0a059a05ec1d1004a00040e780770b5600040e88c8305ad020e1cb8ad307e6009400081cf013613140e8800305e609d417882d1096602f44fc8489032a085c041862114820cac1558df7084102f677e8caf1632188204dc00103a2000c17982f1069a099c5818025039e026c1f98caf04720a8c4fc848919821a242d284c703aa280204dc0010136039c70b87348137000401284b3060e074400182f105e6099c1a681cf09fe30b41678bb700930e5c1f3803389ae126a001c04900060004012803301da044405e81c3038203d409989f903be017404d40f583a203d2088c001004a07440138531038203d40e880271926203c09983cb13f223e40ef8a7714ea15d419e40ed800207440768027192628240ef81e513f204cc1bb40ed81a6005c000802503a202f40e181c101da03d60e78ca517e903b60e8813311221a3c4fc81df1de102f61a68e87122e121c12a85050a4e3222019c04900be168c0248025006602e653b803b013729dc2668a7c80cf074464f8ca307da088404d80a702ca42ec6d6880500b10126000891a80670b84456402783a23a1c6678916802f017c39f400383a208340138001004a24fc53b803b0006005c53e4003804a29dc000893f03a2203c1268003079608b453a84ed0bf200541b58a7f0d12147c5d08db4800724fc01d8bf51d0e29e47f281170005009e0e8820d0002009449f8a77004e29f45eb8d2917463a1a013c03b002f146c02f837e80030e5c0e88001004e01f477f8017188615440a28540804f0004267801703a200941cb851d0066009c126807107a20f34024800f1702382403380f101720bc4628823f069617dc2d18fab0a720fcc26d85771d6102e60e883970a3a0934038804901e2133c2cd83cd07a2074c05c8fab014e148476885188173038c1f9817d0361019e0e8854b0a8218841788fab026e40040e940498b6a0d6a013c1970aaa01941ad802708b900ce0e883970002147400b8025040200cc0cb83151afe02f403d8ef7004e0fcc18d811e806708041cb81d10a3a083c1e883cd1c120bc413081d3074a33646ff84df17c5000604e8000805f28d42d68a388003019c0004021817200bc17083568003074401280490002008401983d306de234c50780dd88e22392000c00100cf00cc06a80170b450006024806703a2005c6218021079a00cc012858513122644000899280cf07440248021079a00cc00b802501a6019c62380b51f5603740e881651b6e03b44fc40dd9422261434a8a0c80cf034c0e8804900420f340198017016a029c03382dd0b4603746db82db13f22ecc08880ed845e069a06ec0ab02ca339c0508123027a27a2033c1d1002e012401083cd016a025c053806b00120fdc038846d0066016c012839700ce02ac5698083052213742b6832b0b4633647a3853906a60adc24f406783a200840358ef700e2) (ReplayFast.packedGroup 6 0x9bc019802500560abc2dc858f03d2009c0d0840b090a048401b8c0720b63454059825b153a0e645484037805635fc6c3818a8053009401582af09aa00940158027055e004466282630b7a308c10d8842802300ac157840b04de00cc013802508f6002418c841301c600dc2dc8165002200a401d82f4802309bc008803b843e0c5a01bc26f08f6009c0128037033e00a404e8010806f02742d14033804e0094141402b89ae09ba013c26f031a05840904025813a11fc137847b09ae108c0128029055e102c61180790cbe081c10f82a6804b09bc1f584d708460abc215847b0a56102c31081e70412050405b865f02aa087c1198a08804300fc1bf401f808e0cc200cc05717b1005e22e8b0904de01f41408ded03e2005c426835e802f117403c826f04690046008845d062a121426b842d08460abc26a879f002e006443d80fd135e0e644d54019885a10ac172829b0c41005e09e812304750046008845d090a10b46ac401185060a0411d88d5001b04943f6400b849e36b2002cd95067205ca001c1d1000204b427384e3000a000c0058c9f194600342cf81c903961074033805101c201642c58620801b0c9c0e8800d0cf6094a006cbb105e1002e0e783590619000e00281d1000204b45fa82f305e20af4001800b0c4207045e484e909ce174426e807306563c7c5a98f2908c60042005c00303a200040968bf509d2139c0e5800b0c4208541958c488007000c000400583a2000409684e709c63a1c179800d049a18842e88b19002e073c1c98005034a24b200bc1d1092500360e88001025a127400081d1025a3a1c179800389d2139c310858b09b900060e880250002003400b809d003212cc18381fb0a060dcc00f80d3101e154c345800306ba0bc40108c9f13f20b4c0138211028d009e17884cf069e1734098812b026a0b22010c2f1072e3c8428e841c803f009c0008017001a009400c81fb060e0dcc28181d1013a1a2c00f800305e2099c82d855306ba203c12184b31a56327c4fc8a4b05a600ac01080dd196e022c62d88ea805700040e8800d00320274012880f03f60c1c281868b1a56327c4fc82d30b5615f41f680e6804f005c3948001004a0064259873103a2018c00683af0e0214f438584cb0d7219f457586f11ee63bb46a38a0311a9006604e8018803f07441798f09122d005e00683970a3a0804013801f00020034012830706e6005c259830703a20b74407850d0056074418385030aa613943458c2d05ba101450b803306c6051c52e82551fe20c1416780a106ca16ac4f34033942e101416e82cb06da02840a385ab14ba0d947f8891280570c1c28181d10d1604f424190b70721009e0b7801f802e07441008554803332ec00bc001001a00940fd400d804a000400c81cf001a08040008019003e0934006803706e2009423181d1001200ec01e8055002e009c2fb802b11aa1bac56c80c9193e2fd46e0803306460bbc13e83491c46071471540338b460ccc0d5402b97723bcc5d68ec3038e33ec1a48bcf01620b740158308804f339c1cb807f1fee2d1407783e50065005e00081d1001200dc006803b18fe009c02e816d0bc60b7400b8c93126601da00bc00d03a20024013805d02da178c16e800100322fd463f8037002e017c0418165067e053a041c00107da385a02fc2dd097642f44834017802e017c06181e30235017600682dd0002007c1268037001a31fc2fb81d10012006401d803d004e2fd41778371072e23542ee805d14863d2c041844519f63bbc0158c4d0191020e5cc840d1d862b7c7b84027801a31fc00081d10012006400f824d006e00ec01e8371193e328c16e88d50bba3ebc2fb802704f601741a48b0280bb03342d181f6804f09342fb82dd11aa00040138ee300be168c0d5405583a204f402a80e905762f645fa8c9f19460b741908e4a807b0024267854b047e2edc64982af18460c2a01dc00100323d92006c01900023d9400f800d03a2000c178824d11aa009415d8c4104e5003600c8001007624b401d801f049a00640e88009000200342dc8bf509ae0bc415d82af083603bc814400d803e0dc412681d10012003201dc03b006e007c1b8824d03a2002464f803d00ba00362cc840d0d9e003420d82a880bb160c00c85b8807b160c00c85b9003200042cc83a28077133c0008019004a007c23181d1001200ec00182f1069e15640c28bb7081500ee267801f06e2000400c802508c60744004803b0b06327c5fa82f1055e0d3c5db818480770064000839703a216e42cc803b1d0e0bc42af8c4d0ab100ee64985311c9a150201bc09d00020064012801f08c6074401d800305e200dc2678240806f007c01d800303a20bcc82d82d1049a00640048001007a039c07283ed014e327c01b88e50f3e0ad41a287fe807b007c01d800303a20bcc00c8001007a34ac64f403d81ce00b448480af138900ee00f824d0032074400480011a56039464f80e717ea0fb410182e30bee0a9c01bc1d1125a324c0b2401f803200040128282803302740e8800900020ef42aa824d0032000c17982f1003e00dc04d808309fe30b401d8589069e039c07283e705ea082a01dcbb70076133c228403b872e126c1f380e6806f07442aa8019000600dc179401f803e017c39a40378d1615b4310401f83a2320c2aa801900060bcc1de80010c42))) (q (ReplayFast.packedGroup 6 0xdc48d4015802200a4003801f00ea005401583d11412283c01c803782a637a44d3402b800e007c03a8015002200a401b83cd00562c3401cca09141e05344e44037803e00a401580db016900ae007801f005603540038075002a038c6db849f013a204a00ac00f000e00541b1801f00e200dc0058da717662e7c6ff8e931a3900de01487a5002200dc09288d4806f0054100814717f500ae2d985a2802b20540078007003e01c400a81371aa2002c6d38bb3173d005600a801f800a246a00ac621001e16dc003807100162ecc5cf8dff1b8a088c686400b89ce0002002c00702de001400785b700b6039400580bf00720054002805b01ca003c00580bf1836285200ac02905fa2722005c00500b6003c005803901ce001c00a801f0056039401480e70102034401d800704920d3427f8255060a0b3c2938c2d0be6029477b82c50b85007e02d80e7001e002c00280070a9e36dc1f684d0802b003c02d80e50016001401480e70102034401b90350072001c06983ed003e00f42a785b11b6e083450583d7122e286c00a8636807b003c02d80e50016001401b800500b6039481a80390052001c06984c30006282c1eb80150c6e283200fc00f000a016c072800b0052039c04080d1003e00de27f802904020b7404a83491676129c7f8401f801e001400f805b01ca00a4073808101a2002c1f382ed05e207d426b84ad09363bdc00385470a9e13fc077841902fe322435d855b1486095200fc05b006e039a002c05b01ce003c17d800b0072016c07380e50102003c0148007049a0fb400f81cf01a22d54002834d059e0c140d6400580b6039401480e7001e0fb400f8007049a073c2048b55142e1b0c27284e701aa09240058f650166159c201831703fe0bdc11e8201045611cc16881e91ea2049c15680050fd9002e02d80e7001e001c005803d049a0fb4258403d81ce001c0fd80fb152e2d4c2848190801700e4007852b001636f41b6400b807a003c27f805b01ce03940408029001600e400380d307da0f146d2868b14160f5c0e880150c6e273c0a48a1a807b16dc007403980b603940278029000e003c01c824d027603cc02480e68077039c1f68007049a10240e785b1098500e6003816f01ca039c0278037800e00ae1f68d7a801f003c1a180070056284401b83cf0ae500de0078a0f01ca039c48d814b02a240144d3402b801e283c003853b00560394073891b01022a5c0a5815119ae269a015c00f0686001c03a806b005628341cd85728057284c27785af000e034c28b84070d361b0429f400f800e034c015800f09aa246c50883cd078e282c506821d0d2a00ce4b980db130900b604e88da801f00ac26a800700b60934007809d062d003e01580e501ce0204014800f00163d9400380ab013a00ca007c0e7000e00ac014802d001e039404080ab049a05942dc80371b5a00e467381b50006208201cc007049a0c5a01bc0291eca00cc09189c880670e54410402d81ca039c040802b000e02ac1268029039e007c204827116a62d5406881651eca285c31580a08057001c1e883cb0056246c5058a1301a611dc118402b800e0f4448d800707a20f2c5098a0b01ca039c04080290016034c11884f709a228042d480390a0a07445d14029833e009e04e85a302f5009609281768027168c599834d027d00460b78006801f001c1f68013049a00b428881bc8013111c28f8380800f009c13784ad000e009401583db089a126c007831901120022007c26f004a0f6c23d8f8d001e004409b85810c42029c2a580c10cbd00461378027004a0a8427284df000e01a45828b651f1a2dbc037802903fa06a4008820105ba152c6568ecd05ea0594003802700d200945828b650b8d00460128007004e01a413783db1f1a0a5c5828b6f013a004406a8f8e8023009c012800700d22dbc0088594805302741378027095a00941ed802b000e01a4037844d09360b4401982e91f1a003c71880f705ca411407c803707ce00a45828b6f00b611b401d819f108e035445d8f4f0c8900ee007865f04de009c012800700d22c145b28b6f00b611b406a815d0c7e2bac3788edd0ffd00de003802700d2009406f81e70c4100ce1378027004a0f6c15084e50052137c23d800700d22c145b7801102f235f4176820105ba16340b2810f013d00a60128b6504de3e34003802700d22dbc25682cd002231d40498d490d9217547924027802211d40128cbd01c90096008808c801302140714007800e02742aa400784de00940328009002211740ac804d0d8e036c66a807b182a0e3c6368b6501aa001c26f84e5173e0fcc2b3802904020b7401381028053004422e838f0a2a05641378065062a002401480d1033206fc10682f10b2900a6008845d02b2335406a826f062a35fc086820d08b1009e10082dd0a9605c42c6402588ea0046019826f002200ac0d0806d1a5a0b0c04b831905be000401280270b7205944094027802206841378423005601b469680a51ed60b0c019809706322ebc28884e109be0b7c0008c071662169c0f4820101220a740db401184de00cc02d802b0342009c012846d08160abc0088485198a048413184e3006e00a40f482010b72012c01d82ad1846038c64e856300162e2412881fd05120b440638b2b08d604744bb815b0ec618fc3208aeb1dda1fd201dc0110052) (q (ReplayFast.packedGroup 6 0xe0018005000e1e3c7e0867d0cfe2bac3248f731d3e2354467840f08f63792003c0010fd9001600087ed0996001c002802d15b220e401288d502de0e9a002c02d115a000416e800e80030004002802d004e143c10c80090006001c1d38513115a0cec09c40098006001c7d283b501e238e413280ad1c2d001600d800180060a342a582dd0002339c004800b0a260012005c00705ba00046738d7f11aa0a341ce802d11be1e3c43683131bde20545e988388013000c089807f004600c4289800a80030b74146800d00020022006c003013a001c289828e801301fc002c5e110da11e44d88f1b0175000604e80070006001411f834b0a96013c16e8001072e0a34008808f195a38347608d4f066a0032000c00503a200042738009039a033a008c005063e2b8c40a800109c6139c274826b1baa021a007c00f115a1fb4002809d0006001c00888df168a31fc0298ad9072e20e42b589191236284c4288ecf07ce00d424d84d9074e035412684251f91004600888df0f1e001c6f788388023003c456800711be1e3c3f68b2d12322142007c35500350036001827e801702740a14009813a04b2001c1eb11aa00140018734800f001439a40038006049400340039c5e225400281eb099e27241d88933000a000c0f584cf076200446f48bd318fe0edc70c4003813a000c00381eb11aa04a444a4003800e07ac46a815f000a002400181eb099e179c0058375059607cc353826d058e0d34006400b8016047400781eb11aa001c25f88ad02ee2dec41c867b10d9003e0028009099e168c006c1470209002e00281eb11aa179c0048003099e002c00785a3028e09e400684471335003e65a8d6317dd003600284cf0b46051c13c89808017001c00181eb084e2352004c005099e002c0f58b5300120ec446a84d71381002e0028009000607ac26783b1059607ac059800711aa36cc32c86fb19ee2252004c5e701663424003c4cf0fd9000e26b809d001a002c00381eb0006002429481f903ad0026005800d001e001c0f580091f2a075c00684cf00160b440f588d5097e14cc50b8013098237047a8830f0145004e006852f0006001c0f588d505ca0054009802e802b133c005800705a207ac46a80dd07561ffa004c00506ea07ac26780fb214a312c25b8a1701aa0284108842880071884006800f05e6005400185d10011000e00184e70013000440a40038c42079c0f584cf18961b0c7ca83ed000623cc00440158a52369c5c181e6801b133c0f588d5001a04f415f832c801b001c0f588d5099e004c00689d0802711c4467400f83d6001c24284cf11aa003c09781e11ebe3d54281854d1802161c4e0400f83d6004a005c1eb000e002c242800f0035004e1c681ba801f07ac2678d6f03d206ec00b83068017027426b801503d6133c0078621167e0fb45358d9f0016312c1c984d31862015c202814b05fa2432005c00506ea188459f84cf0a52060c12b800a801f001400a82f30652372c1f68c9902160bc40f584cf0c420ee40ba8ebf0526003c2808c2d002602a200ac007002a006400dc09d0c4100665208d88802b001c0f588d5092e123c1f784d7013a18845238a411ed204642248d7d07262702003c09d000e123c24a84d7092e041c3104007802a135c0f580070549005626b801b0032005407d836f000a07ec1ba81eb11aa133c7fe839d142e261c13c84651b82035c64b401b803207ac0fd80fb06de341a00cc01503d6235400c9035138207ac00c9035060e0274281801a803307ac2478495003203145248433013a006e1b78b348033001400a81eb11aa133c00c82f103de007400d85450a9e0e2c21782348037307c00d401d891e125421990450869006e0f582c0803307ac46a8015013a123c24a80190b8a307c21984971842381a00cc005060e140c1b781ed030e0e74584847d00c2097468d40138026095a00ac4cf03d604f415c82b3057e005400d84d70031006e0f5852905f100660028015099e07ac09e82bb076212cc04e800505d607ac46a84cf04ae0e7420e8d1b08f900560f58019002a0dbc14a401984920c4200ac1eb099e123c24a8435003206e2008c0051dfe0cda007c005009a3a3a005c005075100260028710800f429c002c0150022001400380d3123601ac0048f9516a60f2463c8a0b1422035412b821d01b625ca004c007000a246c03a800f141a00744e480430036283c00f8a1109fe16dc6168a17029a002450486991b4e07b4332800a803f006c507801d13922834007851719521a64332801f0ab616cc6d0859d142e14c4005c00b0082280200fca0d0a2e14ec00e89c90086001c06980d507f9006e00e89c9002200a400d82a306c9006e506801b000e001448d83d11422145c00e89c90086005411c80d30366280400f80211309007e003800512360f44508800f0492076c505801501a6036c127897301aa087200dc007000a246c1e88a11001e09240ed8a0b0cc2198c5a5869700363d84019401d941a001c002891b00e201ac03a801504720044007802901a637a409e813b134e0a8c1a6826d036227e400e801f0492135c25681db07a2113c5058a1107ce145c0718579172e16a406a868917d216945008b9f035d007e0148011027a0a8c50680150472001c507801f14120aec15f8a01065a011429184af0365007e0148011000a) (ReplayFast.packedGroup 0 0x400182dd115900060168001001d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22035 : (runProg 6 (evenMask 217) (s22035,get4 s22035 0) p22035).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h24 h39 h60 h64 h76 h80 h88 h102 h103 h104 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4637 u39 39) u60 60) u103 103) u124 124)
  have u81 := (R (R (R (R Z4638 u39 39) u60 60) u103 103) u124 124)
  have u33 := (R (R (R (R Z4639 u39 39) u60 60) u103 103) u124 124)
  have u97 := (R (R (R (R Z4640 u39 39) u60 60) u103 103) u124 124)
  have u63 := (R (R (R (R (R Z5836 u39 39) u60 60) u103 103) u124 124) u127 127)
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u61 := (R (R (R (R Z6303 u16 16) u24 24) u80 80) u88 88)
  have u125 := (R (R (R (R Z6304 u16 16) u24 24) u80 80) u88 88)
  have u40 := (R (R (R (R (R Z7426 u16 16) u24 24) u80 80) u88 88) u104 104)
  have u128 := (R (R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80) u88 88)
  have good : Claims4 f s22035 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5310 u60 60) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1039,(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),Z1039,Z1039⟩,(R u40 Z2050 40),(R (R Z3179 u61 61) u64 64)⟩,⟨⟨(R u65 Z221 65),Z5657,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1341,(R (R Z7646 u24 24) u88 88),Z1341,Z1341⟩,Z2279,Z3617⟩,⟨⟨(R u12 Z475 12),(R (R Z6752 u24 24) u88 88),(R u12 Z475 12),(R u12 Z475 12)⟩,(R u93 Z1489 93),(R u113 Z2550 113),(R (R Z4760 u39 39) u103 103)⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z7064,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,(R Z1789 u33 33),Z2775,(R (R Z5145 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5412 u60 60) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1127,(R (R Z7440 u16 16) u80 80),Z1127,Z1127⟩,Z2159,(R u128 (R (R Z3312 u124 124) u127 127) 128)⟩,⟨⟨(R u102 Z286 102),(R (R Z5705 u60 60) u124 124),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1359,(R (R Z7679 u24 24) u88 88),Z1359,Z1359⟩,(R u45 Z2332 45),Z3694⟩,⟨⟨(R u12 Z517 12),(R (R Z6784 u16 16) u80 80),(R u12 Z517 12),(R u12 Z517 12)⟩,(R u93 Z1528 93),(R u49 Z2590 49),Z4831⟩,⟨⟨(R Z930 u81 81),(R (R Z7173 u16 16) u80 80),(R Z930 u81 81),(R Z930 u81 81)⟩,(R u40 Z1824 40),(R Z2836 u103 103),(R (R Z5190 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5500 u60 60) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1170 u24 24),(R (R Z7489 u24 24) u88 88),(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z2197,Z3433⟩,⟨⟨Z334,(R (R (R (R Z5765 u39 39) u60 60) u103 103) u124 124),Z334,Z334⟩,⟨Z1400,Z7739,Z1400,Z1400⟩,(R u45 Z2383 45),Z3799⟩,⟨⟨(R Z563 u76 76),(R (R Z6819 u24 24) u88 88),(R Z563 u76 76),(R Z563 u76 76)⟩,(R u29 Z1567 29),Z2651,(R (R Z4901 u60 60) u124 124)⟩,⟨⟨Z979,Z7243,Z979,Z979⟩,Z1847,(R u113 Z2933 113),Z5247⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z5605 u60 60) u124 124),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u29 Z1255 29),(R (R Z7569 u24 24) u88 88),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2236,Z3500⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z5840 u60 60) u124 124),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,(R u12 Z1430 12),(R u113 Z2507 113),Z3868⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z6851,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),(R u113 Z2719 113),Z5095⟩,⟨⟨Z1004,(R (R Z7332 u24 24) u88 88),Z1004,Z1004⟩,(R u109 (R u102 Z1906 102) 109),(R Z2995 u124 124),Z5272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5349 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1044 29),(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u40 (R Z2055 u39 39) 40),(R u128 Z3195 128)⟩,⟨⟨(R u65 Z233 65),Z5666,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1345,(R (R Z7653 u24 24) u88 88),Z1345,Z1345⟩,(R (R Z2294 u76 76) u124 124),Z3632⟩,⟨⟨Z495,(R (R Z6764 u16 16) u80 80),Z495,Z495⟩,Z1500,(R u113 Z2554 113),Z4772⟩,⟨⟨(R Z776 u77 77),(R (R Z7076 u16 16) u80 80),(R Z776 u77 77),(R Z776 u77 77)⟩,Z1811,(R u102 Z2779 102),Z5155⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5440 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1139,(R (R Z7448 u16 16) u80 80),Z1139,Z1139⟩,Z2175,(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨Z290,(R (R Z5726 u39 39) u103 103),Z290,Z290⟩,⟨Z1380,Z7694,Z1380,Z1380⟩,(R u45 Z2339 45),Z3722⟩,⟨⟨Z531,(R (R Z6789 u16 16) u80 80),Z531,Z531⟩,(R u93 Z1532 93),(R u113 Z2604 113),(R (R Z4851 u39 39) u103 103)⟩,⟨⟨(R Z934 u81 81),(R (R Z7191 u16 16) u80 80),(R Z934 u81 81),(R Z934 u81 81)⟩,Z1828,Z2840,Z5211⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5534 u39 39) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1190,(R (R Z7501 u24 24) u88 88),Z1190,Z1190⟩,Z2211,Z3452⟩,⟨⟨(R Z348 u103 103),(R (R Z5786 u60 60) u124 124),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1409,Z7776,Z1409,Z1409⟩,(R u45 Z2395 45),Z3816⟩,⟨⟨(R u12 Z573 12),(R (R Z6824 u24 24) u88 88),(R u12 Z573 12),(R u12 Z573 12)⟩,(R u93 Z1581 93),Z2666,Z5062⟩,⟨⟨(R Z984 u81 81),(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),(R Z984 u81 81),(R Z984 u81 81)⟩,Z1854,Z2952,Z5254⟩⟩,⟨⟨⟨Z173,(R (R Z5626 u39 39) u103 103),Z173,Z173⟩,⟨(R u93 Z1286 93),(R (R Z7574 u24 24) u88 88),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2240,Z3536⟩,⟨⟨(R u1 Z408 1),(R (R Z5854 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1450,(R u113 Z2515 113),Z3876⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z6867,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,(R (R Z1734 u33 33) u38 38),Z2743,Z5115⟩,⟨⟨Z1018,(R (R Z7341 u24 24) u88 88),Z1018,Z1018⟩,(R u102 Z1967 102),(R u63 Z3016 63),(R (R Z5286 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5379 u60 60) u124 124),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u93 Z1082 93),(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u109 Z2115 109),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R Z270 u38 38),(R (R Z5681 u39 39) u103 103),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1350,(R (R Z7657 u24 24) u88 88),Z1350,Z1350⟩,(R u109 Z2314 109),Z3642⟩,⟨⟨Z505,Z6772,Z505,Z505⟩,(R u29 Z1504 29),(R u113 Z2558 113),(R (R Z4791 u39 39) u103 103)⟩,⟨⟨Z901,(R (R Z7108 u24 24) u88 88),Z901,Z901⟩,(R Z1815 u97 97),(R u63 Z2796 63),(R (R Z5170 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5462,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1144 u88 88),(R (R Z7456 u16 16) u80 80),(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z2182,Z3333⟩,⟨⟨Z294,Z5732,Z294,Z294⟩,⟨Z1388,Z7716,Z1388,Z1388⟩,(R u109 Z2359 109),Z3760⟩,⟨⟨Z555,Z6799,Z555,Z555⟩,(R u93 Z1536 93),(R u113 Z2614 113),(R (R Z4876 u39 39) u103 103)⟩,⟨⟨(R Z960 u17 17),(R (R Z7199 u16 16) u80 80),(R Z960 u17 17),(R Z960 u17 17)⟩,Z1832,Z2867,Z5231⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R (R Z5563 u39 39) u60 60) u103 103) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1194,(R (R Z7508 u24 24) u88 88),Z1194,Z1194⟩,Z2222,Z3460⟩,⟨⟨(R Z352 u103 103),(R (R Z5821 u39 39) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,Z1413,(R u109 Z2421 109),Z3830⟩,⟨⟨(R u12 Z580 12),Z6832,(R u12 Z580 12),(R u12 Z580 12)⟩,(R u93 Z1593 93),(R Z2675 u124 124),Z5067⟩,⟨⟨Z989,(R (R Z7300 u16 16) u80 80),Z989,Z989⟩,Z1864,Z2979,Z5261⟩⟩,⟨⟨⟨Z180,(R (R Z5635 u60 60) u124 124),Z180,Z180⟩,⟨(R u93 Z1299 93),Z7599,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u12 Z2246 12),Z3574⟩,⟨⟨(R u65 Z446 65),(R (R Z5869 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1464 u76 76) u124 124),(R u49 Z2525 49),Z3880⟩,⟨⟨(R Z722 u77 77),(R (R Z6886 u16 16) u80 80),(R Z722 u77 77),(R Z722 u77 77)⟩,(R u102 Z1750 102),Z2764,Z5125⟩,⟨⟨Z1025,Z7351,Z1025,Z1025⟩,(R (R u102 Z1972 102) u104 104),Z3045,Z5292⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5399,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1105,(R (R Z7434 u16 16) u80 80),Z1105,Z1105⟩,(R u109 Z2128 109),(R u128 Z3305 128)⟩,⟨⟨(R u102 Z282 102),(R (R Z5690 u60 60) u124 124),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1355,(R (R Z7673 u24 24) u88 88),Z1355,Z1355⟩,(R u109 Z2322 109),Z3651⟩,⟨⟨(R Z509 u76 76),(R (R Z6780 u16 16) u80 80),(R Z509 u76 76),(R Z509 u76 76)⟩,(R u29 Z1508 29),(R u49 Z2586 49),Z4811⟩,⟨⟨Z921,Z7138,Z921,Z921⟩,Z1820,Z2817,Z5179⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R (R Z5485 u39 39) u60 60) u103 103) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1148,(R (R Z7470 u16 16) u80 80),Z1148,Z1148⟩,Z2186,Z3352⟩,⟨⟨Z328,(R (R Z5740 u60 60) u124 124),Z328,Z328⟩,⟨Z1392,Z7723,Z1392,Z1392⟩,(R u109 (R u102 Z2363 102) 109),Z3767⟩,⟨⟨(R Z559 u76 76),Z6807,(R Z559 u76 76),(R Z559 u76 76)⟩,(R u29 Z1556 29),Z2626,(R (R Z4886 u60 60) u124 124)⟩,⟨⟨Z969,(R (R Z7232 u24 24) u88 88),Z969,Z969⟩,(R u40 Z1836 40),(R (R Z2889 u88 88) u104 104),Z5240⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5596,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1198 u88 88),Z7519,(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z2230,Z3465⟩,⟨⟨(R u40 Z366 40),(R (R (R (R Z5829 u39 39) u60 60) u103 103) u124 124),(R u40 Z366 40),(R u40 Z366 40)⟩,(R u12 Z1421 12),(R u128 Z2473 128),Z3855⟩,⟨⟨(R u12 Z589 12),Z6842,(R u12 Z589 12),(R u12 Z589 12)⟩,(R (R Z1628 u24 24) u64 64),(R u49 Z2682 49),Z5075⟩,⟨⟨Z997,(R (R Z7308 u24 24) u88 88),Z997,Z997⟩,Z1868,Z2991,Z5266⟩⟩,⟨⟨⟨(R Z189 u76 76),Z5645,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1328,(R (R Z7637 u24 24) u88 88),Z1328,Z1328⟩,(R u12 Z2260 12),Z3591⟩,⟨⟨Z459,(R (R Z6736 u24 24) u88 88),Z459,Z459⟩,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R u49 Z2529 49),Z3884⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z6976 u24 24) u88 88),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,(R u102 Z1755 102),Z2771,Z5132⟩,⟨⟨Z1035,(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),Z1035,Z1035⟩,(R (R u102 Z1976 102) u104 104),(R Z3049 u124 124),Z5299⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5324 u60 60) u124 124),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z1040 u88 88),(R (R Z7412 u16 16) u80 80),(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u40 (R (R Z2051 u38 38) u39 39) 40),(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R u65 Z226 65),(R (R Z5660 u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1342,(R (R Z7647 u24 24) u88 88),Z1342,Z1342⟩,(R (R Z2291 u76 76) u124 124),Z3618⟩,⟨⟨Z478,Z6753,Z478,Z478⟩,(R u93 Z1490 93),(R u113 Z2551 113),Z4761⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z7066,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,Z1799,(R u102 Z2776 102),Z5146⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5413,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1128,(R (R Z7444 u16 16) u80 80),Z1128,Z1128⟩,Z2164,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨Z287,(R (R Z5709 u39 39) u103 103),Z287,Z287⟩,⟨Z1360,(R (R Z7683 u24 24) u88 88),Z1360,Z1360⟩,(R u45 Z2333 45),Z3708⟩,⟨⟨(R u12 Z518 12),(R (R Z6786 u16 16) u80 80),(R u12 Z518 12),(R u12 Z518 12)⟩,(R u93 Z1529 93),(R u49 Z2591 49),(R (R Z4835 u60 60) u124 124)⟩,⟨⟨(R Z931 u81 81),Z7177,(R Z931 u81 81),(R Z931 u81 81)⟩,(R u40 Z1825 40),(R (R Z2837 u103 103) u127 127),(R (R Z5200 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5503 u60 60) u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1172 u24 24),Z7490,(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z2198,Z3434⟩,⟨⟨Z340,(R (R Z5766 u39 39) u103 103),Z340,Z340⟩,⟨Z1406,Z7748,Z1406,Z1406⟩,(R u63 (R u45 Z2385 45) 63),Z3800⟩,⟨⟨(R u12 Z567 12),(R (R Z6820 u24 24) u88 88),(R u12 Z567 12),(R u12 Z567 12)⟩,(R u63 (R u29 Z1568 29) 63),Z2660,Z5057⟩,⟨⟨Z980,Z7284,Z980,Z980⟩,Z1848,(R u113 Z2934 113),Z5248⟩⟩,⟨⟨⟨Z160,(R (R Z5609 u39 39) u103 103),Z160,Z160⟩,⟨(R u29 Z1261 29),(R (R Z7571 u24 24) u88 88),(R u29 Z1261 29),(R u29 Z1261 29)⟩,Z2237,Z3505⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z5841,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,Z1440,(R u113 Z2508 113),Z3873⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z6863,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,(R u128 Z1639 128),(R u113 Z2720 113),(R (R Z5099 u60 60) u124 124)⟩,⟨⟨Z1005,(R (R Z7336 u24 24) u88 88),Z1005,Z1005⟩,(R u102 Z1956 102),(R Z2996 u124 124),(R (R Z5274 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5360 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1070 93),(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u40 (R Z2056 u38 38) 40),(R u128 Z3199 128)⟩,⟨⟨(R Z244 u77 77),Z5667,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1347,(R (R Z7654 u24 24) u88 88),Z1347,Z1347⟩,(R u45 Z2298 45),Z3633⟩,⟨⟨Z502,Z6765,Z502,Z502⟩,(R u29 Z1501 29),(R u113 Z2555 113),(R (R Z4776 u39 39) u103 103)⟩,⟨⟨Z883,(R (R Z7083 u24 24) u88 88),Z883,Z883⟩,(R (R Z1812 u97 97) u103 103),(R u102 Z2780 102),(R (R Z5165 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5443,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1140,(R (R Z7450 u16 16) u80 80),Z1140,Z1140⟩,Z2176,Z3317⟩,⟨⟨(R u102 Z291 102),(R (R Z5728 u39 39) u103 103),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1383,Z7698,Z1383,Z1383⟩,(R u109 Z2356 109),Z3756⟩,⟨⟨Z550,Z6793,Z550,Z550⟩,(R u93 Z1533 93),(R u113 Z2605 113),(R (R Z4856 u60 60) u124 124)⟩,⟨⟨Z936,(R (R Z7193 u16 16) u80 80),Z936,Z936⟩,(R u40 Z1829 40),(R u40 Z2843 40),(R (R Z5219 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5543 u39 39) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1191,(R (R Z7505 u24 24) u88 88),Z1191,Z1191⟩,Z2212,Z3454⟩,⟨⟨(R Z349 u103 103),(R (R Z5817 u39 39) u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1410,Z7778,Z1410,Z1410⟩,(R u63 (R u45 Z2398 45) 63),Z3818⟩,⟨⟨(R u12 Z574 12),(R (R Z6825 u24 24) u88 88),(R u12 Z574 12),(R u12 Z574 12)⟩,(R u93 Z1582 93),Z2667,Z5063⟩,⟨⟨(R Z985 u81 81),(R (R Z7296 u16 16) u80 80),(R Z985 u81 81),(R Z985 u81 81)⟩,Z1858,Z2965,(R (R Z5255 u60 60) u124 124)⟩⟩,⟨⟨⟨Z174,(R (R Z5628 u39 39) u103 103),Z174,Z174⟩,⟨(R u93 Z1287 93),(R (R Z7575 u24 24) u88 88),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2241,Z3540⟩,⟨⟨(R u65 Z434 65),(R (R Z5857 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1460 u76 76),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3877⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z6869,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,(R (R Z1735 u33 33) u38 38),Z2749,Z5116⟩,⟨⟨Z1019,Z7344,Z1019,Z1019⟩,(R u102 Z1968 102),(R u63 Z3018 63),(R (R Z5288 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5393 u39 39) u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1083 93),(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u109 Z2116 109),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z275,(R (R Z5683 u39 39) u103 103),Z275,Z275⟩,⟨Z1352,(R (R Z7667 u24 24) u88 88),Z1352,Z1352⟩,(R u109 Z2315 109),Z3644⟩,⟨⟨(R Z506 u76 76),Z6774,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u29 Z1505 29),Z2574,Z4795⟩,⟨⟨(R Z907 u17 17),(R (R Z7109 u24 24) u88 88),(R Z907 u17 17),(R Z907 u17 17)⟩,(R (R Z1817 u97 97) u103 103),(R u63 Z2802 63),Z5174⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5465 u39 39) u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1145 u88 88),(R (R Z7459 u16 16) u80 80),(R Z1145 u88 88),(R Z1145 u88 88)⟩,Z2183,Z3337⟩,⟨⟨Z300,(R (R Z5735 u60 60) u124 124),Z300,Z300⟩,⟨Z1389,Z7718,Z1389,Z1389⟩,(R u109 (R u102 Z2360 102) 109),Z3762⟩,⟨⟨Z556,Z6800,Z556,Z556⟩,Z1553,(R u113 Z2615 113),(R (R Z4879 u39 39) u103 103)⟩,⟨⟨(R Z962 u17 17),Z7210,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1833,(R u128 Z2868 128),(R (R Z5232 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5564 u39 39) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1195 u88 88),(R (R Z7509 u24 24) u88 88),(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z2223,Z3462⟩,⟨⟨Z353,(R (R Z5824 u39 39) u103 103),Z353,Z353⟩,Z1414,Z2435,Z3847⟩,⟨⟨(R u12 Z581 12),Z6833,(R u12 Z581 12),(R u12 Z581 12)⟩,(R Z1604 u127 127),(R Z2676 u124 124),Z5069⟩,⟨⟨Z991,(R (R Z7301 u16 16) u80 80),Z991,Z991⟩,(R Z1865 u104 104),Z2982,Z5262⟩⟩,⟨⟨⟨Z183,Z5636,Z183,Z183⟩,⟨(R Z1304 u81 81),Z7618,(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u12 Z2249 12),Z3575⟩,⟨⟨(R u65 Z447 65),(R (R Z6716 u16 16) u80 80),(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1465 u76 76) u124 124),(R u49 Z2526 49),Z3881⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,(R u102 Z1751 102),(R u102 Z2768 102),Z5127⟩,⟨⟨Z1029,Z7393,Z1029,Z1029⟩,(R (R u102 Z1973 102) u104 104),(R (R Z3046 u124 124) u127 127),Z5294⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z5400 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1114,(R (R Z7435 u16 16) u80 80),Z1114,Z1114⟩,(R Z2133 u97 97),(R u128 Z3306 128)⟩,⟨⟨(R u102 Z283 102),Z5694,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1356,(R (R Z7674 u24 24) u88 88),Z1356,Z1356⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3689⟩,⟨⟨(R Z511 u76 76),(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),(R Z511 u76 76),(R Z511 u76 76)⟩,(R u29 Z1509 29),(R u49 Z2587 49),(R (R Z4818 u39 39) u103 103)⟩,⟨⟨Z926,Z7141,Z926,Z926⟩,Z1821,Z2820,(R (R Z5180 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5486 u39 39) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1164,(R (R Z7474 u16 16) u80 80),Z1164,Z1164⟩,Z2187,Z3359⟩,⟨⟨Z329,(R (R Z5747 u60 60) u124 124),Z329,Z329⟩,⟨Z1394,Z7734,Z1394,Z1394⟩,(R u109 (R u102 Z2364 102) 109),Z3771⟩,⟨⟨(R Z560 u76 76),Z6812,(R Z560 u76 76),(R Z560 u76 76)⟩,(R u63 (R u29 Z1557 29) 63),Z2628,(R (R Z4891 u60 60) u124 124)⟩,⟨⟨Z970,(R (R Z7234 u24 24) u88 88),Z970,Z970⟩,(R u40 Z1837 40),(R u49 Z2895 49),Z5243⟩⟩,⟨⟨⟨Z141,(R (R Z5600 u39 39) u103 103),Z141,Z141⟩,⟨(R Z1199 u88 88),Z7552,(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2232,Z3489⟩,⟨⟨Z380,(R (R (R (R Z5832 u39 39) u60 60) u103 103) u124 124),Z380,Z380⟩,Z1424,(R (R Z2483 u80 80) u104 104),Z3857⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z6843,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,(R (R Z1629 u16 16) u64 64),(R u113 Z2708 113),Z5081⟩,⟨⟨Z998,Z7309,Z998,Z998⟩,(R Z1869 u104 104),Z2992,(R (R Z5269 u39 39) u103 103)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z5647 u60 60) u124 124),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1335,(R (R Z7638 u24 24) u88 88),Z1335,Z1335⟩,Z2269,Z3613⟩,⟨⟨(R u12 Z460 12),Z6743,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u93 Z1484 93),(R u49 Z2530 49),Z3885⟩,⟨⟨(R Z750 u13 13),Z6989,(R Z750 u13 13),(R Z750 u13 13)⟩,(R u102 Z1756 102),(R u102 Z2772 102),(R (R Z5135 u60 60) u124 124)⟩,⟨⟨(R Z1036 u88 88),(R (R Z7400 u16 16) u80 80),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u40 Z2047 40),(R (R Z3050 u124 124) u127 127),(R (R Z5300 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5332 u39 39) u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1041 u88 88),(R (R Z7413 u16 16) u80 80),(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u40 (R (R Z2052 u38 38) u39 39) 40),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u65 Z227 65),Z5661,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1343,(R (R Z7648 u24 24) u88 88),Z1343,Z1343⟩,(R (R Z2292 u76 76) u124 124),Z3619⟩,⟨⟨Z491,Z6757,Z491,Z491⟩,(R u93 Z1493 93),(R u113 Z2552 113),(R (R Z4765 u60 60) u124 124)⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,Z1800,(R u102 Z2777 102),(R (R Z5149 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5415 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1131,(R (R Z7446 u16 16) u80 80),Z1131,Z1131⟩,Z2166,(R u128 (R Z3314 u127 127) 128)⟩,⟨⟨(R u102 Z288 102),(R (R Z5714 u60 60) u124 124),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1375,Z7688,Z1375,Z1375⟩,(R u45 Z2335 45),Z3710⟩,⟨⟨(R u12 Z519 12),(R (R Z6787 u16 16) u80 80),(R u12 Z519 12),(R u12 Z519 12)⟩,(R u93 Z1530 93),(R u113 Z2602 113),(R (R Z4841 u39 39) u103 103)⟩,⟨⟨(R Z932 u81 81),Z7181,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1826,(R (R Z2838 u103 103) u127 127),(R (R Z5205 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5506 u60 60) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1186,Z7495,Z1186,Z1186⟩,Z2199,Z3437⟩,⟨⟨Z343,(R (R Z5776 u60 60) u124 124),Z343,Z343⟩,⟨Z1407,Z7750,Z1407,Z1407⟩,(R u45 Z2386 45),Z3810⟩,⟨⟨(R u12 Z568 12),(R (R Z6822 u24 24) u88 88),(R u12 Z568 12),(R u12 Z568 12)⟩,(R u63 (R u29 Z1569 29) 63),Z2661,Z5060⟩,⟨⟨Z981,(R (R Z7293 u16 16) u80 80),Z981,Z981⟩,Z1852,(R Z2942 u125 125),(R (R Z5250 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z5614 u60 60) u124 124),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1278 u17 17),(R (R Z7572 u24 24) u88 88),(R Z1278 u17 17),(R Z1278 u17 17)⟩,Z2238,Z3506⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z5847 u60 60) u124 124),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,Z1441,(R u113 Z2511 113),Z3874⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z6864,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,(R u128 Z1645 128),(R Z2731 u125 125),Z5100⟩,⟨⟨Z1009,(R (R Z7337 u24 24) u88 88),Z1009,Z1009⟩,(R u102 Z1957 102),(R Z2998 u124 124),Z5275⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5370 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1076 93),(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u45 Z2084 45),(R Z3209 u125 125)⟩,⟨⟨Z247,(R (R Z5669 u60 60) u124 124),Z247,Z247⟩,⟨Z1348,(R (R Z7655 u24 24) u88 88),Z1348,Z1348⟩,(R u45 Z2302 45),Z3635⟩,⟨⟨Z503,(R (R Z6767 u24 24) u88 88),Z503,Z503⟩,(R u29 Z1502 29),(R u113 Z2556 113),(R (R Z4781 u60 60) u124 124)⟩,⟨⟨Z894,(R (R Z7095 u24 24) u88 88),Z894,Z894⟩,(R (R Z1813 u97 97) u103 103),Z2782,(R (R Z5168 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5451 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1142 u88 88),(R (R Z7454 u16 16) u80 80),(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z2177,Z3325⟩,⟨⟨(R u102 Z292 102),(R (R (R (R Z5729 u39 39) u60 60) u103 103) u124 124),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1384,Z7699,Z1384,Z1384⟩,(R u109 (R u102 Z2357 102) 109),Z3758⟩,⟨⟨Z551,(R (R Z6794 u24 24) u88 88),Z551,Z551⟩,(R u93 Z1534 93),(R u113 Z2612 113),(R (R Z4860 u39 39) u103 103)⟩,⟨⟨Z941,(R (R Z7195 u16 16) u80 80),Z941,Z941⟩,(R u40 Z1830 40),(R u40 Z2846 40),(R (R Z5227 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5560 u39 39) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1192,(R (R Z7506 u24 24) u88 88),Z1192,Z1192⟩,Z2217,Z3456⟩,⟨⟨(R Z350 u103 103),(R (R Z5819 u39 39) u103 103),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1411,Z7785,Z1411,Z1411⟩,(R u109 Z2409 109),Z3820⟩,⟨⟨(R u12 Z575 12),(R (R Z6826 u24 24) u88 88),(R u12 Z575 12),(R u12 Z575 12)⟩,(R u93 Z1590 93),Z2670,(R (R Z5065 u39 39) u103 103)⟩,⟨⟨(R Z986 u81 81),(R (R Z7297 u16 16) u80 80),(R Z986 u81 81),(R Z986 u81 81)⟩,Z1859,(R Z2970 u60 60),Z5256⟩⟩,⟨⟨⟨Z177,(R (R (R (R Z5629 u39 39) u60 60) u103 103) u124 124),Z177,Z177⟩,⟨(R u93 Z1292 93),(R (R Z7576 u24 24) u88 88),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2242,Z3559⟩,⟨⟨(R u65 Z440 65),(R (R Z5860 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1462 u76 76) u124 124),Z2522,Z3878⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z6874,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,(R (R Z1737 u33 33) u38 38),(R Z2755 u38 38),(R (R Z5119 u39 39) u103 103)⟩,⟨⟨Z1023,Z7346,Z1023,Z1023⟩,(R u102 Z1969 102),(R Z3023 u60 60),(R (R (R (R Z5289 u39 39) u60 60) u103 103) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z5394 u39 39) u60 60) u103 103) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1091 u81 81),(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),(R Z1091 u81 81),(R Z1091 u81 81)⟩,(R u109 Z2121 109),(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z276,(R (R (R (R Z5684 u39 39) u60 60) u103 103) u124 124),Z276,Z276⟩,⟨Z1353,(R (R Z7669 u24 24) u88 88),Z1353,Z1353⟩,(R u109 Z2318 109),Z3645⟩,⟨⟨(R Z507 u76 76),Z6777,(R Z507 u76 76),(R Z507 u76 76)⟩,(R u29 Z1506 29),Z2575,(R (R Z4796 u60 60) u124 124)⟩,⟨⟨(R Z908 u17 17),(R (R Z7112 u24 24) u88 88),(R Z908 u17 17),(R Z908 u17 17)⟩,Z1818,(R u63 Z2805 63),(R (R Z5175 u60 60) u124 124)⟩⟩,⟨⟨⟨Z87,(R (R Z5481 u39 39) u103 103),Z87,Z87⟩,⟨Z1146,(R (R Z7468 u16 16) u80 80),Z1146,Z1146⟩,Z2184,Z3339⟩,⟨⟨Z308,Z5736,Z308,Z308⟩,⟨Z1390,Z7719,Z1390,Z1390⟩,(R u109 Z2361 109),Z3763⟩,⟨⟨Z557,Z6801,Z557,Z557⟩,(R u29 Z1554 29),(R u113 Z2616 113),(R (R (R (R Z4880 u39 39) u60 60) u103 103) u124 124)⟩,⟨⟨Z967,(R (R Z7228 u24 24) u88 88),Z967,Z967⟩,Z1834,(R u128 Z2871 128),Z5236⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5581 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1196 u88 88),Z7515,(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2224,Z3463⟩,⟨⟨(R u40 Z357 40),(R (R (R (R Z5825 u39 39) u60 60) u103 103) u124 124),(R u40 Z357 40),(R u40 Z357 40)⟩,(R u12 Z1416 12),(R (R Z2458 u16 16) u64 64),Z3852⟩,⟨⟨(R u12 Z585 12),Z6839,(R u12 Z585 12),(R u12 Z585 12)⟩,Z1606,(R Z2679 u124 124),(R (R Z5070 u60 60) u124 124)⟩,⟨⟨Z992,(R (R Z7303 u16 16) u80 80),Z992,Z992⟩,(R Z1866 u104 104),Z2989,Z5264⟩⟩,⟨⟨⟨Z186,(R (R Z5640 u60 60) u124 124),Z186,Z186⟩,⟨Z1307,(R (R Z7633 u24 24) u88 88),Z1307,Z1307⟩,(R u12 Z2251 12),Z3578⟩,⟨⟨(R u65 Z452 65),Z6726,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u29 Z1468 29),(R u49 Z2527 49),Z3882⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z6935 u16 16) u80 80),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,Z1752,Z2769,Z5128⟩,⟨⟨Z1030,Z7395,Z1030,Z1030⟩,(R (R u102 Z1974 102) u104 104),(R (R Z3047 u124 124) u127 127),(R (R Z5295 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z5405 u60 60) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1117 u24 24),(R (R Z7437 u16 16) u80 80),(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z2136,(R u128 Z3310 128)⟩,⟨⟨Z284,(R (R Z5695 u60 60) u124 124),Z284,Z284⟩,⟨Z1357,(R (R Z7675 u24 24) u88 88),Z1357,Z1357⟩,Z2329,Z3690⟩,⟨⟨Z512,(R (R Z6782 u16 16) u80 80),Z512,Z512⟩,(R u29 Z1510 29),(R u49 Z2588 49),Z4822⟩,⟨⟨Z927,Z7143,Z927,Z927⟩,Z1822,(R (R Z2834 u103 103) u127 127),(R (R Z5184 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5491 u60 60) u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1167,(R (R Z7476 u16 16) u80 80),Z1167,Z1167⟩,Z2188,Z3372⟩,⟨⟨Z331,(R (R Z5750 u60 60) u124 124),Z331,Z331⟩,⟨Z1395,Z7735,Z1395,Z1395⟩,(R u109 Z2365 109),Z3773⟩,⟨⟨(R Z561 u76 76),Z6813,(R Z561 u76 76),(R Z561 u76 76)⟩,(R u29 Z1565 29),Z2647,(R (R Z4895 u60 60) u124 124)⟩,⟨⟨Z971,(R (R Z7235 u24 24) u88 88),Z971,Z971⟩,Z1838,(R u113 Z2921 113),(R (R Z5244 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u12 Z149 12),Z5601,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1200,(R (R Z7567 u24 24) u88 88),Z1200,Z1200⟩,Z2233,Z3495⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z5833 u39 39) u103 103),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,(R u12 Z1425 12),(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3861⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z6849,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),(R u113 Z2713 113),Z5084⟩,⟨⟨Z999,Z7313,Z999,Z999⟩,(R Z1870 u104 104),(R Z2993 u124 124),Z5270⟩⟩,⟨⟨⟨(R Z192 u76 76),(R (R Z5650 u60 60) u124 124),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1336,(R (R Z7639 u24 24) u88 88),Z1336,Z1336⟩,Z2270,Z3614⟩,⟨⟨(R u12 Z471 12),Z6748,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u93 Z1485 93),(R u49 Z2532 49),Z3886⟩,⟨⟨Z767,Z7059,Z767,Z767⟩,(R Z1762 u97 97),Z2773,Z5136⟩,⟨⟨(R Z1037 u88 88),(R (R Z7404 u16 16) u80 80),(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u40 Z2048 40),(R Z3051 u127 127),Z5301⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5345,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1042,(R (R Z7417 u16 16) u80 80),Z1042,Z1042⟩,(R u40 (R (R Z2053 u38 38) u39 39) 40),(R Z3183 u61 61)⟩,⟨⟨(R u65 Z232 65),(R (R Z5664 u39 39) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1344,(R (R Z7650 u24 24) u88 88),Z1344,Z1344⟩,(R (R Z2293 u76 76) u124 124),Z3620⟩,⟨⟨Z492,Z6761,Z492,Z492⟩,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R u113 Z2553 113),Z4766⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z7075 u16 16) u80 80),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,Z1801,Z2778,(R (R Z5154 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5438,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1138,(R (R Z7447 u16 16) u80 80),Z1138,Z1138⟩,Z2171,(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩,⟨⟨(R u102 Z289 102),(R (R Z5725 u39 39) u103 103),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1376,Z7691,Z1376,Z1376⟩,(R u45 Z2336 45),Z3719⟩,⟨⟨(R u12 Z522 12),(R (R Z6788 u16 16) u80 80),(R u12 Z522 12),(R u12 Z522 12)⟩,(R u93 Z1531 93),(R u113 Z2603 113),(R (R Z4846 u60 60) u124 124)⟩,⟨⟨(R Z933 u81 81),(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),(R Z933 u81 81),(R Z933 u81 81)⟩,Z1827,(R (R Z2839 u103 103) u127 127),Z5206⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5521,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1187,Z7496,Z1187,Z1187⟩,Z2209,Z3451⟩,⟨⟨Z347,(R (R Z5780 u60 60) u124 124),Z347,Z347⟩,⟨Z1408,Z7757,Z1408,Z1408⟩,(R u63 (R u45 Z2394 45) 63),Z3811⟩,⟨⟨(R u12 Z569 12),(R (R Z6823 u24 24) u88 88),(R u12 Z569 12),(R u12 Z569 12)⟩,(R u93 Z1580 93),Z2664,Z5061⟩,⟨⟨(R Z983 u81 81),(R (R Z7294 u16 16) u80 80),(R Z983 u81 81),(R Z983 u81 81)⟩,Z1853,Z2946,Z5252⟩⟩,⟨⟨⟨Z164,(R (R Z5625 u39 39) u103 103),Z164,Z164⟩,⟨(R u93 Z1281 93),(R (R Z7573 u24 24) u88 88),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2239,Z3531⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z5850 u60 60) u124 124),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,Z1444,(R u113 Z2512 113),Z3875⟩,⟨⟨(R Z696 u13 13),Z6865,(R Z696 u13 13),(R Z696 u13 13)⟩,(R (R Z1653 u80 80) u88 88),Z2734,(R (R Z5107 u39 39) u103 103)⟩,⟨⟨Z1017,(R (R Z7338 u24 24) u88 88),Z1017,Z1017⟩,(R u102 Z1960 102),Z2999,(R (R Z5285 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5374 u39 39) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1077 93),(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u109 Z2110 109),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z261,(R (R Z5680 u39 39) u103 103),Z261,Z261⟩,⟨Z1349,(R (R Z7656 u24 24) u88 88),Z1349,Z1349⟩,(R u109 Z2313 109),Z3639⟩,⟨⟨Z504,Z6768,Z504,Z504⟩,(R u29 Z1503 29),(R u113 Z2557 113),Z4787⟩,⟨⟨Z900,(R (R Z7107 u24 24) u88 88),Z900,Z900⟩,(R (R Z1814 u97 97) u103 103),Z2787,(R (R (R (R Z5169 u39 39) u60 60) u103 103) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5461 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1143 u88 88),(R (R Z7455 u16 16) u80 80),(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z2178,Z3331⟩,⟨⟨(R u102 Z293 102),(R (R Z5730 u39 39) u103 103),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1385,Z7703,Z1385,Z1385⟩,(R u109 Z2358 109),Z3759⟩,⟨⟨Z554,Z6795,Z554,Z554⟩,(R u93 Z1535 93),(R u113 Z2613 113),(R (R Z4865 u60 60) u124 124)⟩,⟨⟨(R Z958 u17 17),(R (R Z7196 u16 16) u80 80),(R Z958 u17 17),(R Z958 u17 17)⟩,(R u40 Z1831 40),(R u40 Z2852 40),Z5229⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5562 u39 39) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1193,(R (R Z7507 u24 24) u88 88),Z1193,Z1193⟩,Z2219,Z3458⟩,⟨⟨(R Z351 u103 103),(R (R (R (R Z5820 u39 39) u60 60) u103 103) u124 124),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1412,Z7819,Z1412,Z1412⟩,(R u109 Z2412 109),Z3823⟩,⟨⟨(R u12 Z579 12),(R (R Z6827 u24 24) u88 88),(R u12 Z579 12),(R u12 Z579 12)⟩,(R u93 Z1591 93),Z2673,Z5066⟩,⟨⟨(R Z988 u81 81),(R (R Z7298 u16 16) u80 80),(R Z988 u81 81),(R Z988 u81 81)⟩,Z1860,Z2978,(R (R Z5260 u39 39) u103 103)⟩⟩,⟨⟨⟨Z179,(R (R Z5630 u39 39) u103 103),Z179,Z179⟩,⟨(R u93 Z1293 93),Z7582,(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2243,Z3566⟩,⟨⟨(R u65 Z441 65),(R (R Z5863 u60 60) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1463 u76 76) u124 124),(R u49 Z2523 49),Z3879⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z6875,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,(R u102 Z1749 102),(R u102 Z2763 102),(R (R Z5124 u60 60) u124 124)⟩,⟨⟨Z1024,Z7350,Z1024,Z1024⟩,(R (R u102 Z1971 102) u104 104),Z3041,(R (R Z5290 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5395 u39 39) u103 103),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1095,(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),Z1095,Z1095⟩,(R u109 Z2122 109),(R u128 Z3304 128)⟩,⟨⟨(R u102 Z277 102),(R (R Z5685 u39 39) u103 103),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1354,(R (R Z7671 u24 24) u88 88),Z1354,Z1354⟩,(R u109 Z2319 109),Z3649⟩,⟨⟨(R Z508 u76 76),(R (R Z6779 u16 16) u80 80),(R Z508 u76 76),(R Z508 u76 76)⟩,(R u29 Z1507 29),(R u49 Z2578 49),(R (R Z4810 u60 60) u124 124)⟩,⟨⟨Z920,(R (R Z7114 u24 24) u88 88),Z920,Z920⟩,(R u40 Z1819 40),(R Z2810 u39 39),Z5176⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5484 u39 39) u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1147 u88 88),(R (R Z7469 u16 16) u80 80),(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z2185,Z3351⟩,⟨⟨Z314,Z5739,Z314,Z314⟩,⟨Z1391,Z7720,Z1391,Z1391⟩,(R u109 Z2362 109),Z3764⟩,⟨⟨Z558,(R (R Z6806 u24 24) u88 88),Z558,Z558⟩,(R u29 Z1555 29),(R u113 Z2617 113),(R (R Z4881 u39 39) u103 103)⟩,⟨⟨Z968,(R (R Z7229 u24 24) u88 88),Z968,Z968⟩,(R u40 Z1835 40),(R u128 Z2877 128),(R (R Z5239 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5595 u60 60) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1197 u88 88),Z7516,(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z2229,Z3464⟩,⟨⟨(R u40 Z360 40),(R (R Z5826 u39 39) u103 103),(R u40 Z360 40),(R u40 Z360 40)⟩,(R u12 Z1419 12),(R u128 Z2467 128),Z3854⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z6841,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,(R (R Z1627 u16 16) u24 24),(R Z2680 u124 124),Z5071⟩,⟨⟨Z993,(R (R Z7305 u16 16) u80 80),Z993,Z993⟩,(R Z1867 u104 104),Z2990,(R (R Z5265 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z5641,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1322,(R (R Z7634 u24 24) u88 88),Z1322,Z1322⟩,(R u12 Z2255 12),Z3589⟩,⟨⟨(R Z455 u77 77),(R (R Z6733 u16 16) u80 80),(R Z455 u77 77),(R Z455 u77 77)⟩,(R u29 Z1473 29),(R u49 Z2528 49),Z3883⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z6941 u16 16) u80 80),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,Z1753,(R u102 Z2770 102),(R (R Z5130 u39 39) u103 103)⟩,⟨⟨Z1031,(R (R Z7398 u16 16) u80 80),Z1031,Z1031⟩,(R u102 Z1975 102),(R (R Z3048 u124 124) u127 127),Z5296⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z5409 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1119 u24 24),(R (R Z7438 u16 16) u80 80),(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z2152,(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩,⟨⟨Z285,(R (R Z5702 u60 60) u124 124),Z285,Z285⟩,⟨Z1358,(R (R Z7678 u24 24) u88 88),Z1358,Z1358⟩,(R u45 Z2330 45),Z3691⟩,⟨⟨(R u12 Z513 12),(R (R Z6783 u16 16) u80 80),(R u12 Z513 12),(R u12 Z513 12)⟩,(R u93 Z1527 93),(R u49 Z2589 49),(R (R Z4823 u60 60) u124 124)⟩,⟨⟨Z929,Z7156,Z929,Z929⟩,(R u40 Z1823 40),(R Z2835 u127 127),(R (R Z5187 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5492,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1169 u24 24),(R (R Z7481 u16 16) u80 80),(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z2189,Z3432⟩,⟨⟨Z332,(R (R Z5764 u39 39) u103 103),Z332,Z332⟩,⟨Z1396,Z7736,Z1396,Z1396⟩,Z2382,Z3794⟩,⟨⟨(R Z562 u76 76),(R (R Z6818 u24 24) u88 88),(R Z562 u76 76),(R Z562 u76 76)⟩,(R u63 (R u29 Z1566 29) 63),(R Z2649 u60 60),(R (R Z4898 u60 60) u124 124)⟩,⟨⟨Z972,Z7241,Z972,Z972⟩,Z1846,(R u113 Z2928 113),Z5245⟩⟩,⟨⟨⟨(R u12 Z158 12),Z5602,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1254,(R (R Z7568 u24 24) u88 88),Z1254,Z1254⟩,Z2234,Z3498⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R (R (R Z5835 u39 39) u60 60) u103 103) u124 124),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,(R u12 Z1427 12),(R u113 Z2506 113),Z3866⟩,⟨⟨Z671,Z6850,Z671,Z671⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),(R u113 Z2714 113),(R (R Z5085 u60 60) u124 124)⟩,⟨⟨Z1003,(R (R Z7320 u24 24) u88 88),Z1003,Z1003⟩,(R u109 (R u102 Z1905 102) 109),(R Z2994 u124 124),Z5271⟩⟩,⟨⟨⟨(R Z193 u76 76),Z5656,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1337,(R (R Z7641 u24 24) u88 88),Z1337,Z1337⟩,Z2273,Z3615⟩,⟨⟨(R u12 Z472 12),(R (R Z6749 u16 16) u80 80),(R u12 Z472 12),(R u12 Z472 12)⟩,(R u93 Z1486 93),(R u113 Z2549 113),Z4755⟩,⟨⟨Z768,Z7061,Z768,Z768⟩,(R (R Z1788 u33 33) u39 39),(R u102 Z2774 102),Z5141⟩,⟨⟨(R Z1038 u88 88),(R (R Z7405 u16 16) u80 80),(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u40 Z2049 40),Z3158,(R (R Z5307 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22035 ok22035)
