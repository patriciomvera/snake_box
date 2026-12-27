import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s40690 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7986896951) (lf 130853695766576) (lf 57349)) (node (lf 31337759285257) (lf 92369916493864) (lf 31337759285257) (lf 31337759285257)) (node (lf 93091568025198314593222676) (lf 6715398554930970476572) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8707800064226900869260) (lf 954873077803106376) (lf 8707800064226900869260) (lf 8707800064226900869260))) (node (node (lf 7305658333200028598407) (lf 3391773) (lf 6789194543922755797030) (lf 7305658333200028598407)) (node (lf 30239724216359) (lf 13691805772) (lf 30239724216359) (lf 30239724216359)) (node (lf 3825655833) (lf 6715425583125804515368) (lf 3825655833) (lf 3825655833)) (node (lf 134705007206549) (lf 130851011411976) (lf 134705007206549) (lf 134705007206549))) (node (node (lf 112710479093893) (lf 3391821) (lf 127555697705016) (lf 112710479093893)) (node (lf 1400875) (lf 6715389541134645952528) (lf 1400875) (lf 1400875)) (node (lf 516151) (lf 112161729380396) (lf 516151) (lf 516151)) (node (lf 1827031) (lf 134149814779916) (lf 1827031) (lf 1827031))) (node (node (lf 12013723795) (lf 774698303698001936) (lf 12013723795) (lf 12013723795)) (node (lf 131403384971431) (lf 92369177608216) (lf 131403384971431) (lf 131403384971431)) (node (lf 1646665) (lf 918833285265195060) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 114359142055956) (lf 16040911047) (lf 16040911047)))) (node (node (node (lf 1335435) (lf 206716105818168) (lf 130855037943876) (lf 1335435)) (node (lf 1286173) (lf 94568939749420) (lf 1286173) (lf 1286173)) (node (lf 9002857885867424759972) (lf 8264961085922410414108) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 44535523156041) (lf 116561923440716) (lf 44535523156041) (lf 44535523156041))) (node (node (lf 110512261111943) (lf 3326245) (lf 114360350015526) (lf 110512261111943)) (node (lf 8486322021408760414342) (lf 116559172304980) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 101717107875993) (lf 7896071247040891846696) (lf 101717107875993) (lf 101717107875993)) (node (lf 135804116164759) (lf 6789194527430081380360) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 5301723143) (lf 3408215) (lf 129755526299716) (lf 5301723143)) (node (lf 59926672416781) (lf 7822230214356251344912) (lf 59926672416781) (lf 59926672416781)) (node (lf 12953575601) (lf 8264952088618760306734) (lf 12953575601) (lf 12953575601)) (node (lf 1990885) (lf 114358605185036) (lf 1990885) (lf 1990885))) (node (node (lf 86321931657363) (lf 89619862355984) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737416622097) (lf 98966247473176) (lf 35737416622097) (lf 35737416622097)) (node (lf 128107132035271) (lf 1008905280899776564) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108407095464) (lf 90170020102166) (lf 128108407095464) (lf 128108407095464)))) (node (node (node (lf 9463472261) (lf 1835200) (lf 2015350) (lf 9463472261)) (node (lf 157236471185422) (lf 1008913530995081268) (lf 157236471185422) (lf 157236471185422)) (node (lf 93696104703966975552176150) (lf 7822338307344378200092) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 114912724066449) (lf 963886876812034132) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 7379454317793767399556) (lf 3375413) (lf 8560118009296671146032) (lf 7379454317793767399556)) (node (lf 31338833158153) (lf 6715299469142098378768) (lf 31338833158153) (lf 31338833158153)) (node (lf 417835) (lf 116559507521576) (lf 417835) (lf 417835)) (node (lf 1810635) (lf 9002902895471056437256) (lf 1810635) (lf 1810635))) (node (node (lf 44531361898505) (lf 3539297) (lf 129756331606096) (lf 44531361898505)) (node (lf 103915728511117) (lf 109960827043856) (lf 103915728511117) (lf 103915728511117)) (node (lf 55531042086981) (lf 8265060175009817395246) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258181) (lf 134149948997646) (lf 7047258181) (lf 7047258181))) (node (node (lf 6641530511650192507012) (lf 10939990040) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751766673) (lf 918817895189413912) (lf 106114751766673) (lf 106114751766673)) (node (lf 15772262603) (lf 8265096208204882935862) (lf 15772262603) (lf 15772262603)) (node (lf 130307833233612) (lf 129752439291926) (lf 130307833233612) (lf 130307833233612)))) (node (node (node (lf 1543626759) (lf 3293449) (lf 8707655926492527198244) (lf 1543626759)) (node (lf 88255274378863047984037892) (lf 963875879145463872) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7010591510958326464662) (lf 6420241649148895789096) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16309182611) (lf 81372987424776) (lf 16309182611) (lf 16309182611))) (node (node (lf 24740957888517) (lf 3408193) (lf 134152230699056) (lf 24740957888517)) (node (lf 101716705222821) (lf 702640711941718032) (lf 101716705222821) (lf 101716705222821)) (node (lf 8389107765) (lf 7527091331768779194412) (lf 8389107765) (lf 8389107765)) (node (lf 15101305045) (lf 78074720927756) (lf 15101305045) (lf 15101305045))) (node (node (lf 114910844559503) (lf 3424633) (lf 114910844559503) (lf 114910844559503)) (node (lf 61026184060943) (lf 6346382606463792283672) (lf 61026184060943) (lf 61026184060943)) (node (lf 8412670172895966150788) (lf 7896026217641687826484) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 7674737325460087685134) (lf 16443547813) (lf 16443547813))) (node (node (lf 118207768879251) (lf 954848888547205148) (lf 118207768879251) (lf 118207768879251)) (node (lf 12282388627) (lf 7527028272577902870556) (lf 12282388627) (lf 12282388627)) (node (lf 100344827939107644646129676) (lf 954868679756595264) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1108019665060905138) (lf 107763280150566) (lf 1108019665060905138) (lf 1108019665060905138))))) (node (node (node (node (lf 548871) (lf 16577880279) (lf 108863999754296) (lf 548871)) (node (lf 1261038683667218440) (lf 819749701120606252) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 99517816152213) (lf 95667980976156) (lf 99517816152213) (lf 99517816152213)) (node (lf 44535523139599) (lf 116561655005256) (lf 44535523139599) (lf 44535523139599))) (node (node (lf 40133852274697) (lf 3522845) (lf 8707655927592038826022) (lf 40133852274697)) (node (lf 88859811120682653817520134) (lf 116553870327875) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 31339638497305) (lf 7822230227550390878248) (lf 31339638497305) (lf 31339638497305)) (node (lf 1098999269653364884) (lf 6789140484234552836104) (lf 1098999269653364884) (lf 1098999269653364884))) (node (node (lf 7526974222789667537028) (lf 3457359) (lf 8707908139066776682552) (lf 7526974222789667537028)) (node (lf 15772000427) (lf 774698309066784784) (lf 15772000427) (lf 15772000427)) (node (lf 1581247) (lf 11543363628) (lf 1581247) (lf 1581247)) (node (lf 193520556818524) (lf 6494001588452941152268) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 1220629) (lf 819734300642795536) (lf 1220629) (lf 1220629)) (node (lf 7010555477762724118670) (lf 94568200896536) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 57729796874311) (lf 918833288352202804) (lf 57729796874311) (lf 57729796874311)) (node (lf 15503777959) (lf 134150351650836) (lf 15503777959) (lf 15503777959)))) (node (node (node (lf 7158066364012550996100) (lf 1711436585663037500) (lf 127556637229126) (lf 7158066364012550996100)) (node (lf 1279072875734867988) (lf 95668451000366) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 9002857885867424645268) (lf 7527136358968959959068) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 44535523123217) (lf 123158993305676) (lf 44535523123217) (lf 44535523123217))) (node (node (lf 92919001325701) (lf 3260711) (lf 9002947947960004640806) (lf 92919001325701)) (node (lf 31338833174565) (lf 117660831416406) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115288604825) (lf 7896107275837910876200) (lf 106115288604825) (lf 106115288604825)) (node (lf 999917328870719638) (lf 8707655911099364409352) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 96216999387271) (lf 3391835) (lf 114362497499206) (lf 96216999387271)) (node (lf 90673421238059478307651596) (lf 7084369458605781860368) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12953526449) (lf 8264961095818015064110) (lf 12953526449) (lf 12953526449)) (node (lf 1990887) (lf 9003074034455920082956) (lf 1990887) (lf 1990887))) (node (node (lf 117108525670547) (lf 878287699444989976) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737416572945) (lf 7822239225953552613400) (lf 35737416572945) (lf 35737416572945)) (node (lf 114912455598217) (lf 864791189248278582) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040960235) (lf 114359276273686) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 10000375941) (lf 3227907) (lf 135255500439656) (lf 10000375941)) (node (lf 303139) (lf 13087703092) (lf 303139) (lf 303139)) (node (lf 135802102669491) (lf 918820094212669468) (lf 135802102669491) (lf 135802102669491)) (node (lf 114912656949392) (lf 123159664394326) (lf 114912656949392) (lf 114912656949392))) (node (node (lf 9597722763) (lf 3359031) (lf 107763951239216) (lf 9597722763)) (node (lf 57728186064937) (lf 7822104113566684741648) (lf 57728186064937) (lf 57728186064937)) (node (lf 1548459) (lf 123156577386536) (lf 1548459) (lf 1548459)) (node (lf 122060556353738) (lf 9002947931467330224136) (lf 122060556353738) (lf 122060556353738))) (node (node (lf 44533509398541) (lf 3211625) (lf 8781713142954398154832) (lf 44533509398541)) (node (lf 130303739076749) (lf 918813497142902800) (lf 130303739076749) (lf 130303739076749)) (node (lf 117111747322053) (lf 11677581358) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693605) (lf 7674593210272011567118) (lf 7315693605) (lf 7315693605))) (node (node (lf 7822230220957683957892) (lf 83571205759000) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 797232803100295312) (lf 116558433779736) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1679437) (lf 963870384137617462) (lf 1679437) (lf 1679437)) (node (lf 130307430383788) (lf 96768029491236) (lf 130307430383788) (lf 130307430383788)))) (node (node (node (lf 4764917767) (lf 3326223) (lf 8560118002699601379364) (lf 4764917767)) (node (lf 95119098552453) (lf 105564056027200) (lf 95119098552453) (lf 95119098552453)) (node (lf 9076653869361651826838) (lf 7822194198753371848744) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327135158293) (lf 9002677715489687502856) (lf 64327135158293) (lf 64327135158293))) (node (node (lf 95117487743115) (lf 3522881) (lf 9003074054247129382960) (lf 95117487743115)) (node (lf 128105521160357) (lf 6346436645261274316816) (lf 128105521160357) (lf 128105521160357)) (node (lf 12953559221) (lf 819749698503360556) (lf 12953559221) (lf 12953559221)) (node (lf 14832803997) (lf 82472767504396) (lf 14832803997) (lf 14832803997))) (node (node (lf 114910844559497) (lf 3187075) (lf 114910844559497) (lf 114910844559497)) (node (lf 91277957943850287122169894) (lf 7526974227183351070744) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 98530627489893313900199942) (lf 7379562419573154644020) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274535) (lf 8781587005880947834894) (lf 7047274535) (lf 7047274535))) (node (node (lf 118209782145171) (lf 10469531676) (lf 118209782145171) (lf 118209782145171)) (node (lf 1482805) (lf 92369446043676) (lf 1482805) (lf 1482805)) (node (lf 130305886871749) (lf 7896161332227578953792) (lf 130305886871749) (lf 130305886871749)) (node (lf 8389566517) (lf 127554489745446) (lf 8389566517) (lf 8389566517))))) (node (node (node (node (lf 1204357) (lf 16577650871) (lf 129754720993336) (lf 1204357)) (node (lf 101715094462601) (lf 107213927071788) (lf 101715094462601) (lf 101715094462601)) (node (lf 134702859493557) (lf 7822230220953321111580) (lf 134702859493557) (lf 134702859493557)) (node (lf 43435743043599) (lf 123158724870216) (lf 43435743043599) (lf 43435743043599))) (node (node (lf 79791760605869319544422404) (lf 3473695) (lf 8560118003799113007142) (lf 79791760605869319544422404)) (node (lf 127005338443943) (lf 10939760718) (lf 127005338443943) (lf 127005338443943)) (node (lf 4362543145) (lf 7379517376979811090472) (lf 4362543145) (lf 4362543145)) (node (lf 1761367) (lf 9002749773083725561864) (lf 1761367) (lf 1761367))) (node (node (lf 7527046286980976582788) (lf 3342673) (lf 108864805060676) (lf 7527046286980976582788)) (node (lf 8633859947400709554314) (lf 7527055287578597376016) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1581121) (lf 116559775957036) (lf 1581121) (lf 1581121)) (node (lf 15101321425) (lf 8560081960708442816524) (lf 15101321425) (lf 15101321425))) (node (node (lf 29139004497941) (lf 954852740864573456) (lf 29139004497941) (lf 29139004497941)) (node (lf 8781505959783715618958) (lf 7895990173451506008088) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535120437257) (lf 98964368638004) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282128667113555558440) (lf 7305793440084505690132) (lf 13282128667113555558440) (lf 13282128667113555558440)))) (node (node (node (lf 2483101701) (lf 2023663) (lf 127557308317776) (lf 2483101701)) (node (lf 121506572181645) (lf 95668451377198) (lf 121506572181645) (lf 121506572181645)) (node (lf 65424767508519) (lf 105563585773596) (lf 65424767508519) (lf 65424767508519)) (node (lf 53331750395921) (lf 14227767374) (lf 53331750395921) (lf 53331750395921))) (node (node (lf 110511187435657) (lf 3457325) (lf 130853024677926) (lf 110511187435657)) (node (lf 26940786663433) (lf 15033983072) (lf 26940786663433) (lf 26940786663433)) (node (lf 833265998702641304) (lf 112161460944936) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 9076798001593970114710) (lf 8560117987306438590472) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 95667176464522) (lf 3539291) (lf 9002947965552190685254) (lf 95667176464522)) (node (lf 97318390292621) (lf 100065222246416) (lf 97318390292621) (lf 97318390292621)) (node (lf 614467) (lf 864786791201767470) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 101164599672846) (lf 1925315) (lf 1925315))) (node (node (lf 117108525703317) (lf 819738698689306648) (lf 117108525703317) (lf 117108525703317)) (node (lf 97318524526761) (lf 7822284261949826400280) (lf 97318524526761) (lf 97318524526761)) (node (lf 936859236700815496) (lf 900819986267308086) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040943787) (lf 8707610882799672016918) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 13221666949) (lf 3416479) (lf 6789149506826970382372) (lf 13221666949)) (node (lf 1351843) (lf 12215148598) (lf 1351843) (lf 1351843)) (node (lf 135802102669479) (lf 85770229104668) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839167571) (lf 76974940848136) (lf 5839167571) (lf 5839167571))) (node (node (lf 13624270987) (lf 3522871) (lf 114361021104176) (lf 13624270987)) (node (lf 92919941079177) (lf 6198808649475800924176) (lf 92919941079177) (lf 92919941079177)) (node (lf 104466222563498) (lf 95669054717996) (lf 104466222563498) (lf 104466222563498)) (node (lf 8389402717) (lf 130851011411976) (lf 8389402717) (lf 8389402717))) (node (node (lf 10035389090457605750796) (lf 3244397) (lf 135255500439656) (lf 10035389090457605750796)) (node (lf 8707655931444491223180) (lf 8265096187314162008080) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 117111478853765) (lf 954858786836348974) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906709733) (lf 7674638246268285353998) (lf 15906709733) (lf 15906709733))) (node (node (lf 5838675991) (lf 774708756574732316) (lf 5838675991) (lf 5838675991)) (node (lf 1466419) (lf 963853891463200792) (lf 1466419) (lf 1466419)) (node (lf 59928551710733) (lf 7822320312737077985344) (lf 59928551710733) (lf 59928551710733)) (node (lf 131407344877742) (lf 1343524) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 11208302727) (lf 3522833) (lf 108862657576996) (lf 11208302727)) (node (lf 99517413499013) (lf 13423370312) (lf 99517413499013) (lf 99517413499013)) (node (lf 31339772813353) (lf 6715398561528040243240) (lf 31339772813353) (lf 31339772813353)) (node (lf 12544308434414017740820) (lf 96766150443016) (lf 12544308434414017740820) (lf 12544308434414017740820))) (node (node (lf 112711552835723) (lf 3227973) (lf 8707746009480191049784) (lf 112711552835723)) (node (lf 128104984289417) (lf 7084306408210998558736) (lf 128104984289417) (lf 128104984289417)) (node (lf 12685058205) (lf 7896071249239915102252) (lf 12685058205) (lf 12685058205)) (node (lf 6510338135) (lf 101164465455116) (lf 6510338135) (lf 6510338135))) (node (node (lf 936845489248256140) (lf 3416479) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 131403519221931) (lf 6346436649659320827928) (lf 131403519221931) (lf 131403519221931)) (node (lf 127008023060679) (lf 7896071253637961613364) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986798663) (lf 130851414065166) (lf 7986798663) (lf 7986798663))) (node (node (lf 963870386017198226) (lf 878296496611885096) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 31339638464533) (lf 6715389547731715719196) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912724033677) (lf 117660629778496) (lf 114912724033677) (lf 114912724033677)) (node (lf 134705544077493) (lf 135251071254566) (lf 134705544077493) (lf 134705544077493))))) (node (node (node (node (lf 1204359) (lf 7986913337) (lf 114362363281476) (lf 1204359)) (node (lf 101165338640532) (lf 11544059948) (lf 101165338640532) (lf 101165338640532)) (node (lf 103915996881045) (lf 7084369465202851627036) (lf 103915996881045) (lf 103915996881045)) (node (lf 100949364644900102929465358) (lf 13690847308) (lf 100949364644900102929465358) (lf 100949364644900102929465358))) (node (node (lf 92918464454791) (lf 3195173) (lf 107763280150566) (lf 92918464454791)) (node (lf 127005338427527) (lf 1008922877850550356) (lf 127005338427527) (lf 127005338427527)) (node (lf 101717107974313) (lf 7379562412976084877352) (lf 101717107974313) (lf 101717107974313)) (node (lf 12618104422856248672278) (lf 91268592222216) (lf 12618104422856248672278) (lf 12618104422856248672278))) (node (node (lf 43433863553039) (lf 3424597) (lf 8707800059272789360708) (lf 43433863553039)) (node (lf 59926403964965) (lf 783705508321542160) (lf 59926403964965) (lf 59926403964965)) (node (lf 1441187619047702576) (lf 11543740460) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 843843) (lf 8707691942095406694412) (lf 843843) (lf 843843))) (node (node (lf 46731190509573) (lf 10939924496) (lf 46731190509573) (lf 46731190509573)) (node (lf 35737416622125) (lf 6715425574329711493144) (lf 35737416622125) (lf 35737416622125)) (node (lf 12101532530700077006856) (lf 8265105214304626065460) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 128108541542568) (lf 108861583835156) (lf 128108541542568) (lf 128108541542568)))) (node (node (node (lf 4630618117) (lf 1958079) (lf 1900648) (lf 4630618117)) (node (lf 120958896808076) (lf 900818892459933748) (lf 120958896808076) (lf 120958896808076)) (node (lf 65424633159703) (lf 7822320292945868685340) (lf 65424633159703) (lf 65424633159703)) (node (lf 12396644407632502292496) (lf 15033172046) (lf 12396644407632502292496) (lf 12396644407632502292496))) (node (node (lf 7379382255801213173892) (lf 3178801) (lf 9003074048749571244070) (lf 7379382255801213173892)) (node (lf 57727112241161) (lf 5756068777307456864272) (lf 57727112241161) (lf 57727112241161)) (node (lf 499763) (lf 1008898681950814248) (lf 499763) (lf 499763)) (node (lf 778315) (lf 107761266884616) (lf 778315) (lf 778315))) (node (node (lf 9346855575561) (lf 3440993) (lf 130855172161606) (lf 9346855575561)) (node (lf 130303739125901) (lf 8265006115321614434320) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663171) (lf 105564793733166) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 1163278) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 99516339626117) (lf 954852741401444376) (lf 99516339626117) (lf 99516339626117)) (node (lf 97318524493969) (lf 900803496679899160) (lf 97318524493969) (lf 97318524493969)) (node (lf 1044949476249731208) (lf 112162400469046) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68726792233005) (lf 7674674279463350894614) (lf 68726792233005) (lf 68726792233005)))) (node (node (node (lf 1006706695) (lf 3547567) (lf 9002758795676143108132) (lf 1006706695)) (node (lf 1351717) (lf 918839882200670272) (lf 1351717) (lf 1351717)) (node (lf 135801968418967) (lf 963856090486456348) (lf 135801968418967) (lf 135801968418967)) (node (lf 16309199059) (lf 6493893499862860808200) (lf 16309199059) (lf 16309199059))) (node (node (lf 24740957888523) (lf 3473723) (lf 9002947953457562779696) (lf 24740957888523)) (node (lf 128104984289447) (lf 6715317483540607893520) (lf 128104984289447) (lf 128104984289447)) (node (lf 4362575901) (lf 8264952087519248678956) (lf 4362575901) (lf 4362575901)) (node (lf 6241820701) (lf 9003074032256896827400) (lf 6241820701) (lf 6241820701))) (node (node (lf 97316511015053) (lf 3252619) (lf 97316511015053) (lf 97316511015053)) (node (lf 1433647) (lf 123154966773776) (lf 1433647) (lf 1433647)) (node (lf 8412670172896167502018) (lf 11677958190) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443613413) (lf 9002803819577788989454) (lf 16443613413) (lf 16443613413))) (node (node (lf 5838659591) (lf 864776894858919964) (lf 5838659591) (lf 5838659591)) (node (lf 92487031301390908245950482) (lf 6420223628153316507676) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 59928551661581) (lf 7896125303430559924288) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662547) (lf 134151425392676) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 13355835527) (lf 3375385) (lf 134151425392676) (lf 13355835527)) (node (lf 8412490009117514285188) (lf 954875276826345539) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35737953558553) (lf 7895990182247599030312) (lf 35737953558553) (lf 35737953558553)) (node (lf 117112149942421) (lf 114358336749576) (lf 117112149942421) (lf 117112149942421))) (node (node (lf 95118293082253) (lf 3211591) (lf 114361557975096) (lf 95118293082253)) (node (lf 8560081976655523119240) (lf 92368640737296) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 4362592311) (lf 7822320301741961707564) (lf 4362592311) (lf 4362592311)) (node (lf 778327) (lf 1146892) (lf 778327) (lf 778327))) (node (node (lf 5570207763) (lf 3539325) (lf 5570207763) (lf 5570207763)) (node (lf 105015240155279) (lf 7084306412609045069848) (lf 105015240155279) (lf 105015240155279)) (node (lf 963880284776317062) (lf 7822320306140008218676) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577798375) (lf 96766955749396) (lf 16577798375) (lf 16577798375))) (node (node (lf 1253401) (lf 864783498371137576) (lf 1253401) (lf 1253401)) (node (lf 93089501971846011145191444) (lf 7822194192156302082076) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121509793800333) (lf 12885917760) (lf 121509793800333) (lf 121509793800333)) (node (lf 1103514964915290292) (lf 114361021104176) (lf 1103514964915290292) (lf 1103514964915290292)))))) (node (node (node (node (node (lf 90117) (lf 7986798647) (lf 134152230699056) (lf 90117)) (node (lf 10330428896601853558792) (lf 107213659013160) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 101716973740197) (lf 783712102304301084) (lf 101716973740197) (lf 101716973740197)) (node (lf 8707854109071898132620) (lf 13422411848) (lf 8707854109071898132620) (lf 8707854109071898132620))) (node (node (lf 1122313) (lf 3440925) (lf 7674638259462424887334) (lf 1122313)) (node (lf 88858040197222780681601030) (lf 112161125793868) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 35737953542185) (lf 7084360464600666636328) (lf 35737953542185) (lf 35737953542185)) (node (lf 134704470204565) (lf 134149546344456) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 112711552835717) (lf 3457357) (lf 129754720993336) (lf 112711552835717)) (node (lf 3154485291) (lf 7084324422609508073488) (lf 3154485291) (lf 3154485291)) (node (lf 516143) (lf 918828890305691692) (lf 516143) (lf 516143)) (node (lf 1843297) (lf 6493992581253686394892) (lf 1843297) (lf 1843297))) (node (node (lf 14161207443) (lf 774708755769425936) (lf 14161207443) (lf 14161207443)) (node (lf 131403384971407) (lf 756688308603781144) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535120453701) (lf 7822338320538517733428) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911015) (lf 1212436) (lf 16040911015) (lf 16040911015)))) (node (node (node (lf 1597579) (lf 206716105719864) (lf 134153572876356) (lf 1597579)) (node (lf 51129237020685) (lf 107213927448620) (lf 51129237020685) (lf 51129237020685)) (node (lf 9002857885867424759956) (lf 100066027552796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53331750412365) (lf 954875279510765644) (lf 53331750412365) (lf 53331750412365))) (node (node (lf 84122371432581) (lf 3162407) (lf 8560226090190170095654) (lf 84122371432581)) (node (lf 8486322024707295297670) (lf 116561319788628) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115288703145) (lf 105564391079976) (lf 106115288703145) (lf 106115288703145)) (node (lf 135804653068487) (lf 7674638242969750470664) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 5301985295) (lf 3424599) (lf 130855037943876) (lf 5301985295)) (node (lf 59926403915789) (lf 8264952072126085890064) (lf 59926403915789) (lf 59926403915789)) (node (lf 106115557171377) (lf 98967723868206) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876163) (lf 127552744914956) (lf 1876163) (lf 1876163))) (node (node (lf 99516071190675) (lf 79173159247888) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737416605737) (lf 810731504132325400) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912455614601) (lf 12080611380) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449976939) (lf 96767089967126) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 10000343173) (lf 3162371) (lf 129757942218856) (lf 10000343173)) (node (lf 157236471513110) (lf 12080021539) (lf 157236471513110) (lf 157236471513110)) (node (lf 93696104730989123407757334) (lf 7896125283639350624284) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709085556881) (lf 123159530176596) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 1138699) (lf 3391797) (lf 8707691961886615994416) (lf 1138699)) (node (lf 57728185999397) (lf 7084234350616960499728) (lf 57728185999397) (lf 57728185999397)) (node (lf 1414164371881738282) (lf 954855488301465640) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1827027) (lf 114358336749576) (lf 1827027) (lf 1827027))) (node (node (lf 44533509398543) (lf 3195235) (lf 130855843250256) (lf 44533509398543)) (node (lf 130304007577741) (lf 900799098633388048) (lf 130304007577741) (lf 130304007577741)) (node (lf 46734412128261) (lf 112161863598126) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047258149) (lf 135249460641806) (lf 7047258149) (lf 7047258149))) (node (node (lf 7822122132367603810436) (lf 10201096216) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106114751733905) (lf 963853888912998424) (lf 106114751733905) (lf 106114751733905)) (node (lf 13758980235) (lf 116560447045686) (lf 13758980235) (lf 13758980235)) (node (lf 130307833233580) (lf 134150485868566) (lf 130307833233580) (lf 130307833233580)))) (node (node (node (lf 2617368583) (lf 3326217) (lf 9002803831672416895012) (lf 2617368583)) (node (lf 88255274414891845003001860) (lf 12886237248) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 9076653869361651925158) (lf 7084324435803647606824) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8929188018558074372242) (lf 7231790284410349322248) (lf 8929188018558074372242) (lf 8929188018558074372242))) (node (node (lf 42334217805837) (lf 3440961) (lf 135251742343216) (lf 42334217805837)) (node (lf 97318121808009) (lf 7822122127965194256400) (lf 97318121808009) (lf 97318121808009)) (node (lf 4094009373) (lf 819749695416352812) (lf 4094009373) (lf 4094009373)) (node (lf 15101305037) (lf 81373255860236) (lf 15101305037) (lf 15101305037))) (node (node (lf 97316510998665) (lf 3449251) (lf 97316510998665) (lf 97316510998665)) (node (lf 25841409253391) (lf 6715317487938654404632) (lf 25841409253391) (lf 25841409253391)) (node (lf 1630279) (lf 8264961099116549947444) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 108861181181966) (lf 15369543845) (lf 15369543845))) (node (node (lf 100615582834823) (lf 954870333855924252) (lf 100615582834823) (lf 100615582834823)) (node (lf 16308953267) (lf 7822176177757792567324) (lf 16308953267) (lf 16308953267)) (node (lf 114912724082885) (lf 963875879145553984) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007157) (lf 108862791794726) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16577880247) (lf 114361557975096) (lf 77978150488493595035746308)) (node (lf 1261038683667202056) (lf 864785690750451747) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 134702322573461) (lf 7084360458003596869660) (lf 134702322573461) (lf 134702322573461)) (node (lf 61028331806791) (lf 954873080487510088) (lf 61028331806791) (lf 61028331806791))) (node (node (lf 40134926016521) (lf 3359007) (lf 9002803832771928522790) (lf 40134926016521)) (node (lf 88859811120685952352403462) (lf 1335374) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 3825639465) (lf 98967321215016) (lf 3825639465) (lf 3825639465)) (node (lf 1098995421161226388) (lf 90169080578056) (lf 1098995421161226388) (lf 1098995421161226388))) (node (node (lf 7527046280383705464964) (lf 3539279) (lf 8781695115361749106744) (lf 7527046280383705464964)) (node (lf 11745452171) (lf 6641611572038928285712) (lf 11745452171) (lf 11745452171)) (node (lf 12819292335) (lf 94566322126892) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457348688) (lf 7674593209172499939340) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 15944596496403) (lf 864770297587589136) (lf 15944596496403) (lf 15944596496403)) (node (lf 8781505959783715651750) (lf 774702707113295896) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535120453641) (lf 954862082686828596) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870068535266164902) (lf 9002749779680795328532) (lf 9076870068535266164902) (lf 9076870068535266164902)))) (node (node (node (lf 1089541) (lf 1711436585662906428) (lf 129755660517446) (lf 1089541)) (node (lf 1279072875734867980) (lf 107214061289518) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1499191) (lf 864776895597117468) (lf 1499191) (lf 1499191)) (node (lf 53331750412305) (lf 1008918475039309900) (lf 53331750412305) (lf 53331750412305))) (node (node (lf 110511187370117) (lf 3309863) (lf 9076734924254977064998) (lf 110511187370117)) (node (lf 22542605918217) (lf 15033172003) (lf 22542605918217) (lf 22542605918217)) (node (lf 7084382990303170461848) (lf 109962437656616) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1108007568553951382) (lf 7305739390291907379208) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 783705509597364358) (lf 3440987) (lf 8560226107782356140102) (lf 783705509597364358)) (node (lf 90673421238057828838834188) (lf 7527091316375616405520) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 869299194305118384) (lf 100067235512366) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892547) (lf 82472901722126) (lf 1892547) (lf 1892547))) (node (node (lf 117110136283283) (lf 774708756306296856) (lf 117110136283283) (lf 117110136283283)) (node (lf 11215841098488869093392) (lf 8264961083723387158552) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 128106595131529) (lf 7822284278442500816950) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726091) (lf 1228822) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 11074117765) (lf 3260675) (lf 130857722298476) (lf 11074117765)) (node (lf 319523) (lf 98966986260532) (lf 319523) (lf 319523)) (node (lf 105015777091751) (lf 954848888547295260) (lf 105015777091751) (lf 105015777091751)) (node (lf 123159329734800) (lf 14362312790) (lf 123159329734800) (lf 123159329734800))) (node (node (lf 11476770955) (lf 3408183) (lf 9002893910262034235440) (lf 11476770955)) (node (lf 57727649128457) (lf 7895891089861657165840) (lf 57727649128457) (lf 57727649128457)) (node (lf 1564851) (lf 1008898683830009896) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 9076734907762302648328) (lf 1810525) (lf 1810525))) (node (node (lf 44533509398537) (lf 3342697) (lf 9003074071839315427408) (lf 44533509398537)) (node (lf 130304812884109) (lf 954842291477528592) (lf 130304812884109) (lf 130304812884109)) (node (lf 125907840344261) (lf 95665833754670) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 91268994875406) (lf 7852564549) (lf 7852564549))) (node (node (lf 7822230220957885309060) (lf 107212585271320) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 864788446912544912) (lf 954846692208443416) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 44535388921925) (lf 123157516910646) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 101166076067876) (lf 1957999) (lf 1957999)))) (node (node (node (lf 4765048839) (lf 3375377) (lf 8707691955289546227748) (lf 4765048839)) (node (lf 125905692598437) (lf 918844288233209928) (lf 125905692598437) (lf 125905692598437)) (node (lf 9076653868811560468630) (lf 94569274638376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327135043605) (lf 82472499068936) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 112709673787531) (lf 3547567) (lf 9076897059339120836656) (lf 112709673787531)) (node (lf 128104447385737) (lf 6420223621556246741008) (lf 128104447385737) (lf 128104447385737)) (node (lf 12953559213) (lf 7527136367765052981292) (lf 12953559213) (lf 12953559213)) (node (lf 14832738461) (lf 90169349013516) (lf 14832738461) (lf 14832738461))) (node (node (lf 792713258540826760) (lf 3219847) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 91277957943850287122169870) (lf 702645109988229144) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 98531217785703672605851654) (lf 7527136372163099492404) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986864231) (lf 9002947934765865107470) (lf 7986864231) (lf 7986864231))) (node (node (lf 118209782145159) (lf 13087506460) (lf 118209782145159) (lf 118209782145159)) (node (lf 31339638579237) (lf 756690507627036700) (lf 31339638579237) (lf 31339638579237)) (node (lf 112713566560397) (lf 116561118134336) (lf 112713566560397) (lf 112713566560397)) (node (lf 7852433461) (lf 129753513033766) (lf 7852433461) (lf 7852433461))))) (node (node (node (node (lf 1335429) (lf 135805189939383) (lf 134152767569976) (lf 1335429)) (node (lf 101715094446217) (lf 954857689941966892) (lf 101715094446217) (lf 101715094446217)) (node (lf 101716973625493) (lf 7896017197248293535772) (lf 101716973625493) (lf 101716973625493)) (node (lf 61028197523471) (lf 13422788680) (lf 61028197523471) (lf 61028197523471))) (node (node (lf 79791760605869320014209030) (lf 3490079) (lf 8707691956389057855526) (lf 79791760605869320014209030)) (node (lf 100616656707719) (lf 8322138179) (lf 100616656707719) (lf 100616656707719)) (node (lf 4362543129) (lf 819747496393097256) (lf 4362543129) (lf 4362543129)) (node (lf 65426780905495) (lf 6494001586253917896712) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 1171471) (lf 3195219) (lf 9002902928456405270596) (lf 1171471)) (node (lf 1417261) (lf 7895990169053459496976) (lf 1417261) (lf 1417261)) (node (lf 11806208975238779568176) (lf 954857687324721196) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101305041) (lf 8707655913298387664908) (lf 15101305041) (lf 15101305041))) (node (node (lf 46731190542357) (lf 954842291477438480) (lf 46731190542357) (lf 46731190542357)) (node (lf 8781505959233624260750) (lf 8264925054926368129048) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 57729259970569) (lf 7896161325630509187124) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608430249) (lf 7674728321559367811092) (lf 128108608430249) (lf 128108608430249)))) (node (node (node (lf 4630585349) (lf 2023647) (lf 129756331606096) (lf 4630585349)) (node (lf 103364630315148) (lf 107214061666350) (lf 103364630315148) (lf 103364630315148)) (node (lf 65424767508503) (lf 864776898684125212) (lf 65424767508503) (lf 65424767508503)) (node (lf 53331750363153) (lf 116556554731598) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 110512261177481) (lf 3359023) (lf 134151559610406) (lf 110512261177481)) (node (lf 57727649128487) (lf 1335420) (lf 57727649128487) (lf 57727649128487)) (node (lf 864792845495894168) (lf 918826691282436136) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 778333) (lf 8707691939896383438856) (lf 778333) (lf 778333))) (node (node (lf 95667176464518) (lf 3318163) (lf 9076734941847163109446) (lf 95667176464518)) (node (lf 130304007577771) (lf 819734305340571664) (lf 130304007577771) (lf 130304007577771)) (node (lf 680003) (lf 7822284274044454305838) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 107761669537806) (lf 1925283) (lf 1925283))) (node (node (lf 99516071190661) (lf 864774695835664408) (lf 99516071190661) (lf 99516071190661)) (node (lf 106114751783085) (lf 105563317338136) (lf 106114751783085) (lf 106114751783085)) (node (lf 8560226109437932765320) (lf 8265042165009354391606) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15772246187) (lf 9002758787979561713686) (lf 15772246187) (lf 15772246187)))) (node (node (node (lf 13221798021) (lf 3449251) (lf 91270471270436) (lf 13221798021)) (node (lf 1368227) (lf 13087719478) (lf 1368227) (lf 1368227)) (node (lf 135802102669463) (lf 116558702215196) (lf 135802102669463) (lf 135802102669463)) (node (lf 5704933395) (lf 6789032397843495747592) (lf 5704933395) (lf 5704933395))) (node (node (lf 13624500363) (lf 3359035) (lf 8560226095687728234544) (lf 13624500363)) (node (lf 128104447402149) (lf 6346382602065745772560) (lf 128104447402149) (lf 128104447402149)) (node (lf 1548349) (lf 7084360466799689891884) (lf 1548349) (lf 1548349)) (node (lf 6510321693) (lf 134149546344456) (lf 6510321693) (lf 6510321693))) (node (node (lf 10035389090457605750792) (lf 3309933) (lf 134156257230956) (lf 10035389090457605750792)) (node (lf 8707709976289488486540) (lf 116557896908816) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 125908377247941) (lf 117659421818926) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443580645) (lf 96766553096206) (lf 16443580645) (lf 16443580645))) (node (node (lf 47832447000599) (lf 878297595318222876) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691421747) (lf 123155503644696) (lf 3691421747) (lf 3691421747)) (node (lf 59928820162629) (lf 8265042170506912530496) (lf 59928820162629) (lf 59928820162629)) (node (lf 1990771) (lf 127554355527716) (lf 1990771) (lf 1990771)))) (node (node (node (lf 13355786375) (lf 3178773) (lf 114360215797796) (lf 13355786375)) (node (lf 125906229502117) (lf 109962102538312) (lf 125906229502117) (lf 125906229502117)) (node (lf 31339772813337) (lf 7084333443002902364200) (lf 31339772813337) (lf 31339772813337)) (node (lf 102762974726246480931749908) (lf 101164197019656) (lf 102762974726246480931749908) (lf 102762974726246480931749908))) (node (node (lf 86321394720901) (lf 3293509) (lf 7674737348549831868472) (lf 86321394720901)) (node (lf 128105521160329) (lf 7379454313390888255504) (lf 128105521160329) (lf 128105521160329)) (node (lf 12684992669) (lf 8265006130714777223212) (lf 12684992669) (lf 12684992669)) (node (lf 6510338127) (lf 107761535320076) (lf 6510338127) (lf 6510338127))) (node (node (lf 936845489248256136) (lf 3441021) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 105015240155303) (lf 6420223625954293252120) (lf 105015240155303) (lf 105015240155303)) (node (lf 118210990497927) (lf 8265006135112823734324) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798631) (lf 9003074035555431710734) (lf 7986798631) (lf 7986798631))) (node (node (lf 7896026202252887867526) (lf 783718705078321192) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 64325255864357) (lf 7084324429206577840156) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510062301325) (lf 963875881695756352) (lf 121510062301325) (lf 121510062301325)) (node (lf 134706416615636) (lf 101166881374256) (lf 134706416615636) (lf 134706416615636))))) (node (node (node (node (lf 1335431) (lf 7986815033) (lf 1605700) (lf 1335431)) (node (lf 828746454143238280) (lf 11543273516) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 134702859460757) (lf 819740899323330588) (lf 134702859460757) (lf 134702859460757)) (node (lf 100949364644900102929432590) (lf 112158508171340) (lf 100949364644900102929432590) (lf 100949364644900102929432590))) (node (node (lf 110510650499207) (lf 3227941) (lf 8707745999584586399782) (lf 110510650499207)) (node (lf 6715398561535624495238) (lf 14228414548) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 101717107974297) (lf 7527136365566029725736) (lf 101717107974297) (lf 101717107974297)) (node (lf 12618104422856248573974) (lf 8560036922513145774088) (lf 12618104422856248573974) (lf 12618104422856248573974))) (node (node (lf 3154239499) (lf 3490133) (lf 9002947964452679057476) (lf 3154239499)) (node (lf 59926403964941) (lf 6715425569931664982032) (lf 59926403964941) (lf 59926403964941)) (node (lf 1441187619047669808) (lf 7084360467899201519662) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 106994141370981130044981282) (lf 107761535320076) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 46732801187861) (lf 9664225296) (lf 46732801187861) (lf 46732801187861)) (node (lf 26941189365777) (lf 7084360455804573614104) (lf 26941189365777) (lf 26941189365777)) (node (lf 114912455614661) (lf 117659824472116) (lf 114912455614661) (lf 114912455614661)) (node (lf 1049465172316979368) (lf 127553281785876) (lf 1049465172316979368) (lf 1049465172316979368)))) (node (node (node (lf 2483200005) (lf 16577847487) (lf 1933420) (lf 2483200005)) (node (lf 990895282651824268) (lf 918841538447507508) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 93694038668630720082395158) (lf 109961632350236) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12396644407632502259728) (lf 123153624596558) (lf 12396644407632502259728) (lf 12396644407632502259728))) (node (node (lf 7379454313395251101828) (lf 3211569) (lf 7305739412282139934768) (lf 7379454313395251101828)) (node (lf 31339370061861) (lf 6198790635077291409424) (lf 31339370061861) (lf 31339370061861)) (node (lf 499755) (lf 11274928168) (lf 499755) (lf 499755)) (node (lf 1558297154291384394) (lf 9002893888271801679880) (lf 1558297154291384394) (lf 1558297154291384394))) (node (node (lf 26939175854093) (lf 3473761) (lf 134153707094086) (lf 26939175854093)) (node (lf 103915728511141) (lf 105562780467216) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728707) (lf 864786794288775214) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 127552879132686) (lf 1876069) (lf 1876069))) (node (node (lf 117108525670533) (lf 954846689523949592) (lf 117108525670533) (lf 117108525670533)) (node (lf 106114751783057) (lf 918817892102406168) (lf 106114751783057) (lf 106114751783057)) (node (lf 1663051) (lf 954863182198456374) (lf 1663051) (lf 1663051)) (node (lf 13429720636300764741676) (lf 101165136543766) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 1543577607) (lf 3383707) (lf 6789194542823244169252) (lf 1543577607)) (node (lf 29140078370853) (lf 105558351282211) (lf 29140078370853) (lf 29140078370853)) (node (lf 105015642742935) (lf 123155772080156) (lf 105015642742935) (lf 105015642742935)) (node (lf 14295916691) (lf 6789041405042750504968) (lf 14295916691) (lf 14295916691))) (node (node (lf 24740957921293) (lf 3522875) (lf 9076734929752535203888) (lf 24740957921293)) (node (lf 101716168335497) (lf 7084252365015470014480) (lf 101716168335497) (lf 101716168335497)) (node (lf 8389140541) (lf 98967589650476) (lf 8389140541) (lf 8389140541)) (node (lf 8389369933) (lf 78074720927756) (lf 8389369933) (lf 8389369933))) (node (node (lf 114908697059469) (lf 3277175) (lf 114908697059469) (lf 114908697059469)) (node (lf 26941189349391) (lf 1008885489690476560) (lf 26941189349391) (lf 26941189349391)) (node (lf 7822338331541218279556) (lf 7084369478396991160372) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676933) (lf 7674674275065304383502) (lf 15906676933) (lf 15906676933))) (node (node (lf 5838921751) (lf 900827138327379996) (lf 5838921751) (lf 5838921751)) (node (lf 12282405043) (lf 6641584557038233780252) (lf 12282405043) (lf 12282405043)) (node (lf 100344827939109294114947140) (lf 8265060184905422045248) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577880275) (lf 135250937036836) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 11208417415) (lf 3408153) (lf 8707908128071660404772) (lf 11208417415)) (node (lf 8412526037914533249156) (lf 954875284275494988) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362543159) (lf 8264925063722461151272) (lf 4362543159) (lf 4362543159)) (node (lf 134704470319253) (lf 1114120) (lf 134704470319253) (lf 134704470319253))) (node (node (lf 112710479126669) (lf 3227975) (lf 8707800052675719594040) (lf 112710479126669)) (node (lf 8560118005452542083208) (lf 756683910557270032) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 4362592303) (lf 109962706092076) (lf 4362592303) (lf 4362592303)) (node (lf 778319) (lf 127552744914956) (lf 778319) (lf 778319))) (node (node (lf 10134659219) (lf 3383707) (lf 10134659219) (lf 10134659219)) (node (lf 131404458762415) (lf 756688305516773400) (lf 131404458762415) (lf 131404458762415)) (node (lf 1035937878814244998) (lf 8265042163909842763828) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257863) (lf 101165002326036) (lf 15638257863) (lf 15638257863))) (node (node (lf 13745439023113) (lf 11275624488) (lf 13745439023113) (lf 13745439023113)) (node (lf 93091568025198314593337380) (lf 8264916049926136627228) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 130305886822541) (lf 918844280381472840) (lf 130305886822541) (lf 130305886822541)) (node (lf 1103514964915290292) (lf 1441840) (lf 1103514964915290292) (lf 1103514964915290292)))))) (node (node (node (node (node (lf 548869) (lf 7986667575) (lf 135251742343216) (lf 548869)) (node (lf 1261038683667218452) (lf 783720904101576748) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 101716973740181) (lf 7822203199355556839452) (lf 101716973740181) (lf 101716973740181)) (node (lf 8707854107422429315212) (lf 109959484915784) (lf 8707854107422429315212) (lf 8707854107422429315212))) (node (node (lf 22541666164743) (lf 3473693) (lf 96768163708966) (lf 22541666164743)) (node (lf 88859811120685952419553314) (lf 112158508154947) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 35737953542169) (lf 7527082322370501181480) (lf 35737953542169) (lf 35737953542169)) (node (lf 1098999269653364932) (lf 6125057697579801018376) (lf 1098999269653364932) (lf 1098999269653364932))) (node (node (lf 112711552966797) (lf 3490125) (lf 134152767569976) (lf 112711552966797)) (node (lf 11745468587) (lf 7822194185559232315408) (lf 11745468587) (lf 11745468587)) (node (lf 12953575607) (lf 954857684640317484) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457348688) (lf 6789140486433576091660) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 14161436819) (lf 878296495001272336) (lf 14161436819) (lf 14161436819)) (node (lf 131404458746023) (lf 6715389545532692463640) (lf 131404458746023) (lf 131404458746023)) (node (lf 57729259987013) (lf 7896125296833490157620) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781959) (lf 127553281785876) (lf 16577781959) (lf 16577781959)))) (node (node (node (lf 1335443) (lf 206715971502136) (lf 114362497499206) (lf 1335443)) (node (lf 1279055281468375052) (lf 810743601377476654) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 9002839869819446395028) (lf 819740902410338332) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 44535523155985) (lf 117661435084876) (lf 44535523155985) (lf 44535523155985))) (node (node (lf 92918464454789) (lf 3211559) (lf 8707800042780114944038) (lf 92918464454789)) (node (lf 1384489) (lf 14362632278) (lf 1384489) (lf 1384489)) (node (lf 106115288703129) (lf 864783495753891880) (lf 106115288703129) (lf 106115288703129)) (node (lf 135804116066455) (lf 96766150443016) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 81605370723237347941498886) (lf 3490135) (lf 134153572876356) (lf 81605370723237347941498886)) (node (lf 90671650296583557193433100) (lf 98965710602256) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12953559225) (lf 819750794927980590) (lf 12953559225) (lf 12953559225)) (node (lf 1876131) (lf 129751768203276) (lf 1876131) (lf 1876131))) (node (node (lf 117108257235091) (lf 107212048400400) (lf 117108257235091) (lf 117108257235091)) (node (lf 26941055115281) (lf 7084369463003828371480) (lf 26941055115281) (lf 26941055115281)) (node (lf 128106595147913) (lf 7379562420672666271798) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315742763) (lf 101165136543766) (lf 7315742763) (lf 7315742763)))) (node (node (node (lf 11074084997) (lf 3195139) (lf 130857453863016) (lf 11074084997)) (node (lf 157236471513102) (lf 12080930868) (lf 157236471513102) (lf 157236471513102)) (node (lf 101717107957927) (lf 8265060165114212745244) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085524113) (lf 1008922873085821012) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 1006739467) (lf 3424565) (lf 8781478938181588418608) (lf 1006739467)) (node (lf 57727112224777) (lf 7526956208386795044880) (lf 57727112224777) (lf 57727112224777)) (node (lf 1564861) (lf 8265105207707556298792) (lf 1564861) (lf 1564861)) (node (lf 1827019) (lf 8560226073697495678984) (lf 1827019) (lf 1827019))) (node (node (lf 26939175837705) (lf 3309923) (lf 134154378182736) (lf 26939175837705)) (node (lf 103915460010125) (lf 7822338300747308433424) (lf 103915460010125) (lf 103915460010125)) (node (lf 97926681079912863791333380) (lf 918829989817319470) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 6789140487533087719438) (lf 7852630117) (lf 7852630117))) (node (node (lf 7822230220957885309074) (lf 13087473688) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 7084346957107568115856) (lf 10201186328) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 15772246155) (lf 954863184882860086) (lf 15772246155) (lf 15772246155)) (node (lf 1067481769849749676) (lf 135249997512726) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 4764852231) (lf 3244301) (lf 7231952429390097743908) (lf 4764852231)) (node (lf 88255274414894044026257412) (lf 12885450816) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9076653869361651925142) (lf 7379472340983537303592) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1744981) (lf 7305577260705321746440) (lf 1744981) (lf 1744981))) (node (node (lf 81000834017446539126980612) (lf 3473729) (lf 9003056039848619868208) (lf 81000834017446539126980612)) (node (lf 128104984289445) (lf 85771570872336) (lf 128104984289445) (lf 128104984289445)) (node (lf 8389107757) (lf 7822239236948668891180) (lf 8389107757) (lf 8389107757)) (node (lf 15101304989) (lf 6789068428839538032652) (lf 15101304989) (lf 15101304989))) (node (node (lf 114908697043081) (lf 3506553) (lf 114908697043081) (lf 114908697043081)) (node (lf 61026049777679) (lf 7084252369413516525592) (lf 61026049777679) (lf 61026049777679)) (node (lf 47834058006599) (lf 100067638165556) (lf 47834058006599) (lf 47834058006599)) (node (lf 9003074085041038983332) (lf 114358739402766) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 118207768879239) (lf 963877533110681628) (lf 118207768879239) (lf 118207768879239)) (node (lf 16308920467) (lf 7895963154052764991516) (lf 16308920467) (lf 16308920467)) (node (lf 130306155323595) (lf 12885540928) (lf 130306155323595) (lf 130306155323595)) (node (lf 8389566579) (lf 114360350015526) (lf 8389566579) (lf 8389566579))))) (node (node (node (node (lf 1106053) (lf 16577781975) (lf 1507384) (lf 1106053)) (node (lf 84122774184073) (lf 864785697394393132) (lf 84122774184073) (lf 84122774184073)) (node (lf 103916265447589) (lf 7379508363183486566428) (lf 103916265447589) (lf 103916265447589)) (node (lf 44535523106831) (lf 117661166649416) (lf 44535523106831) (lf 44535523106831))) (node (node (lf 40134926082057) (lf 3408159) (lf 7305739406784581795878) (lf 40134926082057)) (node (lf 100617059377319) (lf 639043) (lf 100617059377319) (lf 100617059377319)) (node (lf 3825639449) (lf 810740300225347624) (lf 3825639449) (lf 3825639449)) (node (lf 9003002017000365523092) (lf 8560027915313891016712) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 7527046286980976582794) (lf 3178833) (lf 9003074058645175894072) (lf 7527046286980976582794)) (node (lf 15772016811) (lf 6715398548333900709904) (lf 15772016811) (lf 15772016811)) (node (lf 1564855) (lf 7896161321232462676012) (lf 1564855) (lf 1564855)) (node (lf 193520556818512) (lf 6789194529629104635916) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 46731190509587) (lf 864770297789153296) (lf 46731190509587) (lf 46731190509587)) (node (lf 8781442908838841073806) (lf 783709903281045528) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 57729259986953) (lf 963869282075787316) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 9002758786880050085908) (lf 1908841) (lf 1908841)))) (node (node (node (lf 872488965) (lf 1711436585126035516) (lf 130855172161606) (lf 872488965)) (node (lf 10478164998020038557708) (lf 954858789453594670) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 34638441930791) (lf 7822284264148849655836) (lf 34638441930791) (lf 34638441930791)) (node (lf 53331750395977) (lf 13691224140) (lf 53331750395977) (lf 53331750395977))) (node (node (lf 110512261111941) (lf 3375405) (lf 127554489745446) (lf 110512261111941)) (node (lf 57727112241189) (lf 15033720928) (lf 57727112241189) (lf 57727112241189)) (node (lf 864792845495992488) (lf 7822338313941447966760) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1108003719927611542) (lf 7674674271766769500168) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 79174434898054) (lf 3473755) (lf 8707800060372300988486) (lf 79174434898054)) (node (lf 90673421238059478307602444) (lf 7822239221555506102288) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 565315) (lf 819750798014988334) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 7674521152677973508110) (lf 1892515) (lf 1892515))) (node (node (lf 86321931657349) (lf 878296495538143256) (lf 86321931657349) (lf 86321931657349)) (node (lf 11215908654132681310224) (lf 100065759117336) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 128107132035209) (lf 105565330604086) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726059) (lf 127553416003606) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 13221601413) (lf 3293443) (lf 134156257230956) (lf 13221601413)) (node (lf 352291) (lf 107214464319540) (lf 352291) (lf 352291)) (node (lf 135802505339063) (lf 963856087936253980) (lf 135802505339063) (lf 135802505339063)) (node (lf 123159329702032) (lf 15033401440) (lf 123159329702032) (lf 123159329702032))) (node (node (lf 13624254603) (lf 3424567) (lf 108863462883376) (lf 13624254603)) (node (lf 57728185999369) (lf 83572547584016) (lf 57728185999369) (lf 57728185999369)) (node (lf 1564843) (lf 11275305000) (lf 1564843) (lf 1564843)) (node (lf 6510321749) (lf 127552476479496) (lf 6510321749) (lf 6510321749))) (node (node (lf 10035244958226898321416) (lf 3457387) (lf 129757942218856) (lf 10035244958226898321416)) (node (lf 6936768500368374268044) (lf 9664315408) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 112713432342661) (lf 8265096203806836424750) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564517) (lf 8560036925811680657422) (lf 7852564517) (lf 7852564517))) (node (node (lf 1237015) (lf 756694358065217564) (lf 1237015) (lf 1237015)) (node (lf 864788446912512144) (lf 8265105198911463276568) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 59928551710789) (lf 1008906380411404342) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943791) (lf 107763145932836) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 9597689991) (lf 3408145) (lf 8781478931584518651940) (lf 9597689991)) (node (lf 99517145063557) (lf 109964249645128) (lf 99517145063557) (lf 99517145063557)) (node (lf 1515577) (lf 774711503206318120) (lf 1515577) (lf 1515577)) (node (lf 12544308438262509879364) (lf 90169080578056) (lf 12544308438262509879364) (lf 12544308438262509879364))) (node (node (lf 95118293049483) (lf 3178821) (lf 7674728341350577111096) (lf 95118293049483)) (node (lf 101716705222793) (lf 6641584550441164013584) (lf 101716705222793) (lf 101716705222793)) (node (lf 12953559197) (lf 864785691690139692) (lf 12953559197) (lf 12953559197)) (node (lf 1008927826794610844) (lf 91268860657676) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 936828446616682632) (lf 3375485) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 97318524510375) (lf 85772107743256) (lf 97318524510375) (lf 97318524510375)) (node (lf 98531217821732469624815622) (lf 864790089736650804) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 127552879132686) (lf 7449927751) (lf 7449927751))) (node (node (lf 819738705199775878) (lf 107212853706780) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 31339638579221) (lf 6420241642551826022428) (lf 31339638579221) (lf 31339638579221)) (node (lf 130305886871693) (lf 954868682440998976) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727329169461) (lf 130853024677926) (lf 68727329169461) (lf 68727329169461))))) (node (node (node (node (lf 1597573) (lf 1112522164304265398) (lf 135252279214136) (lf 1597573)) (node (lf 828746454143238280) (lf 954870334929666092) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 134702591025317) (lf 98966515908636) (lf 134702591025317) (lf 134702591025317)) (node (lf 100949364644900102929465414) (lf 954875276826361932) (lf 100949364644900102929465414) (lf 100949364644900102929465414))) (node (node (lf 79791760605869320014209028) (lf 3522847) (lf 8781478932684030279718) (lf 79791760605869320014209028)) (node (lf 100617059360903) (lf 13087244366) (lf 100617059360903) (lf 100617059360903)) (node (lf 3825541145) (lf 8264961092519480180776) (lf 3825541145) (lf 3825541145)) (node (lf 12618104422856248672326) (lf 6789149491433807593480) (lf 12618104422856248672326) (lf 12618104422856248672326))) (node (node (lf 3154255887) (lf 3277139) (lf 114362363281476) (lf 3154255887)) (node (lf 26941055131685) (lf 8264925050528321617936) (lf 26941055131685) (lf 26941055131685)) (node (lf 11806208975238779568176) (lf 117659287601196) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 123709958095056) (lf 9002803818478277361676) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 46732801155093) (lf 1008913528579162128) (lf 46732801155093) (lf 46732801155093)) (node (lf 1450033) (lf 95667712540696) (lf 1450033) (lf 1450033)) (node (lf 57729796874249) (lf 8265096207105371308084) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108474212521) (lf 9002893894868871446548) (lf 128108474212521) (lf 128108474212521)))) (node (node (node (lf 1409392645) (lf 2023615) (lf 130855843250256) (lf 1409392645)) (node (lf 120956816359564) (lf 819754099167117364) (lf 120956816359564) (lf 120956816359564)) (node (lf 30239992635415) (lf 7527172387765978988572) (lf 30239992635415) (lf 30239992635415)) (node (lf 12396644407632502292552) (lf 1008923970718318670) (lf 12396644407632502292552) (lf 12396644407632502292552))) (node (node (lf 110512261243017) (lf 3457327) (lf 8707908129171172032550) (lf 110512261243017)) (node (lf 31338833174537) (lf 1015875) (lf 31338833174537) (lf 31338833174537)) (node (lf 864792845361676440) (lf 954855485617061928) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 761939) (lf 8781478916191355863048) (lf 761939) (lf 761939))) (node (node (lf 95667109314694) (lf 3375457) (lf 127556637229126) (lf 95667109314694)) (node (lf 95119232770189) (lf 7527136352371890192400) (lf 95119232770189) (lf 95119232770189)) (node (lf 1614019) (lf 7896071250339426730030) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 108861181181966) (lf 1990851) (lf 1990851))) (node (node (lf 117108257235077) (lf 918841536568459288) (lf 117108257235077) (lf 117108257235077)) (node (lf 97318524526737) (lf 7822320290746845429784) (lf 97318524526737) (lf 97318524526737)) (node (lf 1044945627757707400) (lf 109963377180726) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1071986469458493610) (lf 96767089967126) (lf 1071986469458493610) (lf 1071986469458493610)))) (node (node (node (lf 7231862348606289805445) (lf 3482023) (lf 8560036937906308562980) (lf 7231862348606289805445)) (node (lf 1400995) (lf 100066497888310) (lf 1400995) (lf 1400995)) (node (lf 100617327796375) (lf 954848891231698972) (lf 100617327796375) (lf 100617327796375)) (node (lf 102158438002440724053245970) (lf 78074452492296) (lf 102158438002440724053245970) (lf 102158438002440724053245970))) (node (node (lf 909820592747806859) (lf 3391803) (lf 8707800048277673082928) (lf 909820592747806859)) (node (lf 101716705222823) (lf 6420169578360718196752) (lf 101716705222823) (lf 101716705222823)) (node (lf 4362575925) (lf 810742496161595436) (lf 4362575925) (lf 4362575925)) (node (lf 6241820749) (lf 8707908112678497615880) (lf 6241820749) (lf 6241820749))) (node (node (lf 10035389090457605734408) (lf 3285391) (lf 135255768875116) (lf 10035389090457605734408)) (node (lf 8707709974640019669132) (lf 954842294161932304) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 117111747289221) (lf 123156980039726) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241477) (lf 8560081961807954444302) (lf 15638241477) (lf 15638241477))) (node (node (lf 3691175955) (lf 810737553593761820) (lf 3691175955) (lf 3691175955)) (node (lf 3691405331) (lf 10201563160) (lf 3691405331) (lf 3691405331)) (node (lf 44535388872717) (lf 109964048269376) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986913395) (lf 129753378816036) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 10134610055) (lf 3277077) (lf 127554355527716) (lf 10134610055)) (node (lf 6641602578041397330052) (lf 109964250021960) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 3825655861) (lf 783718699374067752) (lf 3825655861) (lf 3825655861)) (node (lf 12544308438262509764628) (lf 107761266884616) (lf 12544308438262509764628) (lf 12544308438262509764628))) (node (node (lf 95117487743109) (lf 3342661) (lf 108863999754296) (lf 95117487743109)) (node (lf 6789194545579406164104) (lf 7527028265980833103888) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 864795044384964764) (lf 105564659515436) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 794719) (lf 108861046964236) (lf 794719) (lf 794719))) (node (node (lf 936845489248239752) (lf 3473789) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 97318524477583) (lf 6641584554839210524696) (lf 97318524477583) (lf 97318524477583)) (node (lf 127008023044231) (lf 105565196386356) (lf 127008023044231) (lf 127008023044231)) (node (lf 6912794663) (lf 90169885884436) (lf 6912794663) (lf 6912794663))) (node (node (lf 963870386017198214) (lf 878297596123529256) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 64325255864341) (lf 7527046286976412385308) (lf 64325255864341) (lf 64325255864341)) (node (lf 130306155323533) (lf 123158187999296) (lf 130306155323533) (lf 130306155323533)) (node (lf 134706416615604) (lf 107763951239216) (lf 134706416615604) (lf 134706416615604))))) (node (node (node (node (lf 1597575) (lf 7852597305) (lf 127556503011396) (lf 1597575)) (node (lf 101165338640520) (lf 13087637548) (lf 101165338640520) (lf 101165338640520)) (node (lf 134702322458773) (lf 7822239228152575868956) (lf 134702322458773) (lf 134702322458773)) (node (lf 100949364644899552838074382) (lf 7896161338824648720460) (lf 100949364644899552838074382) (lf 100949364644899552838074382))) (node (node (lf 92919001325703) (lf 3260709) (lf 7674737338654227218470) (lf 92919001325703)) (node (lf 8486322024707362447522) (lf 14227767363) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 106115288719529) (lf 864783492666884136) (lf 106115288719529) (lf 106115288719529)) (node (lf 135804116164807) (lf 8707610875103090622472) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 5301723147) (lf 3539285) (lf 9076734940747651481668) (lf 5301723147)) (node (lf 26941055082509) (lf 7084360451406527102992) (lf 26941055082509) (lf 26941055082509)) (node (lf 1441187618913452080) (lf 7527082325669036064814) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1892581) (lf 7674737324360576057356) (lf 1892581) (lf 1892581))) (node (node (lf 83418980840614172431630340) (lf 13087408144) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737416622121) (lf 7379508360984463310872) (lf 35737416622121) (lf 35737416622121)) (node (lf 128106595147973) (lf 963869284625989684) (lf 128106595147973) (lf 128106595147973)) (node (lf 1049465172316979368) (lf 9003074038853966594068) (lf 1049465172316979368) (lf 1049465172316979368)))) (node (node (node (lf 4630683653) (lf 135255903944894) (lf 1949806) (lf 4630683653)) (node (lf 4228046863) (lf 954862087988478004) (lf 4228046863) (lf 4228046863)) (node (lf 93696104730989123407855654) (lf 900805695703154716) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12396644407632368042000) (lf 1015886) (lf 12396644407632368042000) (lf 12396644407632368042000))) (node (node (lf 7379454317793297612932) (lf 3244337) (lf 7674674293757002055728) (lf 7379454317793297612932)) (node (lf 26940786647049) (lf 6420151563962208682000) (lf 26940786647049) (lf 26940786647049)) (node (lf 516147) (lf 92367298871336) (lf 516147) (lf 516147)) (node (lf 1827037) (lf 7674737322161552801800) (lf 1827037) (lf 1827037))) (node (node (lf 44531361898509) (lf 3490145) (lf 135253218738246) (lf 44531361898509)) (node (lf 97318390243469) (lf 864770301614358544) (lf 97318390243469) (lf 97318390243469)) (node (lf 1613893) (lf 7527172397661583638574) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 129751902421006) (lf 7315726437) (lf 7315726437))) (node (node (lf 117110136348821) (lf 963853888912908312) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751766697) (lf 7896125281440327368728) (lf 106114751766697) (lf 106114751766697)) (node (lf 5302231115) (lf 12214452278) (lf 5302231115) (lf 5302231115)) (node (lf 130307900154029) (lf 108861718052886) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 2617319431) (lf 3178761) (lf 96768029491236) (lf 2617319431)) (node (lf 29140078338053) (lf 105558351306816) (lf 29140078338053) (lf 29140078338053)) (node (lf 135802505322663) (lf 1008892086760243228) (lf 135802505322663) (lf 135802505322663)) (node (lf 16309215443) (lf 78074452492296) (lf 16309215443) (lf 16309215443))) (node (node (lf 42333143965709) (lf 3350935) (lf 127555160834096) (lf 42333143965709)) (node (lf 128105521160359) (lf 7379400270195359711248) (lf 128105521160359) (lf 128105521160359)) (node (lf 4094074925) (lf 810742499248603180) (lf 4094074925) (lf 4094074925)) (node (lf 6241755165) (lf 6789041407241773760524) (lf 6241755165) (lf 6241755165))) (node (node (lf 97316511015049) (lf 3375481) (lf 97316511015049) (lf 97316511015049)) (node (lf 26941189316623) (lf 9664692240) (lf 26941189316623) (lf 26941189316623)) (node (lf 8412634141899923931268) (lf 7379517383576880857140) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676901) (lf 8560117990604973473806) (lf 15906676901) (lf 15906676901))) (node (node (lf 84023517546404981246148614) (lf 107212853329948) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12148170899) (lf 7084306414808068325404) (lf 12148170899) (lf 12148170899)) (node (lf 100344237589254090412032012) (lf 112163071557696) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577880243) (lf 96768163708966) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13355901063) (lf 3424537) (lf 9003056033251550101540) (lf 13355901063)) (node (lf 8412526040113556504708) (lf 13691543628) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 31339772715033) (lf 95668786282536) (lf 31339772715033) (lf 31339772715033)) (node (lf 134705007206597) (lf 127552476479496) (lf 134705007206597) (lf 134705007206597))) (node (node (lf 112711552868493) (lf 3293511) (lf 9002947957855609290808) (lf 112711552868493)) (node (lf 8560118009301034123400) (lf 6420241635954756255760) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 532543) (lf 900814491796176940) (lf 532543) (lf 532543)) (node (lf 15101321431) (lf 129751768203276) (lf 15101321431) (lf 15101321431))) (node (node (lf 12013707411) (lf 878287698908119056) (lf 12013707411) (lf 12013707411)) (node (lf 131403519221903) (lf 7822176175558769311768) (lf 131403519221903) (lf 131403519221903)) (node (lf 8486466154191170060422) (lf 109963242962996) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257831) (lf 107762072190996) (lf 15638257831) (lf 15638257831))) (node (node (lf 31337759301653) (lf 11274838056) (lf 31337759301653) (lf 31337759301653)) (node (lf 93091568025198314593337364) (lf 94568469331996) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8707854109071898132676) (lf 7822338331533634011208) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 134705476960436) (lf 127555160834096) (lf 134705476960436) (lf 134705476960436)))))) (node (node (node (node (node (lf 90119) (lf 13798700558169410289718) (lf 107764488110136) (lf 90119)) (node (lf 10330428896601853558792) (lf 810742501865848876) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 134702591025331) (lf 7895990175650529263644) (lf 134702591025331) (lf 134702591025331)) (node (lf 8707854109071898083468) (lf 7896161336625625464904) (lf 8707854109071898083468) (lf 8707854109071898083468))) (node (node (lf 22541666230281) (lf 3490077) (lf 8560081975002093977638) (lf 22541666230281)) (node (lf 88859811084653856798556166) (lf 112163273277516) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362543157) (lf 810740297138339880) (lf 4362543157) (lf 4362543157)) (node (lf 990909030104334484) (lf 6493992579054663139336) (lf 990909030104334484) (lf 990909030104334484))) (node (node (lf 6346382602072256233604) (lf 3359055) (lf 135252279214136) (lf 6346382602072256233604)) (node (lf 11611234443) (lf 94567664025616) (lf 11611234443) (lf 11611234443)) (node (lf 12953575599) (lf 1008900880974069804) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457348688) (lf 9002749775282748817420) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 945853788350218387) (lf 783715955024183312) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 131403384938639) (lf 774702704026288152) (lf 131403384938639) (lf 131403384938639)) (node (lf 40136939708425) (lf 112162266251316) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 129752305074196) (lf 16577781927) (lf 16577781927)))) (node (node (node (lf 1597587) (lf 1711436585663037532) (lf 1622086) (lf 1597587)) (node (lf 1279072873654419468) (lf 864786796906020910) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 9002857884217955877012) (lf 7379562406379015110684) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53331750412361) (lf 963882478765523020) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 110510650499205) (lf 3227943) (lf 8781587019075087368230) (lf 110510650499205)) (node (lf 26940786663461) (lf 14362001475) (lf 26940786663461) (lf 26940786663461)) (node (lf 101716973658265) (lf 7822320299542938452008) (lf 101716973658265) (lf 101716973658265)) (node (lf 1108007568553951430) (lf 8560081958509419560968) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 96216999387275) (lf 3359067) (lf 9003074065242245660740) (lf 96216999387275)) (node (lf 90673421184014633310388236) (lf 810727106085814288) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12953559217) (lf 7822239238048180518958) (lf 12953559217) (lf 12953559217)) (node (lf 1925351) (lf 134149814779916) (lf 1925351) (lf 1925351))) (node (node (lf 99516339626131) (lf 734172511369134104) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737416605713) (lf 819738700300075032) (lf 35737416605713) (lf 35737416605713)) (node (lf 128107132035269) (lf 7527136373262611120182) (lf 128107132035269) (lf 128107132035269)) (node (lf 13355938164705535279146) (lf 108861718052886) (lf 13355938164705535279146) (lf 13355938164705535279146)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 134155988795496) (lf 13221568645)) (node (lf 1288081174635397134) (lf 12080144436) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 101717107957911) (lf 112160655638556) (lf 101717107957911) (lf 101717107957911)) (node (lf 123159329734856) (lf 14228095060) (lf 123159329734856) (lf 123159329734856))) (node (node (lf 5033287691) (lf 3506485) (lf 9002839867066505691184) (lf 5033287691)) (node (lf 31339370061833) (lf 684626313432203280) (lf 31339370061833) (lf 31339370061833)) (node (lf 1548467) (lf 117659019165736) (lf 1548467) (lf 1548467)) (node (lf 1728715) (lf 8707800026287440527368) (lf 1728715) (lf 1728715))) (node (node (lf 44531361882121) (lf 3178857) (lf 135253889826896) (lf 44531361882121)) (node (lf 130304812884133) (lf 112159850332176) (lf 130304812884133) (lf 130304812884133)) (node (lf 97926681115941660810297348) (lf 1008901980485697582) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 6494001589552452780046) (lf 7315693637) (lf 7315693637))) (node (node (lf 7822230218758660702340) (lf 89620399226904) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 864788446912544936) (lf 83571205849112) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1053954476615417994) (lf 117659958689846) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307833036972) (lf 91270471270436) (lf 130307833036972) (lf 130307833036972)))) (node (node (node (lf 2617434119) (lf 3244303) (lf 7305739405685070168100) (lf 2617434119)) (node (lf 99517413531813) (lf 13087801408) (lf 99517413531813) (lf 99517413531813)) (node (lf 9076626847213796245654) (lf 7527046293573482151976) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 46734814781461) (lf 7674512142180183867400) (lf 46734814781461) (lf 46734814781461))) (node (node (lf 86321394720907) (lf 3506497) (lf 8781713125362212110384) (lf 86321394720907)) (node (lf 101716168319113) (lf 702640715028725776) (lf 101716168319113) (lf 101716168319113)) (node (lf 8389107741) (lf 100067101294636) (lf 8389107741) (lf 8389107741)) (node (lf 14832804045) (lf 8559955859918876213260) (lf 14832804045) (lf 14832804045))) (node (node (lf 114910844559501) (lf 3539321) (lf 114910844559501) (lf 114910844559501)) (node (lf 91276186993368266130636814) (lf 7379400274593406222360) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 98531217821735768226848834) (lf 819754096549871668) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047274567) (lf 8707800029585975410702) (lf 7047274567) (lf 7047274567))) (node (node (lf 118209782161559) (lf 10940022812) (lf 118209782161559) (lf 118209782161559)) (node (lf 8929043885775664726162) (lf 8264898035527627112476) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912724082829) (lf 105561438404672) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389566549) (lf 1359910) (lf 8389566549) (lf 8389566549))))) (node (node (node (node (lf 1138821) (lf 16577781943) (lf 127555697705016) (lf 1138821)) (node (lf 101715094462613) (lf 864785690951942188) (lf 101715094462613) (lf 101715094462613)) (node (lf 103916265447573) (lf 7527082315773431414812) (lf 103916265447573) (lf 103916265447573)) (node (lf 61028331806735) (lf 963880279742267464) (lf 61028331806735) (lf 61028331806735))) (node (node (lf 79791760605864921497911300) (lf 3440927) (lf 7674674288259443916838) (lf 79791760605864921497911300)) (node (lf 96218610196615) (lf 1597518) (lf 96218610196615) (lf 96218610196615)) (node (lf 35737953443865) (lf 7084369471799921393704) (lf 35737953443865) (lf 35737953443865)) (node (lf 1098999269653250196) (lf 8707601867903835865096) (lf 1098999269653250196) (lf 1098999269653250196))) (node (node (lf 7527046286980775231620) (lf 3244369) (lf 7674737355146901635140) (lf 7527046286980775231620)) (node (lf 15771984011) (lf 7084333429808762830864) (lf 15771984011) (lf 15771984011)) (node (lf 1564847) (lf 8265096202707324796972) (lf 1564847) (lf 1564847)) (node (lf 193520556802128) (lf 96766418878476) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 15944596496389) (lf 107212048023568) (lf 15944596496389) (lf 15944596496389)) (node (lf 8781505959783715651726) (lf 7822203197156533583896) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 57729796874309) (lf 12080234548) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047028777) (lf 9002839851673342902292) (lf 7047028777) (lf 7047028777)))) (node (node (node (lf 1409359877) (lf 14020088509751603462204) (lf 1704016) (lf 1409359877)) (node (lf 103914386137229) (lf 11678277678) (lf 103914386137229) (lf 103914386137229)) (node (lf 31339772698647) (lf 7896071240443822080028) (lf 31339772698647) (lf 31339772698647)) (node (lf 44535388905489) (lf 963886874261880910) (lf 44535388905489) (lf 44535388905489))) (node (node (lf 92919001391241) (lf 3391789) (lf 129753513033766) (lf 92919001391241)) (node (lf 31339370061863) (lf 15033172035) (lf 31339370061863) (lf 31339370061863)) (node (lf 864792845495992472) (lf 8265060171711282511912) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1108007568553853078) (lf 101164197019656) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 783705509597364358) (lf 3490139) (lf 8781587036667273412678) (lf 783705509597364358)) (node (lf 97318390292645) (lf 8264961079325340647440) (lf 97318390292645) (lf 97318390292645)) (node (lf 581699) (lf 7379562416274619760686) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 96766553096206) (lf 1990891) (lf 1990891))) (node (node (lf 99516339658901) (lf 810737553325326360) (lf 99516339658901) (lf 99516339658901)) (node (lf 11215908654132547092496) (lf 819738703387082776) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1044949476249747652) (lf 864791192335286326) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040943819) (lf 8707601875600417259542) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 11074183301) (lf 3350935) (lf 6494001601647080685604) (lf 11074183301)) (node (lf 417827) (lf 100060793061411) (lf 417827) (lf 417827)) (node (lf 101717107859607) (lf 10469621788) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728595) (lf 5460866824533992112136) (lf 1728595) (lf 1728595))) (node (node (lf 11476787339) (lf 3506487) (lf 9002902917461288992816) (lf 11476787339)) (node (lf 101716168335525) (lf 684626316519211024) (lf 101716168335525) (lf 101716168335525)) (node (lf 1466539) (lf 7084333445201925619756) (lf 1466539) (lf 1466539)) (node (lf 6510321741) (lf 129751499767816) (lf 6510321741) (lf 6510321741))) (node (node (lf 10035389073414974177288) (lf 3178861) (lf 134155988795496) (lf 10035389073414974177288)) (node (lf 8707709976289488486564) (lf 79173159338000) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 125908377215173) (lf 116559910174766) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778560549) (lf 9002758783581515202574) (lf 6778560549) (lf 6778560549))) (node (node (lf 3691192343) (lf 878294296783290396) (lf 3691192343) (lf 3691192343)) (node (lf 864788446778294416) (lf 117657945423896) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 42336231399437) (lf 12214829110) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911023) (lf 108862657576996) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 10134560903) (lf 3457297) (lf 9002839860469435924516) (lf 10134560903)) (node (lf 125906229469349) (lf 13422362691) (lf 125906229469349) (lf 125906229469349)) (node (lf 35737953558581) (lf 6641611585233067819048) (lf 35737953558581) (lf 35737953558581)) (node (lf 12544308438262509879316) (lf 91268592222216) (lf 12544308438262509879316) (lf 12544308438262509879316))) (node (node (lf 112710479093899) (lf 3195205) (lf 107764488110136) (lf 112710479093899)) (node (lf 128105521225897) (lf 6715371526736136437776) (lf 128105521225897) (lf 128105521225897)) (node (lf 12685058221) (lf 7822284272944942678060) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 96766418878476) (lf 1826911) (lf 1826911))) (node (node (lf 7674638247921714299016) (lf 3391869) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 97318524510351) (lf 702645113075236888) (lf 97318524510351) (lf 97318524510351)) (node (lf 98531217821735768159698950) (lf 7822284277342989189172) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449927719) (lf 129751902421006) (lf 7449927719) (lf 7449927719))) (node (node (lf 963853893275631750) (lf 774711505823563816) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 64325255864371) (lf 6641602571436743295004) (lf 64325255864371) (lf 64325255864371)) (node (lf 130306155323589) (lf 8265105220901695832128) (lf 130306155323589) (lf 130306155323589)) (node (lf 134706483601589) (lf 134151559610406) (lf 134706483601589) (lf 134706483601589))))) (node (node (node (node (lf 1138823) (lf 7986913385) (lf 108864805060676) (lf 1138823)) (node (lf 84122707067016) (lf 963864889196724268) (lf 84122707067016) (lf 84122707067016)) (node (lf 134702591025301) (lf 810733703155580956) (lf 134702591025301) (lf 134702591025301)) (node (lf 100948774286038799349235726) (lf 963882476215320652) (lf 100948774286038799349235726) (lf 100948774286038799349235726))) (node (node (lf 84122371432583) (lf 3178789) (lf 7674728331454972461094) (lf 84122371432583)) (node (lf 127005875364007) (lf 963886874261880899) (lf 127005875364007) (lf 127005875364007)) (node (lf 106115288719541) (lf 100066832859176) (lf 106115288719541) (lf 106115288719541)) (node (lf 12617996332616565440534) (lf 7674593206973476683784) (lf 12617996332616565440534) (lf 12617996332616565440534))) (node (node (lf 5301739535) (lf 3391829) (lf 8560226106682844512324) (lf 5301739535)) (node (lf 24741897609229) (lf 95667175669776) (lf 24741897609229) (lf 24741897609229)) (node (lf 1441187619047702584) (lf 123156845821996) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 827459) (lf 7674674273965792755724) (lf 827459) (lf 827459))) (node (node (lf 29139004465157) (lf 9663963152) (lf 29139004465157) (lf 29139004465157)) (node (lf 26941189365801) (lf 783709906368053272) (lf 26941189365801) (lf 26941189365801)) (node (lf 12101532530700077023300) (lf 116560312827956) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 128108541542600) (lf 7674737328758622568468) (lf 128108541542600) (lf 128108541542600)))) (node (node (node (lf 2483134469) (lf 1958111) (lf 134154378182736) (lf 2483134469)) (node (lf 120958896808084) (lf 864790095440904244) (lf 120958896808084) (lf 120958896808084)) (node (lf 65424633258023) (lf 900805692616146972) (lf 65424633258023) (lf 65424633258023)) (node (lf 101553310987325458780586000) (lf 14362001486) (lf 101553310987325458780586000) (lf 101553310987325458780586000))) (node (node (lf 6198790635083801870468) (lf 3506479) (lf 9003056034351061729318) (lf 6198790635083801870468)) (node (lf 57728185999399) (lf 1597564) (lf 57728185999399) (lf 57728185999399)) (node (lf 516157) (lf 963862685006020648) (lf 516157) (lf 516157)) (node (lf 778323) (lf 7674728314962298044424) (lf 778323) (lf 778323))) (node (node (lf 1187857) (lf 3408225) (lf 129755660517446) (lf 1187857)) (node (lf 130303739125925) (lf 7822284257551779889168) (lf 130303739125925) (lf 130303739125925)) (node (lf 1630403) (lf 8265006131814288850990) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 114358739402766) (lf 1990819) (lf 1990819))) (node (node (lf 117110136316053) (lf 83568118489112) (lf 117110136316053) (lf 117110136316053)) (node (lf 106114751783081) (lf 109961363914776) (lf 106114751783081) (lf 106114751783081)) (node (lf 1044949476249747592) (lf 918834384776822838) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1941613) (lf 9002803823975835500566) (lf 1941613) (lf 1941613)))) (node (node (node (lf 1105927) (lf 3514795) (lf 8707610890496253411364) (lf 1105927)) (node (lf 1466531) (lf 107214598537270) (lf 1466531) (lf 1466531)) (node (lf 135801968418983) (lf 117658213859356) (lf 135801968418983) (lf 135801968418983)) (node (lf 14430150867) (lf 6124958618387998687240) (lf 14430150867) (lf 14430150867))) (node (node (lf 1155085) (lf 3440955) (lf 8781587024572645507120) (lf 1155085)) (node (lf 97318121824393) (lf 6641530507245635469328) (lf 97318121824393) (lf 97318121824393)) (node (lf 4362575917) (lf 7896017206044386557996) (lf 4362575917) (lf 4362575917)) (node (lf 8389369941) (lf 9003056017858387312648) (lf 8389369941) (lf 8389369941))) (node (node (lf 79724190736521) (lf 3482023) (lf 135256305746036) (lf 79724190736521)) (node (lf 8707709976289488437388) (lf 117657408552976) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 125908377182341) (lf 1008901982364893230) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638241445) (lf 8707655914397899292686) (lf 15638241445) (lf 15638241445))) (node (node (lf 5838659603) (lf 878301993364799516) (lf 5838659603) (lf 5838659603)) (node (lf 7717969971) (lf 6346436651858344083484) (lf 7717969971) (lf 7717969971)) (node (lf 59928820162573) (lf 7822338327135587500096) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577896691) (lf 130852890460196) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 11208351879) (lf 3211543) (lf 129753378816036) (lf 11208351879)) (node (lf 8412526040113757855906) (lf 954875282128011340) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 35737953558569) (lf 7822203205952626606120) (lf 35737953558569) (lf 35737953558569)) (node (lf 134704470319301) (lf 108860778528776) (lf 134704470319301) (lf 134704470319301))) (node (node (lf 112709673787525) (lf 3162439) (lf 8560181064089500958776) (lf 112709673787525)) (node (lf 8560118009301034123428) (lf 7822176171160722800656) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1564735) (lf 864785694777147436) (lf 1564735) (lf 1564735)) (node (lf 6376054863) (lf 114358605185036) (lf 6376054863) (lf 6376054863))) (node (node (lf 1543675923) (lf 3506557) (lf 1543675923) (lf 1543675923)) (node (lf 131403519221927) (lf 6715371531134182948888) (lf 131403519221927) (lf 131403519221927)) (node (lf 1035945575462789314) (lf 864790092823658548) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040927463) (lf 91269397528596) (lf 16040927463) (lf 16040927463))) (node (node (lf 963870385950048390) (lf 810740302842593320) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 64324987297813) (lf 774704903049543708) (lf 64324987297813) (lf 64324987297813)) (node (lf 130306960629957) (lf 1008911877969543232) (lf 130306960629957) (lf 130306960629957)) (node (lf 134706416484532) (lf 108863462883376) (lf 134706416484532) (lf 134706416484532))))) (node (node (node (node (lf 1204363) (lf 1693418338862825528) (lf 129755526299716) (lf 1204363)) (node (lf 101165338624136) (lf 94566321848355) (lf 101165338624136) (lf 101165338624136)) (node (lf 6936804533563976614036) (lf 7896026204447548293148) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1712209) (lf 8265096220299510841420) (lf 1712209) (lf 1712209))) (node (node (lf 110511187370119) (lf 3309861) (lf 108862791794726) (lf 110511187370119)) (node (lf 8486285992611741450374) (lf 14228676692) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115288719513) (lf 7822284270745919422504) (lf 106115288719513) (lf 106115288719513)) (node (lf 118211661586583) (lf 9002758780282980319240) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 3154239495) (lf 3359063) (lf 127556503011396) (lf 3154239495)) (node (lf 59926672416805) (lf 810727102998806544) (lf 59926672416805) (lf 59926672416805)) (node (lf 12953575609) (lf 7896017207143898185774) (lf 12953575609) (lf 12953575609)) (node (lf 1925349) (lf 108861046964236) (lf 1925349) (lf 1925349))) (node (node (lf 83418980840616371454885892) (lf 79173158985744) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 26941189333009) (lf 810731501045317656) (lf 26941189333009) (lf 26941189333009)) (node (lf 110514274869385) (lf 123157382692916) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108541313192) (lf 9076897043945958047764) (lf 128108541313192) (lf 128108541313192)))) (node (node (node (lf 4630814725) (lf 1843393) (lf 1998964) (lf 4630814725)) (node (lf 157234323701774) (lf 954870335466537012) (lf 157234323701774) (lf 157234323701774)) (node (lf 93696104730989123407855638) (lf 918820091125661724) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709085556937) (lf 117661971955796) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 7379454317793767399558) (lf 3309875) (lf 101166881374256) (lf 7379454317793767399558)) (node (lf 57727649128485) (lf 6641512492847125954576) (lf 57727649128485) (lf 57727649128485)) (node (lf 516139) (lf 8265096200508301541416) (lf 516139) (lf 516139)) (node (lf 1810643) (lf 108860778528776) (lf 1810643) (lf 1810643))) (node (node (lf 26939175854089) (lf 3514795) (lf 127557308317776) (lf 26939175854089)) (node (lf 130304007577765) (lf 7527172381168909221904) (lf 130304007577765) (lf 130304007577765)) (node (lf 46734412161093) (lf 109962840309806) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 130851414065166) (lf 7852597349) (lf 7852597349))) (node (node (lf 117110136283269) (lf 10200834072) (lf 117110136283269) (lf 117110136283269)) (node (lf 97318390276241) (lf 112160387203096) (lf 97318390276241) (lf 97318390276241)) (node (lf 7181295691) (lf 100063880265782) (lf 7181295691) (lf 7181295691)) (node (lf 130307497500845) (lf 9076734915458884042774) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 4764803079) (lf 3211529) (lf 8560081973902582349860) (lf 4764803079)) (node (lf 88255274414894044227608610) (lf 954868679756505152) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 135801968320663) (lf 10469998620) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430134419) (lf 8559928836122088685576) (lf 14430134419) (lf 14430134419))) (node (node (lf 42334217707533) (lf 3375425) (lf 129754184122416) (lf 42334217707533)) (node (lf 128104447402121) (lf 7526974222785304559632) (lf 128104447402121) (lf 128104447402121)) (node (lf 4094074909) (lf 7084369473998944649260) (lf 4094074909) (lf 4094074909)) (node (lf 8389369885) (lf 7674485122781442850828) (lf 8389369885) (lf 8389369885))) (node (node (lf 114908697059465) (lf 3408249) (lf 114908697059465) (lf 114908697059465)) (node (lf 61026184060967) (lf 6198808653873847435288) (lf 61026184060967) (lf 61026184060967)) (node (lf 8412670170696942895236) (lf 819754093462863924) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 107761669537806) (lf 16443547845) (lf 16443547845))) (node (node (lf 100615582834835) (lf 954852741669879836) (lf 100615582834835) (lf 100615582834835)) (node (lf 16308936883) (lf 7379454319987958022172) (lf 16308936883) (lf 16308936883)) (node (lf 100344827939109294114947084) (lf 918839885421969472) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16309182643) (lf 101166210285606) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 13356032135) (lf 3375389) (lf 9003074047650059616292) (lf 13356032135)) (node (lf 1368103) (lf 13690830915) (lf 1368103) (lf 1368103)) (node (lf 3825655849) (lf 783718702461075496) (lf 3825655849) (lf 3825655849)) (node (lf 121510330671253) (lf 129751499767816) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 95118293049477) (lf 3457353) (lf 9076734934150581715000) (lf 95118293049477)) (node (lf 8560118009301034107016) (lf 6641602564839673528336) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 4228309039) (lf 8265060173910305767468) (lf 4228309039) (lf 4228309039)) (node (lf 1843423) (lf 130851279847436) (lf 1843423) (lf 1843423))) (node (node (lf 14161191059) (lf 878294295977984016) (lf 14161191059) (lf 14161191059)) (node (lf 96218744414351) (lf 8264898033328603856920) (lf 96218744414351) (lf 96218744414351)) (node (lf 1035945575395639430) (lf 900818889842688052) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577847527) (lf 108861583835156) (lf 16577847527) (lf 16577847527))) (node (node (lf 31337759301641) (lf 13087604776) (lf 31337759301641) (lf 31337759301641)) (node (lf 93091568025196665124454420) (lf 774704906136551452) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8117504253868195217548) (lf 112163608428616) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023543) (lf 129754184122416) (lf 2023543) (lf 2023543)))))))
set_option maxRecDepth 524288 in
private def p40690 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x130c46f92a592f6234a4b7c4fb0a2921464b78851254724dc38452a18f1e328a94fc4d90a2d25864b9882110a7214c4b0529d8da2209a2a2c52d0a89159e297856691ef25a447b529ba5364a747f482a71fa54a7615f82b31f8d4a6e7e48ffd055a3f7294cc24904c1211e477884712921e42565cacb03b62b0294bc4e110514a5629687410b1e1512949c86511354a463e8830509a14a3e3ec86c8a51b0c14067812aa5174a2c0a4813b1e6d4a2e76d81431ded04460bd81c2821b04340078110a4ff49fc38452898dce15242ff52878a02073c12152858a06048c122525b89f6496a941c4e50f7220b2940c70b24ff146493ec93d127e239a93dc30507660e3a93cc6cd0e09072e34c8923111d07160e280110395030612880450ec21054173827a817f030400680bea4ef01442ad48458016211c42252758f5e171a939c0cd0bce042a2bfc07d0afd49c61d991da90fb258c43e457f8a6e1a943c2857ea4df42fc40d90e2a4db143c41e526b8eaa1562934c253089e0b741504133828a04dc02e805900ae3fec7f3926902663ce2934c3751e71499e12982d5089e0a8233ec6770cfa1b22932c77d0541498e129877d05b20a7a930c7530f31497e1f184d0a4bb0f6c231525b89b6146292cd0f9227e206c8a35257803e07ba92ac59b2485494e32b86c8a4a31d6c2fb8560a49f1d8c029855c91e724cc479524d92d62262925c46f16e949262d092478ef6490a450c17d09a1213e42788a0a48b0dcc1b684d0a3ff0344096488ba3fe222a2bcc5370af1490e29b857aa46b14dc91a524184d200a242cc8950e1621644a0523f803e07da913d227111548f630b923b90aa224291cc9350e1548de15187830f0e20f291ac7890af548ce3c382a0a463094c151522f830207b2916c17b03d948ae31f8714a2bf1b948af522989e61472483c907244f25ec49a5225837606a40145223834a06d40145221860a0e3a28ec6e90a39487e3738686a43b1e1490dc5370afd4866900870aa42f12a427583bd0a55485629b87890afd484e129878905454846371863f0bfd483e32b868c90cb2564432520d9c5220fc6ee520b92f6241a43ac95510e925464ac8950a4131f5c3f952078dc617fa902c96b11dd480e3c482a0923f25ec48f4909910224da42ac855121122be4b888aea40345c449b51ff92f625b2492c93f1249248e4298922a3fb249449f88cea3f71bac8fcc4ed047147de4798933113d47d6275917ea2c31bac8b051f3918a258c44151f18fd2138441551d9876e47628f7c8c512c625ca8f6c305071547ae3bc8796a3d30c143df826b069d479e3a987f50e521e5a3d0d039103a40323cfc79f0e3a1e828f2c48b04b63f2a8f1c85712ed478606b87b722fd477e0438e70a3bb45c48e551db89d614aa8e5c4df23954766254852aa3a312948b251c788d6470e2678392a353095412b84d0a2ff0c141a9504982260e4a476c8a312d223b2461cb41074e33ea443c8192019216e2e186c8823345fc321863f0e221b8c41f8119235237544618887238e470c6da8491054a136427c851711c221444b7885b0ffe20f43e7879f202a46247095015902e40e242dc4f9092213648e3851711be216c46482a5060a35f48e8919f07a210f413f91d9072620c43e790150f3e100c82482ad1fb547660e691d323aa475e259900ca3ab085c202821ca3a701b405d800f0259474621f83d1233d473e03a812ca39b238428b51cb8dbe1fa441551c989f246428e3c48709b2384c6da86df0fd2468627c91a0a38b465c28b51c38c7e190c4438cab237a35f2443c4d91682384c6da8cfb0dbe13e423d83a701b6221c28a51c191c222064b88880a37f465c28a48c39baa46a44618c3aa37b13bc18283b104ce46dc2fa834ea3771f2c41e51b784ce13bc1a648c3a2c246dc5a08e131b6a33ec46184f9074e13c428c8239046e23842f38189037a21443648e09122e193c36b91b98fce19ba8dbc4db09ae33f2461cb411c2636d467d8d7d09f211ec1e983a70fd2466428a88df11c2216c42888d311860fec18c84c2a36b23848d9c971118546c629c853b0d9146be328866ea35b194434c51ab8806467a8d4cdd51682380c70984db09fa1bec08b82451116216c46f85170a32121c1d38d7d234a33ea8d3c1890fc61a228d2c3db233d468e26d84d91879468628b91971055467e18284ef09a1467636f8228a337114c41e5199890e1fa428a8829232f45c447051958926121c5ce519389e206bc11b518f847208d427881c682332d046ea8e031a7e384c1d084fb0232136c28c88df10b6222c8c7519187a610fa8c7ce03231b1bec122518b894208728c4c6df1055461e0db821ea30b1d7c2af5183912e46064b488a2a2ff190c31f8b4122fe13dc70181170df60914445885b11be143c7098d3f09b60e8428c517f907e37528bec1151e5d04c60988017026523a642c88e8a2f712848bcc09d22ef078c10e48b592ae22d2459c97b116545d60bd8028a2e7195c344517192e225ba8b7c06d025945b646f916b92f6222a449c93f112545a606b8352a2cf128c8b2c4e90a55458e277834ea2c304148afc4f30471221e473822b10af215c443415182a222044b8886ca2bb1bcc385451d836208da28dc51d096e146a8adc6d309b208a28acc6f509fa090a387c0b5043d1c3638786b30e19) (q (ReplayFast.packedGroup 6 0x15a22b7c52f0add234647588d0912b23ac44a488991d62222438c8eb10e1236649f88d8923724fc49e4905927e246a46ec93f120921a646e886890c72374431484d926621323d3c9570f4d240e4ab890291ff255c47f486f92ae21ba462c9631189235e4b888d6909725c4425490192e22402489c97b122523264bd88c891ab255446a492992aa256a487c959121d19564b58654908725a442147a7929a1e9a38dc9450e351aee49886ba924f24ac35d4915925a1aea489c9270d75236649786ba91af24a435d46559226195246ac9150ca9130e46b84c2917f2364261484b91aa130a1ecc8bf07b1002e425800a9093212400548439086002a426c84d00154e7e3c08576a65f01ac99744298a6e10a297fc25125fd09863a48260a59701ac96552758a7249d2942c6fb250949de29a9276a4e3141c93852518a6a4942935c53524d5499e03d926686230954188429f84a60a7a14ec2530539171e29c85c684fb094413e427b84a209ea13bc25104ed09e612882788537094c14d455b8a6a156a2b0c5350ac115f629b857c87cf095c1f346638a76198a13ac25104e9462627391888abb14d42ae45598a6a1562919c07b24654dc63c29370a4d301ec934521380fe484a927c535249d4e762f8855ca737133c2668462a73300a4395829ea72f0a340f853958cae1a9a9c9c2ed02c602da1abc40b09a10d461a884c906ad4e46039921aa71f01cc9c6c78124854d3e3d487c0a57f1d6c9a751a5879a467c1e743858a164692150c2db00e2094c95f878307020e14150533f80e20b6c99f538b85da14a425a53898b86180a150c2a1270f11142685385928e1e42097c0b7001e04ba919c25308be48ca9c1c25308a21e1c14e47c98dd61f2299fc253267d245e4b88916a7034704289537fa51e1b240c18662a42b01fc90a52fd82fe1b2233fc67f25f94df61258365050d151e29685468513092c144537b8e821e42151c07b04a6117c15153798eb24822996c24b26594dde06686c8a6eb01e490d533f8f0e4cfa9b9c7ab0d914d36152879e8d471a8c9a653718a6e01f4352857ca6df0bc43cd457b8a6e01cc2bd536d86421d1c2ec93549147228c1d543ad84960eb29b5c77d0f2d234e4bd88d309854da63938798a6cf13bc21348b98ef222e29a9c77d26a54d9639787d0a4cb14dc3bd85a50af5480e12992028d1f094c932468b8d161afc347536389d60d329b0c75325594d7e179879e8abf14d42af535d8dd208d29adc71f0fa14d6636386c50d4d4ce6267838891734ce440a43ad850e0eb4451c8b911454d5e2648388a69f14d4026934e880b103c20284d0a6ab1e8c3dd4341889211341a053538f321e7c3aa85b0a6a3111c26848fd8a5e10e43b8932f115722ac47e534f8bf615722fcc5f90bd61b229a6c69d0d914d2e3be8798a693115c22e84d0a68f1dec3cc494392d6250c38d53458ef21e629a1c25305414d063bd859d0eaa1e7299cc7210f314b4e3a89338812b092c02e877325a5024e28784d08003024c0008094a67f1144150533d8a5a00cc2a3533b8f521f4299cc2dd0f311abe35787c0a66f220444652b9861a1342477d2b911dd4cd611781c88d031a043f9533384961dcc21c8288a6631df416c8798a65f092c3ba8288a4d31df4934494b90c623744a5879086830d0419884d0915724cc455532d86be0a1a357c72f0fe51ab635686c30d5d48d603f9234a30b195c35548618a6a46123b8c7710d2615b2234c93310c1119e23384cb08d14cae020815725c14ca63f983df0fed4c9e28491d0914f229c433c95910cd4c96008800d03d94c8e00681ee8aef14dc2bb442980f215ea212c429098e1092990c6e1263f1bf438a520380fe480a98ec1b10dd21a2298dc63f0ff94c662d387550f2d08061008d7709ca334a100c4db09aa135c66e41f5a01a08047c141f183ea00640f85317a62e4c647e982c1201d4c6616282cd1f954c5e73e8e73058639b298ace611d060fdc736531384a2012c13a531189fa1bd493f530f891211c42418ba4a61b12542488b9aa6173e0c80681fd1f554c260bd81c08ffb1b8438a47f78ffa1c843fb47c9803e03bc8c747c78f921c7c3e353078c7e1b8c30353058db6037c94187b906524c0e4ba88b192ae22c2980c7e90fd637b297fc76304f94bf633c86c8a5f71f5c3fa52f98fae1d7c3fa52f78ebe4bd697292eea5e7113422484d0a5e31b94977c6ff0e294bb62858460a5d705ec0f74c4581be3112130c249006e0c8c13052e9819204aa970c0c902154a9626192a512d906a60d492e0a5cf094c151c787054549ee283927aa5cb14d437086e30ac1236e26188eb11b523364b188cca5c714d43af85610dd21a0c11b52e18dd208da96fc0c902114b7632c87e0a5b7032409652d9880a0702937d26f21b94b5e12a830700514b568b384a903814b4e2188288a5a3141c29552cf86b21f42966c01b0e714b2e3ba856b8a5e15aa964d157103a441a963c52f00d615b2962c3db09a1440640c9100a58701440e152c184a61e0c39c52bf85b61e0c038829ea57b4af459387e716414af63f487eb16a94aee047889991324ae64b5885e917b256445e4947a302251a45cc96911714ade47b890ca56b006400f812ca5670c141c452b18cda4abe4b9891992c62462956c7770f314aae3158e36a553124c2408daca54f) (ReplayFast.packedGroup 6 0x11d4a6655178a1214aaa8ac4f301f208cc0d081ad28ee1b0404b80af00524b5ca6a815d01a9544e32186e30e29543607a950caa230c141da850f071d543e133841eaa1b03a4014550b877e099c17a5509922624642e5c5cb0cd9541e3ad855e925720144955505a37e20aaa81c3d32a031fb4a6654878dae2084a43882aa9ff1454a7ed197105953ee46e85daa9f303f40ba54f38dca53caa7bc18929eb073410b54f3a2be08dc02480ed034200a2a66c4e1299953c628086f903b62014123843f29df233444754ed8ebe1572a75c783053953a63728236a9cf143c1c44f5982623d62a6bc4f329ad53963218714a9c7056c97754e18cb6061aa6fc2ab210d537614a812907112476444891ca9b723a44b354d9a2e220aaa6bc6e528ed535607c823306a60d340d694cea9a71bec0918246a9a30d34a67c75d04f553361fe88c512e620aaa65c4a9013a0872a64c4e70dbe1edc41654c7835e108aa62c2670841530e32b86a8a9831f8c21154bf850210f2a5ec5bd0c3152ee9d08602a97306dc21154b780ee00a2a35c72128d552d63f387e91af152ce0368134a9631b5c8f854afa4761862a56c7850aed52ae0c88228a9531c9c3cb54a7a2e247c2a52c4272947133c1a754a18cae1a12a4fc4cd069d527636b87e71055526e2b28694a9331f9c8c45497837a08daa4ac7b918bd524e48c866ca923141c1c7548f8aca1a6aa41d4830bb9523626e86d501c6522e0cd822ca913161c89a548790a625caa42c5df2907240c44254818f0a15ea46ec8dd12ed51fe3b08276a8fb25cc4298824a8f7171c364547992ea240c2ef547781f208e2a3ac88110f551ce1a6947186121f02a37c05112f551b63ac87f528d71cbc3e051658a0a125c8b25469809e09d2a33c28d07115196322879ea8c7048c684546191221594a2fc8550c2d51763ab8276a8b7342470c80e3189d51663728238a8af01f42bc545590de2242a0ac74f2829514e10692ea957b2b1c0918abca8a31d5ca27c04504f1513602481c904621b228bac07522e94f9e3ba8286917f05f41f348b580ee4f9a099c38702690246048813300010dae1b588b5117d512e03c938c8e9719ac3a5495980ee256299ac049266a07248d48970915b234c4568328a59f4b3c14353658e524d92a24c04b04f150c63b19430a88f1d5c956533580924cd29fdc76300a64feaa22c07b089e4d0aa21c04f0ec2107413d5441978a188c5e9543f809a156aa1ec743282950ee3b180530ac150e628291d0a86f033493a54358f620c42a19c17f0cc550c6029855e9297252c047542d8a5250b2a17c59b126550b616a83ce8b4f1d542d38932a6ff01449bf4933809a24ca169c77d05a6508aa0dc75528354cb63b7932ca857104c13d542587e65092a14c07d248d509e3a78544a83b1deca0e54258e9a098a997c74f265d508e3ab8798a84317043da541f87b61192a0ec5a10851506e2ce855ca8331e2414f5417865e1342423c8470a89505601b831d253100f601e83f104c5504e033842f051150463b0827aa81f1af4355540d8e3a09e2a05c4ef22fd502607e8600a80f07840c3540580de084405e53fd85d6011403893fca8071d5c13c54018d861c52427c8f5109e098a1d6c06306ba1da41d653ff8e9e4a648fb8546a7fb1df43ab93fba6860a7c13d838504f14fe63b1827aa7ef13341a953f5808e16a405d53f38ec609e29f8c33d04f14fbe022827485af01c416b80b6a7db00fc131526580e649929f5c0470b5602ea9f4c1af09e21bac11b49478ed2251a303c8410a3e20f2300c6010d82181a9f3c38727cb1e0c9184959870e25629f1c6610fba061a9f0c49f0a550ce619c87ad27994f7e45888bea7bb1c2446b8936a7b70f6c20f53d98f0e0a7a9ebc30d0e714f56108844f03e14f4e3a993308d071a0c2b053d18e4e1f029e7c7b1279b032c18853cb8b96244a9e4c77726754f1e3fe86c30d0d4f163a892aca7871bac9d552cba5964adc31b53c18ea21e629dfc50d09a14ef629483cea77722048ad53b9899208e29dbc78124354ed63708686928f251c91b53b38dc617f29d8c1ab030d440601c91008e971d2c2a353af86ba0a1a424c4c508d5049642481248c7318e409253ad808e24463aa855c90d30d74453479d8eee1e7231cc63910d224429d5c4ed046d4ea61648fc8a74f094c3c1934300524e961f0818692c7258c83490510566416a433c6eb046921264338848a7471a1c36385fea7431b1438a539d85ae01c44ad5393921e23c2422c0c510894dfe3418860a6f701cc2bc536f8b8603528e3c50b238d4cbe2ea85448f371d443cd4947928e4dea982c8df0a2d17ae06685eb24e94b668b58242a52b1d9c2b5523780c60d743b48286a3d34adc31d51c991564cba880c5d5252925ee3ad855c92e3039c014496b8dca13c411c49698dca08d2453c125114e0a1a4b1c96320be0abc82a4963856e0b24827495b86ee25663c1829e92af21d4005457d8f1215f24aac77b0af925363698708928b46c49bf493f89ca4c1249ec253246d1e863d0903e926714d49ce493180824e4a497c77726dd23f603588fc8ee314bc3b8492d82fa4b6212fc81722010926124825e84cb092413242638492098a495c46f23910a2e125828a8507092c141456d8a5e15b2143c24b050d0a16125828491d70ec48f445698a5e))) (q (ReplayFast.packedGroup 6 0xf32b29c0df065159460d784f10475593e2788236aa2b58c4a8a48a780c6229aacdc6f32b35024601b8090862b137418a413380f604ca1d6c2b30759251e2c789468f93003c3e4564d8de246b2b10c74d2c41573e1d095ceaaaf1434aab555989c255621c8c09d0721592e32b957cab2704a4ac955a98c4656a2ae0c6f92b81531e27894c6a957137ca5554c589de5312997c037265d4ffe01f93fea75f018c9d748d58a66235232ac5330ca90f6612783d8ac8f0ec4b2355bf89c656faaa7c4e72a9d39660398e58a84f00fca13479b85b21e6a9f3c06b27cd514e0379452aa5f1394a97547789e651daa4bc6e9292d48de15992368ee301a43b8519989b64662964d2c9102e206c882564989da14722f4c75d0bd11a0e3af8682a7e7014c9f9545185d651429d6c5ab275915f603f857ca5ff014c97f56478a1e1f3c14891ecaa7754ec19255bf8dba56fab22c6dd270256fab21c6dd0a2e4704adf56418da6137c38489092b6158fe92792bf069958f611b823901924892b1dc29300da0be2b1cc1bb0475530627386df110245c411494c1231158de36b819309ce08a2b1ac28d25d958ce36c912a9e9b1b747a654f389e653cab18c0f92aa158be07d9582ac5b1bc44a641cb8396090ab15c24528aa054ab14c4f10a39255e062803512ad589e37c81d10485519e2859466ac4b133c2638267069d52de1c5838f019252daa51c4ef29461082afac4db2939553e36f822a9eab1bac11c4f4d81ba08aa7a3cd3f1baa0e845a045f7808a0b8caa745e980960d2413e44438bd217dc3644441888612f42204e5f8df648f41204e598b4657d2341c0510d05151e01f874f0a8d395e72b8e5905960ae47a34e599eaa0ac47a64e579cae39641598e5e8d5f1d643575623a4620ee49a1562187ee098ab0fd2052c1d58760069242a70b4e14143561b80ea04d2b0cc2ef2689585e25482f4a3ef1d3c8fb474b8e9e00fc3a551f7807e47da3a5c74b07ee213a967c77500d646049675615807e1d3c94c52cd803a4b328fbc54523ee4a6201ec74f0079584eb098abf03262b5ab09c19b032a2ae2b08c19504c5583e3a08544ac1b4864416560b8bde493aafec04b2bf9582603e86a6ac0f1d449e295fba68a20f29b4c75126d257eab02c13502d9580e408846aac031e0c1bb933aabff079c10c55fd8eba0d2413c55fb8ea21f123bfc77f0fa157e62d5879eaa9f0cfcaa755f7a3064a62afac1652be7010405d52bb8e9e00fc95d9298abe30df409848a786ca1dbc30788a6abdf003409a55eda7261512af5c077026957a636f84e71059579e94295e5a2da145aa0cc07f2831578e4708512abc31b7c41655dfa87a577645d83aa91470d7c451932c92af255c0ce55d98f024ceaa0ac03f0e9e5764a0a486980c621a2130c75b008e16a413055db8b5a1e7aaecd1f70a891e6e3be879aaab30654aac4af595a22bd40718ae8abaf129c17a55d58ea24d2aae9c7791079574658b8b3b2b9f0e6458354a98ea252a43e25293a5260392ae6c6410f2d561e0279586ab9704d40b5543d857e50f2960c7a92581252e29a85370b69227e39387c48e7b09c41a642618bde1572048c09104c111a602f873d059616343b3894a8123227c234809092a71ddc98c48f392a623cc2a248bba49a22eaae4c6f50975571e3be829eab8b13f428b55c38b3e167417c55c183a20902adfc0e3045556f614684a105f956ee3ad87590d0956e627c843b0a2e56de46688e2ab6b1ebc36455b384aa094c1c455b18da652aaad7c6570d0d561e20e9586ab5b0c2c1c755ab8a6a14e42fe55a98d9e54aa3fcc7290e3a1fe2ad3c5b90b621dec90d55a58da644aaad1c6d32256242438455a18c561bccacfc6d322565676484870aab37045c31582452b33489c386487190e22502acbc1010475565636386c50d5512ee122832da44e1c22193c32d09760c9a895c4e301b608aa88bd1171d8a161c89555598dae1fb4aac882eab2702641dc8172ab2349b4a1b86c8ab1f1b6ca3c952eab1b4ca420f558b835e1092ac4ce8f20f60ae482b51efa3de1002ac3c76104f9561614782f48723128414982f4871b0e44266838cab0706c49ae555189e25542941c6cf24324a0a333c6fb0b7a244c33385e0a90b16f4a4255818ca2244aabfc28d08cd555e40895569abb121c23d8d5caafb06c4343557b851a55e69cd838aaaef079410e55758dca464aab9c64325dd55c607d8234aadf0e3c16a8392aadb1fa43dc952f233225b44b988d3118a0c52ab5c7e90fd6382aa78c3d329e155a64598366aacf1e1c14e55658da247c2ab1c8b502e555860d0955f8cbe061a8ecc50723b1557603b829aaab74dc42be8462aab31944a91d52312e5555e0f38464aaab23141fd55538a0e0eec2955551835e08caaa7c75d04f153060c494c0aa63141ca9848ad860622b2aa6c28f052a12c2aa5c17f2a931f6c33155478fba22faaa2c9612311550e09194f0aa83035c195553f8eba09daa9ed1ef07f554ee26083faaa730a341c5553789921314263828d071620c4231553587a611d41fd553381f647eaa98c3bb23a154be3dc86db105d54b636d9282862b130418a83faaa5716f42ef5529815e129c10f55278fce2082a92c6ff1079548e48c866eaa430a54976551f890625ba9f0c50527c154764bc9498aa371274295551987a6) (q (ReplayFast.packedGroup 6 0x8228efc87d04112dfe5bf88409a53139cb624c9589ce1b7cb964c7b81ae5e125d5c979105d2dfe7a182d71756125c25184a518f63554a0b8b7f00da45f263dc06f00ea5aa25d5c4ef092e128c25281372f262eac63d834d06a24a346aa94172f123cbc9e2929b2e7531ee09b92e92f02477c5c9cc7b1a522e4c04381cf1cd52eae25284a3092e5e4c09b8271016e35545bfcbab282e2dfcbb08c94af2704dc99281ed016e007c09596a99aaa477e5d594172e763cba5d5d6a9073e477c5d5579189de06e407f8232af1702dcbc0804304655e267ee8f2f20030d948005781808202dabafc8151066530ab8fd2af104d5c263f98420acc701bc0f655fba55a57eaa0bc39f19914f4e267834c9e875dc416b8f42a4c7010405c4f4389de14ac6fa42d7af020b5c09b852907991a063a887532cb110ce374966285af5e04340843319920f6c277813705ae11943c3829f00e23d0c21093d3262d3d0e1ed84ef282d0b5e1ed84ef00f6498c268832f1e860b5c98b4f4387b613bc7a19417262d3d0e277820d282e107a795c78700ee0a7a219d7810d0209fcab3955d053601ec219829d0efa5a44b84969b1caa0b3479d4433ae763254b878f2b08663d0a340d781026e5e241ed84631066202c34083db08c25d7cbc5468187b6118427781e303be5c7c268872323620cbcb6c8681083d5e26bc497911b955476273919d11125472bc8c47f2e115e3e992806f016d3f1ebc782c1056a3f1abc7ce6f055239b2bc6d78d056e0ad473e578d9fd20b34737578b89de0f6c231880f09a20cbc2108cc924c24c5abbac2812ee95e26bc08cc888131024268412f80da04babafc4ef00de5d7c05b578785863f1abc2c8572a9d0b5e27782d72ebf09c4baf578389de09c40dc841eaf030ef4420577f80f6256ab8fc4ef09a25c7c0d992d6a94709cca51577d922e21eabbdc07127b15de61c783890f065dde0389342aeeb11fc7ef4f0f9e1e3a9409c8f52aee701c497353e580e24f92bb8c51110815d262879748aedf021c664576d89de5b1c082841306995dae0e7843eaed3022410556858dd25a12bb3c6db0bae20b2bb2d56724260a6c03d86acaec713e423c8516aec3073c7d156c5a33a46240c496c4aebf010c20f575d86ee118abadc0871ce55d661ee817b083d5d5e2678426aeab136c4155753902220f2ba8c8df0a355d3e0db8424ae9b1f3c936574b8c9a3cdaba4c7cf0f9a5b2ab47d68f0c4a38e2ba3c4fd0a315d16b7b8f4cae874cdc7a6574184da107ab9fc4cd06a95cf60d9841eae1304dcb84573b822a31eab9cc4fd23195cde91a86acae6b07942b986acae671afc3638604ae6322041d39720ae5f095cb66572d905a478caa7572ba2e2220436f954f105a035c3db940aae531b2c8c957278612134221ad16b116610d446956b789b65adc28c572580da02eab91cd172cc2316ab63c1052d8d5c864708518ae3f13bc268841f04e24b5ab78c6f92de15c760988f2eae37087c10c806f01755c6632b931cae2f140c1224ddba7d2376ab8ac3dd233d59ee36f84e72e1a08a2a43c7e7290d2376a9688dd2cf5565e0dc9596ae27096420f5711822a140cb3a570f9e6255747ef570da3c64622b85c1311e615c26098969b1e615c1e974800d25c15c163f1882aae0701ec14f57018dda1b22b7fc7f308455bf60d381b900515bee8b6823eadf3133c1c556f7a3821462b46c6e72d195bd68b68518ade713f424995e52c4d5bc6b768518addf10949f9868aaddb45b4122567b8db61ee4b3d56eb804604b2b74c7a9069d5b9e27784cf08120d32b72c1a70cc55b8e38e935aadc3035caa7565b8f7e596ab6fc4d106121f42b6ed18105095b6e26784c927ad5b6626784c908415b5e0d18028adab1f9c7214d07822e341ab69c3df0fc15b462108423009e09e2b67cab1155a1ce2b66c3dd00515b2e277919f23520f7c39c56c98dce1524b328684886b0d9c21a823ead8f1bac11d56c58fc6109ab3ec80f2cf95b0e9c8800d008e486c2db56c187165ad41c743118b82170c18856bfa4da1b243c287db0d3a2052b5ec30b07255aee02685b8ad6708dcb598238a7af46a49eb84d0ad73012ca0156b791c245c4afa56b580ee4d0ab59c04902155ac611c823700924b82b57c3a72cc25ab68e0851aad570e9c49f56a985020e7c7ee4ff19fd23fc440b8feead4f0e7c797528ba5163bbc7fc813d1e5d5a960a38eeead471344201834ca443143c91056a187be1342b4fc7210e3a2052b2cd659084d5a262779688ad3b01ec49e569b822a045c6a35699abca4a1ab4bd16d0a255a562778403282d5a4e02685608beb17d432553918b724e442d7569180e20a6a8d5c30509de46ac1a6568f9c52041462d568d8a9217f28c6c11723195a2e2a4868aad130d3cb43c40309a15a160de823aad07104c1a856818f9e1ce2b3fc40306a959f64058738ac7b1ba4b1e567b81be54ae312952aaca71ee4b29542186125082b3cc8e90a2d59de8c481890fc61a2ab3ac6f9048959ce27e8244ace3073c11f566f8f9a508249fc4db2a5a24fc4bc84bf11d21462b36c1cd043159ae18487b4a7e3012c9f8549789e2525ab34c1db2ccf1be412156658d8e17f2b31c4ef037a041411d56618dbe44aab2fc30522c559763e58368acb7152c3b25659899e0d52b2bc40906a959561a88355060a) (ReplayFast.packedGroup 6 0x5cb4a55582b84a2094c17b51f3833647cac14c1c503263deac13c041021160961f08464a33b1b7c8ce582383a20812aaad2ff0d15130eaaa84c2b043045cae0422583220892ba9c6dd2a554f7e286975287db121c289432587e20fb49ef8324b0231374c0857cb851a519c1c684cf2f95606e08981cd2df3606ca33557f84820734abf963510625be2c0fc501119245ac21d823f04fe60760898388b037133cb1a57adaf5a220ac0cc773050d605e8ee88e1302b121c28b43f589ce0fd2c09c3e12c6950d61c19434b02321fc44288d3116213041f583249053236c4bc8828b00f1d74c03580f860a45fc1a7980d8096602e3ab827aa7370db49cd5809858a4302c03c04504f560164b691cab00722244bc91f0b0031d4c3cc87290fe95ffe3ab8350afd74774446519dafd6472a1fac88122e246741fa9188affb137c36c819b0451540636f819b2a015fee47097f989f2145a8f0c4e70dbe22048b891e0acd31404b3457f78e3a1fd28f0d54f23c220b2bfad56729d620f2bf9c88104515fc602993f8afdf220c46283f8a9df076c37c843f29de090abf6c7530fe947ce8f983fcafd725dc42b94aaafd31b7ca664bab8dbe139c5d5954eafcf0d4c1a7804b28215ef62d186a8ad8b5b1480757b7879e3feabd1c6c50bfd5e7629d85350d095e4e0a08e70af233c5c75681391eb55d6e3ad85b4ad031f34b40432989ae0ca2b9ed2db00f201b42d95723801a070ab6ac04305e95b4632c86c8a8930e3c1c5807725b5341e00b800d021533fe0118015020d32be136973c8d1b1b9c30286c70d1931162b2902697f713c46574299af9e011420f414d9c9a210467f814d0a160f6c14c84e9092e45941db8bfb188a525c92284630ffe345c27297a2988b13a40a6849719fe142c5fd9165076e0f6c14c81372f2633245e98495188a5b5495c92452da22dfc23188112eb61b9c05f97b70a92181403786c725d61a1a5fdc4e9029a125c67f9165076e0f6c14c8caf2aae392437c97e7053232bc5fd979d29825f3c20f888d008a08540e68d07048132be0d794492aa105364208dcb09d232bc25284a305325ef40a697911b9532be4208dcb195e13a467f850f0a560edc1ca8299029a5c8a657cdcb09d233fc287852b076e144414c979127d21f1c68b8caf08fe40443dc920caf230a64b9156d5adaa5e42622c137021a311477842038e521e620a6cbd304060532b68d7dd2da15e8e5e98cc92f46390abf3d7910fc61f9c21181b71c855f1e3dc8e288d331ad434c576f8ae216dab15c30b01de4dbaa2ac3191051080ebb78bd2829b332471c8501039e5f0c37d8117111e58ac0a6887d0c4a035c10194551c515c8ebe39722afcb1d5c3a98424afc70e2c1c6830b22dd51563758189047505360a69455047d5f8632b97df8a92487abeec7590f8523464688966afb71e1c40a57d98aca43d2be5c8312f9532e612a8253071532be65c88dd195d5f5e380883cafab430c82d83231e195f4e2789685037a5122be8c12d2b655f3e20f952f04f15f3603692daaf970e0423157c98cae1b9c2a48684af8f21fc71c916b2f855f1639387c2af8714048c657c18cae07cabdfc04900961092bdeccc9074a345abddc38f07121e0c9a157b987963feab4dc6e724a533fe09b969b02623ce2622cc4517f6037467f5435819e50d2bdbd7810082005c0834c4581b63112acbc6eb09e2565abdac65f0d915d0627881b92e815ece26b8518af6309fc230565d84fe5972bd7c88f2f5b21f410257ab831246baa24d52f2892107a981d17129390c9ea969303064d5ea64b6949caa5f107c3b084229bb754bc6ed57a7a2d65702ab4d56912d95e9618d884aada310843ae96d0864f037c3dc8326af471254a43431186221342bd0c07503d95e7e24a80870415080e23e808704055e760c481b72a3a343abcdd1970a315e668cb9188a84f174ca13579783265472b29c495041154be272952f2606594abcac8050ca2076c34c5791af223932bc9c2991a2d21ce439819caf23316cb86d70d2cc15e361619086975722245d557859d2a3a141618e9aa7b32dfc9ec8464aedb051c72d5761af1a39cc7ef82b9201d574e3bb95d2ae77197c354572da382145ab65c80529bf19440e5c6f9039551d618283b1069d417ea3a820aa09f1b64b654e879d0e417ca6f8ea69d0f3a1c15c82c5209d58ae280962aae571b6426c96cb832608a2b62c2ad1fbd5aa6036807107115a3e3258ff8aa43078ca904e879d0e0ab47495417832646ba974c0dd044d477e2738f4ca3570b1c16582b121212e4e8ef888e85335dc414c85091be90b5e273919c85335dc46fa829917264ba412982d707660c14277979123561cac3c19715296e0d342098232a3572e4c16b830507660a64bb68221092e128c97481372d6a4d0c038864b25165a3c73c8ff9027e3cda14ccb9325d20b5c1d98137282e1e0c14c927b25b646aaa0bc2d7076604dc5c9849709464ba418293432d820074a0b97489d7b161475e52e99726128c16b83b305ae0c141c491ed09de04dc3e687cf25d2007466496cb04e64a6c9e0834ea82f003400b84ef04e60d3c1a687bf02114ba618284ef025a4b6c011834d04e65d227a1c4e72e552e4e93882d696ff0f6c23042d7aee20b5c7a18b7f1bea129425184972d220a6caae807b1726505c8be528d8112)))) (q (q (ReplayFast.packedGroup 6 0x64ae00883dd03565f3ab42c4f12d094ec632d93b0b253196c0fb59279ce23ff415c8fdca5bb0f7c96e59258b264452b21c4e32c85648eb7e8236a10f530449b4e9b9d36421ac8ec4d904555226c8e9489223d648612a834eb23f161475f591d8b1a164c888591b8da21b3455157bfaf7e4b82a03c65f280d6466927855924ee1d7c21259179d460ad484159158ea61d5c210591385620b2c8564ded8da21b346f65911a2da5ecac87c4e5240220aa7e2c8051f8959660299658b21b394c75081491d59631e27183a32c895a96c6396a4a357417484282ab1d493a6e8d58e9b05660b2474a4e9ba3563a6c1578eb0b21713c4b97842308420944b7e5053a0a63a641538e8aa0a70af41589052b2131bac2fe59078fe21572c82c50331a9640e128825305f563a612898e8930f1bd442c82409307640c4c383991305640e1d383a11409640625381b70e1d5e9ebd38934b1ff03dc01458fd87b6143423053b187ba4ec2c7dc75d289d501e1ee9406865b1bd4196824096272c34b348b12b1f34e0cc7284b2b183104cc6058f7999e5e4ac7ac7f1084163ce36886d30d9e312296ec7ef25b95b16b628fcab1e34fcc343841d0d0963be36886d30d9a31524a3cffb205e3f9c81c8f39128e406ac76c0b302e563ae81c8fe7056e4032c74c25305e9639e894913f0b1a3b0ac72c50d1079529627794a4b1c740e43b39026b1c31d6c2ac56938eb65a4ac6fc4cb098a109ab6bc0432dae02f2c1fc50d101660fa90cc6f52431637609f813b1ca1636e26c84d709b62ffa76dcedb31b63bdc09c8e78b1b704f40a08e50b1b301cc02280bab1af489c1214edb9e6e3b6c0a38e54af273cbcbc98ff8b1ab1bd41968242b1a713f4b765687881a5a1a9dfc3db277d6346b4f92089833337c59495a31831633e3788708b19b085c209821caf0b2ddc23d8b78a0ab4154c6798cd055a0b14bc258cfa0aa0b3415b9784b19b3a2415c9050a0ab4154c6682a905825e12c66d09105563ac282ad06920aa0ad474658cbb196633415682c51d31633674582b920a5632e83a8ecd055642b2c64c75f0fe55966277804d00a25962c63d8c71dee051473c58c78292052c72858c5899e132421356a59ff25a947385087b18a420484382cd1d256316c628ea7056e3a82c62c2b9056a4302ba8d16b2ea1630e1548fc895fb04545134af195fa2bc2c60d24f082a1a2ac5fc6d10d9e377ac5ec4f12d9b46a4b6684d09a5f01cc0b94c7398e61e3c69758aba32e146ac50c6f50e15333e09f81431d852bc666798a115e2318a667cccf18e60e9458750b186c20d748584afdb1562bf2b84c7290e3a1fcaac5c25104ae5c22994d3292b1562ee03a806d04355e6e26d979b2ea93d5607d8f54ae131cdc3929708b17357d426d91c4b16f45c4a9658b58dea13f4c59c70b244e0912c58d5e5048962be28195c8a97f13fca5f4af1872e0e6c5784e238da21b3c3668e2289771bd427e84bab15b3eac73d81fb1f055bfe21187d72a5f54bcb7f58a392361c3257ed8a315fa0e8c57558ab874e0e841d48c60b15311ec56058a789ae136c58458a589022ca2ac7c7b909ca563ac51c399073a2ba2c50c39f072e2c0ac4fc6e928ed627600c800d03910d8e2818362b1371be40ed8246a38356fc8e097b2b133140cb1346998d3247c2c4bc353009e533ac4ad3f32a7e4c4c3005893848e07341b35849999212245e955e189ce22048b8954f2bc2035cc2451f38fd647cabf4c1d12f5e589a21dc7e92fd10d8e8b588c911a608fc1b1843ab123078c14a8466b11f4c4ca348232b11b1344222838888af115c9224b9397265702c25d54709a12e4e0e88b92aed71404bb54da18ec21fd21f5c3eb309636821f5c7e907d5592e374964ab1171ba411c5889893a128c1f3412bb09e04ac39c588780ea07bac42c0ff035a08cac41c453095d61de22c9876b103003c006812cb0ff09ec00c872107cd61f602280b6a6b71ddc9ad52cd855241ca095d2cd004604aac3dc257004a006c0f7846ab0f30bdc17a80b50f2d61de0c09872b0eb129c13680a905e961ce3ee83e6a9df1404a77548b89be1b64a45587185365a4403d8214b0c71bac0d69862b027077cc09586f89b611bca58919712dd6046036821c864b6044192822cad8f13ccb63581f839e607ac36c1cd25d958e637484f301fe58e2c35c07b245d61a61568ec49b2b332412d8d16905351fca9f931325fe51a434643eb8fce365218bc4dd062e0fcc1f58828b0cf096c7e4586589aa0ff2c31c1010469618626d882c862b46cc18a884aaed7223c46683d308e65daac2fc4e1105d617644691b307f9616e72697c7af8e345ac2cc4871c7213f4af2918cab6f0f4c27c97f92b6e10f2c22c26930895d0eba1918cafa3008400d97d0b02f137cc0b5857a3ba2384243851ab0ab0d343d4875d0f8147ce26f91f32ff9614e0788354b0a31acc114584f8042006c09557b1900a20821b3c4c107a25ec41b3584d8fd646bac25c7eb1c8961263db8350afdf137c0c897ef2955611e4089184b08b040c1a65843a3c22382c20c7df0cbe0f9ac1fc3e308c560f61e983fab0770ec414698398a1647b2c1bc5a30171198633087e0ab730f4c23795b8b06b0f942685833803e004408458318fda1b5c0ca94ccaa371414a8d574587421364ba2582faffa478ca58582d890a) (q (ReplayFast.packedGroup 6 0x45843e159afb35e2adace9ca810f722872538d9bb14e167461e995009f6b3ed486659cf8dfa1aa2ce6c7010d514ace25292d09177141c95947498e9222ea5d5c31d1755672e18f9614b37b0c7ccc859bbb37a66ec81c59bdb37a161429a901aa8271dbca0956eb803a5baabe5c50d2f95672689d85872249671e864858721992a8e38086c8949b2a8c3f58a4cb38b406c81385871cf5635e37a850131ad277654a8a3b13b9670e39887230e6a14d4ce086e90dd61f045408a9f203640ec2ec8ef904623e0c33587f3207d670651d89eab35f28ec4f586e5335d66fe38986c8947714d480d8a3b337666f42c29038b37b14dc81359bb8b021cac39187969d7b164c75e575789de099cbab91b6b3730f6c277950eb287650cadf59b7849a093c42559b58dbe53ecaf44a3bb36a28ec54f59b58e6a28ec39187f333631f9c81f4a3bb36228ea53dc3bb22c929b627483db092e530251dc995147529061df826706a126564ca870d14f629b45208535126e22048b899b505ae553c8c495e90312035c3f187b70d1a2a7a53dca4114f624dc44091712a9e1764af44a7b932a1c32536c9950e1a290429a8937336a29b453d548381ba520a520c995148228ec27386df0a6a2a3c379870b126e22048b882d7231252740c487e30d162a7ab67c7e72b7556aea4e8a9e94832904388871323612a660c482d6948314d480c4a3b8e621cac39187352d9d265653899b90c3e14d429b85af0b6208843958723004e005439a8799016a0bcc05982eb147626540a68a410fea0704c17868b153128ee30f82210e621c8c01380150e6a008ccd881c30fe61094ad587c1021266dc53d982f147556ae37195aab36f66dccdd4a41932a053452059bb8a6a66ec2eb901eb37714d477959b98c3e14d437a99bb126e22048b88a6d3372553c8c495e901ae1edc30087e714f566ee36f8708b373139c44091712ece553ab3bca8f0c462a02536c88122e259dc16b4a6b94d6188c53659b78baa174c64a59b5910245c416b866b231166c629a853b0dc266c434399b38fc60624b3d59b18a6a14eccb659af8dfe46c2ad5c5390a6a56ac2ff87b72d77035c64a538780825aea7dad0e30d263ed2225c44b270d66b63d487ad071d227e38e889eb35710c41af828497c706540c88be2b35332245ed819316e9669e7e88ffb057a39eacd2cffb1cf604fc79c54158baa50522a2c7470a89668e81c902f0b12409acd0c68729da1a22ccfd0391ff60b24806599d903644f2ccdc62d0c4e3862cccd9991ffa0b0c7f95999857e0aec8074e1199921e3c70851c589ce4714af4599780ba0ac4451529580ca183494a454580721512a15c04f2855025615a8094b32b0acc03188a28bd317a40ba533d8e82164c99e52c79aba369423a8d68a3934724963402d805a051c04745458bb21512cc9d4310c7e50eaaf6c5d30e8e57b431e59918eea0a9c9d791832c29663e03882db01754e16159806b270922ee18f9298875f0afc18f961511760ebacc6d2750d91662e3af9958b3132d743dc8b46b30f13b411959858eee1e0c17c5983960e2be41d18b3aa70b1da49c2598183265eb4827528189fa1bd4940597f822e18acc5a597d88f65fe2cbdc1cf250e11ccbd759798b82180acbbc06d01715ae6172833d2d714b1e3ba92c691e7176401c88f326d965d61f9911ab2e73f2c7ef82ab1ce565c6b7b915ab2df1b9c3024d959b2a367acb6c6e10d0965ae276988ab2d31b1c3608684b2cf34443dc8e20abe76374af95849b092367acb2d9651d1e3acc1548e9cb2cb659416082b520ad659683582ab2125658e16382c120c165863738684b2bf01c414f4b7195d202245b8572380325c8acaeccab1702022457c559dab3a089acadc1cf0a026352cacc6e122e559fe27784cf2cfd56ee36f8705240246229b9d5bb26e61f02a5cc3db093652e2cabc9612ea965561de84eb27c1654e2378514b29f1dec2bb59498da62b92c0ac4d5302952be09194aeaa4752c43f69522b25b137c11457958df25e52974c6dd25d155f6374957cb1371364c9658138a02626ab37c4a130250c36186966eac4300ecb1055b189be56c2330c3e50cc155b60189072a96f1394ab646678daa199a65cccb9296d54ee26e953aa9ab13cca6a564580ea4baaaadc4e32c89528e03e955aa91315449d88028a3571364ca45053a0a646aa858c75329454216ca7810ea0035224c738f539d72163c7664f4ba0023d2c7b8835f1ea54006858900121096546272882ab29f007c0e1594d89c608aa746c2c9058e0aec746592d89c664b2ca5c017001a043a9ccc25327316526b96822aa80f068ca0359478ebe1582ca2c115315d650e8f1952cb28313f4b13593f80f64baa8b4d4c12a9e133c8b4593b87be1fbc3f0529f89fa4a7ab8bc1152e2d637600b800d020d635ec6b870a9e1f1bd443f888122d624dc12281430e153b8634486870fe201342ae4e5d9e1e637472e81451dc15a4e2fd9692b1ef48cc3535793af2663dcc9d50a3858a0aac851593d861e1ed2667cccf327764ec0a58e5cacb359642ad593b999e3d92c8fd4891d72647c7665913b2263b341598e98b2731b1c3608688b26f138c114593598da0e9c57d5933899613142105931803e0044085592184a26482c97c5b30a6a152c39c52d189d24b4261ec6d10da630f2c96c4e719ed) (ReplayFast.packedGroup 6 0x28ec4eb497f82560b4493d9a148a6f26a44c395c134262792011c01d107e2ac4b3b953314e900764ce897f05a204ac011801d025a49ec41f8ab133b614dc8b0864b1e6e40d44c7902492ff20fc558897f13a62774281959a929714144a54995892e49724bfc2d102565bac93d4027825613ac168872b004e141c1d9830523b24e14b60402782561cac013801d002a008c9189955273125f628383b323d91cd627591d88a6b03e41a6412b82561cd441f8ab1338225f44f68a232b422a52095c12b107e2ac429a861f12fe1b4c39887230f8628ec51199e32b7e653454380d7140525fe39a89ea82571cd44f5812b107e2ac4cdd8735132904ae41f8ab10a6a1cd454f89e30c8204ac51d8a22825720fc558812b0a6a187c4e28a8f15021bcc4bf498589c6413a4bfc0e32b39252e24b941e8e6b1cd400e8023025a27fa39ac7350a6a1cac391953302d20f0c4a58a1c8e6b20fc55889850a6a54cc37a8a6b12fe1c8c39a87f30e621f0c095861f135a41344e59165147d26164bf883f156214d430f870d126a24dc8b5917113e226145118a15293a12dc8c68a1093e320fc55885350c3e25fc386893722e22adc27295aa9397646ccad8a52936b26d4830906b058e3a3a4dac9b51d660af486149b5b2c60aec75449ad936a26b494189ca92ff1c8ca4b86e90e6a1fd4bce4963826e20fc326484792c6211c15d82bf054e4242423d0c105525e32095c847025629d4cff872b0e4614e63cc87a0825714e4095872b108e0b4400e8023093e4d0c294812d071904ae3958723108e1e6400a82790a720b443988027003a1cd401183c9273204ac94d89f112fe27d41cd9788908f14e429a861f107e29c453a864b34061c04b24883f15622a7c3868935126e45ac8b8884729622922538ca710a7212a428383b70a7633fc3958723003a008c3cb80b5133a04b472e4a71876e141c2548723002a29c417f91d104f929c629c8535107e02d43264a4d8dea568a29cca4d09520f0c29c85070a7629d229cc5350e561c8c53895cd0a7129c652684a9015e0f0c3958723003a005417f82fd04fa50e49184539949a12a405783c3003a005401185090a7614e2526c7230e5629c4058894a943b20fc32347c584221ab229cc10f2b9514d650e87c5149a3cd400a8023020e14e43e285351552642279ac0d714e21f1441f8ab10a6e14d4a9989eb151e1b4c379994d110224dccb785b102ae3cd2cb7c83f0e0e2ac279ac2d11e6a182c3068f3e949b14d4554860091e713b49f047c594e214d429b85af149a14d429b85b10e621c8c3e285810e560054011879901660bc408582d10a6a44548a090d122863c843a388f2949b20fc5264f3585a214dc8128f350c1e40b2c71c0fd0bfd28aecea87c0931f184c5158115131d416e36b8651032a548a828d05120b60ac474450c1a1020ab486042a189d60a829c2c49f24e14ba6b4b9940a59f678cad851b18baa174c77e4a4dacee2ac251fca3f14992aa639887230f8529d64f58a3b156d29aece98ab6940714e429a996e934b0f0c254853a908f211c4d249db8226035c0b7499593b6265453a49cf939e28ec50148bb89f61462150c8bb054249c2533c19325d128ce27183210455252e3cc894a908f2aa4b888a328ee30ecc45d453b89da14aa168d9bb0a760b4441b9a0313b628ec53a42d18a761dc4398872b0fa20b441be88370c82680cce089dd108e26924ffc99d151e211e08b8f3885a30b4429d87710c8220dcd01884712fb68444be4847a36217cc77c8ffb028a39ea168c01d0a761dc432080150e621cac3e8835905a202dc2d699bb0a6e14d4813901b1ff640e43a0899d13fe4e141d4999f1fce299c24f934285a316b42e499bb0a6e14d4152902720363fec81c98e30e824e144238fe7007e0b447e84771a05e66bc558872b0e4614dc29a861f0ee229c229dd9af156266ec29d8a6b0c3e66bc558872b0e4614dc29a87718b6216bc3cc80b333b514ee8178537204e1cc439587d1335e192c09b8647004e007429d8831106e410435391b133861dc4d1081ef1f561a4c55447718a6a406c29b902733761cc43958723004e007473d894b00be00cc3cc82a5011e217447b92cf0ee23f9c7d5828d03ed68863259a1f8162191ad02c6d334096876ca09a1ba2da57124d4c9cb147626a2d0cc6d309b24a02d0bc6d109b64a02d0ac9dd250a274e4e98a3b1465684e51d8aa893c71b4c36689e2b42328ec4d25a0f8b1a3adad06c48f2d89417e827819320bd682e1d197b2a4fb49f428b5a098c461c2a382c705294f529c49b5a07855641cad02c707121256c2d01c6eb2361680628484d0b3ff1c8c39a87f5292e1fcacfec6d9309967eebfe866f923a19bab3cc4870fd2136c8f894cd12f212f4b3c59f9804e005427980f9313e071c11959f781f65a12cfac7e9209967ce2759516b3e3465cae259ef8a1e47b2cf3c4e933cd67b60578214aae31bacab859eb87a611d440294eeaa0b136ca8251bf89c246fca5859e98162087ab12d625298928fe3f38a3eb3cf0f6c24b8422aec7136cbb159e587b6125c2828460b3c7242438649e5935207444f24a3f8fd228facf0c2db2685677ea2286b0b3bb40fccb9d00d07e63f42524d3e914913f1e7e39972b3b726743158a8eb3b307348ac559d83265672cebc6450f2d47d61d991f4b3ab))) (q (ReplayFast.packedGroup 6 0x579412157218dc2152490886c70d0d5bd60db9958adaf0f6c24d8422ad071b7406e91aaaa571b5c46b461b89f60e648e045e189fa0e84b7a9716865b1bdc31485650c3508162f08dcb1b9e1b44196952b1b865a146b282051b5a4d74b06c1892cf154ae1028dad0bc2372c6de86f3284e24dc8b89762a78f0744c6a529d82f608da49fc7b929f90cb61028dad065a1bac6e78db9253a2cc407c8ce70f7258346de432d927e4f1c59880fb1b72339c19685e11b961b3c37a9748a78f339c1028dad074e135c27e96830a3124fe2f08dcb22c236e43679477127e2cc294ec5e11b961b3c49fc2051b5a65fc6de45e18bc22cc41028dad1b9e136c49f8dc709fa5bcc5d695751aca121cb4195c4927f373c37f85e1166208146d6929d175a55d46b2952b2e42339c6e183a7127e592c32b95830bf236e294ec5e11662373c94e96d7278e370ab6bc2051b5a13f40fa968391be45ac8c68dbc847f073411f5681a2da4a129e3d4971ac94a761028dad2bea25e447484db092657124b7c39912dd17862f08bad29ae339c37282051b5a1bfc6e792ef0926190c6dc87c72a5a1ee48818975095e240ca4b96d71b851786a6b8ce70dca4a746e19583036258bc06b8db91b9e36f436d952d0f7216f44ba89030bbe178430f853d278d4a76aba97211ac949e6a58920124f148263a99208840b0814b248dc3107e372c6e786f50d9a1f9c94e8709321e339a102c2050dca1bac3748dcb1b9e36e46e186f5284e24dc8b8952d19ce4a766e78dcb0dea509c49b9171296235943f3949d253a12dc28487b72d022cc4acd8dbcad0313b407c83c104665a0c29d4205907e372c1028b312a6651dc6dc8ce70d9e1bd4384832d926e45c4a968dce840b2eb441f8dcb040a371cbc681d12d020cb2102c83f1b965e745d6883f1b961bd4276823703121c3449a8937127245ac8b8887d2e2e34ac102979f192e62f4c5b8d64b17b141c1db9166b16f370ca588dce840b525c6b2893910fa13b4528848d201a082c102852901060734cd291e900f2008ac16c6f1284d5ebe40688090e7153f626d94fd0a3154aea9586db22c236e2a95c4870fd213cc26d967923e206244b9897512f25b1c462890311d236e428d8517072a12f427d83fb1a560964182834f069a36f43db80d701f254ac598573189b2036cb98994caf3b18ac6de578d8da2373aad5d1af2b56589ab06c6cb0dca1bac6e58dcf1b72188c37984db2c19277618289dcaf130c1416883b513bb0e248bf89dd06995d8eafa8dceae931c2c3118dbcae5f062444082d6ae4320fc6e78dad2dfb52c424389792dd723a4b6dc4db2b895b5e36b87150c3e190c3228dbd1b7236d42de87b90a7e176ab66c4d50dbe60b2b40c1171b7959f627e9677af5e090ab26c4932c7b136cd0e51a7910245c416b91a7105519be3378228abef02bc10f55df8c9e1a22a57d4af250957363f4848732ad572e36c819b33f5537e0e894deab572464447402d8b2200b2acec03105560174afb8288866f0cdc1a384d0aad702ac04f8028aa470ac499655158192012400a550fa7e663ec300550d884a53ce9f9868ca96b0c148f684c5069d522603c8578a8731ea43c08738a84f1b34384495785ae255caa7541b89b652748cb9762a72b1bf49ca53f983be078c4f5476b8ed60abccd553d7a77e20528bac7ab019a171a00ac01522e94eee00a9488a74f0054c915399802a642a99ac0152e5d4cbe00a96cca6470054c5e52d7802a5b5a960c0152df94a5600a9680a4930054ba45241802a4f5a912c0152db5488e00a967ca3d30054b1e4cb9802a32e28aec0152581430600a94f2a12300549115061802a48927b8c01526693cd600a950c9e4b0054a8a4f0f802a4e9a67fc01525ad1ce600a8738805300540144be38b22509a5bad2430e4e171a55bd249001a506a558c58923d24a52554c60f1ee2183489c460f8c16183c7b14a9f82be5c9254ac651151f1b5ca914a87808e156a540d4810d5129d63fb92f90d0d29c66d18cdb0f72361a535c7510f8523be3be82df2eed00b699788ef0059295e379964094a762dc4704a49a45a12649844a3f82ca498a51dc04300de083405c4a23aad652d46bf4a1d8c56457250ac4fd09b21b4c11588811e1e5c82508c4853439280e00a8353069e032492049ff8a125f5a4fac4cf0992107a4f8c05327e6502c9fc49ed857e0c74aef49eb802a03acc7f4971802a03cc4b849e593ca2de42438b7493cb12342498c8293c72f8ccd449dd802a1d7496049d780224c8a4e9d99b1bfd273e00a983f2d0118b631686231c05111e10f8447042d272e4e589cf1e42174c78d49cf8bae176488a49cba2823c942ea9120938b644cc9349ad835e543a4d4c491133b0ea428d498f874e5eca4bfc4d932f91cc627e959a8e571ffcb2647238dea1c2229bd3bb126d0b4618283b5071d07d626a84850a2d04ae26d9310802b66bc00a8840804f07d473d40238e02530a00ec7010d4d005600e80150045007600e812b107e2ac436586d10da651dc4f640158a1204ac00e83c109d61cc43958723002a14ac01391d109521e6413d929b139e03e4a9987c106a1008e41f8ab10dea1424011812b003a0f04398872301f254cc29d99f9330e1f04b414023804620fc558870b126a45ac28482d11352656c4bf81130a6e1c0441e881114ae) (q (ReplayFast.packedGroup 6 0x277e29298e913f526ae4d591a8939b41ac861831d1e3126ae4e689aa93a3414475082ab21012736152872d0e4a094c1288799253526ae27684e90e4a1cdc12889ab13be27344fb8a0113de1fd43f489d093bf13b427485250e66094c00982550e6e0944010982b13be5fb4535810702ae3ffc8088fd51fd641341c48f3d07e60d7451249d1a0062eac7ec49ab89da13a41298013004a09447308a0713de274417a8afd25aa398c4d54e6184a60944730852505e9398e399872503221f0c7c34e6189da13a426989cd13ee280436f8e61111225e43f4985e9cc3280436f87330e4a094411587c333812bf612982512c2d277e3998a6b0e6e094477e90111faa6704bf68a0707e641324d7ca450fd22aca4d3c9af0336269a25fc19113bd0ca64ba8979116223a419484bf0a2929a637194ba94731ccc392916109e61f04c904a37874e2862514c013004a1b8437281c8944f2864a968a7c941b5784bfd4931926226624fcc72d003649524f9c50f2fa12756a58919703e9260e0c9819513a91d0e37c81d12cf90f161e287431f2e16447c847438b0e162c7c943c59cca398c2c18e66833f41043498faa807704dc399872504a6004c00d825704a20084cd783c50076067c3f187430a1a11844c18421273210942748107041a3bac77887c31dfa283418f8eef05e2207477d4983948a094401d9973033d24c608a811714511d0ecd78ef9026e0f1401d819f0fc6004c00d8021020e4e64522825104a60bd40098021020e24c4ccd874292631fa439687250e6e095c128850b076e29a42438fcb24820fdc1178f7a833f14340cf474384a609441e582f4833f66bc09b80130042067c3a181071df1227610693088e87094c01d825708c61c9400982550036008499192fa833f00eccd781370026095400d825704a2008478090131fb2041cccd9399033e400c3a184d1045e3e241f88a07074e28da3a1c2531fde142cc2789311e81067e1ca8021002600ec00d8137335e3c0408393993336404c0cf850b309e3d043a1848715f91d0e08a8a24833f0084009801b2732666c1288fd92026094c12a825708c213440e6822f1f120fc45038a37149613f4bd9979b11be1acc96c403b878a1c9439b84990fea067c09b8021085666bc24e84a11df2006c4c1850b025a09447ec813700260084083825504ae13441178f8900760d641298fef02160a947a0838900c60bbc1768283208e3a0c4528743240a49344e096111139260e1298fef026e613c7a089310796400a498c98306ba289a44ec13f0282400c81b82ef0be2411c99e902283f7490c356419f878a126425089f3026e004c01099af093a3be4083810b044211b4152825513f207ec51b8a4b074e146c471887d033e08bc7fd82ef25e6097680a9040833f1f9c51e87e3026e004c00d82512d1628e4044928d017239b4730803b2c4205dc44e8875033d07ee24c84a113e61f8c24e82a504a210ac3f487eb14d22a841d389311fba0bbc28691a9045e097498a8f751fa607ec40b8fa108a63f6a12ec5c904a609741fb8e611eee3e1402e80890ed229cc1448549114a587c7be4fdd84a23f241fb8f79045e14348d449318942095400d825112620bcc7e48ffd07ee205c7bc9005045e4bca4fcca070fd228824f9c9af0fd2271a1e2ca19335e095412b8fdd078a27cc4fc850509a213a4cea49f3b35e0f1409b85112f6d0f167ee96af026e1cb439282530026095400d873704ae0944010810713e63f2c7f9999b078a142c9208463264608bc4fb8f7b07ee4bec8094ff39fe60e9c4fc85050a7527ce09b80130042041c7ee872d0e4a095400d873704ae0944ccd89f9074e630c7e489f30a164904991822f13ee0fc47bc49f393e604dcc27917cb187004c0108107333627e41e298c309e2121c4fb58c38a1646a27eed6af335e04dc0098021074a65bc0838fdd33360f3a7eecfdd318565be12982511dd63bb41548ef0ad5f04dcb5783a51ff665bc1e757b7874e0f3c77756afb3a627cc28599af08da5edc24b96af13f15edecd797b733ab27dc50087250e6e1fd43f48f00af6f04dc39280130e6e0084083999b33aa13c4bdb89f9140227dc1d387f50fd20f3c80157b7826e004c010810733360e94bdb59d5826e004c010810733361cb4392873704ae67e41d28ffb33aa0f12cfcd9d30e5a1c9439b825713e667562859240b3a766bc09b801304aa095c01083590736674c08399d50a0a13b426859db93ee1fa450059d5826e0d641cd83c51ff5674e777996f0789670ec69851ab35f66bc50c4a0d9356124c50659c1b3763f5418e8ffeb3770c8c1908fc8b35f1ccc39287c304a240ec1918fd0b357292c3f58aa0b3531f9c51e599b8a0a13b48d45989b40e3f92cb7c5050a4646a2c61c25304a23f2c7ef82a71fe53f76129825131863f72b57c0210036004c12a9323026e041c12982511de23bac7768499093602dc72882ab140227bcb5789ccb2c713243da59558a160c141c784f309a20f841f189dd01da03fc01459278ef64dd2c91cb41323718cc3138b4cb21f0a3492e590b8c563422c84d1031032454ac7fd989160d63ee3688c5eb16f2b343158bc4a8831c0ca208bbea2bb0e3c8ae8388af5b5d8cbdd579d8c462d32bc6c73928721ddc2d75763802e00340845749af5a0b5a8c8c1db08ea20142809190abcb) (ReplayFast.packedGroup 6 0x3c3e0ef8f0ea5db142c26383e107c63cd4bc452d5a4be5e2294cc4d924fd4a4e3849303126d49f62438a34a40b1c049024e6789aa399a78cd63129a928462808f1893a71354508462d8c5a274a912c19b33f93af62c78ebca40b079cc2351cd80ba548a4cac505132945d637094a0a18f0bc4aed50b189b23d32828c75325f5411e26692249847081461150158bda45d27edc7bd28413e5e2d1938e862f0c8c18b432589c60c9221ac4ff08693e3e285988c86cf12f41b34e6788de56da657d8e12cb12a9627893a69543094cc3d4a9989aa56e2548c75121612a0e2538cae94ef18ac65d498f89fa263a539c62b022e5e9c3864a558da23332525c65b0d0d28d693e870894630f840ef92ec945b13ac514c25504ae6802513c0dd1929289636f98032a9d28860a489ec942f129c80a453589e614d2509c72d0e4a675a504c03725264a62503d051054e0af474a4a018e5a1c94c158fdb31d127e623783d330c927be26c84fd0dea686428c813d2dd9271e26c9970934f282428d49a193ce569450c484789be3d3229cc4d90dba08a225fc7330e4a45843e0440f8a7227bc4f3840f108e12fc1298257134e4b544d0825114a2136427c97f9262a3cf24d3cf9704a6095c96a89a1898a269a25fc8470a7227bc4f387250026009439b84be908f103c29c89ef13ce095c12889c709fa124c4d08847083e062426c825304ae145c46f88e122d6220411486b315224a1c94295e514aa61b4518484793ce27bc29c840f138e124c4d0825304ae13142778a21108e29544d3c81108c526864e387250026009439b87f50382292ccac819114d63e3a423c539138e124c4f784fd081e1bf44f384d90e5a006cbfc96431e2a238c5418aa110fa1b8c32b86c9240a490c53994c30d4e07343ff8e670412163487a440f881e211c29c89ef13ce13f44e3846d0dfa136428b8f1511c22a8444086570d560734af286b3134208a44c8c7e3134d211e29c89ef13ce103c23689c709b2204452a84fd039e579437d8a90881f14e44f789e70e4a004c0128737081e12fe3fa81c132b212fa207c46d09b2095c128840f09fa145c79e88e10fc6220454c8426881f103c208995913825e5c54d453993de279c29c846d108e13f44c896f50fc6268626c8f3d156526464f7853913ce211c27e846d09b21c9439b87f313422a8436f91c50a2e46ac3db88e101ae22048b8822903124d9c50999432e6229dc96c899093431c9439b87f313de14e44f3884709fa129c23686fd09b21b6428b88e1110208a40c4936713f2280451086e32e6253944d049f98a7211b44fbc4fd3171211e23687250e6e1fd44238a6b09b227e44fb8aa093f313644fc8a4b2ffa47cc44084bd239927e626c89f789fa3cf2423c6fd0dc25284cac820f298627e43fe4539940e14e450389ef0e4a1cdc3fa8a17108e1bf43968013004a27dc178821f039228a4a5093190ff927de39287370fea1e8229cc7250e6e1fd43968538908f1c9439b87f50e5a094c12898790f32211cced89f7090e431a50bc72d0e4a094c128839530f214e2504c48708f628d2503c253202a13f427789e70a221cb439282511566281c1ca8e65146e61e43cc929b2975281e36f84d90a324c54bcd49ef944a2acc4f789e6940b1364446916b2bc2237c1ca851893df27bc26c8aa509fa1be4af28f3d039a076c4d7904714a127be236847b0922121ca6d89ef062627ec52285111cca1364396872504a60944c3c83cb015e640c3cb99010e1e289c0c488e12a3a496c51649efa9b61cb4392825304a227bcc3c83952b16281450b8a07141213ec92d98fd11be07348b59666ab17584452249ef93ee58444f754dba9b62864ac589f72c2313bc96a558b8e5a1c941298251076261e2a6dc6df2976266427e9730a97727ec396872504a609441dc9878944b28944f34ab18c1a2ac2512ca2509262702512c4d91382687455244bf944a12fcb3d536784ae09449b3533d8932643a98ac7e311c25cbc2124a278dbe095c128888122e220acaf487e30f6e1094210818909de08b406b8a2725b3190c53452d584ae0944952c421251b66cc20f525583125fca500ca211402631c541501584ae094480a4991934252644c85205802600942a497df32d2106c0e0519789de0d528bec6d70fce655a840d1712e09411e129825704a2126c5bf84c5202b107c0db958aa00b1b447f9c4db090e67c48f84fef8da23ddc7eed201319d3f6e05987969f431bfc3fe4f9794a211e44e04f93b3823bf47c8d9bb1dd60c7c77749d593aa12f4c184f8787ee29c27bec6f5250d3dde36897549e7b5e6428b4f1983b65b2a78ac4d92e5a5caa783c6f50da6145c8d588df11ce035c8b5891b048a1c2c089861f02dd28f637a89b98da21c224d3c18932b10d861b283612105260e2d882f30b5d12fe25f89a7137112fe4c184bf1479399e28b94db104528de5318a37133139965178a190732298a731c6f52e2d398618192a4935714244d549df93be28625d5c6450ff926ae4d58525235126ae50c852b135609441298847054a2bf24efcab30f7229f24d5c9df135613a427689fb0e6e60acbf6872d0e4a004c1288021135e1e5c5d580b3020d2eae5d583230642418a5d5cf07063e3c524efc25504ae134429289df04a2094c42398e915fb1cb4392879894d766ac512c7e93351))))) (q (q (q (ReplayFast.packedGroup 6 0x264c23681890162086a52cc6e5263e187c31f864514bd272650789b31392276637d8a8c939326347d0863f13761b6c53f49bb8a6614c446c89772eaa47c43f18aa72dea291a4c6c5330a5e14c44dd8a791392187c31f8645107e297452c898d0db627624e4c83f264229824ddc9bb1392187c31f864514be3edc53cc6fb107e297252fc5330a5e14c453c8a8913261b6c37d89d9822e517c48a49c9939220fc52f49c98a5a14cc3f386d70cda24644b99189263e1b944dec83f13b126ee41f8a609367283c4de89c9107e26cc4dd90138a5a14cc3f386d7256257d24ddc9bb0a5a14bc813901b0b364c82507c9c30df214cc297853120262ad446b89210d2e1a540e685310a6623644bb86bb1112235c4708fb7141e136c27e97551032145a507d0c1107e297c4ec922920c254b450750c18a5a14bc813901b05ae167c0c48216a1231b943228714a0271b2c80950618dfe4c6c41f8a58a02714b429786ff0e2a409c2cd901a9f6f1b5c29685330a621f9ca4989269e6b021c244820a9e4b13a496246718ce21ad433a4efd822a3a1608b8d489ccb20c41c94d79866a5a1a63dd685037a13c4be98335083d30e60a68b5a93ab121c4ea4c0d822e56641204bb58a1655ea5cec6e72cf646240c4897718f64e8a547d4b1151e25dc35b891b284d2d9e8638e7a95fb11ec240847517352ace803900f0b0a4022556c4db23412a964b893b901a92a860d0897095370ec4a334a8b8bde638201dc03f007529f61f487e90fee404a535c50b076e1274abd4a63adee08aa528d9e32c6d07ce0f99404948b0e2c0ae839294730c2c06a4a37805207040e380ed311528be1828392945b132c8e14a29945228b45b3819b176928b60c88195187128a66068b9d032635e250cc165008201b496f8255147d285e0ab97808027004ca914a1380265452504c0132ad5280e00993f89403004ca1c49fb80265eba4f9c0132f1927ae009995493bf004c5014971802625c24e7c01313d5270600989ce802b004c00a493180264eea427c01315491f0e009992e8e73004c96b473780264b02399c01325291cb600992228e4b004c8f44627802642422a3c01320c1103e0098f34866f004c792425580264302129c0130e7100a6009802884a30cdc13c403b8a8e1d3c427402580ce4cca009c013054a2bf4009825104a600ec94d4021855e0aec742401b8da21bcc31387048027004c01d8255081e094439b85350e661c9400d87c30042190c4ef8ffe8043103c978801b8036103a009c72d13f6103c009801babb62102009c03b04aa094439b85352bb6094c009801b00421b94732850f07164c8c1c48a01095e009417c8a13263e24c2012c6e5002600940ab815f231e4c84498c83115411cdeaed803b0e6e28e451b473780761cdcc2789311e5d1cde01d89f28e5b27ec20795db00761cb4392825304aa1cdc1288a3930f2210450b84a10dca1fd45048a6b1432399451b850f1382538c1c44a198e4a1ccc3e1803b0e5a004c00d90e913be294450c931f0c7e04643cb855f248643948658585219d2866129803b21161cb400d80250e6e07dc40a8fb7087243aa504c6e50e4a006c012958303625c64344868b03ee1b0c10b8715016a24ca4f3c64102e926ae372931e881f00ec4d58841081e298a4e0c03b04a6094405782f9142605d24d7c773208126ae51689aa8a47562429190b505563b52291c2c5055a3a7225fc2ab1fcd10b62788f54807700ec2938522807721044d789fb14c600ec396872504a6004c12a801b04a20084207842d29ae1e644e083c7097e68342879323271526be01d83b9145e2acc5458a63072a269eb40925a897f094c1288afd319510b601d87330e4a1cdc2079575085a12fc3fa87c314d626844ef904c934303ec96c44bf8dca560c0b392ee885b12fc2164999818a2822216c25504a203e4adb43198dea178212bc4ef277d00ee559803b09b6139c53195db13cd00ee5598999072a10b455689a114c6103c372803b046e062412b916114fa1b6cb3c8a452aea525c4e08a9b092662acafa4257872a26642168aad1342298c01d8257079500ee20787330e4a1cdc12884f109e629144d787f50f8600ec50c8fd9209a294418c89a709f24a9a4d0c9990e4a004c39b8021145213a427684eb135e1fd44f381071432036c780442da482298caed924114c610b4291c521235110b64f3924114c62664399872504a6004c12880210a4613a42758a450f86041c01d8a191342294406d887f07a63bf47758ef11dda0c6421688d2a4832acc3688999072a13f428c88e71236287454542578e5a1c9439b82570a1e4902aeec48b20dd576e2768a28942f13c450b55b9890e5412adbc4f306a94a9e1e992a6ab6709aca3a558ba7e6557e027868aaa47424491654f9a40663da22dc2712669115622d845509a1210e0bb80611085049603080c50249539691a82fca9b70f84aaf54d58ec650aaa5dc749063e5772a50c6db0b7a1aea93ac0cd0bce49d2a10c7010cae17e4b2553a7882a50420f9c011001a07ca9b3c3bf29f14c56ad889092c594c0e37986f1196d4bb698184fd0a160ed4ad9830507120a5497684d109a66554168838528ce4c546468cbd090e1becaf281cd1062119298acc8b09fa1fa42438f3d17d14c0e28583b52b660c141c4829525da134427594671945) (q (ReplayFast.packedGroup 6 0x4e8c71b86f3143a315cad0893709ce22048b8882b105a2abc8f8954f05ae1f8c3db8d0d19ae035c0c484a5317a54329ddd2192482592468a8e3f27731bd49825219a4822d5c27583b327724fe49598c130c3e18cc62b8e0d0dea139c5578a891c7d304e36893bb0da2486460952b387664aca9fcc3b309d61b445e88c572777478449b98a0a7730ecc5ab916117a25a3a38dc84d0e354e8e3e3864b206638943dc8d14a717529c50e5351943a489cbe15169910245a26b0cd611c91222e44592849ac335845ab51c384ce470a96ccfc725b25d824cdc15310de266a999c32f06761342982c4e5155d216637a88591cc54b663ab95faa5af06b407f9986a483392c9208bcea58303740a845998a7a1662953c3a9198d49069539240830f061c01452a796ae136c71b84fd254d4ac628c88df22d6421e8c68e369087421c2af4005800a210a092c0050249255e002895680170014005471b800a1c6a4a1c00512852136002884ca54f46342499a1aa54b141c275830526a249c294ac6d70fda617a92dd2851bc505460a8954ea48307d441f8df0a47b0ef48754e2fa87e49dc4b44def8a7a17726ccc3d3297d2f0e3798bc29a1b3434ad08e2e979b24dc4408bcc97a318c47124bcd9b3656c462b49ef8da631620facb5717a227bc5e68def029a366427e81f51c6b237c8b5918d1c6927be5ab8e4b0da227bc6e4d97f1c6d285623c969893df2f446f8431989b60c6209dca1513de04ec0a498b497a3392492d8bcf16ae392c6e483b716ae2f4436886f52481372672586d117a21bd4cad8dc721d648f25e8c6f5252a13ac1d98bd10da2315c8f092a297a31bd462c8bd10da6656cb208dc922ca367294ac6f51a2a568c62b4c13a3e2304a92dcb571c9635866a986d13289307e60f94ab1ac14906cad923d8da213b46638dc7010e1c2424a8937127245c443e91f104125e7c6cd81cd0312125c9df83db129631ecb7f523b851a5f2c089957ea45747c46cd52238da247a6a538a3ca38747c468f51b58fd256e28d5d62b005146a64a5993f1329468605a95bca2e71fb436b9518a1d7141424e853aa1cb5dac94350878022198a78ac4931e29404e277826707b64a927eec4eb277e125c39682732db12adec518976956b12d42334aafa93a4804a134a9da3ba24da549c4e907b6125c8434a8d926a26e243bc4fd07326444942484584ea51fcac541dd8dbe21fc4b68a332bd1065e00287e900c246748e5967b12ee05dc0cb885703ba553c4228876950b07344a54a7f90fe24d44b6954f2ece1c2a493ca4704a514c6408894a800b001449386d30a6129be26c81db0df25792530c4fd2355291e32e96d2943713ecba24a0f819a00a24fec4f301f208ea30ed23b0c3927a68da89f893b3195c2a497df0b6206d40d285730052273c2e19288820303bc08080288bff152432099690bfd270e0d794072aa225c40f28671812e085a299c6e922e514be26680d4800b249c4f485310a662a4c002852f0ce1001600288408a5f18ac08b852f10aa266e49d870c8a67266c49345318a6614c437a93dc93371bd44cd49bb89b665f2297c52f0a621bcc30b49a383be078c4b8499b8a6214cc36893dc93231b447ee91f08ce31b3c36886708a8f151c9ae4927800a2aba48ac281088114b60ca852c8e330f048b24671950a54cc4d14005800a283a296c7eb0ce10016296800514fd1c5eae987968d77190c990452d94b2190c4cd8a8d0a5a1aec53741198dc6046438a4695a2e2220416b89912311176e37e91848b2f189c01485550d0d14b631489d88513512c3564005800a0a24978861f0a5a14c4a6b8a1b156a54b43dc86db29f50a2600292f10c3e1aec537852d0a62266c55a86db0512270caba8a4723e225d448185db0bba1ee406b915f14350a260fc9012800b1bfc54e87fd156a1aec53789e90dba14b4299852f0a62187c54680050dee2454489892711fe25b449191890b2e205c34a40098aee15e438e800d0ab9001635d85c913d229bc530899b156a14c4296861f336a1ee400289c3151a2a7436e86fb1375001650d84d90a5a002400287190e2e14bc249919d204e406c91a924f156e3f9c7e8903904ca0ab444b89fd23020efc5068288a19f15748ba49d989fa2762865c7ed2561404e09b852d0a5e022473d901b2026409a4ecc11713b143063f5903e94c318bc53050618fd2121c36d9504a027011c03980b8953b2ad48098a9c9f6f0bbc17685b8973b1facae54aa7870e11aa54bc3db0936555a544c549173a1f8cb6499690f6e5aec9444a7988f662e2532c91d209d2986296853121621b74a4149d98a5e14c437d923d04891aee35d8ab4937b06f4cac46bb8d7614cc29889bd0dbe139c50784fd13b2244c46b887f11be223416b95c503fa090a4ecc4fd0df61be4bcb8a890926139c79e85170fc6238444082d70312656455349bd93b226f252fc6e50e29278624998b8937b1aec52f8a6113c24bc44de49e18dfe136c4f087fd15392986322899a94bf283c52f81171519297e27e84db048a45ac249930494bb1f9cbcd4a598dc64bba507c83f14c9278629985310dae272648997a893671b8c915499390221ab235dc6bb15692636217909e8d7726cc507898d2026272454b8a5913c22a2436f84fd09b614cc29886fb0d762254474888904864634ae282d7039a) (ReplayFast.packedGroup 6 0x661491852639e82400c09f8e828ddb04c43819657077a12a437692630c9a195c32597df093a596c05085a3245a6732b2dc6570dce39742f38aa2a4c71bb4b2b83bd054a498c098979305b60bccb478549128d498e09886ed0cae645cb2b84a9077a498c9459793020602e4037807333991bb609897890dda595c25183bd0e06192ccd280a1015a16b42d182e72b1a197c38086a70fee596cc0157898dda1c0c32646edacae12a425199172f12147c38081310dd94dde41886ac8ddb595c251849d077a13acbc980a105b602b417986ed0cbe33fcc2046edacae0ef4bc980ad25160a9438186ed0bf2251a376c6ed26ee0422c8bc70322c2192c8b0968eac570454b1558c78e3e09eab69d6d3322e0b1cc635873a0723f9c1598ffaaf0f1344c2098730d555b16b62997f056e5e1acbfcfd305523fa2cb9c047328d65c6a1486a6b2df57a4416996989c23052caacb6d2bc22f52a68c3b3060a13aca6891f4b25f40c480582b71fc9648635e86c50c094f4638e93d0929b45ac49a894cb2370b04839466b9f0640fc335901ab21f40e415b8fe6b207141c18284eb23ea62cccd687c0a8e751cc1a858f784ce5b648db5263af264a2cbb19262b1d31b443678bc0b18f0abc74b4b7390b22dcac61c85918f950ae1a6942b31670d4c3ae834cb15701bcbc558a9a4be1ef2c20d84109a162963188d4283f7003499281fab0bf138426f8c32aa7b54f4c2f58a382465a62c50d427121258dac46c64b205d622e3158de49a63045c69858858b5e011c2db56658d7e5992c3dc1eb03d25632c36c1b72fc1614ea0795950d5a1aacbda85730ae256343de81030a9a5ccac27c4f909f62c32c23d325022160de381864b2a4640bac18c7850ef216da657c5590ebe32bac01c831300556de3f895b6b057195c353807d230960561d083a918f9603e3bd86aca8eb099ca3a580b8c62311ac01cfdb13f5572e4408937284d1ade36697fd110224dc38487eb0d6e572a45dc3a111755fee3158d8eafdb2adca4c57db9022119abe9d7c933665f8209dc6d302755f4636886d3186534c608a8d30af6f4b6cbd7c1032b195ea635586a703ca4e32bcfd43106a15e763ab8796af3318acc8d8e02af1b409481885850b1a40640238e78af1307147c1902f0c6628a2bc0c04712f55dae0f081e52ad633fcc295767808e014410b574580a20722b09c1c516423e0aac6d58d01e200a2590d61315c62b240c88b20ae5f16dc2d8972d8eaa1582b82c7030c9a648c8174093860a024ab7bd23521415bb627e9814ada73ab484782b121795b2e927875520a95aee38e8560958762a456156af89266292948c71d0e421c7c1f3929086cb0d947f356ad89e608dab4cc6f531655a3e88b902eacfb0e845ca56218f5e587e06885c695fb588457e961eacf30beca1d85b4ac432bf4b10565983d607a401456578e062102b15c1171a95588624984871731587e5d2848d1ab54c069808d770fce35bab0bc481191d5846248839d0a352d2e5a5964aa81f1afca0755af8f6a094a299d5af25f214ca5a5d4ed2e312b1e5638b4f163e2a3c5a5560d899e595ab03c3db08d51ef63df87bd04a55636ac68028abc71b443668b54abb7602cbf885b4ab731efc2a59732a22f18ac3188e189d7b445c75e9a0f221d504667f80d4951f06545474685afe2504434248718e1a21c40aa55b5ab6a3f6aadbc55332c1563667f936eab1748d4a2591ec8fc319743f0547b803e197ca3d5585894e0ec4133809d2b0955ae0f2956a982703b4609558983ca1aa40398216aaff01ccc1b5567a9d6559c4ff557b9022079c4a55577ac0e603aab5c1e10051548ebce8b46aa3307840d08218aa2b33fc268550580522824abb54fb8de6188c93c54e38ae61aa2a38c34d06a21d44a3849ad89e626b2955d48123094a9e00c800d038d49063999448a457179432551f3890e58cc8f98881097a578a8e1c493210f5ab4b954e1d8c7e15242d84dc98fd620926b0c1173385298e26c8a629a1b0f842354c1381fe00a2512c1830cc528167258b571ac22894502883f29c63452502ca25107e28946b0924116ae304c6f884fd1a1a315c84386df111a28148b8826724553436372957509e6458491482371b363874b064a0d88f62832609d2a71be12f461e9847523e528967248dc916ae49046b08a2517a2141c1ca8c13095214ec6864c13998e0e9468a4bd19aa60e6c68a4a259c922f446e48d6124822d5c8e192b309d60e54609814918ae28946cd51c396ae35845e886d1072a4aac62b94fb0dea1c2c49a893722d645c4af09717238553ee6a9839f198d2f467248b57248237248b08bd12c9253ec9598e350fee192c81b54fb9b9249045ab91612c9238745e886f50e1624d48b597171aa54d26446916b11be0fd626d83f52b891f769a487dd2fb537265ab8df11c921b446e454e3874e37c2a5fc4df045535866b08e4aa94f1b8c38886c8a9271d7cac6548380de07daa36c047043d517e1d9830509d647d41a6875d28565fc43455439aec64b6a958d46d2fcd35866b0883f25614fe606b953aa5632d5c6f884db09fa4ac270ec6d70db6387271ac7e90fce364a6b0cb571ac24fe427e84db1c6a14629fccd6116ae4aacd0b53bb89e662129d1c10123f5486625483bd0a7535866b08df11c922d5c90c93bb1a1b4aac368924116ae))) (q (ReplayFast.packedGroup 6 0x1e0cb81829f11fa1f444a5800d318d2c865a69285162d24f659291f116b9147e0989657077a13aca8d9657127a406428f893d1f1e02d4b2b83bd054a13ac38187010a1214ac8b382e705e62c843fb85492d3648ac4a3493d9f1e147c75e91612cae0ef427587010a1224f4295921722ce00640068b2118de1fda75ed657077a13ac284852b2cae0ef425184a91f1e147c3808b210fee195c37395b51d7a0be43c990510fa227fa75ec4a304d63684c018f7c9643458405b97c9164207147bf451facae0ef4275951b1f5202dcb2b84a309523e3c8b096131f120b7416d851f24261c0c380969d0d5a600c2a999230c9a3af45a04f89acae0ef4275951b2cae0ef427595171f1e595c1de80b70e0612a425191610dea648c3268f371ff23f9455e835d1f122b540c88b0a91fb23f43e85019a7ca5dcc4ff4ff1a49e58fc1a74fa9acae0ef4cf94f8f816e60da7c4cb0b32f62c327bfd2bd1f113df69b289fe9db75b1c082942a9af322ac9f34c6faf925f8420b81c096fb662473c49eb8de652f24eec759084d15be3ba856e925b1a8455148fd86125ba2222c50524bd101e108820f00aa55aa145c30507ce134205bd657016e0a2c20383e307660c14275844512fa01dc96d98b3300627fa222c0b72cae0a2c20383e3070e4acc283830509d61c044189881088a5344078956b0d56610424f8466888b595c05b873505150f8e3b8927b0a0e0ecc2758445093e0a54aab83e307c25ebc4ee444589d60ecc283927b0ee21f4c3c1830511fa1ef432e97bb2406079422247d3860a61143e948fd876649ec3b892b30a0e0c1427591f5069e040c3e997bb04f6006494847d3860a23ac1478733306a5632203c0b7080e595c9c2828a880f595c05b83b305164acc283830509d61c0cc2091d9080e6204a6892df01da512496d956b00f2111638088310d61101e27591d9076649ec3b887832eee192cbc943e587661dc414a89ea85431b44cad428bacae02dc1d982a105161c049ef88110f9e459428384eb24e21274abb916108560c14348809324be11147c7844b0e661ef42c098810a9662ccbf3892d2e7a4b6cbe4861f2d5215cc4e2870d126e45c47f88b5f2392278c7bf42a18516595c05b84eb0766141c938830505425a24b4396a10f7e49041a642a189d6024c1d9850724e21c041829841096223acc22980313fe1ccc1f282a10dda1aaa150c7712a9a5632145d6570e0202dc28383b3060a13ac381864b222e0a2c9ef88111e4a497c39998b324e20a8422292a52082127422592db00f216047d495771fca5aa481289c511f90a2eb2b84eb016e0ecc04991170e06192c18283590d2249c415092b50dda3ea45b9904113fe0e1c7f2806708721dcc14588a91252201c3e987d507ce101c81b4b738a0e2024418880d31125b02376c075245d0a861d9927b05425e4a2f9c74b2031111693883b3060a13ac97992a51f1e112c356944b12f902deb2b84450262674c05b86ed09d61c0c38085090c9617cc2958b73334a168c76d4b7383ca0784108958d020639725b3c6572fc206d40d2820f29c656322f9d28b22c2187c29485f516ce17ca2fad7e1036a0694a8280172b1917ce52a870d126e45c442c8b7c888b04c46bc965709d617cc282852b22ca02dc381864b22c2187cce986ed0e024f7c40893650bea2dcc22287832dbd2dcec2981eb30f6040c72e85ad30fa4a6a2faca5516e631bc386920133a917ceb2b80b70e06192c8b08d790c3e674c37684eb0e021424ab3852b09623df42fa94471fb627fc4fd8809101a1efc139929b24560d442d085f302065ed4baf920903865292a23c83126ca614a2fac7010c964584bc78e5d138a17d4ae9879904e61d4cbe4984729493df652a98c29af302dcce986ed2cae1c0c6bc81310a43192c29085291efa1c0440893df288e256c00699d6a88f204438092d908ce07aca234f7d8c96148429487012ace4b642d185ad2f1e3df419e96c49af302dc381864b22c2595c30f86ed14aa2dcc3868701126a24dc8b5917133aa31bc6bc881127be55ecbbf894a9af321646bc557b90222652a23c5ad30fa5b125b3d00d1fce643c15a8b66a5175064bb2899383ce264a915c64b2456179c1a84b838a025a625becbd918fe526463b4b5f96be2e0ca4c8b7c9efb1ab435495b930053b6e04f80ab0d52197cac64d799efa31c205bc131016d0abe3a897fe816f595ccfc86ed016e0abc3158efd2d4e3522157c62b2cae14a477e8f31092a11fc24598b71b7a55ec6c740b789d63b6c94597931ff2010405b8fe5055e402c28f8d78816f01c4b4893e1016d35e615382b320e640c43ab8d7904f53b6e294900b1db6511c38093df13fe5a4440692cd284664baa23d39d288d3b6e76d8e79067a646acfcc6ed14ee40bacf8c70127bd678e2db85b10eaa4ab2a23d92f288e4b367f292cd2015676e3aa9344b3af5064bb2987b0d596586b999960b3ab55949678bea98df21646374ea385920b3475159d38e061934bcc902e8ddb595c27583bd0dda545ace1c9f5236d670632b99b3335e02e2cdac30701a966ce02380430d0d66be0378073298566b615186a8af3b48d4bce59ab8ae60202cd4c35331661f02ccdd2352902119acbfc5b10b6e0134c8bc7950ac1536e0f494daaf3b5e243bd82fcaf130bf4bce82f4ad1f04fc799565b85f2) (q (ReplayFast.packedGroup 6 0xe0422a56df832e5b7c367995b1b9d5b7eb5096deadd31bd4b2056df8dea1b3c3848937110252ac6d156a78dea5a8e367870894ff139c3678a7e94db4674ca186cf147a656c49b8cdb14da339ab50c49729912fbe0cb96a1077628f449a893722d622048b8952d2aca5a8c5f786f5250e45945f856a3abd229c437a928722ca56d2b50c3bb060a13ac2838a3d126e45c48f09565182a52f4b8a80f5081e32e409488310ee201ec03f86acac7f51f48f856138cae1ba4cb594371545573e29284d0aabf18c458b52cf8c46313a7a8c0a505f1386e27680f90a6a625ccc34d819c165ff46bf4ab78de64c120cbc1971a86065c55b8bbb8da238b255bd657032e140c55b944131462eea55bc503156e1c6c70d4ab78a061c6c51e995b31aa24dc6db81cd22e220444a595651b01065e0cb86231a92065cb2b86230d9e510471e9905147a656c0e689371b7a45c440895651ea1065e967955f032e037c6ac86b98d9e1ae20cbd55f259e065c55b8b18aabf4b3c0cb80b719a14b3e0cb91670d9e21628b3d16716ba2ade55b952ca2cf02dc58350a796ba54b45834ebd8de62426484954c99ab348cad88c0891fb193c4894197832e23f45c3c6cf2abe2e5247ec19733e21f2c40887010d9e1bd43858935241635242de86150ac64f7432786a6832f595c0cb83c10dea1b3c385893522d64a1475e8d08832f573cb2b88fd0a121b3c28196990dea1c2c49a916b250a24dc8b88691214e54b45c3819709d61424295916719a9065e28196990226065c29d80f9096202cc0b550a79b7e656c5e34b8799c6656c5c341978dea1c2c49a916b0a06090c942893722e2065a47ec6cf0a065a6428488fd21d6335429d4ebd926e45c4a968e3c99ab3fec7c7835d1fcd23f637a86cf0e1624d48b5850304860734408894b250a24dc8b8836119aa13ac28487010a56127447e8ebd2c253d464a58d8e9e9338f4a968d08973f139ccb4419786c2065c8f88b9e99ab54b4ab28cd486c331445e392cf1b210d7e85383611ea20d7c7a447b38f66171ab09c93522d64a1465d4a4f8f065c0a1b2cf3906ca40f20cbc70d126a45ac942850332b6293cae48c1b1abe065c6df560d9ff240d41af8fe4abcb2e24a968bd4ab9f1c0c323902eab730f0c8b355b5984656fc6735599b35a1a9aabbcae52b7e2c1a3d9c7b309a1435e379954ca14f435c853835d1ed1557ecad8d2aa65718c45664537872a05c20fec1fd0a6d3b6e2798eda94df140453745ff8dce17fa50cca19265507ce10881f284a31d74128554d8d9e682249ec93d08d304dc2344f8f9f1e5d924f5c62313d5548ebcc99228833445ca91440988321022a8bc4ef2c1926b625389ac98f7133c63d4f258a0a3c92a71c0b71409285e0368a1695370c1454d533d8a164cf2a64c3b325a152f693883050a0e0ecc27596a2928f61cc4a354b7890e52da194c4d706513cf626c8f3c93e71ea44f9547989fa57924f1c1f913c5511e24984fd28571b4426d8a34a847656c6de53e581aa00a2562cbbb0c562b129efc6d309b228d2979d95b04091c6e09195c88a8737743118de48a83150c2a0871aa59b073c36698d6a54b1bd4acc9286a51723a46375241860e0c242e3522b9b5e54b466f487590ea002a8b1c27322c548269428de4a403140cc5151c9a49e557a35cd2832a5a1ee435c9478a2d30e645c45051ab7e52ac669501989de17d26b7c3950be931be27d83992f652df626b997c96e72eb44bf8b6c96cf0a048494b21832635ba4b7c4d712dd2c2e20791b6927b34e41cd8cf48ddb1714c9e4469ab9e0e9c66843e3854a4b62100d8db30be0802145c2f705fa011405c402f805e11a2097d87f2f7502deb2b812f0dda4e14b2b812f0dda4acc28383b3060a13ac38091d9016e0f8cc4092b529a203c4a24956b10620a2c32e86aa816f02dcb2b84eb025e476493892b30a0e0ecc18287032562192ca919037257a592449e945e958f6104551493da8725eb2376c6ed10221c04b2b812f127a4a948c246ed927a595c09783b3060a13ac380927101262b1c95a86ed16e64612563c70124f61dc4418986b230924f605b9657025e24f41d992d1092e578c7c4493d816e578c56386f30e1224dc8b8893c8beb45c4637454f9632559458545218ef61a9a28fd2c9229d04beb2b812f0262147c05b870116424a2cb828af90a422d9c2fa45218a121c0c32595230a42574c3cc87570a9e1d4c5be92cd04261a2a590d6570a121c0409781310a3e02dc2758af920a24a2c59090192ba61e643ab875122d24b6404f80ab0b4a5634bb5973aa2d314242948ebca033595c05b851f025e2be4828928b1642142409884eb203214acbb096c5065e0cf404f80ab26de5634ab588a104312c86af186f52a462c843854521b25e14a429050518e061e7cc91864d16821e3c81850198a5261ca7d4c4e70dea2aba4c3c113039a261a7c7d4192706113c3564f89959a656c5984f7f808e1582097c51f025e5064b2b87012ace4f7c40887832e061ab27becffb1fce0ac473d4b21926a45ac5904521a0623f941598ff8825f3dfc28f812f0e02595c2848ebc825f595c7bf85090e02147c38185291efa4b640978521201a40bc24a98b69eff147c05b8af89efb1e7c05f97609d7b3f9c7fd9873054e574ca118fd098df53248b448fd89d61c04ab393df1022) (ReplayFast.packedGroup 6 0x2d5c36786f12c261c22132c4ed04ca0a74aa9846d0d9e1bc4384893910fa24dc8b88f49304616f4311818927ba4eaccc386510dd2035c72386b91a210a7636786f10e1224dc8b88f491336188c6ac928319a109960cb86f52a9a24dc8b88cd71c9500de01286cf032e00dc6f886f10e1224dc4409051186100de0128197179a1b3c3788709126e220401b86cf14da337201bd1711102302cab28c14804b14d451b96570a9e313428484ef07d20c4c0cb83c12dd203e471a81f12b7208cc7fd8413082e3be47e8903f1f5651cca3880370e9a1c74b4f903904ca0a7482082bf112e3f9c8c080248a9f31342a783c1032e07c45c38c1f03a63eaa60fc6cf0de21c2449b8881126a45ac60f93c6970f2e1c2a74cd583e23eaa2a7c1970a9d2c4e3119200946f14d451b86cf32b636b251bc535146e2c4a626c6cf1f1128de51b86cf0de21c2449b8881126a45ac1d993c732b6307eae084b70226640c06b822b184528de0cb8b570dea28dc36796a3126a24dc8b58881250e307a589c5350d9e065c38c86f10e1224d48b58c4d19aa266c5894cd58d9e1bc4384893910fa13ac2848e3501f211b4b5382329817368cad88c5e970f1b3c4cd8b868e331b3cbb9454f8dea590229ac535070a153c0cb87191be12a3e8b888811a511c66367899b1a71153e29a850d092e153c38c8e35151d2c7e28684ef07b613441839727092e5e0c7ee9399129601ec92e47198a6a153c38c84ef092e1b3c3788709126e0f6c5ae94c115c92a3e367899b162d153e29a81970e322d5a29ac6cf032e153c58f8c0b0a6a1bc4384893522d62cec66a90ea8a6b065c5ab8d711be614d45478de898175cec1f28b5702261bc4bd38708963f153c3678197163e347c3788709126e22046c686cf0de21c24605893699ab044cae04c0b91020c4c66a96df1815347e367979911020ebc6f14b1f8a9e065c5e686cf0de21c2449b888109d60ecc69a8d1f2e7a188c58f4d358d9e1bc4384893522d60c1427583b30a1a5704089838932060a5468dc40f07c2024a5e6c6f5179a5a8a2a7c6cf032e153c6268d35247a123468d523d8a1a11b471a923d092a2be271ac3c10a7534d671a848d1ae1153e0cb8c4d0a9e496c69a4d1b9336346a92dc6cf13365d9468d4d359a6a1bd4b51893522d6496a2a7c1971c6a5ebc36781971c6a1bc4384893722e2266c2a757af8d9e1bc4384893910fa03e4cc396a78312608a71acb5701f265ac3fb903f1c6a392a626c1971899363656d94ab1639347ead8899115cd3356ad88c30989b313436786f10e12266c49b888119a93136b538935126e45ac44086cf1a3e188c6264d1f8dea1b3c68f9285189b3134a558d8caf3330bca558d70a58b0c2c962550b81f20efc24c8267236e27d4183873701320a4ca85578fab7e220449b96a2aeff133c2648422aee7656c6e3554daa9a38dabb5cb032b7e2b6abb2c9911a755d7e14b897cae7b45c4b9e8ae72aca2b5ab9eda0523c22c9ab82d52d1a295b7e6ba8cf509de0ed48f08df8ac83371c943916b1c9629fc62b4d1f9a3e681460356398fd63642adacde72a5a33b266bd52d2aca335a4cdc503278d17d624b85f483bb237c0ee97b288ab021c1d2899a83fb136436986f509fa1c2451a81fd31a9065eb2b8361032e2efa0d4cb47225634020cbc361032e02dc22a86f51c5a340438086d1147a1394557995b126e38846dc91710cae1ba4cf895b50d9250dcb424197832e0d8422a8a370dea38b468086d109ca656c557820503523882adace2d2aca361a22ac36131e6656c6dc83610dea065c623964108aa361a57fc4d709aa2bfa1d7c93721ad0d861d783610d9e4cac37a870b126e45c405b95e496fb2ecc5c48b7d2b692dce5b98bb286c30ebcb2b94410dea0d84367870b126e45c4af243618d9e1bd40cb94410e1624dc51b83bb06c258e4a64850f060a0eecb439954ac731b3c37a870b126e22042759639175e2dbc5d18501297e5b7cb4c43618d9e51043858937110224d490584eb032e67c4b5087cb2c722dbc1b08ba30b7a1864a5f96df8226035cc815639a3c22db28b3cbd530c22eca4f5c63125050ebe8b383af016e1b3c37a86310e1624d490596df33e21f2c4f58d09250638f24f5c11713d5459e1d78419075e459ab09c93722e2429a819d8ff20654b1628592c4ac0713cc07c83b522fe1f04279830501f262caa67c127025200a296ac3a3191543ae28584f3060a03e496a453589e60c1407c83b52c7214d48bf98b3299e1f043d4983a9c374a0c67a43af875e595a5f7c9e509124c32296c3bb2e090ebe5f783af0d9e4bca1d7ce1b0dea065c1dd850717de14ec23684ed0a2204dc87591652e76623c0d486cf0f8e1fdc38489371272245c4298da31c8e1fac2968fd9200620941d7904c83530eec28381a9052a07ac0948389099e580a70dc19717de584c51b86f52dbe28f251bc4ed07760c1407c96e9012614d470d9903330e05f41348129146d584e1dd916533e25cecb0987f72e7a28f449b91712a5a336ab9ec7c7151e659ccfa573b877645948759705860a386a0d4c4ed32d606a44b856e981f252f266ed4ab2b7e3372b6fc935126e45ac44092872b692fbe5f78c5f0dea2fbc0cb86cf2dbe5ba4cad8709126e2204ada56e98dea1b3cb748709126e2204adf8cdd08ab67c4298957b09d2)))) (q (q (ReplayFast.packedGroup 6 0x3a7215ad0b5056a3b52759d07b1d660b041618ed49d673acc1629108a0f741ac83d82cd1d1d5e662948840a4af01d492b961aa127442475982b921253d4e7a98ec2af2b01442ae5605801e0034b0255ef801e57babc7c0a7013600a2bc1c3bf0f8d5dce0bd92c2aabb5574b48816caecb1e04353573d89b2417ab9dc8172081490692086c8ad67078cb5956df83be5602b59c1df081d5a9e03d821cad470f049f0565d842a02bc14c4cd599aa490ab29c1272b5959061f081a529c152de4e794b6ac27048c71c55d1902611aaaded31327de05aaadac49707b664543cc934b0ef22652ad8c64131d956164af8822ab0302bc8c5554dab4e01f42d855098786546a337c6d907b64f6c21081890fc619baa7ec1cf09026602947d28f0fc1285627c8a14a96f180430185550b8600a2a55c1cd33d952362498742a6734ce4235548bad0257128aec4cf07be45726a3c5bd1a8d459e2de916692df25bc942528d876a0c149468f18a8cf126c986524b8772492a946c4f3277603e4119928d0342533aa23c9a3042947f6074840f2ad6025c10e4a638dba298a6b8c4d91ae12456402847f03b65e548fe8914923b522c48e92249273079c49c53ed894e1c3a9eec0af077e591c250828d2b7a60ecbc4879513814e6604b8028a61b0f6c5fd4b0b876a0c145854a4f8a1a4974a0f8a4f10794a3605783b902d508fe089823f042d496e0d181b300512c2eac28b0aa4971284b7c4b9d877e2e72523c9fb148d2e7613384a7338521d623d8a6e849f19445ce419d90ea0672126c24d049e234a5c6c115022e2e3291ec1db16c54806912891d291946e63a793ec96c3139c2728b60a35b032409a51a78ca246e24e4c651139145a61388028a2cf1bdcac050eb872a05d2132c6f90ca20992842c10f02d941468b48bb29fbb13f41e994b697332e6423b924a97332ddc2418b989f131b843444f49b0865b6a70dc40f06a1378e27391a6905f1f9c4174dd986920be26ebc4c906165aca6c6d88132ed2ec65d885769b0b13c4b2781a712e208e26b8d7fd09064e026a2d27b28926204a68493f8db624fa69ac72d107934be1ed84269a530ee4a33446f88de29ba68fc6dd3239340e8209039102e40fa678d243085234ba5d8d48919a92d965b28bb103362e6a66ac781246a0e32659c5b90ef616c25bec9e509164c320bccbd3107e05e25b9d285178905e60bc8bd493bb51cc26789dc82f32f4c0bc8bbe82ef05dc4ab4a5d88da5b6a0bccbb316e61b6c52e84fd02f22df45ca8b89073224fa5bec4fd0db6136c5c495e51fe61ee4ca18979174253f45b688e907b60e541d186e509e2593c28b8b8128b211b4be58a132c6905e627e86db09b6535c5be89bf16da2e547f98ba107b632cc46f88e122d622048b882290456459ca4e85d117921a545e786f91226090c122817903b2255a659c4ef09b6145cb08846d17025314133928c96fb1b6c7f9838517412dce5d98a5d16fa535c5b68bad09f22dcc23d88e114de62e45e7869517912df6af2897712f2215c4748b7c94bb29745df4c7b839a20442ed4aad89e6024a52ecacd155a2eb428696ab17121b6c26d84fd1fe62e841ed919f172a59f450d85e12f3629745b686f90fc62f240de9959179d2ab627c86db09b611eccbe98b9155a237c5e487e30fd245ac5d09669179e6564b4181bd16d9310e609915e981f074460746b98d6a33720e9cc4304421ae401281971c4a308c0e98cd4988763cc01286b932b636e2607ccdd0d6a656a5ddc0cb02152c46c528b1095271b44c3046f389ae5bca35cc0250d721bd40cb8a930de62eeca4b8e23278e12dc27e8ddf155e375a5ddce27288e3762549c0250de61ae424b8a93177624d48b596270a0612dc37884f1277e350c38c8c7b1c5a2abc7104bbb9776633a549c025032e389249cc50d107a597423546b98de600940cb86b91c4a303c0cb80250de6389454986b998862eecc67893910fa24dc8b8893522d61bc40e893c71336570425b811319e2340c6a28b490d7232cc68ec49d0e31340e416899114e20f9468e4cf19c5a1bc4557882d1322360cc4f8a709887389c9118d84981f1b44c5f89d31b1130363158c0c8de763cc0cb80250de63894549d8cf126a45acca08ddc8de7065c01286f31526125c1ed84e931e6633c49b8e2d2982311a549d8f3032e009437998cf126e2204c798c0f2956361a379d8f31c4e310c70b919d0de61c245498d8499bb140440281ca9817302c43f4b2b9656036c6704cd79a0644ac5a44c0f989226446074c4d809242124b7d16d12dd307e02c92ba9817247c8d64bcd9a96608458c4b879dfa2c5a5bfcafd095e3e92536c96d2a1225ca51bc3a116b924f649e95d08eff12645bf4025804a1d3628896568c471dfc3e887831329009631180248d73021cb294623826e18c4381988c8b9712dc7a6454f8c4638da132c5cb11b100de37a978e804b00dc012819704ca33c46f986f52a5a25dc48d96a2806f00dc012854f0d9e1bc4384893722e2065c0e8899b0d72429a38cc509076e48ea35cc5092b723eac0f89165092e0eec806849518f9153e01b819716ae14240cb95b9198e1c6424b8535892a4032132c6cf0de21c2449b91712b6a188c2a740378a6a009401b82650de2150c2a7ce1b1bf114d60cb8025006e09946f8429db2ce391a132c19704ca) (q (ReplayFast.packedGroup 6 0x140c60395c8a78f140c37a8d4b048a45ac49a94271c8d4e6605193989bc3284c10e47df8a1247440db87df1bc10cae4b6897511a622c41e8971306552ef60e98bbc9693484cacc4b4596922abc5a24bcd89ce1bd4ae48bcd31a94cce2738aaea61b58c4a7146318c622162952cb03260a2cda483d3df08da241a6f0c701280e195c37381b7243e562422194b69a97048c08a8b4e9857048c6f34a5bafa2140c37a95c90e12635409189371856379c52d8881313605da696cde71bc24c146764d2b82e252cc0ba49ef8da227ba693d2cf188d271e26c89c7343214640c4862d11be02c48b599d9043531de36886cd1c8d301e77e8123169930160958c509807150cc518de498031b443668e3297db57245c7c1231bc92e1e26b85e0962f07d469149e78162279a588c189141d2b56aaf8b10937311dc537490789b613bc368890713712a161ed84f1035e55440c6c9a32cb9049636984fd0dea24d449b916b11024564122915b323a06640c6812483eb07d4b2b8d590dea2a1456a8c072c92302466884a50da24a8cca184e90da245c4a6099511a86132c3f195b92a192b5660386f515aa2c5c2739834962f2fb4272982095ab14245c795b918ee4c146304a8583ea3564b2b8b17150a5924a7186d1319e24d48b59669126e12942748ad529820f6c6954ad5a9c61b44c67893522d659a449b917115aa3004a5c87e3105612dcacd8c02950b538c36898cf126a45acb348937016e12942748b871a5a2a125c3d171293253041ed8d26950b1b44c678937122e1bd42748c0530422e1c8d384b707b60624c6a96ff150934b61028cdd835e1294274850507b623cc99993da962f07d46ac96570dea3374b248cd1162e302266eccd109ca60d2603c3c1264d06760ce8ee0979b05dc4408937137105de030817704512e3e25284e90a1214ac1e095b9232606bccc3930d0d7a61c40b192d8970f2e1c6034a0f894a13a41218245039a044c10a965d012e028c267936f26690676380865730da501c4e186e92d0a55f405b8d070d9215445074035806a06725c3cc051422300258fc1db19b907d66918b87172a07d40e995331ab228f449b86d132b613a458f41f5ac2607d42748b951ab21b4451e995b126e2c7e69583db092e530460441f583ea538c21996c70de2608c0c48709126a24dc8b5891722e259a45e68b1f172e469c5c74b1fb0464f1c25b8d2d0fc62c7a696d1af105635425e6cd2d234e349a0facb950dea1c0c5e681bd254a07d40e88c0f1a56679c3f193cf0da22c646068d4aa79f1bd438493c7126e12dc8b8882b1ab14a965e681bd279e5f84695952325492f3637a87033046656c3848d2b126a45ac9e781f52c4e12dc5e69835955e353a5e6c703179a07d29e7cf2533e24f3c8fd58238da21b346a84b87b0462e1ac12c4db155d608eb09842d1a72608c5ca412b8da204aa587cd31161d067e0cf9026b04707f46044b8782622e1c79c4b17ab462c5ac10caaf18095fde39497f6b007336c6c3952d1b451f7e2948169043d0f9e3ef83e698231f9c6084c4bb196328a383d8ef0e0e24dc4408c4b2fda2872ab4cc5f17fa308c6298be90606139427f8397050255a4a4e4ab7956e30cabffc6e7110245c416b954f231257a40c480d70fc61edcc9c8602956f30ac5f98ab718595f9e13798f4afbb1394a4e8c52af732f545b68bc90fce5c345c447b198a6469c62f46238c461ec479257b18c5635bcbd7ce312f2e38f2bd3cbfd1a325e5c688540396ba2b94b1b8b529a0b2db4ad18b889897312cad18d04a457500c7e34da7a456369a5d4d499175154368b8888109ce553c16b882d01ae06243db950caf3318ccacf509388f6424abb2d7650fa1584e0e98b94aaab0e745f454d3873a2e02a2ac197179d4d6e23d8baca5d362e47185299814a05d2944c641151147be1cc8d1897871bc45e150b5860e4dba549ca331525424e402917ca0fb1b443698c16a0f724f4bdc4d6f8c56313a50ecd0b2b4a3142483c9371ade49fa196ca1d120e0cb25c5c4d717153ebe36992989e8b4c24024804302d53b5eaaa905c9dab0ff44aec189043d208627e92e88d331fa4410895d12be247c8b886989d67140ca6944c387a6137447084c3236660f2468d19111a25ec274fd0470715165e37385969c2313b4c474d7189fa35c2261c8df11c2234c8b89454830f028c1098186864b52c43f6819b23dd09d66cf88411c9a09d4a998c5b0dbe0eec1e083c3064a044c6aa85031a2e0c0c26e8cc91b2a14241ca8e390df614a43f4848b23e2130c4b683d322d622ccc498dca864b210413a83c319920eec6aa83250c8238e409185290f3e38442458f5c864b21041dd8d550a06584c4208e4d04ea54cc62d86df077635541e08d1706060f0c6ca83951d3e035c98983250a523d1274fc841078633241e08d9502da4fbc294848b1e893a769ad879c9d23077cc1245ff8a924a242e086012fba17fa4e4c6d7139109de13b8e9120fa0ae482c4849898e2122747c011001a07da15ac4f509a109de13b82ad058a3a7a13bd0b705563b5a13ac84107820f0c664827527de36547e8427590820f041e1827528ba5e643e3985b077665943be970328ba616c3e38d9520d63a3c7d781ff043a05e213ad79910820f04c2d87c707860eec6648eb304ee09d438e800d053e424c15a82b7059a) (ReplayFast.packedGroup 6 0x14c411e8a0498833104624d5e3040a656c5664c41874a0814688990b259a2e224abc99b0e1a1cf449b888122e2255c4ca8ffb074a5e9a565c1f10de23eac0e88d0515952e0e63b8b830409303e0e88aca909f21c4c5b862b18024bca298c6f114aa29dc384893522d62aecb34884f03a22dda11eca5514ee1c3449a916b0dea2aec427823d048a1404102423d822e08f42988cbc909f1bd4c6b8c93022e09023e4c6eb0f92213a577c375052a46aa55dcabb250e2bba603c099051e02025b4c6d30d9e2da25e5d7f3126d2efe0e99454977b2b345c48bc52b422db25d4c58b22692e9e82396c0970b39ec81c859320352b065d38ac116c656845c24b8b8cc21cca53bca7715f127be381864d13dd2d867fc82bf20612d5626797e7208d2c4627186d304512b8e1ed84e9248a6792050c28f014202023c9c7930f2a094a4abd40312ad2af6399865915792b169958ac493eb09b4b6a89f49593133c1ef873307152af6418993b0e6527bea91902e937f6454afd49b797d2530457d88812b4a530463649b1aa9e6534584499bb16e5ec45ae8b532f2e2b924cad7b912ad1cf6386893722e222045af873d19822654ad2963718d926565f597dd17ad255e5678ac916c2527239ecafb15ee2944568428ba46a0a2a39bc3b5060a13bc39e46c58e6e08ca19cc1db1f8907f6c5b870a83972e3455e41a9835200940fe81cb162e0ce448386c5244e633a483c6d10da62dba362cb17004a07f40d481cb0672301c3328503250a2dac5e389b7120d0ce636284970a0a54cca4b8e350672252e49b91712bca2efa362c5f5126a45acb888acc8397072c0d48025162e1b1428198e931aa076c5d646c5835207f40128b172a66140c362866512961ae6b3481db22d624d435c98ce929726c45d78b63120f1b445e646c5867263bcc6a8937247a076c8b88ba9175d188e567862b178d072e0d48025162e072c8b589350beb62dc3864339b05a1bc438486d11795072eb348e63158106a601281fd162e074c27486910a060744b13899b22d61ad436886d3126a072c38687ff120e14140d4894b132a275c03d81ef003e4cbc2fa85050c4620f43628c5f0c3e5a14cfb83392d1a548a2fac49707b613a436598ef2d8e17d2483c99b0da61b444839497181e3092483c99b0d9a1b446078dc491cf3e942948fa28beb08eca97872f27990c661ed880b10665bfcb7286c883fb00943788b170bea07f45d984fb06322db44838bd486332ecc27d949717aa31dc18c8acd02566354a6981db2a1608120fec95711ce266c0fe98fa92af239cbe8899a91cf45840e945f5804a1bc458b85f513de41445d984fb31b6146446f88e111ce45ac440891b305a59d4121811f03ae26fc5b6895717a927be2fa899b0da21b4cbe88bff23de140cc8899408beb17d48288503176627bca4b8bc893df1bc4366927f02562e2a2fad4970a06589c8b5893511be266cc1686d11bda31bc689432b83a23eaa0d4c1890a061bc4348899b03a21ad4b3b81cb08da1ffca0f993f24b90096b2b81a90656538c1e09327004a2f3c7128e4b16aa315c36894e307821bd4274870932b624dc2fa8dc686572c5cb2b81a90a0613a44f78025094a345472583033286315c0d7955101ae0caa012c5c9004a2f3a4f7cb172cae06a45718e250a061bd45aa8a0513de345462b8b110e112b8e58b965703522b8a5aad53314092b8e5de8ae30da6140cae481231c6d2b8e502953318ad18b618899432b7e572c5aa432baa5a13943dc832a86c338f4ca18d0883532c5c0d486cf0c62595c2e48361094a14243808a970c5a2b8cadc91d12fea0f045facbf51882650c673977518d531066e7977519992fd62e487c718be2ff45f48c230f7211fc8084ae3816e429c8f195768fbf1724c7f888122e22b94adf95e9161118b6b2b81a9162e1b3c2e48361094a4c348198dbe86232b9ca138ae28353595c1888b170352129481985030dea13a4284852b07821f7cc798bf5036e67a410c81cd048645ac316923897eb1bd45fa8e2d266638825facbf518924c1462047df894a13a4284852b07822a5cadc90330fbe63bca5985030dea57243848123279e38c2a59d5690246313a9e7c93722e22c44a4c8d0a962324dc440893522d6138cca6822901ae2c42819d407035e554407380f312e255ac04b821483530c4458b9033279e63cc05b81a9168d21660bb824283531bd4b8b8859111a602c44081a8a79f2c5cb2b831120664f3c58b5427a60a2b4a9e7c701016e509c32b86e7036e1a249e7921f0b8219f2a13d8ef284e352c7d48b531c6256846884d4b8a06352c9e3542795ca35be6b78858a06702dc8c993e90d9636fe3e387030832192c42c90328623595c1888dbf162d4cde99b9636a847508c5e4949916d9508e37a995b184662846e153df8dea63bc38489371102656c6e28ce9130a30926dfc1972a6636fa9e7c6570e0256dc4fd976513fd4f1e9e395c89b7f36fc28193cf024614c636898d5039a14c4a118bc4a79f1b44c574dbf9b7e4f1e3698c5e9b7f140c5ea98d52b92656c0e681230a6236fa603d8ef315e048c5e297af189d0c46b2b8b170e02142427493c727be1b4405b81970a06301cb4c969b2a464f3c18853df832e1c049e3850909d202dc38181311a965a6c18893cf2a465d2a9e7d7e108165f229e3d3c70da2))) (q (ReplayFast.packedGroup 6 0x2abc57b4957951e525c37a8a8f00762aecb94812b13de4c44248895695770ea41d38c6d304a31a2549c7e32ddd2a3ec6d8a8f32921bd498889ef0e1224dc440917109222bec5688a9315d12a3e27e813b2b3630141d483a717ad29de66f935119d927be37a8709128223a44f7851b2db664d2222c03b088a1294b2b47318e621bd43848935126e45ac8b889ef14ab34b44a58a47ab365f0c25b8dab293a36ba4f7c6f50e12250447484fd146a2674c5347319bda578c3988c00936f0134a76495789ae31b24a3d20326861df42db484fa7e6524c21245f587b65484962925a888b00ec10f81af0366068c8c3821d2cae13a422289470a1e17d4380823d03ca4d0c96c45f583ee255c03d922a888b56d401d8a97140a1bc41ed9521258a496c9ed93f32dae1114b84921b0b6a647c42787032a4619342fa900a928f29dc5f489472fda33024cdd6cf165911161ed84e92dfe54bc9cd8444932b5f3c13c9328930b55449f499311a0e07da4abd3172ec201ec0fb9343002250324a5d2a51679251e65e8beb18da568457d484f95e63194ad18bde86af106c1ab473d8616496a395d76b166917d675190d3058e3b12081c0dd165500ee01d83e903520e1401d83e9035210541da8103060a143c153819728822f0c2fa80f92c0646dc39387cd2d8117d65df810316d217d438544158e06105442045f5926a45acb348bac882b00ec1f481a929920ecc1828507082a5a242779687069a128ca2493c502062b14381864b20e62d845c04415acae00eca71810309de0fa40d4830529920eccb5084a31db617d449a893722d659a45d791e116c5040e01d83e903520e1408142a78a1e5c5427782a70125040e381810310810a9e2778305076a03f4075873706a662cc20a8028820700ec1f481a90a1e5c540e9830529920ecc2518edb297a03f408180f1197202dc01488310f9e07c4b5482a725ba2af43de9162854f070cc5641fb839a1caa01dc03b03a663a45df894b319d03de65985b90f321d4c3a896c8807700ec1f481a90e0607ec38180f7108106fe25987a081ef03dc1f481a9007603ac1dd98bd037e07c49d885ed0f3e0a9c81c87f12d3e5cec81f40eb8616049c2e180eb01a90a9ec5e83bb0a1e07c49d88abd2ca617b43cf8fab054e331c0ed8c96854f3fec15389948bdb1904bc7817302ea04a44e74415825245720dfc3e903521c0c62080f70cae1b9c01d83e903521c0c42083bb25a210544ab87f10aa61e7c90781bf0356104c3b28aa30b8617b42f28029025205c2298cc592cd2309220ac23d0a624b7439e4227a4065ddc3c386ac81ef1c0c01d83e9035203dc0fdca7b108103de38183e90352310401d83e9035203dc2168703108263bc1dd87231ff624dc440917103f6089c153871d109e5ad4bbb8172854f4d2c81c82bf05963f44a278e7a844f3f9cc398f7d054e51447e841fba60633045f48b5f3142261463640f780760fa40d48703085a21041dd98bd22ca08f420a803b085a0fa40d4870310820eecc5e9165047a213c0fd854b128e1e343ab87530ea2180406b80f711de49940ab8ffb20363f9c7e8903b204e66f479c40f787d206a401d83bb25a211b411e9165317a13a421698ef0a1e05cc07b811313fe5b043ff98c50312561444082272b921404611494783f6152c01d842d07d206a43818841077662f49689165047a213c23698ef0a1e251cb6089b702260dfc2dc808302ae543c94d8cc117d2572425b850120be2dda4a3c1fb0a9600ec21683e903521c0c42083bb317a459411e884f09d2143c4cd80f7014e026c4a38127286a4cba4a3c70310820eec4a340f782e605d40938129286a03dc997484f8c8210563cf884f1ff640e4c3982cb2eee39ea0fdc3e903521c0c420823d00760eec8b292d1317a13a421698ef0e02143cafd853113fe1f3439983df0cba291c20a81fb0c82266c4ca8be90dea1c2449b9171151e4f7c5af41fb909e07ec3559405334d26de0b997770719266e1c383812ef205ca4cad29b289e2712427d8ef0dea1c2449b917116be508c9ef45318a1e20c44048ba6847b1f3c40689fe80771c0c420803b140a1bc411e949707d206a427498bd133614a4c95853107b656d44278ae303de0a540379760909f29544db92a28a630e540f88531109e265424a88e6933708f401d8a05292e4594565499583a2213e2fa893522d659a4560403b87d206a4287823d292e1b9c33287030cae1c0442098bd109e324c29495b731e24034afd8fd1132a40e416185810a9200ec80d49958f3e02fc381864d2a46402c38690311cf224d449b82cd22d622045f48cab0dea2dc4ad28aba909f0fa40d498bd047a4b444278957af92105cbf0484f8f3e02fc381864d2a4640c473c8ff9059665723e1d2b5310d1cf639989fe8633045c5c1423d8e06255c1f481a9047a0edc420423d92ae0fa40d4850f079e13a4294873d0dd6593c11c87c901ae08f4502900d109e0f6cada8ae323524ae4037807d1016203c18c89ef0bce1f0a427c0d7072a07c42988fab132a213c607499585820b347e896b9207108f61e7873d07d206a43808c93047a31241ca83e90352143c427808325b20db4204900d05823f4239ec99b0e1a1cf449b91710a6a2652649d9f106ee55ea4abc3e903521c0c4ab8c41b17a21024abc70312ae21048b28ffb1882) (q (ReplayFast.packedGroup 6 0x4ec07082910cd214c40ced68500761ba425381b70cae08ec0ce430da2d600ec09d80e1052219a41869159039a086c298ca052cd2081210dd6850dd2129c0db86570476086c05a8ee0861b00ec09d80e1052219a4b248b0319ee1b4453b4291852200ec07084a7027606dc381884109d20c3450285bf27b64b141ed966f2a4214c22dfd8cf0da21b4c35c8c24861b1c1c39887c685231c0cbb8893522d600ec07084a70dea1c0c148871910810a46148893522d624dc01d80e1094e1bd409d81b7061a14041efd66d04850c364408c232b4a2cc2148c93522d600ec07084a70dea0a441ed9635039a1c645818c0d1bc90a46395810301c204ec01d85bf0a1e24dc8b8893522d6129c27483b70e622814b348ce917e24624a6095e90fc60f7c3db974f061a09bc129829115911cc60db86570e021c1c221921e8e5724dc440893522d600ec07084a70dea1cac38c893711021cac3e3893522d6038409d803b0e0e2814b348ce917e22c048ef8ce08e5733dc5f98b0323be33aa383c4a7036e13a411e87070e565d3c211993904de0f7c39995ae8e570edc28787f10fde1ccc129838b29221ed414791fe8e0f2d543f7977e8cd3129c27883db2cde4b14a909741005116fe53b8b02863345b44c7423ba80e06bc27895970dd608ec07781012ad616fa09dc7032ee204ea0fdcce92bea339209dc6f5007604ec0d781fb063254c4ab885431bba4a0c6fc4319807604ec0d784f101c20c6425383db2dfe4cf20fdc72b00761c1c37a84bb0e1224dc8b88935123e45ac01d80e1140a19a425398bd03f633ba395c74d00762a5c09d89c306331bd409d80e1317a252c696988b06311c1ea988cf48cd31bd407098bd14a918b624d8a848b7f027410d44bb8da21b346894199815e5de209dc7070dea18b409d803b03322b4c5fc953117e6636c55741998e0e18b47d48d10824b13f427386f50e1212ecc6a8937110245c4cdb8229045605dc415882d024a066406287450cd20014a95894f0b7e16f43dd47078c5a00ec09d8b092a6233dc27e8bff31361bd4c7793c72622635451a849102260e540e6846d08f631b4b7c8ce88c5b18b462f862d31de04ec5ae803b0e0e138c37a8709128223a449a916b262212ec8ac83a302260734666897f2496373a383c03b2a6237e2316d8ef0dea04ec272862d0dea1c2449b917109ca20b4440803b14664c443838b532a6237aa383c4e50dea4a4a316caaf18a514c6136802883ab02d410e413b826e038409d85310dea568cc778709126e45c449a916b0076129c38c97dd03a914c6c7786f50e1224dc8b8853117fe2fe4a4e84b72b362fda298c3e9007604ecc7786f50e1224d48b5893722e2038425381f90a621404be18d0b0b331bd4384893709ce2abccdb8bcc8a631bd438c8abd1b9d04eec7786f50e1224dc4a0917111d204ec4c78abb158104eec7786f50e1224dc8b8853131b604ec5ff8aaf17f114c65478ac083f70f6c99e81fb2c6911164bb891b21ad075662893511849040e36886d317fd038608180e100764fa43e398ff207503860818957088a0fa401d81f9329214c433281b70dea1c2449b88810b3213a4252829907b618b44cf8b0915ce2ccc4d88b110a02036407098d52b92075400288728c5b0fa401d81b709d2129414c83db32921bd4384893722e219940fc870732922b4c58089810a022f322ccd9490dea1c2449b9171110219941f4803b03f22b6c59e898b0e5646245e687e30a02543424d8b288a63040cca48957007614c427484a50dea1c2449b894116ba1bd41889949110226c406b917109ce530416b95e907a20f6c0c487b7109e1664316831b168a236c30085010c3e266a2ccd499160914c637a894a820714c4a4b803b0a6206dc4ab84450b3213a4252829907b61bd408187312b4630942808871ab363142398cce90a02566c68541038dea00ec0db84a50da21c2449b917102061c1e549995082071bd43688709126e00ec0db84e9094a0a641ed81030a021a36b3698d4820745c44408bf12a9e462408187e32a19166601d81b701065f4437a8ac10e1224dc49d917111fe1c1c27289eb2b4665444168c2917ba1f8c3db968b2be6309c346878f0c661662383c6f50e1224dc8b888810cca0fa401d81f914162fcc5e691df2312140467587e31832126ca86453192ae111401d85310e0e21c44df8daf194a11fc3984871807606bc041850723a24fa4cc3839501ae445c43849bf8dea1b44384893722e224d48b5803b088a14c43838957148e34b2383c1af09e20f6c24d82988a631bd44ab8445007663bc384893522d61c1c5608531137e568c54b86f531de1c2449a916b184a27bebe18c4e937f255c37a87071582141c22298ef0e1224d48b58531007612942748c6d13de4b4492298eb0e0226fa4f7c6f50e0e63bc384893522d624dc44083db19d25f0c50e45318dea00ec502966913de14c4ad18ce893df129427489ee958330ccad18cf68e0f1bd4c778709126e45c44ab844515761c1cad197dc8e0f2b04c7786f50e1224d48b597c3189e642c3834ac18076129427486f531de1c2449b91711582568cca887e3159617d4cf34acb8fce3072560c03b13de2af6672949917e12aee54795a332a21f9c6164a8f99de52645f949ef87b617d414c495792ae2a3ca4b86f5314e578c4f7849115f6) (ReplayFast.packedGroup 6 0x25b44b98a0522d623143678e63198247646a74a359c6647c46c54a1d9362287c50e8c52943f00dc4d88b52943b568471849b18dea4c1401a87f72182368a4d2c0351b4525860c493c292b70e945924947a8d24fbc10f47239bc2087a346c0b11bc267a201bc0370da200d48f4868c8d9f1fa4272825b091625841fd8c2307a2127caab468da772365a01bc0352cae368c3fb8509006e26947088e470fd641e412d8ccc806f00dcb2b80350d9e127c0f399f11022555c23384c727c254244ad939d0d191b3eb2b80351b4663bc4a384a9015e1c8cc7784dd126e46cc4d886cf0fd631544ae899e928f00d44a38da2937f1fac7234947b1de1c8c49b89b1128e391a4d8c88118465ff46e249478fd622048d997fd12c22faa03bc077128d267e37a8bcb0e111b3e23a83d31da91a36c4e8214806f1a3436785c92cae00d43e38037133e1bd428489a50fee38444df87b9250626c466087e904b641fa4d8c7b90fda26c483f865104b6331a4dfce4b1c8e33343f588d10916096c102849f20dd267e34686cf0b9200d437a8da33006366c941897312ee24646cb82658fce099201bc68d006a267c37a803718a61b3c62f92831362194462b49b1aa5a25b49e589be933f00dc60a468dacae1a34a998e252cae54cc01a899f1c42595ca9988d1040a23cc24f8e2d152a0624cc38163288d267ea998d868d1b00d43fb98ef2cae1a3437a899f0e121adc49b888122e22c448e581891c8267ac6e2849f043e02bc9f799dc933f314c62b9657006a1a3437a87f731de2344611849f13620f0c0578c5f188e1c1454a861f0312267c0ba49b18fd61bd4623803518be2fa4382848b04b6187cc4a906e933f280c10a468db1de1bd460a84e3133e1c244d886b9126e22048b88b110456062406b868d293a365a346c7f731de359c24f868d093e0eec07589e70bda1e7c3d0468d962e140c3464a0f82f607da505c7eb0d9e5594536927893d7122c12d83a52a75255e3c7825b12ad23463f5847511a127a63dc8df892c3137412d896093b3079c8c549bfa19654b24d8cd89155e360a4c5c9e9131525c6378927c8ce3252c0d8935d134619c44b848738d9e21cc6c8499f9b3a2abc6c9499b96a617846a7498b89f2654a4c4c7b91c95260624583fa92c311c4c1e46758fda52c4957867492af1e7c7e948ff953a1c2a318c6cf0c6117b605783b9094259bc14685ed2f121f3c47f494b83be590247fc80f176923f647e8de286330c64b9c487396262c5a438cddf162634ea427c6cf16251fbe1cc89a68f6b482469c47b19a92350c75e95be8e9b02c432089d88e63401462f472ba6924a1238cc50d08d514de06b85368e0f4bf40e446e78aa21a2ca3f80548d9b0be4256462dae66487a2cbc6e70d92170c2cb45bfb2921bc456b870515cd14c63c2937489775fec5924311a1f60c7c85e430d8c3e05ca148cd5130461c120fdc4d9074e47ca0fac0351649075ea5884ff07a639820bbc3992369047e747994b247e043a08dc1b30156087a081c5c72e0103864b09950806b00ec0fd9629006a1b4c368829107d203840fa97d1020631bc46f916b250a314201ac1fb007658a41f480e1004a1bc4384894111d224dc44081f50a0663540eb89352b92047c08d8123052207ec332803b03f20c3428183e9007607e45fb989b02ee08a41158a1f00690c366378a5a85230fa401d84a509d207ecb2481b701c2009434881f5061a1b44369829107b614149ed831133d25424b2e8c3d05324fcca5195b5323d0c4636986d10a0621c4ca4430d87d200ec25284e903f6592407081f50a0606dc01286f12b921c24c6a8123126a07340ed916b061a087cb2e80af09960f6cc38852b02c62fd45078db6861b0fa407080250de21c2449b917103ea140cae48123328a00ec27481fb2c9219940fc830d29721f8c1889951169d0c465848ad313022f32186c50331aa076cca28b330e0e26245e641fb80761b3418685bf07d203840fa85030a620094378803b0e12635449b894103b645c44748311035e55c43168da718de07ea188c31118de2ada188cbff17f257d45f9430d8b7e0fa407080250de207d418684bb1bda2e1caf1430d87d200ec07081f5004a16fc186849b07b614c43788709328a2504188894b11d2531c63787e31fde2c222dfc3e900761b3407081f50a0614c401286f10e12635449b81cd122e0fa401285bf035e06243d886cdae5263ba186c6f1061a1b3438c86b9165a2e1c6d547198d723392186c5030de263543849945061a076c4a0928b16511c1e28198d5328a076c56c453187d200ec29886d301c20094b168937110264dc0c481f50a0663540e685bf128223a46378bec8b7f129410c453187d203840fa85030da6518cae4430d8a066514c6a81db16010a4661286b918b106764b6897722d6215c0ce423b910205da10dc491199906761218177a2d60914126817682770ee425383db051a59bca9098750052049c1858d2881c300ec07095312cad038607086f5007604ec14886690476067418684d704362814c6786d11b9e076c23d9478843700ecb8c821b0fc607348ac888d22d645c446f8f77131e2d72186c13b01c20a4401d866904760674186896d0a622814c6786d10d7233a2298c03b2e321f8c7bb8d18833b00ecb24819d140a633c36886b91b5d08ee49a916b0076)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x137c01b8361072a0efc07b8deb1116048c71840f78a0604ac09280b10da603dc6018125016203dc281812b09be0fa4369888b088a68644e38123095a48142a78e1686c304ac35b80b10da60d846f588450a8619043a68a891be5150e37a86d30e62150c47f43ad824a04ac01b89710e1235246ac83ad1a8525c6092812b016225c41ca812b09be1b4c9888d3892e30d8469c48458a06264461595c886c313f41b04709878203f44f3444589f625c21d6c44523950d862438844843712b410f4125843600dc1d68125256635f401b81250e6a4acc1da84eb0dea04ac3698e13239647844bb893710ae1c2ca5f861f01ae05d405194d0833320c43554125833237541ac812b0da60d840fc8137024a384a0cccdd502561adc26f80370a1e0c141da86d309fa121c4458709108a044c0cc488b8dea13f4445423b84762382384d00512e2382c9028e0e8d9f20c4bd4421b875a143c01b83b502561b4c37a8709126e220410d84eb130e4acc39a91e10f3e1b3c06b94bf1b451b3e2758305076a47d41a686cf300e5fc4ac5991e84370eb42878abb158204ac36986f50e1225044748037076a0d840fc8137156e086cb8a8b0a95832aec1d6812b006e0ed41b081f9026e4f7410dc6d30dea1c2449b8359043637e47a18d7484371b4c37a8709128223a426c81250436571255dc12b0da61bd4384894111d224dc8b891cb2dda37e255bcd7512fe35921d6c0372cae14241e091d102561b4c0fc83ad162e140c55d43ad8256595c01b8509242e1b4c37a8709126e45c444083c1130e144409b94bf2396035c6ac85032b92044c0b59691156e3fec1d68fe6957b04ac36981f907d2140c2cc8037323a456cb0880d703122e746664abb8b32368a55bc0af2d221e7c7fe835d1fd12a962de8616875f47841d7488b890e62c2438c4d5073a547a367d77902d504ae01b870302560f0427586cf006e04ac4c38c2309d60f0462f850923a230545cf83d30fd255944b6897312ea231448195350a0209644698301069a0d3c06b80fd0f6e311cad48c4e8d9f0cdca9980f92c6208cc96b816b02ea06843238509242e3c6467f80792bb651cca38975b06a10d6e04194f4825700dc095963124520d6c37a8deb1aea1b3c6fc473190e2379a1adc12b006e03e4a3b86cb22c248a49469631066e1cc427e888b154a213c71e8e3106b61fb430f90eb2f352a966a48d5929f6353a445cd431c5a388470c888b29611cc658b8d8707df213c6c7412b98621cc4095435b8da213f437a84d5316a4a04385835b126e2504425917111d25d541f795c4825704ac6238aa50256311c62f86d1182a1bd401b850f2e2a4b3c585870b17d2250424896ea825713f462f8c150dea00dc07e82a7162e00947f7942b02561f8c236839531ee5552552cb17109e313a54ec3b50e02544454e883101ea03a4ab586aa953b05acd0f81708ceb1b5c33a45f5893617d2192c4df06492a4e37b948e951f12346e44a858a1655e253bc4fd0a2529b636b91a694b71b5ca814a558df652ba3efc0170fbd29260948c068f93525c3e44a438db2505a296d6e90a5927be56281788e6f03d439b498789d65a8a1f3cb171a410d86189836083530fa40d4402587d200920c2c18507cd242607890b483a707e40e944cf8a1e48ea097c4cf025d1f4e1c387d2908b136478345338dd214ca3eec4cf0fb91f7e00f8aa48f631bc46064705841e2922346ce9b194518ce2a4992d297e062406b87052d161d6431640378dea00dc3698361006a3464384893722e247c466d403786c2595c01b964917f90d86b2b80372c921bd434683610c66138c36984192b3e1c2cc7f8937110245c43ef882d19ad1c16b4597df0cb21fd2319c3610d1a00dc31986f5006a1c14ad0959f108a38f2382cb5d164a5f4c2ffc99114090d8634686f50bfe56fc48483608bff595c01b86330d1a02c401a85ff0da61bd470c8d871c5a47c44b6897722d6215c48d9285329a1c2c3d880d70c3e0eec0ba468d8d1a261cb2b80372c9200d45728c1513225594502896d240a45ac4f78c228d1b261c36880370c661bd4b2b9649006a17fc60a8d270e0917fe058864101ee17fc1e184a90d1a56c207bc6410a9203da428c47507a66174be148458c3e2a2420c4633908a21443198b412b42380a428c633108a1bd401a8a432f321b4c59288512395290e37a86332f3221145ae4633acae00dcb248c3b130e1b44b2b88450dea00dcb2480350c6630524c3d657006e592462f463395ca18cc3824845acae1bd442283c3095202bc52186d3130e187c0ba817301ae044cca6887f22d609040e6821c930f1b4c37a870b126e2204588994d0312035c10a898702d5290eb2b80372c9230ecb2b80372c9200d462f8c150036313a422c037006a295436984e3108a32ac7098d7d04b61fa48f8899112e6383446292052a6a36d2422c79f14aa00dc01a8a43108a29b452d801b197529b66668a5b84b61e3c7e94a438da6595c37a80372c9219940fc80351b46290c5e687090a0624dc58b888122e20eec422994d337665ba52ad657006e592401a8c1517d2317c61d86d109161e3c3f4963e948f28248bb8028943f64248aa4a1d996626c63cc85b8806f00dc68886f5006e00d468c8cdb0d9f13845574037943e595c50e84ed044226c401b80351b2e31dc72391f11322) (q (ReplayFast.packedGroup 6 0x379441f8e3a8463006c4688dcc83fb006c41f8b5a83eb0e548f041d3965a045c6dd41cb876623ca0d4d6590d55054e8b59668825713bc24d92c50bea0f6c9ed952122d104965938d892162305a081c815107900ee264936e806f2d4c1d38d10806b314c6279167188d009656683a71711006eb2b8103006e009401d9533006a03f415380b7003641f45d0995b1ac902de28483ad0f9e5d7a01ac035006e00eca99801b016e336c6d184e50dea187c60a8a3d155e24dcbff8d96816f00dc012803b0036250401a953320fa02dc01a8037007654cc08183bb182a336c5cf86f5147a267c52895bb126e06246cb87e3110245c4ca6882d14660c8c76b40b7934a006e01b803b2a66009400d9223016d006e0958bcf17aa2db45e2982f00362f24be98bb6816f00dc148803a806f049408180372566105201bc0370976049405b8a0502a61c3449b893522d6074c08181a911fe45840e541a9816e28141d984eb164e0a84ae091e102260f9456b415382a600dc25d81250e064584c464153820600dc09284bb02a602dc50286f120fa1c2c49b81cb03522e8a0e5c3b309d6478460a41a9824a02dc50286f1006e12ec83e870b126e220449a916b0206142460b8d9106c2566c68e84b7065a3d343e788310bfe36220a9c0b7140a0ecc2758abf164e1ae43868b1b126e23cc8f085be824b00dc4b881f5134a1b4401a810319b61bd451e995b126a24ec6b2916b10de3474645895b010e054c6c74037824a538c4c88037024a06a4a71931503a607448b087b118a106a60e594e2824b049401b81a903fa18ac9118e3c83fb088491186f50206346471e81172b361c3422a8501126a3334611916b1a3906a69118b5c832f0edc24e812faa6e546a092d223024900de01b94e303fa06a40958103155a0c141d984ed07d2142438192d7243223cc95894d1030a5124a1b84190c9620dc81b86c904623e041fb907304f604bc95a9290806f07f401b81970c4628120fec1a922c200dc5ea86d10dea55944bb891b03f9188e01b812a8353040c0d498f30c46065c4f78a050de21c2c49b8881177a13ac1d9888b109e47844238bc08c47040c01b84eb076663cca7198cf126e072c311888123c2211c71646239322317a0d4c3e9020614240d489070c6613aca7183b30de221cc311870b126e22048f094bf0d72035c5d783ad2a361f3c196463383522ef2318d83b051a27020d4c5090352040a2ffc49f31223a44bdb83ad860a13acc5491f4865b0c141d98d44835300dca7181cb03521f2c4c883e91c7a317c08b86d30d6e58b41968e47126e384c4408632839726445ae41a9860a0ecca7183e924f65124c4094d13076264435c8dce8207040c0fc81a9039617fc58b81d32a6641f428183ac8bff488c08181d303960a46a998c5f14ae38f20e5c1cb162e040c0fc81a91b461b44ca28b248397488c6ac8b5d0a06566c71e41259a32317c5268b5c8207040c5ca8125020606a45d0956512da45ac5b9412597aa040e0818025016e281437881252c9245840e58b1715aa0a4493c8d58839759248b08e230a12072cca29219004a02dc50291612c921bc40128b4715f22d4c32889151416081466e8b24839745840e586311c59072e0128b5c824b040c09281cb162e009405b85fe839704943688103039635bc0818025016e281437881cb129a398a0e5c02515ca009405b8a050de200945a6894d250904966ac80251a95040e01b871b0a062f543688971020604940cb8b6d2a6662dc0e5969892e300dc4a0c03517410496092871b806e2e52092c037178a4a14bf58bd4820700dc0818bcf024a140c38d42a1964e0a8458d48ff94e63642311c9910c45222e4c88ace90e7241c55c8b6f27162daa427c99116dd1f763ee8a2c82a718ac08b8152908b1df4233474da2d646345e2473580de07ba238c4711b311cc6989946904691c26ab5956100510ebe26e83ae8c83093c5e4454f96ca153c5904599976231122a7c191032a30b22a1ce8f2ecd137e9bd8579088b01e40b543af8fda1ee4a9e422b83be4e9201dc02503a6065c5e780250076074c5d0802503a604ae4c88bd4824b26445e34103972226445cb40f78432087404b8626804b04ac01b8025060a0ed409282210e06595c275898724e24acc28387350e124ac407b822b0e0208f4c2096c1153a1f3441881270d56040cab580f528bd0d866b386b91b3908ae6b286b91b3503de01b80252cae049438484eb02560ed435b80f71c8e38841d78e3081ef04ac26f8037004a595c95981250e6a1c242758305076a4ac493889870dea1b4ca2f80d701ea03a411580f71102222449b89790e16633c8e5854f1c4d03de2838701047a55ac8c288312d81009607b8b170a0604ac09280b1006e00941e085090e12474422283610dea1b4c1229699111a187c44096e102e911164398d88804b03dc58b85030dea04ac3698025072a57247d78b8e87df481425643adab920d860918d8e804b03dc58b8361004a140c37a8125016200dc1f78d8701fa19040b78113048a45ac5468da286c3140c09586d303f2633c2cc95c9126e2504091888111d2363c55e8de681ef04ac09280b1006e0eb407b83c109d6261c28487090a5611b41b086f509be38f46de8e190fd20f4c53f967b29ee0d8a1b0d285109e22348ee8e2c81ef0eb4092812b0d6e) (ReplayFast.packedGroup 6 0x35dc6b58d6d11ba334a1a0c2310dca055434892ef0dca13cc11b915f0dfe024c1a081852a8e1b2493a926c868313cc049850f0dfe095400c922922be0c14372834124be1124331959087f716f41ff43f1b23e415464c43c9899251621adc3a520c50d0612a915f277603b400c8a4686470c8c41f8230864f20140ed869886470c8ccf58204864708c4372815506b60d0419383f10362252c914851d2b06131c26483fb079e1cc4191848709760e9c1e49867196112ee68084698db63fca1f8c32706820d6c11887f702aa121c23484bb074e1fa453e83f1200512ee4fb8d1088d31fa424386e509e64584049823707a2062454a9865299a230436d916b2e723852193c34106b608c40aa84690362252c914851d2b0633d426384c907f60f3c6518323074a096c1938ddc88d31fa427086ff0dca1a446f58a95293a0ffc0c4897312ea16ec4b48237118a22c436480d709e633d44f58ca32cde0a34250983f0cc50c8e28e84c92b06252c2859863064620c465c43ff8df227221a0cdf906b608c437281550d220d041ff81b112961474ac184c709920fec1e787311a3233341d3986687ff1fdc8608e4687e312841e743418dfe142c37284f3060a09548af91612452024c92f8019052a078c33186c9286e47b49368a2d068260421adc23106b62cec5ae83f1160d0fee37f86e50e2a142c14684a122f2118c387821f020220c450c839287e313f437c84d502aa121c3f483fb07e22be4cc19a0b04b646fc4708b53115e46cc9fc958287f71b9428e823707fe2d4a1f8c4c9098e13f4250953707e20e54b4b43f18a160a34250846108c607344189049048d0d6e11886ff02aa142c372869109e60c1412a915f22c248a49dd8093046e497c00b8019052a0624331944d0b8e50dc38f983b23da49b451695fb04f60d04036905515f62a5457b42318036367c00d823106b659243fb83eb02aa13b48ec83fb311e0fc422a85bf0dd612ec9d5818908d20e9412d90630a5257722dfc01b07d61fdc3e3985b1b2a41fa25dc01b165e23445a8423187e208c41ad43fb80360fc40aa835b09da47642839649060a458496b92710766534423684d107a20614118832d07d613843e68837286e1b24365882b12e623141fd8259069e28ac9488019256a5eea118c01b2c9208c472243f182aa0d6c1fb801b09da23cc8ec9385311e127c28396490d220fac3fb83f10dd6618c9d5818903424e8c5779521312220c441987dd00da0f8c234c01b08d10fc600d84552f8e1f1c886907f04b60fc4234ca95197d115600d8d1687ef006c72643e789c2130c28a43c9874e1ee406f83292a590d6e1f682a100361354c2c415582aa0d6c1e495751a450f261ad883f07920f9c1fb841589b60f921fbc35b2aea05546ba43e786b60554aba8da287930d6caba815516490e469578a6c86b7006c0aa835b07ce2c540a6c01b02990d6e00d839106b65924721435b80360d6c1c881550792053400d949716a10f2600d8d730036136c1f28b22872305541c8841502aa11541fb846909da23cc1e4831727d20f6c792955115062eea1fbc66507ee13c40d783db277e126ca97872f279a5542234c01b19e62ce46b9839b06061f9c6ed445582aa0d8422a846909e206bc1ed93bf09364f6c9f48bfb2aa209b45dd44698036336459184d707c9115600d8df6882b05541c8801b0cca14346cf84f3035e0f6c24d96d7135a5bfc23197092e06507a1fbc01b09f62c8c1d096b687230e4400d814d14222cba1c8c01b1422358a1adc1550036367c00d8c38862f006c6cf41fda96225cc46287ed13f225e4474887109c246fc200839504b22be41c88b3082ab115418b84fd0df20fdc37281fd09c210540d892292b064bbc23480d70c3e146446f88e522d621bc121835b02a910561fb86e5062e13f437c81fd09c210544cd4455862e1154914851120f5115618b83f70dca07f427e8b53082b121c2888a95237e0624b56893c87ef5dc418b4323ab0614740d8894b0202078c10b807110910c5e18b883f1a720c5c41f83f7022a10549148322882b0fdc08a831703fa0fa498087f7082a24f41e58f58882b37ac37284f3046e0ffe0c48a9487ef0c5c1b3c83f16750c5e00d81fd062e34dcb2486f91a9a1944a5886d7152a25b4489818927561bac6a38d40862f0fb400d81fd108259242848115082a0c5c1b386eb2756062454a8e42862f07f442081150a121054479849f062e0f2437591fb275606848bc810086cf006c1f481fd108259243fb84ed0fd2616c1fb87c712da25cc7b9916b12325ac4b8398130d96661cbd58dc0862f006c4798395093e140c37c83e903fa59243fb84ed0fd21384c2d83f70f8e25b44b9910d1ee645ac45988c512325ac4b8382470d96661c79481cd03120d9c1ff91af062e343a20ac5030df259248b083f712da25cc8b588b3118a2464c098247039a106447983950829106600d8dca882b006c90c96490fd2138424f8367043206241fe848b14da32fa1fbc01b23e252c436d8e1e87db006c5ac41fd9ab22d740fe84d5146e13f4b88916b11be0fb21f2c6f90bc10eb600d8d5483fb07f41b0c01b107e39320fec1fd167a34ec08a9161064724f41e5971c85230f4c23a954283fb0fa41488df903fa006cb248131107e38ac32583eb0fee1894b158f6a8543006c6fa42918036))) (q (ReplayFast.packedGroup 6 0x1fdc3d040efb0c61b9410984ad12d208dc04e80ef098e1c22085d9f11f2e264a050c84102aa281437286b9012300dc4208155140a1bf4372931f039602ac05a85ad1366168c2d4810b27de1f1c3fb8765132612b4a8c950504be012e41886ed13f500de0aa8a051082024434c804b0dfa1b9498f81cb0142095408c81310a1e0a24980803705465074ae9931933890a8e3fb87a108da146c46f916b054617fc28d42a38fd21facb9c8e328513055450280910d321fdc81f425582aa2814420809104a902860aa8a051082012c04886fd0dca1a643fb931f03964af405081190cd204c40c4850f05125074ae9931933923b4a144d2bd0fee2d4c769914f0b262d7433a8b24845f079ccf88811051102863e383228123210402581cb3102055450286fd13664b844b486e50262143c98f810b0fee1f1c04880a103ca079c10791ff15461974350883d2be21f3445a8793143e63fc31983e30c550246420804b039662040aa8a050dfa26cc97089690dca4c7c08587f7045e02440f2820f23fe24b412f40919082012c0e5988102aa281437e89b325c21b94b5884d3098e4c7c08587f70262160408981f9043a11b412e84ad0546024427e95c511be23848b59171006e5ce412286b3146a5adcb1c4037806e1fac3f38da281230a943e3863305c23a0c7ec8f0101224132151c84112d206243fb81cb0f8e112498082a32099097628799f110222a9a117c8410396055450286fd13661b9498f810b0da5020637d8d608097055450288410096618c311803b03ca087437e89b30d321b9498f81cb045e1e7c4ec82dd05de0204cd287f7257a438449e8b3107923f0c859843922ad08be0aa8a051082012cc3186230076079410e86fd13661a643fb866903121b9408c931f0396088411784ad06826694a1683cb010240fc12e83c98a1e1b9441886a3072649cc1e443418fee4af459d8aff06820e5435b4341a1c224f414782f925fe14ca117c155140a210402598630c4600ec0f2821d0dfa26cc34c87f70dca072c286881113b21ab41e7851f246a4ce2025c84102aa2814372931f0c9221043728155140a4c7c37e804b0396042c3fb80a103ce08bc2369269041e12b411b82ef098a13241c4893d0dd60d0425d9262845f0554502804b0142079c0f288410dfa1b9498f810b0b42072c10f81ad2ad608bca2c84c5099203542e2935913f61e541e797bb15e23974375422f845e49cc06586f5158d028642086e502aa281498f85a103961bf43e3821d0d521ab4363865d106220d440880a1095a5164cb187928a673b4c8a785932249147e3988f8f0da1012e420804b02aa281412ac6e50d7102860aa8a050dfa072c10b81ad045e0952025c84102aa281437e86e5263e028408587f7009625a410787a0854737e4102917332cd097e12f851e821706c432b964b0a66166c353404b82aa28140e588410dca4c7c050804b03ce1fdc085850f1bae0a8c10f84ad2ade20c481f973b0f8e3e6c8a68f8720e91b4e3fb87c7257a0c8ec7f915285471b940aa8a05263e072c0d6822f24e62b1a085c7f702aa28140e588410dca4c7c37e80a10096079c0f283cb0f42083c25682372cb60be426282a31079012e97f804b0b6a49cc34f8aa2814321040aa8a050dca188c98f81cb042e08740d681b10216516426284c9064612b437880a12ade00a40cc86c701a90c8e40883232b2a4f92085c155140a210410b81b1035a1bf431181cb045e042c06586d32f0e1bd628786f1927a0f2ccd286eb8fee1f1c95e98ff21d11b4e42086e5042e06c43fb821d03961284286844b0e620f3c1c486d1927a3a1c31590e084bf1f8c12f92c922a11ae6324931e8d6f308c4c58b248d3306c4b8c95832c9626dc334d863042e219c077956a80771bac0808029007608e2319ce832006051478045e1906a2044c2543eb8be250fa196cf53065a44fc2c8911e865b1654c9241479d4242f40a38f0c84ab64c408580cb2f0d072e0fe92d702aa28142798255060a141c8ec81cb30825344076956b065a0666380819884ab07f496b916102aa28141f586e5263e09540f294cb0bc21922315c62b19861fa4644462b8fce1fac64645e182aa28140f28019002e5cd42b9809f2a0a04c42f046238342078410b43eb803607f4b2487f707d640fa2f0d383010116fe45f8aac83fb07f4182884102aa281437e86e504aa458498f84f302aa28140f280190a1e0c8cbc340a183ca006400b97350ae6541440880a1095907f642086e502aa281412a81e50032005c9dd9161263e07f419186490262027ca8299ab095a0b54cd244bb8976368c3f38d96897713543f587e91aa2522c71943418fee4c046988f4086472044b9a864883fb21040aa8a050dca13cc11b818904aa006400b931f2776458428e86492e6a5414408846d0646613c59284d5257a0d04470851509762d4c52d81fd161912ee51b8b18868346cc4fc8b3086472c7459e8b3714b62ca2118c4d51315055600d82312aea0c8cb24815509e247649f484a525660d043e3985b035e661c3488985042a01044ca969f0b7d0d063349466864708c4aba8840846308c441f83410976458419185e119b6263c2ffc8df22d65ce46c745e186462c9225dc3231ae90d061a082310dca19249774341868212ea2dfd155100a081225dc32314e21f1c81d4449963a) (q (ReplayFast.packedGroup 6 0x1d40ad81ee84bb60ec14683b1024a0972112d83b051a0ec4092822504bb0abc1f3835105d22702112ca9b30760ec409285ed051a02e4056814909e613ac18291b7234207040add2b50c8a21020a4c0b90b020494c1d83b10bda13cc2758305236e0a34152831306b210ac112815b05e60b9c0598351269e1d6c12e81491dee41cc7fc8fe5287a1da48c18284829316040a48eef1fea3f242ea91f682930bf40a48ef885fb2b945ae8b25168e2cec36e8ff284bb3f4c7fe90311df6505480e415b844a1284146983b076204942f684eb060a46dc54d854f04d605d426387cd0e664ad4396884900ea07bc420932102b502b613480ad0a9d0896146812530760ec411282af1381089614683b130760bdc13589c081730ec4092983b0a660494c1d83b10bda0bf41128a9b289613cc2758305236e0a341ac80b9068e58eccd182f7094220c441b884110921ff43828a2904b902e6092983b07620a341a8826b068a0ec40928351249e60ec17e8225060a2a6c05c817530760ec4092835104d60f1205cc50b0bba5aa405c45dda896647c4e596a5167d089617e8a9b307604941d885ed09e60c148db826906a20a349a787510eb61d64a25835905f2029402180a9054a0974112978d20e617cc81b4225803605e41128191164a35f43178d8685fb04941d8983b15360a34324815f05fa09a42a7c60906a10bf654d983b0c924f740af81290c8e04941d885ed09e613ac18291b7051a533c2a782f905fa09ac92785dd10921c140c1861d276a1fda30ecb8b30751776c4192fb0bba07140bf996c8bbb4f8c399454f876260ec299c777055e1e5a1e2c28d05ce27021a2c4a1138108961a28add044a2b7a1a2c345186a18a461f43458c5e189461b425d9dc63de47ba8f8114423e120adc7f70fc10496092850b09e60c1492f80f9076260ec54d873325b609acad987512c75049654d80c9307658841d8828d0c3a13ac27783450c460be417a998509420494094815b01ea103c12e879502521f34399872d109219840f487f72b4e20dc33e425d898e1e5c3aa83c52cb209721e2d44b108220c441b88492c8a060c36486e1338a28a47c1412580360c4c54d983b0c3a13ac277834b068a0ec4146862305f20bd41e284a102f211b43c684d301ae14cc09286df14c104961528313024a22144418881120621f442988e10a2e12f47168da316ba1b7454781912fde38f4bb485bd0c4a4ffc2ee453398be30543f48c470db651f4baa43c59862210496f8049009a12843119621051a0f1421586ff0f9a1ccc39685330dc25b42299c54f26021fdc2998f8d1f3a39a47c58f9f0e8e18ce3b9959c878b006c96f8049009a12840bc86230f2a512c3248d7503220f146ea46238192055cc1342258c5e18845704125844a049230ec3b130762a6c14683050c3a04a468d461d81925d8cc1992df304e277c1348609a69e1d4417c45ed860a61548bf45998dca464c01b453d877e4a62299c1c526021fdc7ca41a9902206a2297c52f2ad5147e406974c8483187412044bb8dfa26ca237c6d90326112637c81d129be56ac40c967687f705d40b683b92c350f9e3a8934e879313649c0972a81bf0f245eb80df17c10f2606d80dd18cd0d0626c9742864713149fb43178036332218ac395139a0c7c1908f0485c31b94b274289873222b212ad4570af24decc4e8216806b00d462b8d9b0512392a01ac0350142006c18b825505c20a2419142e1803613f424384d718ba30843f4919107a60f9c18a88ca84ab006c18b8255018e0a241704255862e095424380c70512006c37c84fd04ea135c189929f2c8651e446f8e2b039a45acb3a81132496332c41483a330cd0c8e2378dcc85c3093c72242558036121c06382891aae25bc71d40c78036316a050c035018e02841448487049e391c27e86ff0ffa190cb218e2c8143317c37f80a0847703ac2f640a189fa031c3f484870142040462987f7237e44141d184a117d1028627e87e906261ff430f86430c8a313c62387c7014215943dc85bd2b1e466406b9137072a137a0ecc079276d031e6d18c1500361bfc26b813709fa1be40ee994322d659cc12181d91b0e190c3fe87f71b2e1f9c1ff96b7206e031c1cc86090c7102862348c34806b028401a8e4b090e095462b4035803600d47268035014208ec62f42a3924a2a4c709423b890e135468c86ff09fa093c72387fd0c8a38f470995e70aca08ec6ac4035806a0282144c48704a900d6243803504ab472c4bc88e9253d00d600d803518b504066299093184500d626a8255006a190c6238c4f07f6314a01acbfd0fd2135462986d70ca257d41ff896d12e616ec48c866d0a7a040401a42559f42187c3218645188e313c61d86db0b7a1bfc37c856523e257344b687ff100a482c61186150a1a46ea11dd027076a2ec2085d8b901dd040637198e28143368c6cd801b0142367a077c4fd0dbe136494f94790476237a050ccdb0dfe03bc3fe80a10c8a348c6c78d7d076a1662077cd970fee66c2050c6f90ffa187c32186451b1e361c6be85bd250a048ca3040918c8a4bba01dc0af26cd00de048803710820554502803b0dca195cac199b328422d2a01dc155140a2104372931f006e042c04880a130c603bca8c825524ca1e7c86388ef013a040401d802912d2516409880cf041a13149bb838a84ab) (ReplayFast.packedGroup 6 0x2eda308c6f909fa0c9c34881f90142040426c86111c1228446da849b1c265274c5c951d12da12440c4916b195652ac121461183f20c9c080869101421bfc37c8645016226cc97786cb10ea184433681cd042e08740c4849b2a3a373a336c4d909fa51e4121846d111a495410f46119b863884723849b3286087408d8d1103c6077c2e6ccff04ad0c9e11082a38eb20406bb8810117aa317caba82250546391c3fb87eb0dfe391c37292ef2a2619147168e131c5e14fc89242a398be55d411286e50ce2308c97781db100a24ac71e86450546233a080d7710d220c9c5b68035020211b42488be9015e17348c38c528b9b02bcafa89731232257453641018d2200d426d86f909fa040424d83db0b9a314c32895f507fe45f44b687ff22d6247c2868465039a091c34b8611189d173634881b733d2087c61d8c4f26f65f62080c691006a1be4611810103b6201437081b725de19143218c4f1876311c54986db0b7a2484cab88d70fc6577a193d7710df21f3c11284870fba1734338832718451736a6b84db044a121c3f087c70fd21b9427e87f7101619448df8a950dae57d484983ff22fa06244b98c230ffe25a411b891910a6268c26384c50cda209423284a1262620a46808c6b0b9a0afc83f4829874632c42de8cba90171fa424384fd1c423444cb38fdd2332443461183a3094233023f0c6e52ae51f76372957302f11f3eaba842d02f11d663ac964d07ed1d663ac86e50f9e08dc0c4948c8f9f134cb7947b18dfe544a3acc49332820fb68b588df07d91d1e112819518a50fb6b6d8c5e86cf0fb441f8b3b09fa0d9c566874707d200dc572981716b90d9e3a38b5d06ce2d5c0e887b1167612143ac436787da1f3c1b341c78cae197c0e347cf87da2d743a384850f9e2cc44ea8b531022176c0e687588f9f1d1c2428b5d039e1d663f486ea8e8f08941f68759159a55d43a38ae48eb31d643f183ed107e2cec24987cf16ba1bae26d96db28f21bac47047cf892613f41f681cd039e07445988b571022176c5ae98b916a51d1e3a38b5c8eb31d643d88b3a8eb32d7427e822507da136c3a38ae52aea2b3424996f331721d645ab47b1907e0fb23acc9bd16a51d1e36f84e707da20fc59d8ff3044a1d641ca87b1111a2384cbe929f166211b4248849307b62be4566955716ae1be4267893d0e8e66e40db8b528f631d641ca83ed0dbe20fc59d8ff3044a139c44091712a9e20b4a4c832116a62c1c34a901916ae11b4b7986f901dd1d661f686df107e2cec7f984fd09ce265cb5b851916a6237c470869522d622045ab96752de61d2e37c88588e8f60bc11283ed107e2ceca8e84fd31720624236849108f62be4cdc8b308e47671c752471b9d4a43342c690dc8e1b6384bcf470b89b26602382c4fd2de11c0e0ab87228a4f5ddcb539342876f659c68943b3876e0eb41d987030e0a11540a682250a52149c8f247098312296a382c3b7062d115e51884571d211c0e38283ac8a4f14a41d9870326265174a3493ef0e0a149cc478709062e1154063822501b61c2c0cd826b105218da385cee71dca0b34727470987661c0c9f7945d2a7e0c5c73f9011059a410a382c3bb07d91c0e1dd86d2876f0edc41f83ac8deb1c74be246f197fa525462346eb8d6653621d7d47d104d06be36b83ae831b0f6caa881af2c6213c40c646b78d6e14ca369c14d07d91ade24982a0861f27d4187802884df09bc493445b89de1344997845b01ea1ada368c0c70bba106415089b9062d08569cc82148d73044ca78468189de1a0235bc4c727a5061e10881868d33136ca7f4675875a4a1417e46698b56011c2af463b8b2218ea330c50d0e6654e2325c1f9044260a213ac4d92de5006e00d827482f3006c0bc464780362ac231ec01b309118ee00d95ec8c73006c6ca46378036616a31ac01b259518c600d920c8c47006c31b461d80362aaa304c01b0c7917fe00d863a8be7006c6d945dd803639222a7c01b1ba514ce00d8bd2878b006c66243a1803632fa1a3c01b17cd0d1600d863485fb006c71c4285803638a2135c01b1c85097600d8d7a844b006c6cf883f04d6089412e8d7484d7006c6ba8d9f182a13641358d97050a2e8424996f32b8a366c47086951b450a161358d971aea30541128035240a0a146d1426b9aea305411284fd1b460a1460a8d7531725474bcb846d03122e84aff803484bb006c6cf86ff09fa368c372947719b609ac6cb98b92bea5adc236847b12da0e541cc92d51aca45ac691825d099d09ae00d8d9f0dca51dc6d182fd1aca0d145d0849304d65b6a1a2d58303621ff44d18165042d0bf600d8d9f0dca51dc6d184db32fa09ae47091712a26600a112cd75164a368c11284930bfe5b6a112cd751b46136c59284fd174200dc60a86df2e62336c1358c8b050a089469183a107ca5adc6cd92051b2d0a1600d8d7509fa367c6b28ab710ea11ec4708d9b31721a546cb426b89fa1244c5c80ef04bb1bec6c7422589420ec405686312a6e23aa0a4d7670ab504963ee926c817312d44f289e31ef502b6152828d30760ec409280b90b020524112825d015a0d4417c934f0eb216a40add03f1fa2406c3a58f82815b0ec405c825d2342089454d983b02920a3409280ad0bda13ac263826b1382056c424880b0e65056eb10845302b6536ca67864b0dfa1c4c947873282b7)))) (q (q (ReplayFast.packedGroup 6 0x1540db801b0dc20584977427180aa09c40db83bf07820fba138c055036e006c37081b1036a0c1c1df83b5072a087413880352642195c0f281e70c86191414d879f0d0a415411d8225199a13f4830427180aa06dc1df83b50782006c37092ef0c8a05843cf8dd5044a328c69c8de52542122c0918f5c80ab14bc02a8091072d015618383970a5e133c07a800d001e27f41df83b5078204d40b6864304e20154bf891c90d0e1f646d04055842e087c02a85370d1217dc8f385c48bef079c25645c59d1e00d42a0c44f189514de32b86771d1e1e7c2298d0284e3003410b821f002213bc138849b03ee1bf432b924126e60d52297c6e1072d133e1cb86ff2a26668418383bf0ffa1e7c0b081672a26085c4fe83c10d8e060c32c8657336a515c01481e300f614bc27784ce8a5f0c1c10b81830ffa059c0b086c7336a00a40f1821f077e0f0425644cf843e11b4c6084cf06aa631433e991f319632a464c8c9114de2f7a267c33312f64f44c8f93d73196410465488051921130e01a930088df1b049d04437a81e4c7a20fc6e32f46544a183c39702d20c1c9774417853e5b1219bc9cb04750c1e1df80b102d2058c0ae83970dfe1ff419b80a307821b0437199b5082e0c1c3cf80350fee4c046ea92a1229d105e35f86cf2ad62a04360940f0a5e20f21cbc3c110810c1e9cc94070146025c99a83bf02d258c41e083070936061c35f92ef0da10c1e11d80a3012e4cd41df80b10e72058c0b484ef083e17dc92789ca850b0f040904275860e03a406a85c5335108f604b80a302ca057ca089398824330c41518c56823b314c3f38c5e81c3177428487012b72038424b881114f6293a070c5092b720c5c24a8701018e525c13583f70fce08ec36d861d09d207e46118501039e09d429482850a5a08f431b84550f8e209c27280e112da25d44bc87ff100620048b589ff0f960bf42de86fb1226091c32786530226048408e83972406677a1cbc50107120c0446d87a7086e15047d890b921364c9497142858a1256e418b84e9075a559c140828501f2661c0d3841708263ecca38966304ed0a1631b84550f8e0e5c8444275862e1424aa98e35075a559c31b87c716cd093e063949704d6074434881f90a1256e418b8495049e18dc3e38fc12206125c0f8424f818e5ba471a83ad092e2454611423b8c6208ec0bc824f06ce124c716846f2db5093e14282750c8a093a13ac28504ea3e84710424f850a093c13a8e21047605e470c84930cae1bfc2618017001a60ac0d487ff1b72133c0e78faa899f13e40068657050a1b8411d8179039a1becb3b90e503120894cac99070d0d130e142824f04ea388411d86e10dfe0f7ca6193951022195c0f69325245a51ec343871f0ab90f7e37086ff271a490ccf88727101a51ec0f685da84eb08ec0bc84fd0926130a127ce25047605e413a87588477133c71683df1bba36e427c8285049e0894aba823b08f662e471044cf849e089424d83df099e377454b8e250076186c8c38491015e32c2267c367099e38946ee85370c370a1412782252aea311c0fc84fd0df2042c7164537850a093c1129575188e136423d84911b7232c427e8e2d0dbe5cc41f28d01015a350a267c285049e0894aba8ddd152e36e411d84f908f63884261d8b91c5911be46f916b2e723862193c3270069093e1f4824e87bf20fc142424f8c62089414284d5049e0f7c62386e529ae340424382a31c4a13f498f86451c3237fc37d9479039a11bc6dc95810e62255c658446fadda121c71687e90985093e14285110b32093c62343df844a093e27e98171c5908ee6dc8c471c32377426c847b2ff2237c8b5823b2e720d9a11dc47b050a1b8426c8e1904765fe46ff88df0c8a4c7c8b596691c4908ee23d84d92ff2237c470891f1c5a0a1437086df1bc61a543278e25100a1bdca4d40a18dbe237c47e88e0807700ec27e83270a22031c13583f71422093cc5c96b72a3a1064112846d0d6e12440c48317027666e41d6839908a900ee26781f9064e040432086d914221a44050846f0b021be401d83df0c8614dca4c8d591b9e08ec24d83db199a38f4a9084910aca15e480443df8076133c0fc83270202190450884d90d22028423786f909fa186ca4e98b92a3a25b4236818922d60f7a30dc5811ab2373c716813b093614fc3cf8ccd32320ffe3c7901c80771be423784cf064e1a4405081f902021904508865100761b6426c86ff09fa186ca4e83ff3172547429b85bb08da062438999b1128a086230dc4d90b02373c716849b0a7e186cc8c8d19200e13bc248866f04ce333201dc6d909b213f43218537293238f4b4096110a32333401d91ee8a6f136427e896d12ee25e48b5885711d259ccc8e8519022614da320c4cf03f20c9c08084d90d2202841f486f909fa391c36f80ef033a21d423684912312370c66087e307b604eca628d4f1a2221dc71844cf864e1f7426c96f3064e1f7434b818909b21be427e8511179219045088225175a2f54a4e98b92d6e25b42368491072a45ac5c084cf337218468288b9488df0c9c308846f0fbb1d645b6446f864e13f4308846f09b21a5c3ee96f317911f7626c86450df213f436c819317aa5274c5c96b712da25dc248839522d6215c5c09673323a02cc4ed469789b252345e486d90452220c48c8a6d17a911be61d8e0908de) (q (ReplayFast.packedGroup 6 0x66e30f817d067e502411d4059800e187c37f817d00aa0efc1da83c120425b8c9b2805917561fcc811819b1cea058c0ae939d1de60f747998fe104ca0ab415b8fcd0b9a401a132c73f02fa0ffca6b83bf07820e54189813713323f3419f81c1a81209920cdc61f00b21e340be80830b7101660be83bf076a07040cd8e7500b232aa0cdc3b52dc6187c09b816302ba4e741ee8f331fc2066ca0495d9202e082e3068634838316542c48e75271e405a003c17d000e406a02cc2c5059a0ae47e6900706763f82003c17d077e0ed402c96e30382082c2c08007255a40c2105c3b52dc60efc105879d2061082e00385930b0a39e49c79024800f0ed4b7183bf062604dc1058ef7050a00e47f283dd2c1e23c447a886510c6039400380c51e6e057473c82b9011d0f762e4934f1395082e189813702c60cf40ac8e7920e63cdc1628c1e8383190c11d80590c8619141da96e302d20efc0b381c104160f7465582c5059a0ae42108eeb1dda3bc419dc32f0676112ca7544218c8a173c69f8a551c050f761da96e3077e1e740b0816702d2394472a819b0bb239fc19f9601319632aa105c5931cf507063ce903880b30efc1da8137206a05a40b381610c8619147408eff1e7e01642c9879f2089016602c831303361764825833f1fae4aec15582c51fda1e6c822419b9a7a048c6fd417d8dfe544c0e087fd28760f7402a94d7038a13bc34192c302fa108423683b52e46007c09a83bf00a21c54972871d053e5b8cbb986cb03120ffc1e08395099e12cc19899f10e3205b43ff8083033637e428d88e310fa082a1eec1c107fe535c02a83bf076a0f042e283dd0f621bfc9d684b52fe2011c38a87fd25ca02e42ad96c50e3a026c14f45f78d7e50021eec5f709de17140b181c108de0574cda87b10c361094211924f07ba5e3a30dc04725ed17de2e281c1008e01541df83c10f6212cc2fb92f706a917de7d0943a8b8b0f040e083ff004e0ed41df80550bee3e843d884b3287617141aa816d2bde651a2fbc4b5004d173619784ce8b8b03f407a833d328e0d522b8c4932c2d14de249849519450f7e286872d2c0e2ad21aac4ef1a5d07063218645249e059c0b483ff29ae01541ef98ad00a249dca3786790aba1b8438f871124820d5427786c90382007c2e343df8c8619140b3816907fe535c02a83bf076a0f041ef855d0ebe5b8c2ad86e112f6493c38885370ae265640f84571804e09c48cd45378cf24c24920919687bf003402889d7264a009c22983df195e12d21efc3df272914be80790090c8e3cc2267c4b304ae12d2241cb99261e2e6a1ffc0550f6205e2183c50d1a690a164ac939d02d909c6262973e8173071405c426599362f848e18cac847f08fc26c8821198d08fe5f28beb09b620820cdc19b047e0994bf48de884cb521c3f3952709ce257c4b29145185230bc48b8264847f12dca4385031a65066e27e84db0a2a238444082d7024101561cb823f0c8a535c02a8307076a0f041ca819b181234e46a784d909fa1b64138419b847e015418383bf0782066c14283ff1be237ac65189151b5a126c10f811b043a05ec0f185cc87ff0e5ca6b83c103360a1411f8307072a13f437f812109b2191438a86cb04e10a162778397047e191402a8307077e0ed437e931f280e544c35f828503ca103c0b695ef19fe0ffc10f848309a2545c9e89251267616c4352883c890713bc41a86a70ae214bc1aa86af32650ffe10783ff0d4e15c424184cb099e14bea1d82731361133e27783550d5e109a241c4ef2d2a20f41aa96e3269d0ffe41a86a52d2a16dc3409344850b4c7c35f94070dfa13bc10b91d50d5210dc0d98573106a54520cdc23f072e1914a6b83bf07820a14256819b006a0a6e0f38811086d066e1e08055047e0e5ca6b83bf050a12b423682250c8a0e546f58c310a0637e40cd91cb2a022a54977896d09820f446f886bd102222cc49c4285872e08fc32294d700aa0c1c1da821f043a05ecc4e81c9081e581211fc055060e0efc1da83c1072e08fc11d82851baa37ac651853f0f3e4a8488f94310ab649dc2ac98cb001a5d9c10f871d089e588a142c05505360a141f7c03b1c7d0a161428055076a0c1c1cb823f04760e54241428585360e5ca6b828485370a6c1cb94d700aa0c1c1df83b5072a1bf4a89823b195e0fbc2678c3b17d214fc3cf83fe899f1bf4a89823b07de120e27e84d90a32238444085390312087c10b846d039a51e437d96b71c790fbe27e8e091982353c6298a63338a136436e94190a322a5c4708e471b8645c441682810bb23f8214dc055077e0ed411284d509fa0a6c6608d4f0906579c718429b877e0ed41ca83c1060e01541cb94d7006a133ca0c85630dfa544c11d8225053613f42978537065a156c93b9767043e079c23683ef237e35c466645378daa13f411284d50c3e14dc236851511be238490588812ffa302462786fb02462a9229bc21f043a05ec0e4804f039a41545f48cbb0df619b2297c3bf0f3d133e01a86fd2a261e7c112829b323e156c93b97670bee087a1f7cc5f1812308cc378c52853738246558d71187509c628c88df11c245ac4408228847f190c07e8a69083e05b4af79506845313f4c8e822901ae062411f816c80ab01540db801b03620efc1da83c104e200d414d8d391bca048c37f8bab1baa1e7c9508f6c8537) (ReplayFast.packedGroup 6 0x140c26e83032aae67c41e887cb06d502de1b380b7030e14cc09d822507ee472cc17896d04d645ac90297110bb902de09d8225075a0fdc8e587e912ee5c3442b8455108e553c11d80d7016d063636d823a827706440a6836707ee0e5c299818d018e1b7c54b85dd0df2065c15084fd09b60f6c1f4803b0cca03bc0ce849123120c5c3f1813b298a0eb422a87ef05f9065e1ed83f7072e065c27481870a6606341b080c6872f5dc4150849f030e14ca1a3d5c511be45ac8c682fc849f1bec17e41919082061e0c38225029a0d9c0708397018d0386110842d049e03820c3c50507ee0fa4246919d018e13b40c3852b0766006c1ac834706cd061e8ce80c7093a0c5c1d08191030d0e868ce80c709da14440cb8f550c621b6c8f88039807225b21cbc14d06ce065c24b83db09d20fdc1b0d4c1111a19d21aac96110810d1e08a970a83230d9c0a682250322031c0ca826b0dd206249d58840830f0d9c0a6822509120a9479a814d044a1fa4270887910f645ac8d9917107fa0d548f883d10d662ab4b8b83ac8223025c0c340c5b1ce03140888ebe864b12a4afb431585fe4dac17a42158fd631520cbc83f01d504be3f489be81ef0704058870302e503ae075881107ee29ec1dd883101ee114424f852512fa0e341cb8129018e54cc39281790c6e08942ee955904d503de1dd850701d620c4b29812f032e0fdc53d853b0a5649c4264838b08be03dc2998361018d03de31c8225018e0c9407b826a832f065c53d8225062a0eec283846d0a561324198853b07ee03ac2458347239625cc48c881110620f14b29838b244a117c1d0894b0c4e085218aca7b0c7904be24e83bb025d03ae41f83f7062a03ac24f8a7b072f14cc1b0d19d04490d56112863908010c5641f80eb093a11b453d80c7044a14b4a998e110fd2138431c84550c6e1f1c11d929720fe1b6c4ba87f72a7a22c4cb584c12a8103ae1dd850b0a7603ac41f80c681d70d8418a83bb01d6554c26494910226142c2638465039a134c9388a6b14f620fc3f491cb12da25cc8b588c506aa12f419d4355848e1bbc936433b862e18e44c0431594f6089212dc3152fa903ae1dd850b0a7629ecaa984c709d6118c232828d070e56f419d80eb107e0d547a283170a6608942448fcb1ef6096c0c88bfc86ab280c748939902d50cee41f833a869b08ec63587b919990cee2859553098e118c1468317077629ec2859553098e118c1c384eb051a18dc3e3833b26c2287a19dd5bd0c6e0cec8619109057e41aa19dcfd1057649ba199d9991fa64ea47e543318a165372197c5d522024e4c30442c5858a433a184c76f26f90b363a78262858b45d40289958850b08940c8874684cb3c7c89b85d9222108fe277835113ba0d32105c00723b50706058864502e906fe3cc8cb30f3d066e02c8c4e82fb58043c187d10f5e180a088c5891d99039683990a330d23a5a062c595175101563968462800f001c1cb4039a2d619d2003c3bf00720f041da805529ae0ffc00387cb072a03146518493047e67c48eb40c58f3e1bfc5d58495018a37e43da8deb266e30c2062c059189e30244d38c5e80b313f426c851311be23848b588812e56353c9428e30807300e41e083bf00aa535c1ff817d000e1f2c1ca86ff00b2058c0628bab01ca328ca89823b0926272c11f86af33e206fa072c059018a026c0b1803907820ed41df805502fa066c19b8333067e4f442678416818b016401c83c1077e01541ff817d000e1f2c0728111092a0312088c0e5033601640ae816300720f041df805507fe05f409b8dd5091e04420cdc0590dfe00e41da83bf02fa001c3e58fdb28120cec3df83072d21044611d89cb06664f44267857b0a5e402a062c0c5096667c49bd99a281cb01640b1803907820efc02a83ff02fa32ac65180e50476124c4e5833327a215ec2678ab281cb00e41e083bf00aa0ffc0be94090666133c24980c5a016403c2c7900680b3001c3e583bf02fa00e437f80590b720cb4655405980aa0efc1da83c104ca066caae816d0a1a3cac41e403987820ed41df805507fe05f400387cb02d219143cf8039170a32aa01cc6ff04ca00e4c7c931680730cbc2678534800f05f41df83b5000e01640e08111041640f430f8055077e0ed41e08313026e5b8c95683df269e410c2e9819b050a3bec01c854511e2219407280c5059a3cea105d021203a5b8c95641c18b0207048108e9d203907062c085910b060704b71820b0f3a39f2105c92f271e40a20e0d0451d024994816411180b2001c81e83bf0dfe0ed430f8cab175605f409b96e3255a0c2479d833102c64e741ee8fe90382082c8144059800e016481e858f077e0444655861f0f1a163c0888355076a5b8c1ef934f047646c42e9833d1cfe0b147ea43df877e03f4142833a86ab0ed4b71817d077e058c9ce83dd195608ec19dc17d00aa0efc1e0940906660cfc26796c482230ed4b71878d0c3e1bfc0be8bab02220cc40b183dd0b5e07060be83ff29ae0efc1da83c1072a57640e0433182fa16e2184c15d0b71044630f83b52dc61e340be8055077e0f040cd828507ba0444166c15d04cb632c2e69760833701541df83c102c60cc419e84cf262d044630f83b526ca5b8c37f8bab0fe61e34a6b8055077e0f04142816d014e066cb6284b5096613bc1aa850d0222070c1ef83091141))) (q (ReplayFast.packedGroup 6 0x308c37d803911b2193c35481208073136c4bb81211056285408e87e32dea05e2017c02f1c7a00bc00d883f0e6e143cb8a94cf060a001c1c482a709de09d422d8331051e32ec6de8de508ee3d22017c7370a1e5c54a678305000e0a9c277827508b65aa416885ed01ae00bc01c85bd016e1edc1a78273249102de36f954f110a240c18685de80730a9c11d402f854e38b400d883f1bf213642878305000e1cdcb8a94cf07120a9c277827508b60cc414782d10bda035c68f888111c2373c66684772ff1006e01c8419003614cc0e78501108200bc23983d30a120fdc27080b711a60d8c18083ad0766607a05bc02f003614cc01c841907ee13843f480b7018e11cc1e988c112da0ff48f88355031902de00d802f0a6646741fb402f844a210400d853300721064240802f003614cc01c81cf083100be00d8533029a0d9c1fb802f0bba1424070810b016e031cbcb826b0dbe13a4adc80eb110245c407c812305ae553c8c4882d0a5211540c480d70fc61edc31b94f31f2103ae00d8533007203ac20c4123829a0d9c00385092b720c5c38080b7018e13a41fb8039083245c4af091e1231209cc1d69567102e57ec1408fe8816f05341b3801b016d03860a6836707ee006c29984e701c2031a075c88d01d5042e1fb801b0a66521c1359497018e1b7c01c84190a0213a4aa297490fc60624085888122e2553c41680d70f6e048c07c8177084e0644a79863683231424274972704e627ec82041778f6e035c01c84190a020f44b3f884b0636115207cc14d06ce0fdc36f9171105a2204aa7803908321404a6083d110960c6c07c8454824705341b383f70dbe45c441687b71102553c06b80390832140427484a31482530422a83d12f49042e274801b0a6600e420c887b1196257c104843f0882208c1e882b90846128c18b402f829a0fdc00d853300721064348880503e21404b1386f929de5fa458f88e7111a223c25c86b522e221f44918853105a082434d802f104503e6003901881d7093c943401b80360d9c07580f9094a12a42948525044a0c5c1fb87e90216072cb24988f08aa18e43fb835a82170fdc01c841901d603e4252822500360d9c06391cb12da45acbe182fc81f3006c1b380eb08da00e420c82a109f2053411284d5068d006e01c8419032e08941e9801b07ee03e406384e70246042c0bb850f0a020e2c18088d3300905de1d682fd032e08941fb80f9018e472c4b688c902ee1cac1504177832e089409180eb00721064254831708e21ffc40289ff0bb903e61fb80eb08da03e411284a7094a58c4a4b842d2aa20c5c150845504d618dc06b95f507460ca207cc12302160fdc01c841907d20f4c270801b01f209acb24989f0a3a58bcac182a108aa1314264863701ae13e41c58289075903e6075846d02ee03e40c84177833a0eb4075846d01f20a8401c841909fe0fdc36b817708a90676946884103230fdc3f686d709c200e420c83d307d203ac23684a92a6618e431b953c82470fdc075846d007210640918197044a0f4cbb882a10952064406395332c9214b411d826b08aa18e40d7419187ee065c11284e1007210641e9801b0246064417e86fb0a02143c380810b01d611b44189501239609ac4b6918522d6234c0e68247060260720cbc039083214041fb80eb08da129415098b901d6129415083e905fa1bec1fb846d03f209ac0779629018d06460758039083217740c884a502760a820c8c5dd0246042c075846d007210641128327054212a40c886b90ee1064601c8419044a0fdc3f484e107a60cec46088c92321048e01c8419075a03ac42084a9062e0a041fb84a5044a1fa4294810b05fa20dc41c81232dc64d943fa95fb21163d3c85b95ef057e09ec82c410b81d608cc08580eb00724e0ca7581910bba1c04303419183220a8401c813b0831064601c810b04fe1064ab385dd03b6065a085c03901d6064420c850104fe11b4151819d0ffe042c252822507a610f446591b322e2075a085c191007203ac15184190a020fdc23681f9054212b417e83e90df6270c08580c6854703ac119c4a91081075e1fb8039083208941e984e10fd2472c19d928d018d0676380851f288a480c287926d0d6221042928381094a61020c8c27f0bba06440cbc3f701d611b401c8419100a04ec22082a1119612948b88225239652c4063964904d5064601c81db083103ae0758840827711ec53782a281d704ec0758367003600e420c83b307760f0c18b81912ace61c42ee81b7122a09aa0c8c039083204ec1d980eb06ce0f0cbba831681d704ec42083b307ee04dc1ca80390832064422a84e5060604540a6843501d621fcb3080c68323210409d83b3007210641de831708fe00e420c831705020d6408a970e827704ec42041878a1e1ccc74f40f987ee00e420c80f9313e13cc119870904d504ee01c84190a1214ec1fb80c709ce04ec1b3820b23a208941e991cb0fd211d421d897303122314192833a8277142429d80c707ee1b7c27380390832474411283d323961fa44b9897712f2231442b953504b21404895954f11b6115406b830126c503ae11284e100721064b2481cb04d6075c22a40b781c214ca01cc8410276089405b83f7072e141400d853b018e03ac01c91ca816f04ec112839706ce061c29980b7018e23cc0aa81cb072a0ecc5028455022a) (q (ReplayFast.packedGroup 6 0x163c08c44178b1a0462208c58b023110062c4811887ff161c08c43fd8b0a04621fbc58302310fbe2ca811887bf1e3c08c43bf87620efa1eec643083d0156286805483531c040d443d1860a375a127d651049d0cbe2c7832e879b50fc3864033806618ea184c1f917dd03d607a853c80c7018c18443c7826e16621e2c7550cd10f0e380851e878303d48fe43bf8a1e1f4a1dec48f090a11e464043bb9732120c5bc43b5a6f6653c17e43b38bee5f7a1d6cc5705ae392a1d0c7552f290e7608c872324d61c6a1cbd16102f1070eaf7830103850e068c2865732e10dfe1e3800707990dae32b982b230a07842cb43638c8a17dc05889ab263a06b42b0954c86c31b8c1a899930c050d6e3d986c8822b045408b8c748113022408c43558bce5a6a1a7d2e5263d0a26371801a804b00945d94147828e0a24c86413daf2204f4bb68edc86770ea419d4347a0e63ab415e90bc86770e7c69c4331873a353a196d4cf07190ca610f802702f1060e08c86a723d6647a0bfc17f03060c9e10b8196864b1b1c351869f08d50c5e80a85c701a205aa186c007081e533c0b841bf837e0bf2180c01f003204d217ec32d0b72046216ac1190f3e0cb2168c1d11be10b3e1f78dea8573331c01d8ca2851737c425b97e884f7174c11d4275808a01cc9bd86fd04f613bc13380bb017a544ca038275005109ee2bd871d008a09ec173937b0dfa01cc932948122be0a2c38a82a705721c7439487fb04bd0a2e3608713281e66d40b8956b05150ae637086570bb6227434342a7a49e50c42f1969a85470bac3cf42a18aca0462149c6690ac203ec0ba428ba48e0a2a144c14b028a3c5a0a0c141092a124423f8ba4828315c4bc2413d828204f47294281ad5e2b0a046c08d023103162db80c5023109ce2d99001023109aec8f811884bb14fc08c424fa3f200da123d715025508ce605904e845f0374ba941fd8a025d0a08cc1191baa07ce41f801a82a3195c9b94119823234fc709851102a204647a381f283eb144c4708881216208ea0a8c1510232384c69f81f3934e380a0ebc51911be093436f985711c222048b5964d0e961c120cec493079105461ca81191a7e0e641ce8cfb1956006ca6b8c3b09b2046469f84fb1c2607d40f68267141a36d208cc01b03ae0c4c08c815103e6230c1d186431c26067411d8469044907ce70181d703e60c641b341f38036384c08c84fd03ae190c49f823a82a330ec70981190c3e006c0eb86df02a20d9c321823b1c061ee4adf80e32909054608c861f03ae0e9c06d8151022e380a08cc11903ae0c64701411986ce07cc11d801b0dfe04620f9c1d703fa0e8c65595931c261b6c0f9801b1c261b946c28ff3044907f627e81d72f6623848b8952d1c2507ceca18c3a83af33ec0f981d71876384c288801b026e16645db84932db6237c8b597391c05075e0f9813709fa07f450281d703eb384cc0b8d7c83af13f426c84ef03ae22348b588df0a3207d470941d7acd2075a0fec01b045e091c46f88e103fa08ca123c97f03ad08ce46f88e122d645c4b9c8e052bea3802117c23311c222048b8822f144646246c0422f845e08ceb768224845f006c46f88e103fb45ac34a97391c0907ce0f98cfb0036535c1b341f383e623841b38c3b09b2571467d802f232a00bc23680351aba124411792ec83e730ec26c801b110207cc5a18cfd005e35fc70297fd0df6382c0fe8bb9142a12144e98db528f231ec70741fd805e001c61d84d90a1e006c37f8511006a1ff490286570d9e4b1ca88965328f204a40af862729e907ce36f836719f600bc7f98d7c83db126480941d7870a36d20d7d667303659d20ced4d7292e1f3c0ce8db509b6506ccbe8cf914a637f20cec19d09fa1b946c294970f9e5934c5c8e07194e07ac28682930efd067624987ce832f62b40bc419188fa356a0c6c1850569056ea6b957503f9053637e85f729f1047645a80d482171574cc5855a81ef03dc227807b0e02042c0a6851f33c204720a6c70100f62d240c181ec823b0474227807b01ee1c0428f92670a1e042c99281ed003e5c540a6817302b6041c0bbd6a506cd056e00f84f10f9264c4362414d8a1e0474085844f00f607b4b8a8183003e48b4917932501ee1c0428f9343059e0a949339269116a0dfc936932f26461a9420880c5029a05d408785f902b5053628784d1233e13c436981190f8e043481d96a531fd047608580f70e02113c08e84b105aa113c284969d00f648bc0a6837f2b9d0476085844f095d042e07b870124d2113c03d827f039a11b4108811d0a3e4d0c93384a9094e042c352926d116a05360b9812faf260d9a091cb29166e2cf456d99d11639042e06285b70e02042c98f93210bee1b9435387ff024636946e88c2717a235a2091d1a309fa145ca3c88df0df623242208db0823b1c0413f8f8f2462484c5a484a9094e5dbc06285f70217153c12e8a990be503de90a926927aa16dc07b844f04fe07342368e0d1b6a201422088cf112636d4b348e0c81f3143ca9240f7a4d2113c2c080c505b607ca075c1c9042d0386bfe91e32529031e0978224816f01e492d94a48073191407b402f8e6e143c1539715299e0b443e69603005e317c153823b054e143c39b9715299e0b443e69603060a001c1c484ef04ea116c198801b107e00bc627807b00fe30c436d85bd0dfe) (ReplayFast.packedGroup 6 0x414b6384f3155a143c182964722fe0624b7387bd044a497c3f48bad10a22f12239c367176613f436f98172e6208945c484ef08e60e5416b814f1e9207b49ad447389fa136c00d97472d6e23845e481d70d2a28121a0c5e30cfd0b5e1b3967d1765052e26293568067052c019422f8eda182c27f41fd8cfa63220fac145096640340a28140829f2e041d48bb2828b04dc0fa813103fa07d40a28137072a14b42878305029e4ad411780c92892282403c99e2845f04dc23941fd83ea006c1e38145026e18fca1c822e83eb006c1e38145026e0e540a781f50c7e07f41cf41f5999e0d041ca852d073e0b5c18281f48683147c1a0801b078e051409b814f0a6601bcbb1863f199d14ce0a7851f073e006c1e38145026e0e5429984bb03f914ce0a7851f073e0d0400d83c7026e0e54747852f0a1e5eea28fc341026e01d4239d2db029d0d061cf814f00360f1c0a28137072a0d0431f943903fb143c0fe4341829e051409b847306824b6c5028079033d11ce296839f060a0e542c08cce868304dc1a080c9029d0d06b9a812c828b0514259900d028a05020c8c3bb0322323c2398c8283234c3c0c842d783e60e7c296814524060e54182850f24425de4cf141fd821a0c14bd6414f803607cc1e38145029e07f41178341192e2fa465d8ccd2f862234440917105ae0624b9095f50a3d0d061cf852d072a32745ee8c8f194a5f0c36f84e7111a45c441591e12ffe13bc29941fd829e006c0f983c7028a0ea46f28dad2f8622346188df922e222041cf852d00360e5436f84e705ae0624b90851f2ffa0894a0587b7105d053e00d81f3078e0514117857103fa0ea46f28c310476053c31280dd01060ac476f80771e1508be1ca863f0a5a0e7c0fe83a91bca30c46d6823b0a025f0cba1888d09a624048bf87b7045d07f60fe823b192e2fa465d84f9068105162c185350289160e0f9813723a615c479c456d8a5a0d444f8839e83fb32745ee8ca5191e326c27381fc8a6b04dc2b6801b03e60f1c96d80790b0614d42c2c79f0945160e2b681370b064b6c03c879f0189160e02097248adb006c0f983c7026e15b4af98395073e0c142c0c50f2ef115b62b681f30ae315c408b8de48ae30ea408b8cba8adb006c0f983c71caa052c09b83950a5a0e7c7b2856d1ebe04643cf8f6c8adb0c142f88ff12ec61314bdd456b88060104b8d45698a8a08622b3d0410acb221c81f454fa082403440d90388a8b6564c948f8882ab0554502453fa23a44cc1ff8eca8a7b0b7429e4511819a144229ec2e9296914ee76083f71d9114d602685f125bd14ce31583a9260114be1858305020d11ae2538402874b10240e441459cf6051477c439f826e6054235439b873633441d28c7c87370e6c1cf8c6a8a5b14b41d483a519e914b663583a7194514ae251805128d914961ef82a12051147e6f583a919811476253879e8a23179c2e34509abde1572283c46f0bf9141631f801a89ff13a421e44f18976006a276c6fd2d3513ae05a840289d34adc22a445ba56e116a272d37b291205ca270c69517f90e460c9839089bb652c0b644d79f7643d43499106899f22348b5901911be2972260c08d20bd091e2858246897b317c27e91c087230e44a4e449789ce13945fe447f89ae2082206caed190a2f6c0a78c86880707cc088429f8f8e1fdc1a6862b22a507d61c6883b2ef104460fa879f08fe07d400d8213022217dc52c847c847b1bfc00d41118036044437f823c822307d423f8047153e098408a81110036084c04b847102ca05a4543855d249e0d447c984790e3a1d7c363865b273211d406a829f318a4a6c01a8c62847b11fc0fa811526f6006c10893f50c92281400c86e30bc6067c11e95490d9108f60fa811508fe1924108937b140a067c81c85e30be2011ccc78a9f04c204442a98831140a125c24d8835047a4fcc20684032d2a024c7a58c7307be2f6443a8c70847b08f42779654892f5fc4256823d2cd60c1a23fc47f03ea1e7a23fc11503ea09c69bd84a2822b07d43cf801b0dfa08441098477022a011c2458261153e11c42f885e327ea663c03999af0d5a664c11e83612caa09c41bf84c91cc908f61e78f93253631aa08ac211003607d423f84770f3e1bf425180731cb252049c692350af6565438e97b5022a028c238815f02d208f466a8f4b113e09e424b44b1a536318208ac1f50f3e128c2bd923500e64e348e998d91e720f0c08a44a3890640e224ed01b083240ba08ac37f1e964a6c08a8aea892f4a6c7c98c608917011c08544898542409a241d02707fa406a23fc6bf281e5204ce741f581620d9c00d86ff136604442368083090611fc236801b0222120c37f89b3010607d41d4823b029e32ea0fac4d909fa07d2241cc3117d20ea40408c4e88ff08ec6f2814f81ba045c312814f10d621b48b588810b96463223ec0470ab611e637099a086a713bc1a944778dfa17dc540843688eb533c51c44718f62006a088c01b0b32039e10986e5046e131c4b4816501ce17dc088446b99460cee19d8366855b1f1c7848f031e263c44156834c811f160404744658b021e4222dc5810c4511562c085fe889716042b640018b02000221ec5810ad510ee2c08566886b16042b443458b020d1208cc5930231022e0458118884f18bc08c44238c520462210c6210231107e2c881188833))))) (q (q (q (ReplayFast.packedGroup 6 0x44405782ef094e11f417e82010fee49dca1f821702da07349b88113289620f427b915326025bec28a4149842a305a088c01b0dfa07cc2fb932102220dfc3cf82d508fa0f0c93b95892485045600d931f0d9611b40f98007072a077437898db0a36237c470916b110208a4057811481a7006c1b1800108da05e40f98007072a05a43e3814905de129c27a820101a6077437884fd0a26237c470916b110207f40c481e5042d07f629c823a83cb073412186fb07b1034e166847d03fa034c0f292430e3a5fdc162855881a71bf410b86ab2f2a49dc33f85e101a607b20fec6570d3e49dc10b414983e6006c0b0816702d20d8c000879f095a0dfc37e81790e26143c0fe837702920db20fec50f0f3e05e41ad86c70cba28e40a4837110621014b438217080e07f468141498cae1b1c41e96bf0d420524251435b8d9e28b41c984c906160d6a1b6c6fd240653e4ce743638002006c0bc81f3000e0d8c1c8816907f60dfc3e3847327e60024256879f09220d34c65837706da1c44287883d080a48cc10b44918f3e11f68a68e7f082e40aa239c00707221f1c1fd816903e612b43cf82cd069a128c2be9457319a632a1fdc1f30772129c0d64391800e0e4405782ef018a15e4a4484dc872307cc201839107e2156c16a43f19f42006a1b1c001003605e4003864501620d8c1f8871d07f60a442d843fb87e21c7400d86450162001c3aa829101890fc60f9801b0c8a02c41c892f514390fa6977801a8723003c0068e8f042e496c25643638036191400081791f6e0d8c2a1801286c705e4000801b0c8a02c417780c5000e0bee38e8291a4364dd426e4013a5ea006a000c01b02f2001c00980af00020a44322870f043a0bec0bd8e8f0b6203140fb87550d06005c03a836321090a460008179002602bc17d829087030814063823104490bee10e832900fa283a148c00102f2004c057801b000e0874194817b03ee005c14883fb25e2652a148c01b02f2004c0578329031208740e680010772001c1ca8291063607743e781b1040a0fc45384291800e1f1c0b3832903e610748c39583035b00d46f88de51b5a34e41488224800305e400983b9015e0e44003801b043a0ca40d681e50dfa07cc00086e1230e2eac31381b50cae1b2427a8b4901a617849ca838124860bec38e827c800305e400980070f8e0ee40578391003608740f2832908e6000493b841d28520b36767912102324532000c00700261f1c0bc83b9015e0e448aa801b043a0ca40d681e10dfa0a9409b86450bee11bc5a486a708ea0bf4172847d0002217c42e924d23020b341f481c9289a003c1fd42cd8922025482b909b00620b32248d0f1237241aa23ec7c71d9d11d6a1d859d05f511ce19492e70d4a107432296790b621e5402892f4883b49dc16b41ad83ca006c37e80af000e1b944d581b1035a2a84a2c864502c21f1c2ad956b098a1f7c36386cf107a1a9416b43918652062400383950722270c0d88a7103ba08141f8c0c704610f6611d8e3d0f7234221c8c329031208740e6831b800e0e540ee86f131b613f428c88df11c245ac440985104850b5e767912103430ffc89b414d834225a2009c17900260534058879f03e60dfc04b816902c6057400d85f708de28e416b857909450b5e543862708f90a7e5ee8ca11936327c631920119050936839956d007e3ada0c1c1832226104475d4183883e14ea0a6c17900360874009832902f607dc03d807d00ea3a3c0f9800706fe093408f818302da5a7c32286ff0a1e57ec2ae827920aa0532126c01b02f20ca400386e50f9e1cc40d8824d0f3e415414f424d8036024637280908307006c10e832902f607dc03d807d00ea001c08f816d0c8a1e7cbb0879f0652001c0c1814d128e107412f4183849a0ca20a6c79f03e60fc401a91870076331a009c01b02f207cc00386fd06fe05341c8864502d2059c0b0821d03c2004c007830b063611d2009c32903ca004c93b879f128e1bf41e187c70fee149c921876520aa060c35082d6872307cc1bf801b0dfa4c844d585f708de143c1c8821d0652088c0f0944d0f3e57ec3aa816d0b620df4352926c8723006c237815d02c602c40518a392ad611da0a6c1f302f20dfc00d9407029a05740b18169273211bc51c414da80e07cc1bf801b0dfa087419481e50366496ca67830b029a19140b38a3906371b1ca7c86cf0a1e0e4a0a6c1f306fe006c194821d03ca496c18594070366533c003814d0a1e0e4c1ab840910623f1c16bc7c7069a287a126c68304bd088e10e832905fa05ecba2419d833a3442104cdf91bd60e446f841ed8e3e154c2e341dd83e6001c0ebccf513d208ea0d7d43f150e05d2030c713093a40e2005d8d3253d001603082230a2e238446f91c51e7a09343a287e5000a2134005894f07b2235446988d70f4a0c6c2e887ba829f0224104413b8b8634aa082c72f117e5c9a077c45f04bd00960f98bd51766136c27e8025020a605c112814f0cca0b5c5e786f90276075c0778bad072a11b42488b8103da2e2482881dd172a45ac0d742d780361aec0bc414f9766605c1128bc900765adcc5c8bcf08f612445d68b81102207b499e8610820b006c0bc864317aa04045b68bcf0f9e4c8411296fd179100965d984fd09b60d9c2398b6d004a5d1c3a688de804b0d9c5d984db02f20e5401282d7029e) (q (ReplayFast.packedGroup 6 0x7b400b92430d521a9c408922c829b001c00d87c7047638bc3fb80c7224a3c9c2ec915280b3006c37e805914be059c4b5405981d6006c37e8007072a01640a6951302c505b60d48c2282c708ec088c51b022223840b0d1712a5a13820a6c1f300361bf461881292a2608ea094c1f3000e053467a405983e6001c02c823b025233d4618814db28637e2094c059000203ac00383950252314c27e816c825308ec27e955b0339016600d84bb01d600040f98007072a05841dc816300b2053424c812882c700040b080eb03e6001c11d81631bd6053412e8499323243ba0b1c00102c20ee40f980eb000e0e5402c4161800207cc0758007072a1e7c0b0816307be40e202cc05902f9053667a8deb186205346d6417d8336379202cc05917fa25bc60440eb80021254075416dad6e0f2462f41639982421c5f4416199ea328c6f58c310a6e138c260414d89c653f2094c01b0c861b8c286881133e2507c92e81eb03d2273c0be40eb800212341128001092602440f98df10002120424981f31b5a03ac28683db07720004249846d102267c4231941f04fe04a40a6415d8dca36120a6c1f3000e33d2094c1cd0002124c0f987cb072a34e4281830306d222dc449812881d70004249846d012207e40f9837f02820c24650850b07b62044bae99f081ab124c000409181220004003839501aa124cc6d882081ab00040f98007003637e407580d519ea650c11d8643029a0ee42878ca31bca4a2437f86910f3e0804292414db28608ec69c98992ffe223206ac09101a903ae04881f30d220484048800703e637e424b80010d22082206ac1f30d220482048c00101220e5406a80eb03a2006c0f98df920b637ac37f8bab2a2607cc6fc87e9000212340ee823b252e1b6c4b683af22d60f7c65183b91a7204a67598de48123024411240eb892611fa06ac091000207cc003839501aa334c24997513281035600081f3000e0e542468cf509aa2082069c7b713410246048801b05c20624a4b800103e652346fc80d30fce29b436b971e81a707cc6f5409180360b840c4842d000252340ee402d80361edc4d081dc803f327c6508bdd123a320a000c01b0f6207cc003801b02f2000401680d30122035400f864502d205841bf80eb006a04a40ee8159246a05320acc26b12f611f20a6d4ad273e515c8e34129801a15e413592ff2ece01442a0832881d7079c10b80eb001a0144135923524864e3440991c681d7079c10b850b01d609ac91a9205039262741f095d1248503ae9029276803f0354048801b000e04a40b182fd009a043c00f814d03ce4c84075414d8252024400380d502c60bf4026810f01960314ca58159029a142c9db9215072505360f9837e825307cc1bf801b08de02440f98007025205b420184f5029904a606a8091000e05741ba837d05fa031409481832ece1584cf882fa8307001c06a82fd25fe031404881f303ce00d4148829f113e077429141298252049c0ae801b000e4c844a5862700121b9ca67414d8a1605b451c84572731035604880d5029a001cca5816302b207cc00d837f0a161e7c0c1829b2b4d060e3cf859d0eaa0134cf193312d7a043a0a6c1f301aa0dfc3cf80b102da049c1be812933e2569c0a687550052252c2b0414d83e603541bf80910f3e02c40b6812906de142cad38051088e07cc00382b481ab519400d409180361b94048801b28ca4bba048c0d5003619c4048801b0dca07cc71782fd04d6059c0b0923528b20dfc26384c509920e4c9c6939f002e1bf4192998c81ab006c0ae816302d2028c04b9459029a11bc01484c901a904060c191311d920ffc88d40d3805a00040bc80d3012e05a40b1815d0036001c2fb846f02024e6492d822a8203126c1ed80d5147213342648299041a4f62069c1790002126c00d87cf005a08741949187039a079c0f180d3020248540d98189000e03149b4831b083a5cb4ad3410180361914c8c80e7a8ae1e7c13540d3893608740f1832924b606cc0ef81f306fe142ca67830b1cca4972016c001005a006c3e78179015e2764250917b2a5256048c381890366073406986452f060c6c07395a702f21284341847508be287a073c5b1322e0312069c0af13b25604a9494570942461c00380d324ee09aca54841c81a754a4ac081cd03120c6a016c01b02f2000405789d901a60774bc1850d0dfe12848bd96df065200b4100847d07420b5a016c0af00360ca4bc181dd054a07cc3228bab14be1fdc9808f71044607248a58ed91e520b641728051217241fc893805d0059034e00d86ff02f200d484880e702f2000401a86710442001cbc184a1015e45ec194895501a61072073c01b02f2000401a86711c5e02bc8bd857904d5034e11d810113123452000c001003605e4003839501a61f3c07381e50c8a059c4b49583031249dc3e381fd05de0b341c081dc84034e7ca56883c83fb07cc25641e581a64bc400d411586fe12b4287926d01c616c4ced80c481c715cc2bf82170e7a1012069c395000e0004236801b06c6034c3228179263e1b2c08a80e30476044427e869881c705e4000836301a6006c322931f022a001c36586fd175607cc6fc8497105a25b44ba89771206215c11d8c3119ea038c11d8deb18623794333822c822312f468c40d380360d8c37e800108da05e40f98007072a034c99081150f8e) (ReplayFast.packedGroup 6 0x4e43ab8003004e41cc02c87550ea61e5438e873b054a059c2bd8429285209340c190a100c63d6c7b494131e59018e031914283072294926826321f205b61f9903682cf000c3aa879521a20bc406941398eae000c013907300b21d543a887530f2a1c7439d82a5072a0c7c17a857b0272225c8c0816d026e059c0c1835902620d7a0c1c2a5072a0c7c09c88972302060c84793e721e5060e09b82a5072a0c7c09c889b12a2225c8c090a127ce443c898912f07e6018c9b693551ec2089478e85c92c4a5efa0b3c71d0af6059a0bed08f21522064855416d854a1cec3a987510eaa000c02c80270eae41cc1ca831f0272226c45e889723021c743ca82f50af6059cb0683aa82cf5b8c41883591fca4f9c89990f3103244c209cc139049265d4876414d86b25b8c8a4413fa10605341788e96827300fcb0a8311284a436418f914a825341cc1268101284a43b4879810387fe3ab204cc4c5293d009e04c802706cd02660f98129218e05941578099015e040c3ca87570eaa1d443a988410c863e4c11d901b02f2176412e83b722ea1a2c68a92eb03a23ba2081c7510ea6454c00d883f0ea20164881813f0f2a1d443aa875700b2009c09490c705be1c742bd801b02060104be6816721be24f4189813882cf143cbe583890502166429741038f2a1d443aa8129003604fc32486e30c0a040c03691fe82071e5409f87530ea21d543ab8059004e04a486382df00361924c9097330e3a15ec3909961257a1094b6c993314760e24ce798fd2dc6040a09fc7950ea21d543ab8129218e0b7c38e857b02be05947c990df0273448483b91371ede664485741298f2a1d54094923501b104a601380590f2a1c74bc480010c9a04a4ca79429043a20fc80697db050104a63ca875501b1009e094802702720b7c7f341399fce0b64cd241298f2a1d5438e842902ce0362013c795004e1d443aa81370c921934371813f0eaa1c7421480d99cf6406c1ff9026804f3ce43ca81370c9a192437180590eaa1d4c38f80270aca410473d901b02720ffc77c90270a221a8cca740278ea61d443ca81370c9a009c0c1812904fe192402c87570eaa431c1c690bf01b220e4be583892db20c2c57e83c70152041ccb081370c9a2bf41e3883102da10c4871402783061e5409b864d0252192402c87570eaa1d4c38e873b054a5b8c698903d00c62294926802702fa431c82e90bf090e098c01f90c882fb0a9403188a50ede09fc125813700b21d5c3aa87510ea61e5438e873b2f120f2c189962b249a05f43f287e9128609243d19076804f04dc2bd994f248650a4bce9175043a0f2c5c691612e46009a0c1c79512c505f6892913b07fe3b4a0b6c137022e074c60d8ce31abe07ec6d4412984fe04a479c80590eae0e5417a81678f2a04dc32686490dc61d543a8813f80da4b6c8ff860482530d7413f811300b20e543a98e85071a20c42b340598ea240ec02c816d02520b743ab82a502ce04fc7e88fe733960c7c44b9997230205f481e416785e639ea02cc16700b2507479c416d82ce0164a0e81290eaa05b4b47816700b250743aa8f3302da04a416e87570eaa1d44152901f1f9a3f84018831f0e92665c44b9021230205f641889af275d05b617987551d7101663aa901b0f2a05b41ff812905ba0bcc3ab8751054a016484f90713396017444b9181239a44e4b71883106b2606489e416d85e63afc16e82f302fa05b474c417d912e04a417987570ea20a940be99cb1d9d05f61798e8a82db0a94094806b23024f9c996835905e65b8c768416980d615ba0b3c75700060bcc3aa824d20e604a416e87510f2a0a9476180d3214245043a48897230247348a1944b1eca4ebc3b98831228d034e069911481ab035488c414da12e0ffc84e412985de3fea075c6a3295903660a595b281ab44b41ff8ec681a739e41ff902480b3068476740038ea21e5438e861f01a608ec21383670002000c2e983f719e240aa001c7950eaa035400182f300b1000e06a879501a608ec30f87570eaa1d4406c84270842016416f800281b31d543a889ca8007407c7f0836700020bd40ab82a51fea405c7e68f330eea0d744348003297503563ca871d01a608ec21383670002187c67840d38ea21d5430f809180361b8c28340599cea104480b402db24e16c2003c5b1018a1d541494005907e1b94a3b80011be234547258005044a10b4a4b896b2c9e06e40ae81a704761f1c3dc8fff07320e8c6a98cc7299e564c04c828f071a19141f5939f05ad001641f8df11c961bfca89846904750006000800701d6034cc6d805901aa0e54048802d14ee238444088df22d6315c09484fd0cca392c1d696cd2a9e062c0c780d91c6e1bec1219287000a0912094c007005a024468a40d381d603541ca80eb0a3623848b8801b00b2525c0168091000e392c112970509fa4664069823a80b30164075802d01220e5427e96b71c9503ae016809103e637c202cc02d012238fa016c01b01d64c84016805900020a140fc81c51f0503ae000802d00b207e407581c502230a147c140eb8036190c11d802d01d6001c1ca811103e600b40948c30805b0164112801b0dfa00040fc8007072a08843728a5f2a2619140b48167046a1f1c0c4814d0cae06ec36481630fc6479cbfb8683059a09ac01692430462005c0b641638cae1bf416291750e3a))) (q (ReplayFast.packedGroup 6 0xd7e23c801a86b74ed400d434f89da006a196c54500350c962b4801a863f0ecc00d431b8b32006a18bc36100350c4e23b801a8623481c00d4309a766006a085c10b00350c0e4d5801a807300e400d42fb937a006a17bc43700350bd652f801a85df0f7400d42e1869e006a16bc5f700350b16237801a8383070400d42b585c2006a157ce2f00350aa6a53801a853f176c00d429b9366006a14cca6900350a4eb7a801a85234e5400d428fa2ea006a143d95900350a16cc9801a850755d400d4281a63e006a13ad459003509aea6b801a84c725a400d424fa642006a126d31b0035092e983801a84931ff400d42438dfa006a11bc6e1003502c638a801a815f1c4c00d40a38e22006a04bc6e50035018e00d80632a2602bc20180b10002409c04b87fd205e06bc1fb901a812f00040b2858504c24eb49278f93333e0d446354063a4ca006ca8980b1014602bc04b800100c61ff438a81af00c1018e00d8001153e05947cb92350af633549e880631e963e4c1a884b0846b086410b80af080507ee00d81f926160ca439a89d70cb611e20f5c01b0c86191400080ff02b22a2ca3792bf002262b4194816b13ae07acbd041d98f560c5a0e3c1d902e503e607c801a824b006c37f8124827f182c3b681e2824b143c0c740ed800257541c6406d8036190c00081750b560f7200ac01b0dca13cc11b801b01da13cc18280150a162284621401580da03b400a93430e5216fa076c01b29ae059c11a81f300da005414a813f095601ec03f80ed09e628140fd84d681db006c27986e5046e006c00a94d702ce0494006807f00f6071cce7406d803613cc3728237003601b427980930a1e1bfc00a828f07620a3418288a12a8e304c2f6926c80db006c27980930dfe005414683bf2d8e551c93640158036535c0b383970036535c0b3801503e612bc57e806d09e61bfc04980ed030a07c4c3b9609245d08e6a74801a83f7551c0494125803613cc18286e50a1e08e44508c1280db006c00a94d702ce13cc0fd824304920ec4bc5806d00e6049209fc13f0775049600d94d702ce07cc00a84ab003607cca6b8a0502ce13cc37f8093024a2bf441884d68493006c27994d7060a1b9411c97cd29cd091603993b68487006c00a81fb29ae059c37286fd046a010c0e386a92afe4c7a11ac01b09e653a20fdc01b29ae059c27986e5253a598a00ac01b09e61b9400a823681ff16d4135401583f6006c00a80ff22bd00568b080148463387400d40158036535c0b3817903e612d427986e50472005419e82313156284c11a8459155908d600d83050a160e4c0f994d702ce05e418484b508560c4c4e0873b1d5e41047ef86331f9508c600d81f329ae059c25a850b08ce11841188831145908c600d84f30dca08e40f9830929ae059c25a8a1701db07947574015803613cc372823901da0c14285838b071200544188466845b1e04111d243000201cc22240218042417411189d08043281c163802084534f449e0422385520b047494215800205ca104c0010bd20be2100c2f9242603120cdc001008e066a052c001014a066a0ffc20d2f7907ee8b080ac83d7114c9ca41e5a01a07fc7d541e388b610f20eec0d1019248420e9c75b1efd06ee32f99ce804f009c1b341a18a5a0d9a0adc01b037606840f386fd0e26056c0ee81cb333657fca6199cf00862a5c3638707049e0fac0e980c703c507760ad81bb0e26079c10e89d90936127c3cf8037240a077410b86fd339e09ac36397670e0d07760f38217043a126c24f815b006e4814c4e81e482b7481437e951303ce077410b927702b507760dd87130dfa079c0e58a9702be028cccd95ff339e1b1c32f87070fbe4e620adc1e70376074cac086fd2a261c4c0d0821d042e09ac24d849f03ba0794c4e815b0e621f1c166834d018e09da0f2d38d33e1074e3cf84a10006074a0f1d12522760ff48a741dd88a25cda0e9c1a7108a1e5a0ddc1bb1325072e25084028377079c91a881108ce127c21b8840837349dc2ae81ed0cfd069e3cf800323d506869028a970fed06760cc99f0833701340ba4191b0f2000c17b418f8e2e000c3cf418b8a0259c20c1c76125f505f627d84852bcd02360468e6d1cfa0afc738416d80020cb20b3d575039503ce1d8853c800f00040ba80f302e6085c5508079000d053633d9432827f0ef40c841398dc64e22094c287115610f2081c77702031e7c001879681ab190c00d408f8c8a006a031c57b0e3a05940008275289d01660008174807f00c415e808e804f109c11d40038006009c3aa8795007e48d416f80d2807f1d5c001802720e601643aa87510ea61e5438e82a5020243ec88c914b214a00fca128897230203542bd84291d8e3d9c04a80631062455206ac0590006009c3a8810121f61d4c8a5875720e60a943aa9119007e509444b9181214a1e5406a912d05e201ac9f390d1265a0532080c02700b2000c3ab87550ea61e5409c81672dc620c41ac816d0206040409f4103a17a43b487982f10205040608082a502fa0bc4094853f112e10c43b996dc82fb206486d4101a1b20bc4080416d82ce5b8c1ac88310eae000c013907300b21d543a987950e3a1cec152857b329e490ca14824d0d22015c0be8183114a22a4926892904c605b487e8fb921fe1dcc3ea8439100d060e14182870ee643fc2178fbe82cf) (q (ReplayFast.packedGroup 6 0xf1489a804708060624b8d829b32e6046e40e913a820f4fcca1d80f10271033602380730b3e02ea052c8312b290256083810d019a0c22040c15102da16942b9877b280e093c03083030102633416987570d4a1e6425393ed04da0b9413395052b0e09bc376830f10720e92040c243152e05b414d82c502a215cc3bd940700c20c0c04092132686143c25381d505b200e408d95050d4a597c086830b023a5f5a040c16d02a216940408e7b097e3f42040c16d02a216943bd8081072a575c121829b00c21e64930903b069a2a4405294a4810305b40a885a50b3a1dec1278ffb00020254930837f0a1e46948ea86a52082159423680a50cd6327c57b808119690256030815102da16742d284a703aa1a948208e7b1fce40ec7e8901b201a40bc5f188ed012905b60a881598ef604020a8c151049e090c16b82810d4e0a240ac875524d64fb49a2415982a20564bf2800308d616c416a415984860b5c353940700c2012c0828a090b61054612181b305ae1aa4106813d0b62041209ec75505c104be211836682470a2442d411584760d9c3128de4821313f426c9743144e38f2068c24301a104161218101034e148207ac4f914f103be32b835a81c704040d3980e81a308dc0a840c78c4a37949748e3c80c30a04144806101c64f4408080d1014a031a068c2810512038c07a824f00c203449e881010b621d440df89d90d5e1f1c1f382d7058a0c0c121821d0afe03bc93680590b6208742bf813106ce04f48208819207d03be0f082430686284c1e08049289a0d240848191326656b490940e38502093c03080d105fa084c10682f726f21e82030c061049e0a0414486ae80c3038c030821905020a2412781d301ea03bc2d781dc81eb4f449e080b5020103be352825e80c30a04144824f03a6100c27582f300c103a68a291250832453a071c2810512093c10b80e328761d6c07480c50d4a03bc12786af269e637cbeb40ef849e1fdc68140e981c6093c140925103361d6cb49828931c250ec10f846d042e079c16b830304861e342ce86a70f8e1ffc9a29619047e12a4b52947102464af4269881f12ce23a4ae240e3843e085c07b81e105ae090cac4828105120bf43a883e70f8e4f443cc87c10f2e260c1748fb70e5e1a940c397d7098a51cc2078131025d031e121829b018e1f1a068c05124a1031e275820f05ee60c44188281049e0c0c0f999f1101220d425680c72ece03d40248fb702ed031e25681c924a20bf47db87510f260b740c3810506020d2c0b98176814b083c12182d70d5215cc17b829b0366068c2098835014a101467f87c6818707040648172814b083c12182d70d5215cc92d80c30936129c1b481a30366129417b829b0426066441a8115080a038c67f80cf019605ccb52893d31fe3aa4873908920ba43547ab82ab114d01fe00091a480f700041e7404f8486018c027800100f5013e015824300c6056c00092430e4e4f44027869f014a01fc0b5851106d901fe03f961a814b000466a812716ea0db204cc0011c35013e026836f03fa0872026c04f009a08d2027c36f0056013c000820f01320b5c17e80a506be06ba04cc36f0056013c03e84a7000248d4921945705f21c7412181e10d3e493c04c827d001e2dd403086c881330004134840f005205ac03fc0d106d9013e00094e4809b00ac1b78001043a129c254804d0e521c743c087850f125e5417c804f04fa09ac3fa807f034a0a3c0b681ac80ff09540e4824302fe1aaa026c02b009a490a03dc24f035e0bf2026c36f043a12a4253846d031200ac00080170032003403f82f904b2493c1668577048601340e4809704d609f453881d7040a1c7c26a83d30b8e0fe436488c70c9e241411d80c7053a097436a8672809b090c1478183230900ae1b78001018a03fc92780e905fe129c25084a901de11f401592772f2a083c0d881a50e421c740118035102a075c1a88099081e2924b71823d107900ae1b780c501fe000492780e905fe128407784a7046a000407f924f05f201ec15281590216003c026816b2bd60d6401541599d1e07dc2ad817f06bd00ae03d847d01fe493c0008137021600ac0ac839d29763f420acc237065a0a4432b8a7481df0dbc000897b151651bc0ec8011001a5d9c19681f7048619f2074c21b06de03fc92780e90652087493b979526fe51bc8c3871d08fa05641a696cb01de149a0acc36f043a0ca40bd800106a202641e096b3041600d4293868c81d30dbc07f924f018a00040ed83cd014607cc074815908fa5d9c2ab804d269e4f44a2287c102d651cc3d684c5071657ba074c001079a493c3db8351126603a43af81ed055e19fc11a42af80021edc1a8820f2d66529425641db843611b40ed81f306de1f1c23e80ff02b6086c378834d249e0004c4d81d704760f6494d95c509fa1bec1b488e92c86193ca508d1883b70dbc3e3847d08da0abc252849b03ae0f64378823b0dba13f437d96430cda34540ed8ce6855f0dbc3e3847d006a07cc0eb421b86de03fc14182af03625924338821a86df08f403141dd83ba44548888401223d07760ee912907fa44fa0eec3f7083244d200dc1dd003506ee0dd801a827304e400d416382c6006a0b3c16700350db6cdf801a86d30db400d4005800a006a0aec15d00350d8e4b5801a82c3058400d406180c2006a1b0c48b0035) (ReplayFast.packedGroup 6 0x328a015c009011e00041b7816b2896254c071401781aa023c92781f31bca1bec30f80d5047616f400887cb011e37c4150861512162254004800109be04dc52a8ef51fee3f3cb348d3913da0c746d6902919ea02b43cf4011824a057c015804d002e038c01280d5011e493c004800102fa003c023805102d602341318135002202647c98f9103d502660f9800119ea342463598db05f20a3437d8a1519cd004602380170022038c01280d5011e493c04c87b703d505f600080d5011e057c927800912f60d447c98d0903e633d42ad81250056013400b80e3004a058413a83630a8e131426982252ca605f4668416183e633d406a823b17fa636c24996f31a324a7c68a816111c1005e071802501aa023c92781f300120004006855b12f60d4400b86570cf2098c0fd8f9308da33d468a98db3439005e04780d5001a156c11b80170aba1d7c34480a30371057e015804d024a049a026c009011e088a015c04d0f0e023c91a80d50e3a049401581270ab25e542ae8291008e0752093c08f09450136000804d024e057c7a54127824a01341ac80d50e3a0024047800102d614240cc404f848608dc929404d81aa4f440928009011e00040c8802b06de137c0ad804d009e271463e404f81aa1c9c004800106de05acb0f808f0056137c2ba804f0486049c92d83270d3e0db20c8c0d527a20494004808f000206440af8199249e0be41a898cb1f2631aa0c8c0010012023c0c881b109be08dc3c2872701aa023c12185750cae0a7c36485c7001e0d7c393871d060e48b20d8c001071a03549e8871d024a08ec004808f026e15646a7825d1ebe447c890909922463c6c864832133290646092878b00020e346a480d527a208ec004808f026e06446a982a1226a099489b8f632272427c866924f1f2266520c8c7270e3a27ea092c0d503224f443be81f30012023c000812502be0dbc012838d05464d7c7a583511a723344249825a824b0644004800102d603543bd808f024a57bc48880d882cb184c6a44009836200240b2808f02021dec06c41b1801205940ccc08f023106460478100830f023c06a80268013023c06a800902ca06b42d39038801324cc38f8511287e0024121865706d9038e06a808f0055007e13b801e804f07cc0c380e30d5e06cc0cc8027036206fc17e9481032106fe0cc864881c706cc0cc864901c506ce0cc81b10c9207720ccc1b127a2061c0d981990f8d06ce0008cf103b906c692798e128de25ecbc081bf064e004400681d903ce06cc000818727a23d44921844f036200acbe041e78c9207620edd0dd1d4a105c86641d987e263820dfd46f2f020ca20d8c0af01464dcc5454199830e06c400093d1030e06cc05181d906da06fc01580ff2c162a2ca37875b257e19dc18a82f9064e113c0cc41bf800210a491a8dd902d506ce051879f036606fc324800127a200ac0ec857706da195c34e86af1a0507564eb8326837f19240bc81b30f3e028c3db800127a207640f5836d0aee1a74921869f3056065cb91826b0f8d06ce3cf81b1af024f440d7c57b0945046673d90390232406a0d6ce7b082e409a0cbc235032d069689f90d11eca48dc85041a39e361064791419989665d5c257419181d2451c40b913e830f4f440804177a4d61564543855b0e3a587406240d3848608dcce040a981a602a475c83f71d7d038e1278009076902a60698411083e4442031c0030ac6090c144829b006e195ccd9802300860a4201bc1f302b6090c031803711de038c08281010f3e01bc0f082d70eee02a417886491ff605dc1e18130806f00dc0018563094505deac6838d127900de0ad80030ac6090c0318047150e541c144828107d6178cbda81f302ee1f14235821108060b6c1768037339a02744188317005220d40c697e30307033c49e817f86ce3bf47974177808e21841e287a08087090cab586a10245000e1218063008602a400180b502da157c38e857b204d05b612786570c9204762f182a881773bf41b3403d83e60c6a001c003008602d401e9481017602d42bd854f1a0611ac3fc40bb816a090c32b835b041a4aaa01ec003008602d425140038086000c05a87970ef6444402180b500061e5c3bd81a70eee038c10682df05e60bac17882a5219a427c87a90711f3244e489e803d23061daa021c11d0176010c0b6902f058a0184184827b207505b608e901a8237100c10c82270bea5dea05dc11d00e6027c241879f2269010e20180bb0086086408d86a524ca153a08dc0ab0f3e100c055852a8177090c03180bb0b4616b408d9135023a4444201811d041a43d4ab5824300c602ec09c8f9902da427c3b482b702fe00f4838881b103a44f489d876102ed05fe3a0924d129211920b6c40321ea48cccce411b8486018c05d85ad0b46100c10c816d288643d408d913482db090c03180bb0b4641c412180630176168c201817f02da40220bdc41b0fed05b62d1816d213e168c0dd8a090d5a100c10c811d0272089cbbd845d061605ec08d416d8b46100c13f97db02d905fe12180630176168c2d6913482f70d5c3fb4177a6f2012a0b6c2c3192e26347de41398486018c11b824f0cae66bccd9835b03fe02ea08ec24300c6047412799af27e904761218063019a100c87a83c50486018c0668047226a04747cc820d339a0b5c2d48861023504761218063019a)))) (q (q (ReplayFast.packedGroup 6 0x24007800103820dbc0b98471324e65fa021c04b036a090c021406f811a04cc1b781f30636023405a80d101ce047403781a1019501be037808d01a2039c27587a10a9e02bcc68969f00224bea057c36f011a02d427581f301a2039c3d082190a9e1a0c08e806f047a1f5c0a6831b0106203c07580af2482403412b840d090e328a037c1f306de023405a80ab01a2039c27582190f421a0c08e94430a9e0c6c04f80030272158c0bd81bb14120724205811b00dd032e0f9810d079e037c777406f83e60c6c41a84d1234a33fc06581a100dd047604684eb016a08643d09443201a40e41618fd081d74e4404640e78b5a40ba068c36f015902761bf850f01d50236046856300064dea046c36f03e6023405180af0c92018c502815501ce067c25188312ece09842f885e301a21b2410c87db08d6100c17382db03960274176969f030a0d44421883529c20634bf181830051039e1b7808d0c92018c50281a7033d03462f186c90682552a046c31301a2069c04640d186de0c4c0cf8a0481430284c00875300221fca046d37b01190286390820280ff05243f48c108097090c0778555008500460f982370022012c03f406f81be0ab2025c1b700de065411b824305260a0432b80ef280e56243f885510b3600a400e80d1009501fe1b3806f3202028428683db00fe3fec1cf83850341028611b823d016201bcc8081b70142461c10c809f27ea0494a4140a1850601bcc8081b7032a28140a2846d08d6085c0739041106a22e49198831015a08ec050811d1862328c6fc89c52582044c075411d88da146c0a988de814308dc05040e7846e08ec40280a19b7a373c6118dad192e1bdc2de80a1133901be0cc80e70aaa154c00781b7046e0474235821902be01bc1f880a30bc617c4364867d0cb2196cba7977f00520b8c9b783250cc204c208ec1b7042e04740cc80e70aaa08dc1f480a30346010e021836a8347515c0d69038823b14740738199036e08dc8c3815f05d6109433b811d07d1039e0db835b0d16049407786c30fe2039c235821900de068c08187970e4e0c1c0fb41a381ce06dc077827081cf06dc077821f042e129c0734199801e19241f841958a0a0c7a01cc0010072003a002c005140904ce11e829a820b195c0828132832300041b34109a11a42ec1588eaa81f7002404b80fb050204220c3c4430ac105f6778900f20160cbc803416f8002074c92896932bde05ba0b5d6c324a24e420b2d74317f9058e04583df1d9905860d18f2082bf003c10f80472e3502360469026827b06bc08c40df81be2bd2028c0c50b62014409e4115821a012400080c3021d0426b5d9374818f057c11d40ad847602b40f9823b02be38f40638c4f09ce0d9c7a6888912f221fc8b5861f022a6504502824f2bea38c2063c23b02be0d9c71e86db03e6045426d84fd021228142498ff32db6031c11288e121020bea084c23b02be07cc08a964d1c7902b60bc81f302be045430f8163189e05946de8367022a42c444088e102be04244d48a1b07b205840568d4882cb0d9c30f816302be313c858888111c226ec71e4163860605520b0c23b1976057e312836682670bf42828118824f17042e182530aea00a2092c2370356292a085d3d10f3103ae1e78a2f06fd03a665e8c9d2c9a32da071c5d70475035600480010942558a01fc4b516fa0b3c01f80d50dae37e206ac225059e065401f8df105a2081cbbe984c807f08940ca8743000a192c62b4031857a00c43a48899007d02660048648811f0a242f180ea8113003c0448366801f003c238800907e205da046d039080240ba026c28907d1005e26d84d918b1004600483e8801f002400b808d001200440048017001e4994026408d82b202a200bc00905fa003c00b80111ec9005e00482fd001e005c008c15705de004200bcf6d08323d7a008c027066d003e047800903ba000404684e5001e09fc08980010012023c0ee8781071a004400b835d049e5c240748d4f0fce3562046c009011e02342bd81dc811f0404008800f04fe044c000877b0eee0e347a58aa91a910046007827f0226002400090d106ba0044047877b0eee44a41c681652285023e0808011801e002488a808d03ba15ec004827f022600040d288a5249a434489f82b306ba1e043c2838d18fa49641739073339600448a0828927a10236089808e801f002400796f7001e023420c8099246a42b204cc113001e4994047c0090429023600792352131003e00481dd011a003c84c408d811a00240ee83f7001e427a046c00903ba003c850404d9ebe3d8c1fb8f6480573c8478d83f71e3d005e00090dd08324322008c009000202c412184e4801f1df408040098056003c008800901aa023c00b804d01c600940468047150e15743af823d0132088413187590cfe058c0024099811e00ac06a808d150e004400b804d01c6009400081870012493c1a88f9302c10236004800102d6013406a808f0056493c008808d05f20bfc45a8387089e5b8cbca8326811b01340088017030e023c23e8009000205ac01580d5249e0d444ac98cb0699013604781030021003e007802b8022005c0478103024d005e004808f0459003e00880d5011e005c007979524ee1c7402688310521003e04780d50022005c0158953004a493c0f9800900020d84085816b064e003c046813305f2) (q (ReplayFast.packedGroup 6 0x3ab4755804d1d6a01ec3b6860b1d420d146f2890d075223dc1b3803b087501c6152807106fe01cc00c837b06ee08f41f14073854a01c400080110282006400180731d5601f6012808706cd01ce15280710022050400c807b00e6009203dc37f0a0a17247568eb50c161db403d843d11f6243c1a2407b80d6019474a83751cb501ce043819100e30a9400881410032000c2828073004a0144038807b1d56042416582bd21ee0b4c833407b826e01dc03e807b018901f6b69822f010a01ac74a407b854a0b4c347834700ae08ba03bceb505960af4158910b20da0b4c84a4073854a00440a0807103ea0d9a038c5050032004400185c91d4242ec85e805f00a24314305876d03c6014e043802480a314140018019009b0a94cf14045800a315c71f8e371aa6064c942888d11020eb201ac3311bd5006e000813b0621006600882a5009a002428280be8023000c152800700e2004428280450b5e01243ab945100364ff401a8019255a0e32022c0110a0a01c400182a500a65fc49f984ef008a242402880c5013e4cd40498035800e07cc152837f0069014600181f3000e01c43b18053054a4fcc0088549008a01cc28280512fe20544502877d0ef21ddc152823d2ba603e404e833b06463ed4512818680e70a94038876327e2001c0f9803500e20a949f983350ec64fc4022850f0e660e3a022c0110a9201c415293f32fe214140038003256a04c40958305008a031403b8073020e04b403d96b90a1e0a94cf1838a80f70c141a9837908125a1cc5d40738022001c282813100e20a949f98045000603143de8777306203e2022c00700224ad42a4806322de198c11e8122806b0cec7fd401180e20a9401a97f1002250c201ac00300e2001c152879f01fe011401a802d2e3501c615280730f3e01fc039807d11de001c152807127d61df401681f30a0a02ac00d808100f61ef4ac6966504550206003807f00e601f447782a500e24fac00d80ab0a0a1df4caf850b005a3fec04683050f7a2424ac6838f2cca3c3a03ec07f00e6001c0f982a500fa3fec19d808d060a1e7c2d5801b02960e2426580928037006c8b7407d80fe01cc152807d2bf207cc03d809106860b14188407f80060204039807f00921d542a68012811b001c0f982a5034102069a6807280ff01cc03ec2a50a0a1e7a039c00300e601f406285f101fd01f6039800700060a94020802d0ad6141403e85ae80e7000c03985050b5e6214282807d8a96004a039c00300e600b401a82a502be128a039c2a503e6031428280ff0bde01cc03d80072caa13bcc6580c5000e0a940f9807b02ce0dfc1b9837701fe178c14480a3107a48cc10b976706821c1a039c0ff000e07cc15281db0ada0d9a028c28904a61ef4cbc40038266000a01cc3070965006619f833d0495000e00782a5000663640ac80190231000e0ac80510ac60a940078039000602fa01cc159007101469bd803880330a949a0800f003201fc039805101020a24301938d00fa02949cf40818bd64e7c121828905ae1b22028d39f04860a9c2f8938d00fa0a94028923520aa023c9de85292caa13bc42484ac80ff0a94028923531960064152876300a609e47ed82530f0a07cc15280f906fd00e691a98ca80330a940289235003217bc01c4019854a014491a8019007201fc1528051246a3a6ca178081050a014c9d394d513e20a1ca4480bb1cad020603f942f0bc60a94028923506a202045d8838d04865a6cc40855e81033a1c152839b06cd01fe91a82a500a21d8c8294019a46a0a94028944b1cae00642a987631d0e01fc072814306cd01fe1f5835103e6068200cd38d001a00649cf82430abe049cb4d40738eb6280201cd91300724372028c073008f03342cf8047000e02f2025c04b1d1a417416082c31d4d012e0258e8920ba0b2c834404b80963ac415f8ea080970af4c0440498b6202a201ccea507de434201ac21100dd00b6106806e803f08946668be901c23302003c36f001200040b9800f0382001c06282fd270e00b407d80d701860b5c0f983e9051250ecca38049009600e4ac081a9242a130c01a801e807307cc00483e9051201241b7800705fa00b4a1d86cb001e00040e080c5007211b406b84ad2b86080413f80d501f21ffc11280511cce2984611405183e600241f48289009200b401c8225009608d40c4846d1bd637e452d8dac809707cc00483e9051201241b7800705fa00b4a1d800f000207049c380c302e6031403c8029007203dc0ef86cc8093003c00081c106de00240b98007018a0bf49c3802d01f6030c087994728765a4c05b402d80120fc2003c00907e200b411a800906de003c00380010382012423881148093012c004836f001e00b411a8001038201240b980fd324e5cba025c00f000207040168235009200241b78007018605cc01c81f309e2018417b80510102043c408883100f204d407984ac805b0dbc0008009001e05cc0e081f300ea00b414084f100c2078418180810d96103c3fb804b2602075c8a9404b8fee00e4236800f0002070406b804b14c201fa025c03908da003c00081c101ae29843789152805b012c0508039005a126c141804b001e00040e0836f001205cc50983e9051208a4747811f294a5cbc3ab9346805b012c1b78009000205cc03a8039001e030c0f984ad03be00a40cd802c8097) (ReplayFast.packedGroup 6 0x1e4c238946a805f004c00e80550052005c0008031000e002411e850f049200949e2902903e60ae403d85370c1a403c79d84b5070e0e0cb43929a8053004c006800f000e00243c6801b003e02cc04d8025047a07cc1248537007d007e00480c48037004c00d801d8012000412281c68037005c009921500020e3429880f8802f00c4007801d003602cc3a89345000e009400482d70136571c2d580170026000400f945324ae07c40f7835b02e20f84afe8463098a5d6411c8110803f001c018800f003a006c01285a501661d449a280130012067c1f880448037003c00e80b3002e004c0038137003e006c2cf80550052495c01790091f4a01a4117402f801e0074059801f0036167c02a8073005e182c813402f99760b2481c401b80aa0024018801d002600a40ab801b005e4f449ba402f801216bc0074029803e00240008031003a003c059801702e257f419980290c1e32ea014c00f003a02cc00b809b002648742a7401f806240f4007933b047a0a6c9e8401d801a00c40078009000204dc0b98e79005201e402b8e77045e3a049e480c4802f07cc00482d7002600c4007801f0052005c12293c9267616bc11e804a802f00c43db801d0012001c25a84b3003e0574000801702e2035c017803b27063d2a017cc7f192a2f6200bc01308da007400384b50966007c0ae8017005e00cc9db921d007500ce00f8135019e001c00992570052055c000813700aa067c9c18831089a5a1c7e880331fee3e9c7f1902d009a3bd2019c60b207900be0748b7a802f31e46508cb7002e522a014c009000205cc8d68174803f0034007809b1cf500760098031001e002411e8471049202c4001822902d5000e394800327a1004e004800f04860bd412784f10062001c0008013003a05cc01981c3032d0076018800f00120b5c059801d03e6007a00ec7510b4a4d1400e401f801e02cc009803109e24f44caf8009049e0a040b787c704860bd43db8007000204dc11d801f253657f40b880510072070c01a82c90cd603040be401f98fa328c5f48cbb199a007c2679284802700c4004800f09e251ac3e3800702f2090c17a824f03e6004c01980b303a600a44f983e70eba00bc03880b88053003c0188013006602cc27893d1013600243e380a7061a07a4bbb83050a1e2912009c009001e0a0427880310f8e07cc00381790002503c4188013032e4c2c0598065307212ca009c00f0012093c01884f10f8e001c12182f5005e0712006c031001e001c0048001010605cc0ba804700a600a43a8800d048613c412782f5032e31340e1934f33dd0036018802900020024041817300b60034c9387510026012202dc0290012020c0188751001e569c0cd80128053014c02380010012020c0ba8173019200c40078007018a0bf49c380790bf65a4c3ad82e1005204d40bc81f31262487402d81e5041212aa02dc50b1a19014e041803100a600040048175001e031417e9387242a1d6c1704053808e00c4003877d004a4b4c0f24047810600c4019c001001205cc0ba80c92c36284c007803309e2093c194969301ee0bf41f399ef0f8d00ce004800102e601d4007800713ae014cad34031801e0024000804702e605d473d803100b6017402f8fab1fce409c50980f7242a13c4194403180e6011c73d903b001e04dc0188fd1001201cc02a80471cf640ec019901b03361d8c00940478012011c817406581ee4cfca074047801e0194059809b008e40ec00482c5061209ec80d406580ee0194306902680cb01940038025001e02cc0f9807a80cb01dc00781370d22409c306806509d210d203bc0771e7101ee65d8de51c7a38dc247963c80ef001c0048157053205e4089800f0166020c039813700ee01ec03e89cb0b3e015403f8081059202143b380870c16115448688f7172610ea043d04b0bae3bfa042d02b0bae3bd2040ccbb0df6002411e81f305ea14dc651800b17d101fe02a807300120b5c4ac807f056608f40f988310492007415c407f9dda175c7f5407d82ae002414c823a80f7002414c8efb2062038c82140778012055c14c800f0b560cda039c0011ff501c60048001066603dc94d40678eea01ac09440599af205a202ac009205d014e3ad8012809b019c18e88a28097110c9e8403f800e00fc0ae82cf024201340254051801200047fc8ff50baa3bba026d73d05a100e6818901d0baa3bea010c23d0d9100665328a428023571427e96fa80070064001804d0a0a0314024875503e60044152823d33c61e64010872700710136152879f0032000c0d6804d01160064766404d801e0d9a025c2cf02421c2ccc08193051500ee11e98e480430084008803b000201f2010c03b00e2141400c801100061724152804d00a601440108297052a012c9a582d32782152c4da805520ba0b04012808500b1012e152804a80ab0af4163907300664192029c01100a5012e13993fb009500862858e9b00422a141c587570ef2411a026c03b00e2141400c8011000617241528051009a3a6c01087570f321c9c03983db00a901ce01096d31d360a945be980d028e042402f813f00ee0162026c0190006141415293530099016685d90bd027e4312026c03b0032000c282801104e6012c026805900f9013615293f301e203f4af5833b02fd00ee008803b092a009201dc019000608c428285c9054a))) (q (q (ReplayFast.packedGroup 5 0x38c424984db2b8a237c8b5964d00ca195c02e8011031607340ce8204804f13f4c5c8e151b6e0bec0e787e30dd5003e0f982210076003c0998de5006608ea007c03b0442009c04c802b00aa17c40148a3f001d00a604c85f1001e018c014402b9df200ec0228d08804f009c01d822100ae00ac3008055011a0104024402b8072516c015815902c1015e1f48289046e05da013c03b00ae0fa401d80270bde1bd4080813c80af0a243e3403b807607cc6f2403b89fa015c01d823a80af015c02c847b090e36f41c2822480b3017c6a4403b826607cc14483e9007640e41ef8de5197613f426c805900ca21d4b79807500e236f40128d49094612848de854f25f21e82038c09500c901666f2802d1c623c54012815b013500b614483e900fe0d3c04785e50c5a003c016801e80771e7c08181a702b204043be82a503e6409c7f380f90076002479c836500e2349443a8058813738f46f28dbd01ea38c204ac691273e515ca56803b067236f2024c049248e0bf2003ca67000d000600097cc8127053c00340918002473a047c00102d902360008094811700040634087800204ba042c163000d020e00080ac810300040d0407f847a0d5203ec0010f8501ee045800680f30c6400340778002363203ac3e5000d01ce00083d080e30004587406f80026202036c8bb000d01a6b9c800680cf0004a1c40658002281202fca1b000d017677e800680b75d0c0034057ad06001a02ac00131b9014e00092b480a35f0c003404dac66001a025c0012be1011e00092da808b036c003403f822e001a01ec0dd000d00e6000810c806b001c62f8415181100ce00384fd0066342462783a7238100ce00398db09fa0c640b24031800e38f4b558d08801f03640078118805f0e1400a401f8002007a014c23d26f6128c0c780010a1e41ea00fc0d30209007611e824c80371bec1204019800200f200bd16b11be22341fa84cf0449004e037821c801f16840ac400d812e463a004c0010261001e000836680071be40e881930db2112425b8019330220641194001801e001c0048001026e00c400980170052007400f800d0136029c0179031208a006c814860b045e01ac65d80691fd2000c7d69777089e0ccc0f781810a160942017c00f001a007c00e801700621d44076815700da042a006c01f003a00a40398013001a00c40078009000204dc0b981751cf23a0473e95fd324e39b473b860b045e32ec0358069057639bc73592691ce5007e00e8029002e0d64009800d001e001c0048001026e0a9405981731cf23a0473e99271cee182c117806700d239bc9cb8e6a803b004c018800f0f52007401780b3003e) (ReplayFast.packedGroup 4 0x212002c001001e056c6d68051111a2204043803f00c2093c6f5803717a201347618f65044a33d403d800909de51d465140018002003c002802503e630c403c8bfd00d245ac46f96ed044a00446118a97048e00d403240118002003c0f98c3100d245ac46f89bb18bd0016000800f03e630c4034849307d900060008019004a0064002807d001b003c01f8f38800b0cac002400183e60064007803f0df61a4401280010cca013c00885bb011608ec00692a91846140494381cf1122223c8b588951cbe215443e88cd11be158c30c809305221db43ff8441087e01ac25c83d707aa112cbfc88f91bf21954a50400d801e00fc40899f1053e0a443e581cd0ac6006a000c0970502006401281f3001e00fc00a881133e23ce4004805300de012c017800d1ff60324000804701020244c56933d254d005600c802503e6003c01f86fb2552308c94381cf111e21f404985051e7207cc00c80970012014c28780732f423e945bf840505690046278802c801f07cc6f284fd001e00640088e3d1a12009401886f313c208ec0328e3109e2023c00f400f801e313a008c00f189e07cc00c80251c7a379427e84db092659344f095c500ca38c44708901009e16ec0088015005e06f42199685004e03bc04180d70db637ba008c019004a379427e8e3d13c2)) (q (ReplayFast.packedGroup 3 0x57d400b97ff1a21004e68c8d59070a373a006c0050002003c01f86fb001611b401284fd09b2016c11d850500260034032945709110036000800f007e1bec005846d00260734034916b11be1364cbe84fd00b608ec0ad80631b9e1b7c3364005800a04cc0064011800222244bc94991bf100360008009847600f40078001044200fc79c80671df1001601281f3000a019400782a1000a0034a449026800b003c043803f0df6056c6d68051112221540028099051200246f586570086008c2b186170b760082004c00f000a0264031800102b636b4028888d110200fc5e8804d044a33d400891bd00123ce2008cca30f3e) (ReplayFast.packedGroup 2 0x40f9800d0016000c6f5801d0011000e005800d000a00040f980110006001c03284f10475002e0028001001e00fc37d84930015003600280891cf600140fc800f007e01dc79c4005801e0014034916b11be0004b76822509b213f428c839532fa01b403c805b047622348b8800d0026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40690 : (runProg 6 (evenMask 217) (s40690,get4 s40690 0) p40690).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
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
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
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
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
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
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h15 h16 h44 h56 h60 h64 h79 h80 h103 h108 h120 h124 h126 h127
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R (R (R (R Z6321 u16 16) u44 44) u80 80) u108 108)
  have u77 := (R (R (R (R Z6322 u16 16) u44 44) u80 80) u108 108)
  have u61 := (R (R (R (R Z6323 u16 16) u44 44) u80 80) u108 108)
  have u128 := (R (R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80) u108 108)
  have good : Claims4 f s40690 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u60 Z3003 60),(R (R Z7430 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z579,(R Z4306 u126 126),Z579,Z579⟩,⟨Z1333,Z5103,Z1333,Z1333⟩,⟨Z1973,(R Z5761 u103 103),Z1973,Z1973⟩⟩,⟨⟨Z139,Z3452,Z7567,Z139⟩,⟨Z941,(R (R Z4608 u56 56) u120 120),Z941,Z941⟩,⟨(R u60 Z1423 60),Z5340,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2181,(R (R Z6789 u16 16) u80 80),Z2181,Z2181⟩⟩,⟨⟨Z291,Z3672,(R (R Z7712 u44 44) u108 108),Z291⟩,⟨Z1042,Z4801,Z1042,Z1042⟩,⟨(R u29 (R u15 Z1565 15) 29),(R (R Z5477 u56 56) u120 120),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R Z6943 u16 16) u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3989,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1187,(R (R Z4948 u56 56) u120 120),Z1187,Z1187⟩,⟨Z1818,(R Z5617 u103 103),Z1818,Z1818⟩,⟨(R u113 Z2613 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R Z7449 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z671,(R Z4362 u126 126),Z671,Z671⟩,⟨Z1355,Z5133,Z1355,Z1355⟩,⟨Z2031,(R (R Z5798 u56 56) u120 120),Z2031,Z2031⟩⟩,⟨⟨Z177,Z3496,(R (R Z7605 u44 44) u108 108),Z177⟩,⟨Z986,(R Z4666 u126 126),Z986,Z986⟩,⟨Z1447,Z5367,Z1447,Z1447⟩,⟨Z2231,Z6818,Z2231,Z2231⟩⟩,⟨⟨(R u15 Z318 15),Z3718,(R (R Z7749 u44 44) u108 108),(R u15 Z318 15)⟩,⟨Z1111,Z4831,Z1111,Z1111⟩,⟨(R u128 Z1641 128),Z5516,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u113 Z2508 113),(R (R Z7009 u44 44) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z486,(R Z4042 u126 126),Z486,Z486⟩,⟨Z1209,(R (R Z4987 u56 56) u120 120),Z1209,Z1209⟩,⟨Z1850,(R Z5645 u126 126),Z1850,Z1850⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z7293 u16 16) u80 80),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u128 (R (R (R Z3316 u120 120) u124 124) u126 126) 128),(R (R (R (R Z7472 u16 16) u44 44) u80 80) u108 108),(R u65 Z62 65)⟩,⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z4452,(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨Z1384,Z5158,Z1384,Z1384⟩,⟨Z2069,(R Z5841 u126 126),Z2069,Z2069⟩⟩,⟨⟨Z193,Z3563,Z7637,Z193⟩,⟨Z1003,Z4739,Z1003,Z1003⟩,⟨(R u29 Z1477 29),(R (R Z5399 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2315 109),Z6853,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z360,Z3764,(R (R Z7798 u44 44) u108 108),Z360⟩,⟨Z1135,(R (R Z4864 u56 56) u120 120),Z1135,Z1135⟩,⟨Z1729,Z5554,Z1729,Z1729⟩,⟨(R u49 Z2525 49),(R (R Z7079 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z506,(R (R Z4106 u56 56) u120 120),Z506,Z506⟩,⟨Z1241,(R Z5027 u126 126),Z1241,Z1241⟩,⟨(R u109 Z1905 109),Z5688,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7378 u44 44) u108 108),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3357,Z7507,(R u1 Z99 1)⟩,⟨Z906,Z4531,Z906,Z906⟩,⟨Z1407,Z5313,Z1407,Z1407⟩,⟨(R u109 Z2128 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩⟩,⟨⟨Z264,Z3615,(R (R Z7670 u44 44) u108 108),Z264⟩,⟨Z1026,(R Z4760 u103 103),Z1026,Z1026⟩,⟨(R u29 Z1507 29),Z5445,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2356 109),(R (R Z6894 u44 44) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z389,Z3860,Z389,Z389⟩,⟨Z1158,Z4906,Z1158,Z1158⟩,⟨Z1763,Z5592,Z1763,Z1763⟩,⟨(R u113 Z2557 113),Z7137,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z542,Z4163,Z542,Z542⟩,⟨(R u93 Z1292 93),Z5079,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1949,(R Z5725 u103 103),Z1949,Z1949⟩,⟨(R Z2942 u125 125),(R (R Z7413 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u127 Z3037 127),(R (R Z7435 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R (R Z590 u16 16) u44 44),Z4322,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1341,(R (R Z5111 u56 56) u120 120),Z1341,Z1341⟩,⟨Z1981,(R (R Z5770 u56 56) u120 120),Z1981,Z1981⟩⟩,⟨⟨Z159,Z3458,Z7573,Z159⟩,⟨Z960,(R Z4623 u103 103),Z960,Z960⟩,⟨Z1427,Z5345,Z1427,Z1427⟩,⟨(R Z2185 u108 108),Z6795,(R Z2185 u108 108),(R Z2185 u108 108)⟩⟩,⟨⟨Z295,Z3684,Z7718,Z295⟩,⟨(R u93 Z1077 93),(R Z4811 u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6959,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z459,Z4001,Z459,Z459⟩,⟨Z1195,(R (R Z4962 u56 56) u120 120),Z1195,Z1195⟩,⟨Z1824,(R Z5623 u126 126),Z1824,Z1824⟩,⟨(R u113 Z2617 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3180 u61 61) u64 64),(R (R Z7455 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R (R Z694 u13 13) u16 16),(R Z4390 u103 103),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨Z1359,Z5139,Z1359,Z1359⟩,⟨Z2037,(R (R Z5807 u56 56) u120 120),Z2037,Z2037⟩⟩,⟨⟨Z181,Z3503,Z7609,Z181⟩,⟨Z991,(R Z4688 u126 126),Z991,Z991⟩,⟨Z1456,Z5376,Z1456,Z1456⟩,⟨(R Z2237 u108 108),Z6824,(R Z2237 u108 108),(R Z2237 u108 108)⟩⟩,⟨⟨Z332,Z3735,(R (R Z7769 u44 44) u108 108),Z332⟩,⟨Z1119,Z4838,Z1119,Z1119⟩,⟨(R u128 Z1650 128),Z5527,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u113 Z2512 113),Z7028,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z492,Z4052,Z492,Z492⟩,⟨Z1218,Z4995,Z1218,Z1218⟩,⟨Z1857,(R Z5655 u103 103),Z1857,Z1857⟩,⟨(R u113 Z2708 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3321,(R (R Z7477 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4456 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1390,(R Z5163 u126 126),Z1390,Z1390⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z5853 u56 56) u120 120),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z221 65),Z3572,(R (R Z7645 u44 44) u108 108),(R u65 Z221 65)⟩,⟨Z1007,Z4744,Z1007,Z1007⟩,⟨(R u93 Z1486 93),(R (R Z5408 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z6860,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩⟩,⟨⟨Z369,Z3794,Z7808,Z369⟩,⟨Z1140,(R Z4874 u126 126),Z1140,Z1140⟩,⟨Z1749,(R (R (R Z5562 u56 56) u103 103) u120 120),Z1749,Z1749⟩,⟨(R u49 Z2529 49),Z7099,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z510,(R Z4115 u126 126),Z510,Z510⟩,⟨(R Z1250 u120 120),(R (R Z5038 u56 56) u120 120),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z1924,(R Z5696 u126 126),Z1924,Z1924⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z7399 u16 16) u80 80),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3390,Z7516,(R u1 Z103 1)⟩,⟨Z921,(R Z4546 u126 126),Z921,Z921⟩,⟨Z1411,Z5320,Z1411,Z1411⟩,⟨Z2146,Z6761,Z2146,Z2146⟩⟩,⟨⟨Z276,Z3619,Z7679,Z276⟩,⟨Z1030,Z4784,Z1030,Z1030⟩,⟨(R u93 Z1527 93),(R Z5452 u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2362 109),(R (R Z6925 u44 44) u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z398,Z3866,Z398,Z398⟩,⟨Z1170,Z4912,Z1170,Z1170⟩,⟨Z1787,Z5598,Z1787,Z1787⟩,⟨(R u49 Z2579 49),Z7148,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z554,(R (R Z4175 u56 56) u120 120),Z554,Z554⟩,⟨Z1307,(R (R Z5084 u56 56) u120 120),Z1307,Z1307⟩,⟨Z1956,Z5732,Z1956,Z1956⟩,⟨(R u60 Z2959 60),(R (R Z7417 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3044 127),(R (R Z7439 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z599,(R Z4340 u103 103),Z599,Z599⟩,⟨Z1346,Z5120,Z1346,Z1346⟩,⟨Z1990,(R (R Z5779 u56 56) u120 120),Z1990,Z1990⟩⟩,⟨⟨Z165,Z3464,Z7582,Z165⟩,⟨Z969,(R (R Z4642 u103 103) u126 126),Z969,Z969⟩,⟨(R u60 Z1431 60),Z5353,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2189,Z6803,Z2189,Z2189⟩⟩,⟨⟨Z299,Z3696,(R (R Z7734 u44 44) u108 108),Z299⟩,⟨Z1091,Z4817,Z1091,Z1091⟩,⟨Z1606,(R (R Z5490 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u128 Z2469 128),Z6976,(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨Z471,Z4022,Z471,Z471⟩,⟨Z1199,Z4973,Z1199,Z1199⟩,⟨Z1831,(R (R Z5630 u103 103) u126 126),Z1831,Z1831⟩,⟨(R Z2651 u56 56),Z7248,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u128 (R u127 Z3242 127) 128),(R (R Z7462 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z715,(R Z4414 u126 126),Z715,Z715⟩,⟨Z1369,(R (R Z5144 u56 56) u120 120),Z1369,Z1369⟩,⟨Z2045,(R (R (R Z5819 u56 56) u103 103) u120 120),Z2045,Z2045⟩⟩,⟨⟨Z185,Z3531,(R (R Z7614 u44 44) u108 108),Z185⟩,⟨Z995,(R (R Z4696 u56 56) u120 120),Z995,Z995⟩,⟨(R Z1463 u124 124),(R (R Z5386 u56 56) u120 120),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2241,Z6833,Z2241,Z2241⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3741,Z7773,(R (R Z350 u79 79) u103 103)⟩,⟨Z1124,(R (R Z4845 u56 56) u120 120),Z1124,Z1124⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5534 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2516 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z498,Z4073,Z498,Z498⟩,⟨Z1228,Z5005,Z1228,Z1228⟩,⟨(R Z1866 u108 108),(R Z5664 u103 103),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2720 113),Z7327,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3331,Z7490,(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4498 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1395,(R (R Z5170 u103 103) u126 126),Z1395,Z1395⟩,⟨(R u45 Z2084 45),(R (R Z6716 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3579,(R (R Z7660 u44 44) u108 108),(R u65 Z233 65)⟩,⟨Z1018,Z4752,Z1018,Z1018⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z5427 u56 56) u120 120),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u45 Z2332 45),(R (R Z6865 u44 44) u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R Z377 u16 16),Z3813,(R (R Z7821 u44 44) u108 108),(R Z377 u16 16)⟩,⟨Z1144,Z4884,Z1144,Z1144⟩,⟨Z1753,(R Z5570 u126 126),Z1753,Z1753⟩,⟨(R u113 Z2549 113),Z7110,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u15 Z519 15),Z4130,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1254,(R Z5045 u126 126),Z1254,Z1254⟩,⟨Z1934,Z5710,Z1934,Z1934⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R (R (R Z7404 u16 16) u44 44) u80 80) u108 108),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3399,(R (R Z7532 u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z926,(R (R Z4576 u56 56) u120 120),Z926,Z926⟩,⟨Z1415,Z5328,Z1415,Z1415⟩,⟨(R Z2160 u44 44),(R (R Z6781 u16 16) u80 80),(R Z2160 u44 44),(R Z2160 u44 44)⟩⟩,⟨⟨Z283,Z3635,Z7692,Z283⟩,⟨Z1034,Z4788,Z1034,Z1034⟩,⟨(R u93 Z1532 93),Z5458,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2383 45),(R (R Z6935 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z403 u80 80),Z3875,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1178,Z4937,Z1178,Z1178⟩,⟨Z1799,Z5602,Z1799,Z1799⟩,⟨(R u49 Z2589 49),(R (R Z7154 u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z561 u79 79),Z4256,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1321,Z5090,Z1321,Z1321⟩,⟨Z1963,(R (R Z5739 u56 56) u120 120),Z1963,Z1963⟩,⟨Z2992,(R (R Z7421 u16 16) u80 80),Z2992,Z2992⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u60 Z3056 60),(R (R Z7445 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R (R Z614 u80 80) u108 108),(R (R Z4354 u56 56) u120 120),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1350,Z5127,Z1350,Z1350⟩,⟨Z2001,(R (R (R Z5792 u56 56) u103 103) u120 120),Z2001,Z2001⟩⟩,⟨⟨Z173,Z3489,(R (R Z7590 u44 44) u108 108),Z173⟩,⟨Z981,Z4656,Z981,Z981⟩,⟨Z1441,Z5363,Z1441,Z1441⟩,⟨(R Z2212 u44 44),(R (R Z6811 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩⟩,⟨⟨Z310,Z3710,Z7743,Z310⟩,⟨Z1102,(R Z4824 u126 126),Z1102,Z1102⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R (R Z5504 u56 56) u120 120) u126 126),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2497 49),Z6987,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z477,(R (R Z4034 u56 56) u120 120),Z477,Z477⟩,⟨Z1203,Z4979,Z1203,Z1203⟩,⟨(R Z1844 u44 44),Z5638,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7258 u44 44) u108 108),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u128 (R u127 Z3246 127) 128),(R (R (R (R Z7468 u16 16) u44 44) u80 80) u108 108),(R u1 Z42 1)⟩,⟨(R (R Z721 u77 77) u80 80),Z4430,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨Z1380,Z5150,Z1380,Z1380⟩,⟨(R Z2054 u56 56),(R (R (R Z5828 u56 56) u103 103) u120 120),(R Z2054 u56 56),(R Z2054 u56 56)⟩⟩,⟨⟨Z189,Z3545,Z7624,Z189⟩,⟨Z999,Z4733,Z999,Z999⟩,⟨(R u29 Z1469 29),(R Z5392 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2303 45),(R (R Z6841 u44 44) u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z354,Z3760,(R (R Z7778 u44 44) u108 108),Z354⟩,⟨Z1131,Z4854,Z1131,Z1131⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5538 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2521 113),(R (R (R (R Z7075 u16 16) u44 44) u80 80) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z502,Z4094,Z502,Z502⟩,⟨Z1233,(R Z5019 u126 126),Z1233,Z1233⟩,⟨(R Z1870 u108 108),(R (R Z5676 u56 56) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2754,Z7345,Z2754,Z2754⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3339,Z7498,(R u1 Z89 1)⟩,⟨Z883,Z4519,Z883,Z883⟩,⟨Z1402,(R Z5181 u126 126),Z1402,Z1402⟩,⟨(R u109 Z2115 109),Z6736,(R u109 Z2115 109),(R u109 Z2115 109)⟩⟩,⟨⟨Z255,Z3594,Z7664,Z255⟩,⟨Z1022,Z4756,Z1022,Z1022⟩,⟨(R u29 Z1503 29),Z5438,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2336 45),Z6875,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z382,Z3854,Z382,Z382⟩,⟨Z1148,(R (R Z4894 u56 56) u120 120),Z1148,Z1148⟩,⟨Z1759,(R (R (R Z5582 u56 56) u120 120) u126 126),Z1759,Z1759⟩,⟨(R u113 Z2553 113),Z7115,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u15 Z530 15),Z4147,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1278,Z5074,Z1278,Z1278⟩,⟨Z1943,Z5719,Z1943,Z1943⟩,⟨(R u113 Z2927 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3432,(R (R Z7549 u44 44) u108 108),(R u65 Z127 65)⟩,⟨Z932,Z4595,Z932,Z932⟩,⟨Z1419,Z5334,Z1419,Z1419⟩,⟨Z2171,(R (R Z6785 u16 16) u80 80),Z2171,Z2171⟩⟩,⟨⟨Z287,Z3644,(R (R Z7705 u44 44) u108 108),Z287⟩,⟨Z1038,(R (R Z4795 u56 56) u120 120),Z1038,Z1038⟩,⟨(R u29 Z1554 29),Z5466,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R (R (R (R Z6939 u16 16) u44 44) u80 80) u108 108),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩⟩,⟨⟨(R u1 Z415 1),Z3879,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1182,Z4941,Z1182,Z1182⟩,⟨(R Z1813 u103 103),Z5610,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2603 113),(R (R Z7190 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z565,Z4270,Z565,Z565⟩,⟨Z1328,Z5095,Z1328,Z1328⟩,⟨Z1968,(R (R (R Z5748 u56 56) u120 120) u126 126),Z1968,Z1968⟩,⟨(R Z2996 u124 124),(R (R Z7426 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u60 Z3008 60),(R (R Z7431 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R Z586 u16 16),(R Z4308 u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1335,(R Z5107 u103 103),Z1335,Z1335⟩,⟨Z1974,(R (R (R Z5764 u56 56) u103 103) u120 120),Z1974,Z1974⟩⟩,⟨⟨Z141,Z3454,Z7570,Z141⟩,⟨Z957,(R Z4614 u126 126),Z957,Z957⟩,⟨Z1424,Z5341,Z1424,Z1424⟩,⟨Z2182,(R (R Z6790 u16 16) u80 80),Z2182,Z2182⟩⟩,⟨⟨Z292,Z3675,(R (R Z7713 u44 44) u108 108),Z292⟩,⟨(R u29 Z1044 29),Z4802,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z5479 u126 126),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨Z2435,Z6947,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z447 65),Z3990,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1190,(R Z4950 u126 126),Z1190,Z1190⟩,⟨Z1819,Z5618,Z1819,Z1819⟩,⟨(R u113 Z2614 113),(R (R (R (R Z7195 u16 16) u44 44) u80 80) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R Z7450 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z689,(R Z4364 u126 126),Z689,Z689⟩,⟨Z1356,(R (R Z5134 u56 56) u120 120),Z1356,Z1356⟩,⟨Z2032,(R Z5800 u126 126),Z2032,Z2032⟩⟩,⟨⟨Z178,Z3498,Z7606,Z178⟩,⟨Z988,(R Z4668 u126 126),Z988,Z988⟩,⟨Z1450,(R (R Z5369 u56 56) u120 120),Z1450,Z1450⟩,⟨Z2232,Z6821,Z2232,Z2232⟩⟩,⟨⟨(R u15 Z320 15),Z3719,(R (R Z7750 u44 44) u108 108),(R u15 Z320 15)⟩,⟨Z1114,Z4833,Z1114,Z1114⟩,⟨Z1643,(R (R Z5517 u56 56) u120 120),Z1643,Z1643⟩,⟨(R u113 Z2509 113),(R (R Z7016 u44 44) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z488,(R Z4043 u126 126),Z488,Z488⟩,⟨Z1212,(R Z4989 u126 126),Z1212,Z1212⟩,⟨Z1851,(R (R (R Z5648 u56 56) u120 120) u126 126),Z1851,Z1851⟩,⟨(R u49 Z2682 49),(R (R Z7295 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3317,(R (R Z7474 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R Z4453 u56 56) u120 120),(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨Z1385,Z5159,Z1385,Z1385⟩,⟨Z2071,(R (R Z5843 u56 56) u120 120),Z2071,Z2071⟩⟩,⟨⟨Z194,Z3564,Z7638,Z194⟩,⟨Z1004,Z4740,Z1004,Z1004⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5401 u126 126),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2318 109),(R (R Z6856 u44 44) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z363,Z3767,(R (R Z7799 u44 44) u108 108),Z363⟩,⟨Z1137,(R Z4866 u126 126),Z1137,Z1137⟩,⟨Z1730,(R (R Z5555 u56 56) u120 120),Z1730,Z1730⟩,⟨(R u49 Z2526 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z507,(R (R Z4107 u56 56) u120 120),Z507,Z507⟩,⟨Z1244,(R Z5030 u103 103),Z1244,Z1244⟩,⟨(R u109 Z1906 109),(R (R Z5689 u56 56) u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7380 u44 44) u108 108),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3359,Z7509,(R u1 Z100 1)⟩,⟨Z907,(R (R Z4538 u56 56) u120 120),Z907,Z907⟩,⟨Z1408,Z5316,Z1408,Z1408⟩,⟨Z2133,Z6754,Z2133,Z2133⟩⟩,⟨⟨Z267,Z3616,(R (R Z7671 u44 44) u108 108),Z267⟩,⟨Z1027,Z4761,Z1027,Z1027⟩,⟨(R u29 Z1508 29),(R Z5446 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2357 109),(R (R Z6902 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z391,Z3861,Z391,Z391⟩,⟨Z1160,Z4909,Z1160,Z1160⟩,⟨Z1765,Z5593,Z1765,Z1765⟩,⟨(R u113 Z2558 113),(R (R Z7138 u44 44) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z546,Z4164,Z546,Z546⟩,⟨(R u93 Z1293 93),Z5081,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1951,(R Z5726 u103 103),Z1951,Z1951⟩,⟨Z2946,(R (R Z7414 u16 16) u80 80),Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3038 127),(R (R Z7436 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R (R Z591 u16 16) u44 44),Z4325,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1343,Z5116,Z1343,Z1343⟩,⟨Z1983,(R Z5772 u126 126),Z1983,Z1983⟩⟩,⟨⟨Z160,Z3460,Z7575,Z160⟩,⟨Z962,(R (R (R Z4634 u56 56) u103 103) u120 120),Z962,Z962⟩,⟨(R u60 Z1428 60),(R (R Z5348 u56 56) u120 120),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R Z2186 u108 108),(R (R Z6799 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩⟩,⟨⟨Z296,Z3688,Z7719,Z296⟩,⟨(R u93 Z1082 93),Z4813,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u93 Z1590 93),(R (R Z5486 u103 103) u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6963,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z460,Z4005,Z460,Z460⟩,⟨Z1196,(R Z4964 u126 126),Z1196,Z1196⟩,⟨Z1825,(R Z5625 u103 103),Z1825,Z1825⟩,⟨Z2626,Z7212,Z2626,Z2626⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3181 u61 61) u64 64),(R (R Z7456 u16 16) u80 80),Z35⟩,⟨(R (R Z695 u13 13) u16 16),(R Z4392 u103 103),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨Z1360,(R Z5140 u103 103),Z1360,Z1360⟩,⟨Z2039,(R Z5809 u126 126),Z2039,Z2039⟩⟩,⟨⟨Z182,Z3505,Z7610,Z182⟩,⟨Z992,(R (R Z4693 u56 56) u120 120),Z992,Z992⟩,⟨Z1460,(R (R Z5378 u56 56) u120 120),Z1460,Z1460⟩,⟨(R Z2238 u108 108),Z6830,(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩,⟨⟨(R Z347 u79 79),Z3737,Z7770,(R Z347 u79 79)⟩,⟨Z1120,Z4840,Z1120,Z1120⟩,⟨(R Z1653 u80 80),(R (R Z5528 u56 56) u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2513 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z495,Z4062,Z495,Z495⟩,⟨(R Z1224 u56 56),Z4997,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z1860,Z5656,Z1860,Z1860⟩,⟨(R u113 Z2713 113),(R (R (R (R Z7300 u16 16) u44 44) u80 80) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3323,(R (R Z7479 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4462 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1391,(R Z5165 u103 103),Z1391,Z1391⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R (R Z5858 u56 56) u120 120) u126 126),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z226 65),Z3574,Z7649,(R u65 Z226 65)⟩,⟨Z1008,Z4745,Z1008,Z1008⟩,⟨(R u93 Z1489 93),(R Z5410 u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2329,Z6861,Z2329,Z2329⟩⟩,⟨⟨Z372,Z3800,Z7809,Z372⟩,⟨Z1141,(R Z4876 u103 103),Z1141,Z1141⟩,⟨Z1750,(R (R Z5564 u103 103) u126 126),Z1750,Z1750⟩,⟨(R u49 Z2530 49),(R (R Z7100 u44 44) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z511,(R Z4116 u126 126),Z511,Z511⟩,⟨(R Z1251 u120 120),(R Z5040 u126 126),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1925,(R (R Z5698 u56 56) u120 120),Z1925,Z1925⟩,⟨Z2787,(R (R Z7400 u16 16) u80 80),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3392,Z7517,(R u1 Z104 1)⟩,⟨Z922,Z4556,Z922,Z922⟩,⟨Z1412,(R (R Z5323 u56 56) u120 120),Z1412,Z1412⟩,⟨Z2156,(R (R Z6764 u16 16) u80 80),Z2156,Z2156⟩⟩,⟨⟨Z277,Z3620,Z7685,Z277⟩,⟨Z1031,Z4785,Z1031,Z1031⟩,⟨(R u93 Z1528 93),Z5455,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2364 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z400 u80 80),Z3868,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1172,(R Z4913 u103 103),Z1172,Z1172⟩,⟨Z1788,Z5599,Z1788,Z1788⟩,⟨(R u49 Z2586 49),Z7149,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z558,(R (R Z4176 u56 56) u120 120),Z558,Z558⟩,⟨Z1309,(R Z5086 u126 126),Z1309,Z1309⟩,⟨Z1957,(R (R Z5734 u56 56) u120 120),Z1957,Z1957⟩,⟨(R u60 Z2962 60),(R (R Z7418 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3045,(R (R Z7441 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z605,Z4342,Z605,Z605⟩,⟨Z1347,Z5121,Z1347,Z1347⟩,⟨Z1996,(R (R (R Z5784 u56 56) u120 120) u126 126),Z1996,Z1996⟩⟩,⟨⟨Z166,Z3465,Z7583,Z166⟩,⟨Z970,(R (R Z4643 u103 103) u126 126),Z970,Z970⟩,⟨(R u60 Z1432 60),(R Z5355 u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2209,Z6806,Z2209,Z2209⟩⟩,⟨⟨Z300,Z3699,Z7738,Z300⟩,⟨Z1095,Z4820,Z1095,Z1095⟩,⟨(R Z1627 u16 16),(R Z5492 u126 126),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u128 Z2475 128),Z6977,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z472,Z4023,Z472,Z472⟩,⟨Z1200,Z4974,Z1200,Z1200⟩,⟨Z1834,Z5632,Z1834,Z1834⟩,⟨Z2664,Z7249,Z2664,Z2664⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u128 (R u127 Z3243 127) 128),(R (R Z7463 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R (R Z718 u77 77) u80 80),(R Z4416 u126 126),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨Z1370,(R Z5146 u126 126),Z1370,Z1370⟩,⟨Z2048,(R (R Z5821 u103 103) u126 126),Z2048,Z2048⟩⟩,⟨⟨Z186,Z3536,(R (R Z7615 u44 44) u108 108),Z186⟩,⟨Z996,(R (R (R Z4714 u56 56) u120 120) u126 126),Z996,Z996⟩,⟨(R Z1464 u124 124),(R Z5388 u126 126),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2297 45),Z6834,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3756,Z7774,(R (R Z351 u79 79) u103 103)⟩,⟨Z1125,(R Z4847 u126 126),Z1125,Z1125⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5535,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2517 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z499,Z4079,Z499,Z499⟩,⟨Z1229,(R (R Z5008 u56 56) u120 120),Z1229,Z1229⟩,⟨Z1867,Z5667,Z1867,Z1867⟩,⟨(R u113 Z2726 113),Z7329,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3333,(R (R Z7494 u44 44) u108 108),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4500 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1396,(R (R Z5174 u56 56) u120 120),Z1396,Z1396⟩,⟨(R u45 Z2090 45),Z6720,(R u45 Z2090 45),(R u45 Z2090 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3589,Z7661,(R u65 Z239 65)⟩,⟨Z1019,Z4753,Z1019,Z1019⟩,⟨Z1500,Z5432,Z1500,Z1500⟩,⟨(R u45 Z2333 45),(R (R Z6866 u44 44) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z378 u16 16),Z3816,(R (R Z7824 u44 44) u108 108),(R Z378 u16 16)⟩,⟨Z1145,(R (R Z4885 u56 56) u120 120),Z1145,Z1145⟩,⟨Z1755,(R (R Z5573 u56 56) u120 120),Z1755,Z1755⟩,⟨(R u113 Z2550 113),(R (R Z7111 u44 44) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z522,Z4136,Z522,Z522⟩,⟨(R u29 Z1255 29),(R (R Z5047 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1936,Z5712,Z1936,Z1936⟩,⟨Z2893,(R (R Z7405 u16 16) u80 80),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3412,(R (R Z7539 u44 44) u108 108),(R u65 Z118 65)⟩,⟨Z927,(R Z4582 u126 126),Z927,Z927⟩,⟨Z1416,Z5329,Z1416,Z1416⟩,⟨Z2161,(R (R Z6782 u16 16) u80 80),Z2161,Z2161⟩⟩,⟨⟨Z284,Z3639,Z7697,Z284⟩,⟨Z1035,Z4789,Z1035,Z1035⟩,⟨(R u93 Z1534 93),Z5459,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2384 45),(R (R Z6936 u16 16) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R Z404 u80 80),Z3876,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1179,Z4938,Z1179,Z1179⟩,⟨Z1800,Z5603,Z1800,Z1800⟩,⟨(R u49 Z2590 49),Z7164,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z562,Z4258,Z562,Z562⟩,⟨Z1322,Z5091,Z1322,Z1322⟩,⟨Z1965,(R Z5741 u126 126),Z1965,Z1965⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7423 u16 16) u80 80),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u60 Z3061 60),(R (R (R (R Z7446 u16 16) u44 44) u80 80) u108 108),(R u65 Z26 65)⟩,⟨(R Z615 u108 108),(R (R Z4355 u56 56) u120 120),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1352,(R Z5130 u103 103),Z1352,Z1352⟩,⟨Z2002,(R (R Z5794 u103 103) u126 126),Z2002,Z2002⟩⟩,⟨⟨Z174,Z3491,Z7592,Z174⟩,⟨Z983,(R (R Z4658 u56 56) u120 120),Z983,Z983⟩,⟨Z1442,Z5364,Z1442,Z1442⟩,⟨(R Z2214 u44 44),Z6812,(R Z2214 u44 44),(R Z2214 u44 44)⟩⟩,⟨⟨(R u15 Z314 15),Z3713,Z7745,(R u15 Z314 15)⟩,⟨Z1105,Z4826,Z1105,Z1105⟩,⟨(R (R Z1631 u16 16) u64 64),Z5510,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),(R (R Z6994 u44 44) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z478,(R (R Z4035 u56 56) u120 120),Z478,Z478⟩,⟨Z1204,Z4980,Z1204,Z1204⟩,⟨Z1845,(R (R Z5639 u56 56) u120 120),Z1845,Z1845⟩,⟨(R Z2677 u120 120),(R (R Z7272 u44 44) u108 108),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 Z3255 127),(R (R (R (R Z7469 u16 16) u44 44) u80 80) u108 108),(R u1 Z43 1)⟩,⟨(R Z722 u77 77),Z4436,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1381,(R (R Z5153 u56 56) u120 120),Z1381,Z1381⟩,⟨(R Z2055 u56 56),(R (R Z5830 u103 103) u126 126),(R Z2055 u56 56),(R Z2055 u56 56)⟩⟩,⟨⟨Z190,Z3546,Z7634,Z190⟩,⟨Z1000,Z4735,Z1000,Z1000⟩,⟨(R u29 Z1470 29),(R (R (R Z5393 u56 56) u103 103) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6845,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩⟩,⟨⟨Z356,Z3761,(R (R Z7779 u44 44) u108 108),Z356⟩,⟨Z1132,(R (R Z4855 u56 56) u120 120),Z1132,Z1132⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5540 u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2522,(R (R Z7076 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z503,Z4095,Z503,Z503⟩,⟨Z1235,(R Z5021 u103 103),Z1235,Z1235⟩,⟨Z1871,(R Z5680 u103 103),Z1871,Z1871⟩,⟨(R Z2757 u56 56),(R (R Z7346 u44 44) u108 108),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3341,Z7501,(R u1 Z90 1)⟩,⟨Z894,(R Z4521 u103 103),Z894,Z894⟩,⟨Z1403,(R (R Z5183 u56 56) u120 120),Z1403,Z1403⟩,⟨(R u109 Z2116 109),Z6737,(R u109 Z2116 109),(R u109 Z2116 109)⟩⟩,⟨⟨Z261,Z3596,Z7665,Z261⟩,⟨Z1023,Z4757,Z1023,Z1023⟩,⟨(R u29 Z1504 29),(R (R Z5439 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2337 45),(R (R Z6886 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z383,Z3855,Z383,Z383⟩,⟨Z1151,(R Z4896 u126 126),Z1151,Z1151⟩,⟨Z1760,Z5587,Z1760,Z1760⟩,⟨(R u113 Z2554 113),Z7120,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u15 Z531 15),Z4152,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u93 Z1281 93),Z5075,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1945,Z5720,Z1945,Z1945⟩,⟨(R u113 Z2933 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3433,Z7552,(R u65 Z128 65)⟩,⟨Z933,Z4596,Z933,Z933⟩,⟨(R u60 Z1420 60),Z5335,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2172,(R (R (R (R Z6786 u16 16) u44 44) u80 80) u108 108),Z2172,Z2172⟩⟩,⟨⟨Z288,Z3645,Z7707,Z288⟩,⟨Z1039,(R Z4797 u126 126),Z1039,Z1039⟩,⟨(R u29 Z1555 29),(R (R Z5469 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 (R u15 Z2397 15) 45),(R (R Z6940 u16 16) u80 80),(R u45 (R u15 Z2397 15) 45),(R u45 (R u15 Z2397 15) 45)⟩⟩,⟨⟨(R u65 Z434 65),Z3881,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1183,(R Z4944 u103 103),Z1183,Z1183⟩,⟨(R Z1814 u103 103),Z5612,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2604 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z567,(R (R Z4298 u56 56) u120 120),Z567,Z567⟩,⟨Z1329,Z5097,Z1329,Z1329⟩,⟨Z1969,(R Z5753 u103 103),Z1969,Z1969⟩,⟨(R Z2997 u126 126),(R (R (R (R Z7427 u16 16) u44 44) u80 80) u108 108),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u60 Z3009 60),(R (R Z7432 u16 16) u80 80),(R u1 Z7 1)⟩,⟨(R (R Z588 u16 16) u44 44),Z4314,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1336,Z5108,Z1336,Z1336⟩,⟨Z1975,(R (R Z5766 u103 103) u126 126),Z1975,Z1975⟩⟩,⟨⟨Z149,Z3455,(R (R Z7571 u44 44) u108 108),Z149⟩,⟨Z958,(R Z4615 u126 126),Z958,Z958⟩,⟨Z1425,Z5343,Z1425,Z1425⟩,⟨(R Z2183 u108 108),Z6793,(R Z2183 u108 108),(R Z2183 u108 108)⟩⟩,⟨⟨Z293,Z3677,(R (R Z7715 u44 44) u108 108),Z293⟩,⟨(R u93 Z1070 93),Z4806,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u93 Z1580 93),(R Z5481 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6948,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z452 65),Z3992,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1192,Z4954,Z1192,Z1192⟩,⟨Z1821,Z5619,Z1821,Z1821⟩,⟨(R u113 Z2615 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R Z7453 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R (R Z692 u13 13) u16 16),Z4370,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨Z1357,(R Z5136 u126 126),Z1357,Z1357⟩,⟨Z2034,(R (R Z5803 u56 56) u120 120),Z2034,Z2034⟩⟩,⟨⟨Z179,Z3500,Z7607,Z179⟩,⟨Z989,(R (R Z4678 u56 56) u120 120),Z989,Z989⟩,⟨Z1451,(R Z5371 u126 126),Z1451,Z1451⟩,⟨Z2235,(R (R Z6822 u44 44) u108 108),Z2235,Z2235⟩⟩,⟨⟨Z323,Z3722,(R (R Z7751 u44 44) u108 108),Z323⟩,⟨Z1116,(R (R Z4834 u56 56) u120 120),Z1116,Z1116⟩,⟨(R u128 Z1645 128),(R Z5524 u103 103),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u113 Z2510 113),(R (R Z7017 u44 44) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z489,(R Z4044 u126 126),Z489,Z489⟩,⟨Z1213,Z4991,Z1213,Z1213⟩,⟨Z1854,Z5653,Z1854,Z1854⟩,⟨(R u49 Z2688 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3319,(R (R Z7475 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R Z4454 u56 56) u120 120),(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨Z1388,Z5160,Z1388,Z1388⟩,⟨Z2074,(R Z5845 u126 126),Z2074,Z2074⟩⟩,⟨⟨(R u1 Z195 1),Z3566,Z7639,(R u1 Z195 1)⟩,⟨Z1005,Z4742,Z1005,Z1005⟩,⟨(R u93 Z1484 93),Z5403,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2319 109),Z6857,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z365,Z3773,(R (R Z7800 u44 44) u108 108),Z365⟩,⟨Z1138,Z4869,Z1138,Z1138⟩,⟨Z1735,(R Z5557 u126 126),Z1735,Z1735⟩,⟨(R u49 Z2527 49),Z7084,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z508,(R (R Z4108 u56 56) u120 120),Z508,Z508⟩,⟨Z1248,(R (R (R Z5032 u56 56) u103 103) u120 120),Z1248,Z1248⟩,⟨(R u109 Z1917 109),(R Z5691 u126 126),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2783 u120 120),(R (R Z7381 u44 44) u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3375,Z7512,(R u1 Z101 1)⟩,⟨Z908,(R (R Z4539 u56 56) u120 120),Z908,Z908⟩,⟨Z1409,Z5317,Z1409,Z1409⟩,⟨Z2136,Z6755,Z2136,Z2136⟩⟩,⟨⟨Z270,Z3617,Z7675,Z270⟩,⟨Z1028,(R (R Z4764 u56 56) u120 120),Z1028,Z1028⟩,⟨(R u29 Z1509 29),Z5447,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2359 109),Z6906,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z392,Z3863,Z392,Z392⟩,⟨Z1167,Z4910,Z1167,Z1167⟩,⟨Z1770,(R (R Z5594 u56 56) u120 120),Z1770,Z1770⟩,⟨Z2574,(R (R Z7145 u44 44) u108 108),Z2574,Z2574⟩⟩,⟨⟨Z547,Z4168,Z547,Z547⟩,⟨(R u93 Z1299 93),Z5082,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1953,(R (R (R Z5728 u56 56) u103 103) u120 120),Z1953,Z1953⟩,⟨(R u60 Z2947 60),(R (R Z7415 u16 16) u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3042 127),(R (R (R (R Z7437 u16 16) u44 44) u80 80) u108 108),(R u65 Z19 65)⟩,⟨Z593,Z4326,Z593,Z593⟩,⟨Z1344,Z5117,Z1344,Z1344⟩,⟨Z1984,(R (R Z5775 u56 56) u120 120),Z1984,Z1984⟩⟩,⟨⟨Z161,Z3462,Z7579,Z161⟩,⟨Z967,(R (R (R Z4635 u56 56) u103 103) u120 120),Z967,Z967⟩,⟨(R u60 Z1429 60),(R Z5350 u126 126),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2187,Z6800,Z2187,Z2187⟩⟩,⟨⟨Z297,Z3689,Z7724,Z297⟩,⟨(R u93 Z1083 93),Z4814,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5488,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6971,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z466,Z4007,Z466,Z466⟩,⟨Z1197,(R Z4971 u103 103),Z1197,Z1197⟩,⟨Z1828,(R Z5626 u103 103),Z1828,Z1828⟩,⟨Z2628,Z7224,Z2628,Z2628⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3182 u61 61) u64 64),(R (R Z7457 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z696 u13 13),Z4394,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨Z1365,Z5141,Z1365,Z1365⟩,⟨Z2041,(R (R (R Z5812 u56 56) u120 120) u126 126),Z2041,Z2041⟩⟩,⟨⟨Z183,Z3527,(R (R Z7612 u44 44) u108 108),Z183⟩,⟨Z993,(R (R Z4694 u56 56) u120 120),Z993,Z993⟩,⟨(R Z1461 u124 124),Z5383,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R Z2239 u108 108),Z6831,(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3738,Z7771,(R (R Z348 u79 79) u103 103)⟩,⟨Z1121,Z4842,Z1121,Z1121⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5530 u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2514 113),Z7060,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z496,Z4064,Z496,Z496⟩,⟨(R Z1226 u56 56),(R (R Z4998 u56 56) u120 120),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z1863,(R (R Z5659 u56 56) u120 120),Z1863,Z1863⟩,⟨(R u113 Z2714 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3325,(R (R Z7480 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4464 u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1393,(R Z5166 u103 103),Z1393,Z1393⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R (R Z5864 u56 56) u120 120) u126 126),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z227 65),Z3575,(R (R Z7653 u44 44) u108 108),(R u65 Z227 65)⟩,⟨Z1009,(R (R Z4747 u56 56) u120 120),Z1009,Z1009⟩,⟨(R u93 Z1490 93),(R (R (R Z5413 u56 56) u120 120) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2330 45),(R (R Z6863 u44 44) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z374 u16 16),Z3806,(R (R Z7818 u44 44) u108 108),(R Z374 u16 16)⟩,⟨Z1142,(R (R (R Z4879 u56 56) u103 103) u120 120),Z1142,Z1142⟩,⟨Z1751,Z5567,Z1751,Z1751⟩,⟨(R u49 Z2531 49),Z7101,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z512,Z4126,Z512,Z512⟩,⟨(R Z1252 u120 120),Z5042,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z1930,(R Z5700 u126 126),Z1930,Z1930⟩,⟨(R u127 Z2828 127),(R (R Z7401 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3393,Z7518,(R u65 Z115 65)⟩,⟨Z923,(R Z4560 u103 103),Z923,Z923⟩,⟨Z1413,(R Z5325 u126 126),Z1413,Z1413⟩,⟨(R Z2157 u44 44),(R (R Z6779 u16 16) u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩⟩,⟨⟨Z281,Z3632,Z7689,Z281⟩,⟨Z1032,Z4786,Z1032,Z1032⟩,⟨(R u93 Z1529 93),(R Z5456 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2381 u126 126),(R (R Z6933 u16 16) u80 80),(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨(R Z401 u80 80),Z3873,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1175,(R (R Z4917 u56 56) u120 120),Z1175,Z1175⟩,⟨Z1789,(R Z5600 u103 103),Z1789,Z1789⟩,⟨(R u49 Z2587 49),(R (R Z7152 u44 44) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z559 u79 79),(R Z4184 u126 126),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1310,Z5088,Z1310,Z1310⟩,⟨Z1960,(R Z5736 u126 126),Z1960,Z1960⟩,⟨Z2965,(R (R Z7419 u16 16) u80 80),Z2965,Z2965⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3049 u124 124),(R (R Z7442 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z612 u80 80),Z4344,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1348,(R (R Z5123 u56 56) u120 120),Z1348,Z1348⟩,⟨Z1998,(R Z5789 u103 103),Z1998,Z1998⟩⟩,⟨⟨Z167,Z3467,Z7584,Z167⟩,⟨Z979,(R (R Z4644 u103 103) u126 126),Z979,Z979⟩,⟨(R u60 Z1433 60),Z5358,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R Z2210 u44 44),Z6807,(R Z2210 u44 44),(R Z2210 u44 44)⟩⟩,⟨⟨(R u15 Z308 15),Z3703,(R (R Z7741 u44 44) u108 108),(R u15 Z308 15)⟩,⟨Z1096,Z4821,Z1096,Z1096⟩,⟨(R Z1628 u64 64),(R (R Z5495 u56 56) u120 120),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6979,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z475,Z4032,Z475,Z475⟩,⟨Z1201,(R (R Z4975 u56 56) u120 120),Z1201,Z1201⟩,⟨Z1837,Z5633,Z1837,Z1837⟩,⟨Z2670,Z7254,Z2670,Z2670⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u128 (R u127 Z3244 127) 128),(R (R Z7464 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R (R Z719 u77 77) u80 80),Z4422,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨Z1374,Z5148,Z1374,Z1374⟩,⟨(R Z2051 u56 56),(R Z5823 u103 103),(R Z2051 u56 56),(R Z2051 u56 56)⟩⟩,⟨⟨Z187,Z3540,Z7618,Z187⟩,⟨Z997,(R (R (R Z4715 u56 56) u120 120) u126 126),Z997,Z997⟩,⟨(R Z1465 u124 124),(R Z5390 u103 103),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2298 45),Z6835,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3758,(R (R Z7776 u44 44) u108 108),(R (R Z352 u79 79) u103 103)⟩,⟨Z1127,Z4850,Z1127,Z1127⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5536,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2518 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z500,Z4088,Z500,Z500⟩,⟨Z1230,Z5014,Z1230,Z1230⟩,⟨(R Z1868 u108 108),(R (R Z5668 u56 56) u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2731 u125 125),(R (R Z7336 u44 44) u108 108),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩⟩,⟨⟨⟨Z87,Z3335,Z7495,Z87⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4506 u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1400,(R Z5176 u126 126),Z1400,Z1400⟩,⟨Z2107,(R (R Z6733 u16 16) u80 80),Z2107,Z2107⟩⟩,⟨⟨(R Z244 u77 77),Z3591,Z7662,(R Z244 u77 77)⟩,⟨Z1020,Z4754,Z1020,Z1020⟩,⟨(R u29 Z1501 29),(R Z5435 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2334 45),Z6869,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z379 u16 16),Z3823,(R (R Z7825 u44 44) u108 108),(R Z379 u16 16)⟩,⟨Z1146,(R Z4887 u126 126),Z1146,Z1146⟩,⟨Z1756,(R (R Z5577 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u113 Z2551 113),Z7112,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u15 Z524 15),Z4138,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u29 Z1266 29),(R (R (R Z5052 u56 56) u120 120) u126 126),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1937,(R (R Z5713 u56 56) u120 120),Z1937,Z1937⟩,⟨(R u49 Z2895 49),(R (R Z7406 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3417,(R (R Z7546 u44 44) u108 108),(R u65 Z125 65)⟩,⟨Z930,(R Z4584 u126 126),Z930,Z930⟩,⟨(R u60 Z1417 60),(R Z5332 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2162 u44 44),(R (R Z6783 u16 16) u80 80),(R Z2162 u44 44),(R Z2162 u44 44)⟩⟩,⟨⟨Z285,Z3641,(R (R Z7698 u44 44) u108 108),Z285⟩,⟨Z1036,Z4790,Z1036,Z1036⟩,⟨(R Z1552 u126 126),(R (R Z5460 u56 56) u120 120),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 (R u15 Z2386 15) 45),(R (R Z6937 u16 16) u80 80),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩⟩,⟨⟨(R Z405 u80 80),Z3877,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1180,Z4939,Z1180,Z1180⟩,⟨Z1811,(R (R Z5604 u56 56) u120 120),Z1811,Z1811⟩,⟨(R u49 Z2591 49),(R (R Z7188 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z563 u79 79),Z4260,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1323,Z5093,Z1323,Z1323⟩,⟨Z1966,(R (R Z5743 u56 56) u120 120),Z1966,Z1966⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7424 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u60 Z3067 60),(R (R Z7447 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R (R Z616 u80 80) u108 108),(R (R Z4356 u56 56) u120 120),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1353,Z5131,Z1353,Z1353⟩,⟨Z2003,Z5796,Z2003,Z2003⟩⟩,⟨⟨Z175,Z3493,Z7597,Z175⟩,⟨Z984,(R (R Z4659 u56 56) u120 120),Z984,Z984⟩,⟨Z1444,(R Z5365 u103 103),Z1444,Z1444⟩,⟨Z2229,Z6813,Z2229,Z2229⟩⟩,⟨⟨(R u15 Z315 15),Z3715,Z7746,(R u15 Z315 15)⟩,⟨Z1107,Z4827,Z1107,Z1107⟩,⟨(R (R Z1632 u16 16) u64 64),Z5512,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),Z7001,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z483,(R (R Z4036 u56 56) u120 120),Z483,Z483⟩,⟨Z1206,Z4981,Z1206,Z1206⟩,⟨Z1847,(R Z5641 u126 126),Z1847,Z1847⟩,⟨(R Z2678 u124 124),Z7284,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 (R Z3263 u125 125) 127),(R (R (R (R Z7470 u16 16) u44 44) u80 80) u108 108),(R u1 Z44 1)⟩,⟨(R u15 Z741 15),Z4442,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1382,(R Z5155 u126 126),Z1382,Z1382⟩,⟨(R Z2056 u56 56),(R (R (R (R Z5833 u56 56) u103 103) u120 120) u126 126),(R Z2056 u56 56),(R Z2056 u56 56)⟩⟩,⟨⟨Z191,Z3547,Z7635,Z191⟩,⟨Z1001,Z4737,Z1001,Z1001⟩,⟨(R u29 Z1473 29),(R (R Z5395 u103 103) u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2313 109),Z6848,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z357,Z3762,(R (R Z7780 u44 44) u108 108),Z357⟩,⟨Z1133,(R Z4857 u126 126),Z1133,Z1133⟩,⟨Z1712,Z5542,Z1712,Z1712⟩,⟨(R u49 Z2523 49),(R (R Z7077 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z504,Z4099,Z504,Z504⟩,⟨Z1238,Z5023,Z1238,Z1238⟩,⟨(R u45 Z1873 45),(R (R (R Z5683 u56 56) u103 103) u120 120),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2770,(R (R Z7363 u44 44) u108 108),Z2770,Z2770⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3351,(R (R Z7505 u44 44) u108 108),(R u1 Z91 1)⟩,⟨Z900,(R Z4523 u103 103),Z900,Z900⟩,⟨Z1404,(R Z5185 u126 126),Z1404,Z1404⟩,⟨(R u109 Z2121 109),(R (R Z6741 u44 44) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩⟩,⟨⟨Z262,Z3613,(R (R Z7667 u44 44) u108 108),Z262⟩,⟨Z1024,Z4758,Z1024,Z1024⟩,⟨(R u29 Z1505 29),(R Z5441 u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2338 45),Z6890,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z385,Z3858,Z385,Z385⟩,⟨Z1154,(R (R (R Z4899 u56 56) u120 120) u126 126),Z1154,Z1154⟩,⟨Z1761,Z5588,Z1761,Z1761⟩,⟨(R u113 Z2555 113),Z7122,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z536,(R Z4160 u103 103),Z536,Z536⟩,⟨(R u93 Z1286 93),Z5077,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1946,(R (R Z5721 u56 56) u120 120),Z1946,Z1946⟩,⟨(R u113 Z2934 113),(R (R Z7411 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3434,Z7554,(R u65 Z129 65)⟩,⟨Z934,(R (R Z4606 u56 56) u120 120),Z934,Z934⟩,⟨Z1421,(R (R Z5336 u56 56) u120 120),Z1421,Z1421⟩,⟨Z2179,(R (R Z6787 u16 16) u80 80),Z2179,Z2179⟩⟩,⟨⟨Z289,Z3649,Z7709,Z289⟩,⟨Z1040,Z4799,Z1040,Z1040⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z5471 u126 126),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u109 Z2409 109),(R (R Z6941 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z440 65),Z3980,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1184,Z4945,Z1184,Z1184⟩,⟨Z1815,(R (R Z5613 u56 56) u120 120),Z1815,Z1815⟩,⟨(R u113 Z2605 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z568,(R (R Z4299 u56 56) u120 120),Z568,Z568⟩,⟨Z1330,(R (R Z5098 u56 56) u120 120),Z1330,Z1330⟩,⟨Z1971,Z5754,Z1971,Z1971⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R Z7428 u16 16) u80 80),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3025 u63 63),(R (R Z7434 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R Z589 u44 44),Z4318,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1337,Z5109,Z1337,Z1337⟩,⟨Z1976,Z5768,Z1976,Z1976⟩⟩,⟨⟨Z158,Z3456,Z7572,Z158⟩,⟨Z959,(R Z4616 u126 126),Z959,Z959⟩,⟨(R u60 Z1426 60),(R Z5344 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2184 u108 108),Z6794,(R Z2184 u108 108),(R Z2184 u108 108)⟩⟩,⟨⟨Z294,Z3680,(R (R Z7716 u44 44) u108 108),Z294⟩,⟨(R u93 Z1076 93),(R (R Z4809 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u93 Z1581 93),(R Z5483 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6956,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨(R Z455 u77 77),Z3994,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1193,(R Z4958 u103 103),Z1193,Z1193⟩,⟨Z1822,(R (R Z5621 u56 56) u120 120),Z1822,Z1822⟩,⟨(R u113 Z2616 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3179 u61 61) u64 64),(R (R (R (R Z7454 u16 16) u44 44) u80 80) u108 108),(R u65 Z32 65)⟩,⟨(R (R Z693 u13 13) u16 16),Z4378,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨Z1358,Z5138,Z1358,Z1358⟩,⟨Z2035,(R Z5805 u126 126),Z2035,Z2035⟩⟩,⟨⟨Z180,Z3501,Z7608,Z180⟩,⟨Z990,(R (R Z4679 u56 56) u120 120),Z990,Z990⟩,⟨Z1453,Z5375,Z1453,Z1453⟩,⟨(R Z2236 u108 108),Z6823,(R Z2236 u108 108),(R Z2236 u108 108)⟩⟩,⟨⟨Z329,Z3733,Z7760,Z329⟩,⟨Z1118,(R Z4836 u126 126),Z1118,Z1118⟩,⟨(R u128 Z1647 128),Z5525,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u113 Z2511 113),(R (R Z7019 u44 44) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z491,Z4050,Z491,Z491⟩,⟨Z1215,(R Z4994 u103 103),Z1215,Z1215⟩,⟨Z1856,Z5654,Z1856,Z1856⟩,⟨(R Z2705 u61 61),(R (R Z7298 u16 16) u80 80),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3320,(R (R Z7476 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R u15 (R Z750 u13 13) 15),(R (R Z4455 u56 56) u120 120),(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨Z1389,(R (R Z5161 u56 56) u120 120),Z1389,Z1389⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R (R Z5848 u56 56) u120 120) u126 126),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z207 1),Z3569,Z7640,(R u1 Z207 1)⟩,⟨Z1006,(R Z4743 u103 103),Z1006,Z1006⟩,⟨(R u93 Z1485 93),(R (R Z5404 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2322 109),Z6858,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z366,Z3793,(R (R Z7801 u44 44) u108 108),Z366⟩,⟨Z1139,(R (R Z4872 u56 56) u120 120),Z1139,Z1139⟩,⟨Z1736,(R Z5561 u103 103),Z1736,Z1736⟩,⟨(R u49 Z2528 49),Z7095,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z509,(R Z4114 u126 126),Z509,Z509⟩,⟨(R Z1249 u120 120),(R (R Z5034 u103 103) u126 126),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R Z1920 u103 103),(R (R Z5694 u56 56) u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z7398 u16 16) u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3385,Z7513,(R u1 Z102 1)⟩,⟨Z920,(R (R Z4540 u56 56) u120 120),Z920,Z920⟩,⟨Z1410,Z5318,Z1410,Z1410⟩,⟨Z2145,Z6756,Z2145,Z2145⟩⟩,⟨⟨Z275,Z3618,Z7678,Z275⟩,⟨Z1029,(R Z4766 u126 126),Z1029,Z1029⟩,⟨(R u29 Z1510 29),(R (R Z5450 u56 56) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2360 109),Z6911,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z395,Z3864,Z395,Z395⟩,⟨Z1169,Z4911,Z1169,Z1169⟩,⟨Z1786,(R Z5596 u126 126),Z1786,Z1786⟩,⟨(R u49 Z2578 49),Z7147,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z548,(R (R Z4174 u56 56) u120 120),Z548,Z548⟩,⟨Z1304,Z5083,Z1304,Z1304⟩,⟨Z1954,(R (R Z5730 u103 103) u126 126),Z1954,Z1954⟩,⟨(R u60 Z2958 60),(R (R (R (R Z7416 u16 16) u44 44) u80 80) u108 108),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3043 127),(R (R Z7438 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z594,Z4327,Z594,Z594⟩,⟨Z1345,Z5118,Z1345,Z1345⟩,⟨Z1987,(R Z5777 u126 126),Z1987,Z1987⟩⟩,⟨⟨Z164,Z3463,Z7580,Z164⟩,⟨Z968,(R (R (R Z4636 u56 56) u103 103) u120 120),Z968,Z968⟩,⟨Z1430,Z5352,Z1430,Z1430⟩,⟨(R Z2188 u108 108),Z6801,(R Z2188 u108 108),(R Z2188 u108 108)⟩⟩,⟨⟨Z298,Z3691,Z7733,Z298⟩,⟨(R u93 Z1088 93),Z4815,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5489,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z6975 u44 44) u108 108),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z470,(R Z4020 u103 103),Z470,Z470⟩,⟨Z1198,Z4972,Z1198,Z1198⟩,⟨Z1830,(R (R (R Z5628 u56 56) u103 103) u120 120),Z1830,Z1830⟩,⟨(R u60 Z2648 60),Z7245,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3183 u61 61),(R (R (R (R Z7461 u16 16) u44 44) u80 80) u108 108),(R u1 Z37 1)⟩,⟨Z714,(R (R Z4406 u56 56) u120 120),Z714,Z714⟩,⟨Z1368,Z5142,Z1368,Z1368⟩,⟨Z2043,(R Z5817 u103 103),Z2043,Z2043⟩⟩,⟨⟨Z184,Z3528,(R (R Z7613 u44 44) u108 108),Z184⟩,⟨Z994,(R (R Z4695 u56 56) u120 120),Z994,Z994⟩,⟨(R Z1462 u124 124),Z5385,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R Z2240 u108 108),(R (R Z6832 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨(R Z349 u103 103),Z3739,Z7772,(R Z349 u103 103)⟩,⟨Z1122,Z4844,Z1122,Z1122⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5532,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2515 113),(R (R Z7070 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z497,Z4070,Z497,Z497⟩,⟨(R Z1227 u56 56),(R Z5000 u126 126),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R Z1865 u108 108),(R Z5661 u126 126),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2719 113),Z7315,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3328,Z7489,(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4481 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1394,(R (R (R Z5168 u56 56) u103 103) u120 120),Z1394,Z1394⟩,⟨Z2083,Z6714,Z2083,Z2083⟩⟩,⟨⟨(R u65 Z232 65),Z3578,Z7657,(R u65 Z232 65)⟩,⟨Z1017,(R Z4749 u126 126),Z1017,Z1017⟩,⟨(R u93 Z1493 93),Z5420,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2331 45),(R (R Z6864 u44 44) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z375 u16 16),Z3810,(R (R Z7820 u44 44) u108 108),(R Z375 u16 16)⟩,⟨Z1143,(R (R Z4881 u103 103) u126 126),Z1143,Z1143⟩,⟨Z1752,(R (R Z5568 u56 56) u120 120),Z1752,Z1752⟩,⟨(R u49 Z2532 49),Z7104,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u15 Z518 15),Z4128,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1253 u120 120),(R (R Z5043 u56 56) u120 120),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z1931,(R (R (R Z5703 u56 56) u120 120) u126 126),Z1931,Z1931⟩,⟨(R u127 Z2831 127),(R (R Z7402 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3395,Z7519,(R u65 Z116 65)⟩,⟨Z924,(R (R Z4575 u56 56) u120 120),Z924,Z924⟩,⟨Z1414,Z5327,Z1414,Z1414⟩,⟨(R Z2159 u44 44),(R (R Z6780 u16 16) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩⟩,⟨⟨Z282,Z3633,(R (R Z7690 u44 44) u108 108),Z282⟩,⟨Z1033,Z4787,Z1033,Z1033⟩,⟨(R u93 Z1531 93),Z5457,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2382,(R (R Z6934 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨Z402,Z3874,Z402,Z402⟩,⟨Z1177,(R Z4919 u126 126),Z1177,Z1177⟩,⟨Z1791,Z5601,Z1791,Z1791⟩,⟨(R u49 Z2588 49),(R (R Z7153 u44 44) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z560 u79 79),Z4254,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1311,Z5089,Z1311,Z1311⟩,⟨Z1962,Z5738,Z1962,Z1962⟩,⟨Z2982,(R (R Z7420 u16 16) u80 80),Z2982,Z2982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u60 Z3054 60),(R (R Z7444 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R (R Z613 u80 80) u108 108),Z4346,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1349,(R Z5125 u126 126),Z1349,Z1349⟩,⟨Z1999,(R Z5790 u103 103),Z1999,Z1999⟩⟩,⟨⟨Z172,Z3488,Z7589,Z172⟩,⟨Z980,Z4651,Z980,Z980⟩,⟨Z1440,(R (R Z5359 u56 56) u120 120),Z1440,Z1440⟩,⟨(R Z2211 u44 44),Z6810,(R Z2211 u44 44),(R Z2211 u44 44)⟩⟩,⟨⟨(R u15 Z309 15),Z3708,Z7742,(R u15 Z309 15)⟩,⟨Z1101,(R (R Z4822 u56 56) u120 120),Z1101,Z1101⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5499 u56 56) u120 120),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2493 49),Z6984,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z476,(R (R Z4033 u56 56) u120 120),Z476,Z476⟩,⟨Z1202,(R Z4977 u126 126),Z1202,Z1202⟩,⟨(R Z1839 u44 44),(R (R Z5634 u56 56) u120 120),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R Z2675 u120 120) u124 124),Z7257,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u128 (R u127 Z3245 127) 128),(R (R Z7465 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R (R Z720 u77 77) u80 80),Z4426,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨Z1375,(R Z5149 u103 103),Z1375,Z1375⟩,⟨Z2052,(R (R (R Z5824 u56 56) u103 103) u120 120),Z2052,Z2052⟩⟩,⟨⟨Z188,Z3542,Z7620,Z188⟩,⟨Z998,(R (R (R Z4716 u56 56) u120 120) u126 126),Z998,Z998⟩,⟨(R u29 Z1468 29),(R Z5391 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2302 45),Z6840,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z353,Z3759,(R (R Z7777 u44 44) u108 108),Z353⟩,⟨Z1128,Z4852,Z1128,Z1128⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5537,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2519 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z501,(R Z4089 u103 103),Z501,Z501⟩,⟨Z1232,(R (R Z5017 u56 56) u120 120),Z1232,Z1232⟩,⟨(R Z1869 u108 108),(R Z5672 u103 103),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2734,Z7340,Z2734,Z2734⟩⟩⟩,⟨⟨⟨Z88,Z3337,Z7496,Z88⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4508 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1401,(R (R Z5179 u56 56) u120 120),Z1401,Z1401⟩,⟨(R u109 Z2110 109),Z6735,(R u109 Z2110 109),(R u109 Z2110 109)⟩⟩,⟨⟨Z247,Z3593,Z7663,Z247⟩,⟨Z1021,Z4755,Z1021,Z1021⟩,⟨(R u29 Z1502 29),Z5437,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2335 45),Z6871,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z380,Z3830,(R (R Z7830 u44 44) u108 108),Z380⟩,⟨Z1147,(R (R Z4890 u56 56) u120 120),Z1147,Z1147⟩,⟨Z1758,(R Z5579 u126 126),Z1758,Z1758⟩,⟨(R u113 Z2552 113),Z7113,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u15 Z525 15),Z4144,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u29 Z1267 29),Z5073,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1940,Z5718,Z1940,Z1940⟩,⟨(R u113 Z2921 113),(R (R Z7407 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3424,(R (R Z7547 u44 44) u108 108),(R u65 Z126 65)⟩,⟨Z931,Z4594,Z931,Z931⟩,⟨Z1418,Z5333,Z1418,Z1418⟩,⟨Z2170,(R (R Z6784 u16 16) u80 80),Z2170,Z2170⟩⟩,⟨⟨Z286,Z3642,Z7699,Z286⟩,⟨Z1037,Z4792,Z1037,Z1037⟩,⟨Z1553,(R Z5462 u126 126),Z1553,Z1553⟩,⟨(R u45 Z2393 45),(R (R Z6938 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u1 Z408 1),Z3878,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1181,Z4940,Z1181,Z1181⟩,⟨(R Z1812 u103 103),(R Z5606 u126 126),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2602 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z564 u79 79),Z4262,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1327,(R Z5094 u103 103),Z1327,Z1327⟩,⟨Z1967,(R Z5745 u126 126),Z1967,Z1967⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R Z7425 u16 16) u80 80),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R u60 Z3074 60) u64 64),(R (R Z7448 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R (R Z617 u80 80) u108 108),(R Z4361 u126 126),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1354,Z5132,Z1354,Z1354⟩,⟨Z2030,Z5797,Z2030,Z2030⟩⟩,⟨⟨Z176,Z3495,(R (R Z7598 u44 44) u108 108),Z176⟩,⟨Z985,(R (R Z4660 u56 56) u120 120),Z985,Z985⟩,⟨Z1445,Z5366,Z1445,Z1445⟩,⟨Z2230,Z6815,Z2230,Z2230⟩⟩,⟨⟨(R u15 Z317 15),Z3716,(R (R Z7748 u44 44) u108 108),(R u15 Z317 15)⟩,⟨Z1108,(R Z4830 u103 103),Z1108,Z1108⟩,⟨(R u128 Z1639 128),Z5515,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u113 Z2507 113),(R (R Z7002 u44 44) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z484,(R Z4041 u126 126),Z484,Z484⟩,⟨Z1207,(R Z4983 u103 103),Z1207,Z1207⟩,⟨Z1848,(R (R Z5643 u56 56) u120 120),Z1848,Z1848⟩,⟨(R (R Z2679 u120 120) u124 124),Z7290,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u128 (R u127 Z3300 127) 128),(R (R (R (R Z7471 u16 16) u44 44) u80 80) u108 108),(R u1 Z45 1)⟩,⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4444,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨Z1383,(R Z5157 u103 103),Z1383,Z1383⟩,⟨Z2067,(R (R Z5839 u56 56) u120 120),Z2067,Z2067⟩⟩,⟨⟨Z192,Z3560,(R (R Z7636 u44 44) u108 108),Z192⟩,⟨Z1002,Z4738,Z1002,Z1002⟩,⟨(R u29 Z1474 29),Z5398,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2314 109),(R (R Z6849 u44 44) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z359,Z3763,(R (R Z7797 u44 44) u108 108),Z359⟩,⟨Z1134,Z4859,Z1134,Z1134⟩,⟨Z1723,(R (R Z5547 u56 56) u120 120),Z1723,Z1723⟩,⟨(R u49 Z2524 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z505,(R (R Z4105 u56 56) u120 120),Z505,Z505⟩,⟨Z1239,(R (R Z5025 u56 56) u120 120),Z1239,Z1239⟩,⟨(R u45 Z1885 45),(R (R Z5685 u103 103) u126 126),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2779,Z7375,Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3352,Z7506,(R u1 Z92 1)⟩,⟨Z905,Z4527,Z905,Z905⟩,⟨Z1406,(R (R (R Z5188 u56 56) u120 120) u126 126),Z1406,Z1406⟩,⟨(R u109 Z2122 109),Z6742,(R u109 Z2122 109),(R u109 Z2122 109)⟩⟩,⟨⟨Z263,Z3614,(R (R Z7668 u44 44) u108 108),Z263⟩,⟨Z1025,Z4759,Z1025,Z1025⟩,⟨(R u29 Z1506 29),Z5443,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2339 45),Z6893,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z386,Z3859,Z386,Z386⟩,⟨Z1155,Z4905,Z1155,Z1155⟩,⟨Z1762,(R Z5590 u103 103),Z1762,Z1762⟩,⟨(R u113 Z2556 113),(R (R Z7130 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z541,Z4162,Z541,Z541⟩,⟨(R u93 Z1287 93),Z5078,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1948,(R Z5723 u126 126),Z1948,Z1948⟩,⟨(R u113 Z2939 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3451,Z7558,(R u65 Z130 65)⟩,⟨Z936,(R (R Z4607 u56 56) u120 120),Z936,Z936⟩,⟨(R u60 Z1422 60),(R Z5338 u126 126),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2180,(R (R Z6788 u16 16) u80 80),Z2180,Z2180⟩⟩,⟨⟨Z290,Z3656,Z7710,Z290⟩,⟨Z1041,Z4800,Z1041,Z1041⟩,⟨(R u29 Z1564 29),Z5476,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z6942 u16 16) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3988,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1186,Z4947,Z1186,Z1186⟩,⟨(R Z1817 u103 103),(R Z5615 u126 126),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2612 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z573,(R (R Z4300 u56 56) u120 120),Z573,Z573⟩,⟨Z1332,(R Z5100 u126 126),Z1332,Z1332⟩,⟨Z1972,(R (R Z5757 u56 56) u120 120),Z1972,Z1972⟩,⟨Z2999,(R (R Z7429 u16 16) u80 80),Z2999,Z2999⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40690 ok40690)
