import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s25109 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375485) (lf 57349) (lf 57349)) (node (lf 130303739076749) (lf 15033565280) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762974726248130400632900) (lf 918844280381472840) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856913457) (lf 6051198666989325418510) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11476787339) (lf 918821190502998046) (lf 11476787339) (lf 11476787339)) (node (lf 135802102669479) (lf 131951865233436) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056413) (lf 129752774959212) (lf 2056413) (lf 2056413)) (node (lf 2056435) (lf 1071946878650023972) (lf 2056435) (lf 2056435))) (node (node (lf 99516339626131) (lf 109964249645128) (lf 99516339626131) (lf 99516339626131)) (node (lf 8523341855) (lf 900815594260594734) (lf 8523341855) (lf 8523341855)) (node (lf 140752589668572) (lf 1107970730551590934) (lf 140752589668572) (lf 140752589668572)) (node (lf 3162383) (lf 9076861034940148318264) (lf 3162383) (lf 3162383))) (node (node (lf 6509813789) (lf 109962438246472) (lf 6509813789) (lf 6509813789)) (node (lf 13758980235) (lf 11543363628) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404873) (lf 135247849619483) (lf 132506789404873) (lf 132506789404873)) (lf 3375437))) (node (node (node (lf 2483200005) (lf 13087604880) (lf 2483200005) (lf 2483200005)) (node (lf 105015105872015) (lf 918826693429919772) (lf 105015105872015) (lf 105015105872015)) (node (lf 65426915254343) (lf 8265096220299510841420) (lf 65426915254343) (lf 65426915254343)) (node (lf 140753663541480) (lf 1071934784022118414) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 112709673787525) (lf 11274928163) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416622761) (lf 7379508364282998194206) (lf 12416622761) (lf 12416622761)) (node (lf 6510321693) (lf 972862741059141644) (lf 6510321693) (lf 6510321693)) (node (lf 9335178535360133824700) (lf 972867685371740196) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10671546515) (lf 1144026463994478659) (lf 10671546515) (lf 10671546515)) (node (lf 17181409464) (lf 954873083440300104) (lf 17181409464) (lf 17181409464)) (node (lf 1892515) (lf 91269867634726) (lf 1892515) (lf 1892515)) (node (lf 3408159) (lf 1099005860212703300) (lf 3408159) (lf 3408159))) (node (node (lf 6641602578041397330052) (lf 1135001673762045996) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 100344827939109294114897932) (lf 109962840309806) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792478797) (lf 138003205521488) (lf 68726792478797) (lf 68726792478797)) (lf 3359063))) (node (node (node (lf 1171591) (lf 131951059927107) (lf 1171591) (lf 1171591)) (node (lf 12148170899) (lf 7379508363183486566428) (lf 12148170899) (lf 12148170899)) (node (lf 9076770979996205891734) (lf 1135023662652096590) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104664576213) (lf 1044916484390289428) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9961593097067773902854) (lf 1080958476085649452) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1564827) (lf 7822338308443889827870) (lf 1564827) (lf 1564827)) (node (lf 16980353181) (lf 137998239301646) (lf 16980353181) (lf 16980353181)) (node (lf 70927023841393) (lf 1107976775717748774) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 12416376981) (lf 1135030259721961539) (lf 12416376981) (lf 12416376981)) (node (lf 47834058006599) (lf 139649252048974) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443580645) (lf 118757658394672) (lf 16443580645) (lf 16443580645)) (node (lf 3522861) (lf 9076861042636729712710) (lf 3522861) (lf 3522861))) (node (node (lf 8486322024707362447522) (lf 1135006071808557108) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 100949364581849158054887438) (lf 131953073193006) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 139104396091565) (lf 1071984265065775208) (lf 139104396091565) (lf 139104396091565)) (lf 3408225))) (node (node (node (lf 11342585989) (lf 810733699330375708) (lf 11342585989) (lf 11342585989)) (node (lf 9002857885867424759972) (lf 112160655638556) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709622493385) (lf 138552693194836) (lf 123709622493385) (lf 123709622493385)) (node (lf 65427854778423) (lf 8560181045397803286550) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 9731948684) (lf 1008905279020490804) (lf 9731948684) (lf 9731948684)) (node (lf 1548469) (lf 9298122870339612098590) (lf 1548469) (lf 1548469)) (node (lf 14967038111) (lf 81372115402772) (lf 14967038111) (lf 14967038111)) (node (lf 3195139) (lf 1062977062656868400) (lf 3195139) (lf 3195139))) (node (node (lf 1286173) (lf 1134992877669023772) (lf 1286173) (lf 1286173)) (node (lf 57729796874311) (lf 7895990184446622285868) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577798375) (lf 108862053597252) (lf 16577798375) (lf 16577798375)) (node (lf 3522875) (lf 9076861052532334362712) (lf 3522875) (lf 3522875))) (node (node (lf 11611234443) (lf 1080976070419546188) (lf 11611234443) (lf 11611234443)) (node (lf 12396716473473078771784) (lf 139650057355316) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 69826438291535) (lf 738667309266403340) (lf 69826438291535) (lf 69826438291535)) (lf 3285391)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062952877763674252) (lf 16912613500) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 102762974726246480931749908) (lf 9371864833728054919240) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129722695729) (lf 738668407435853838) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 24740957888517) (lf 1008893184392585246) (lf 24740957888517) (lf 24740957888517)) (node (lf 7010591510958326464662) (lf 9372080982320913285148) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056415) (lf 738675560435449868) (lf 2056415) (lf 2056415)) (node (lf 68727329366077) (lf 7969822192339821985828) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14295474325) (lf 112155421147203) (lf 14295474325) (lf 14295474325)) (node (lf 2089151) (lf 11678318638) (lf 2089151) (lf 2089151)) (node (lf 942181) (lf 891802896575283236) (lf 942181) (lf 942181)) (node (lf 3391763) (lf 1062958370958917700) (lf 3391763) (lf 3391763))) (node (node (lf 352291) (lf 131952670802032) (lf 352291) (lf 352291)) (node (lf 59928551710789) (lf 117659287601196) (lf 59928551710789) (lf 59928551710789)) (node (lf 1080992019110461640) (lf 972886381565771846) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3490125))) (node (node (node (lf 1220741) (lf 107214061830190) (lf 1220741) (lf 1220741)) (node (lf 1071952929991475342) (lf 1144006674798854172) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 65426780905495) (lf 8855401037858544992332) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896691) (lf 1071934784022380558) (lf 16577896691) (lf 16577896691))) (node (node (lf 95118293049477) (lf 1376419) (lf 95118293049477) (lf 95118293049477)) (node (lf 499763) (lf 7896017198347805163550) (lf 499763) (lf 499763)) (node (lf 8389369933) (lf 1062934733606715404) (lf 8389369933) (lf 8389369933)) (node (lf 69826975227967) (lf 1098968476817162276) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 12282224791) (lf 639043) (lf 12282224791) (lf 12282224791)) (node (lf 680003) (lf 13423149128) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 1130531060959739942) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195173) (lf 1044943972181082182) (lf 3195173) (lf 3195173))) (node (node (lf 8412526040113556504708) (lf 918829991159496750) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1062970472097464460) (lf 9298077843139431333934) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129722466349) (lf 138004547862608) (lf 62129722466349) (lf 62129722466349)) (lf 3490135))) (node (node (node (lf 10134610055) (lf 1179715) (lf 10134610055) (lf 10134610055)) (node (lf 29140480991253) (lf 98966515908636) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287348821) (lf 1144031961552699470) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104664330421) (lf 1062930883168305172) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 87420906365063) (lf 810743594935025710) (lf 87420906365063) (lf 87420906365063)) (node (lf 2056371) (lf 9298077834343338311710) (lf 2056371) (lf 2056371)) (node (lf 8523620447) (lf 1044920335231418382) (lf 8523620447) (lf 8523620447)) (node (lf 141304359002353) (lf 108856349327408) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1777813) (lf 16912449603) (lf 1777813) (lf 1777813)) (node (lf 127008023060679) (lf 1080981569588297814) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547813) (lf 129752774836272) (lf 16443547813) (lf 16443547813)) (node (lf 3178801) (lf 1098997064119550032) (lf 3178801) (lf 3178801))) (node (node (lf 101716168335525) (lf 954863186225037366) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535523156041) (lf 100067638165556) (lf 44535523156041) (lf 44535523156041)) (node (lf 130307497500845) (lf 1071986464089030764) (lf 130307497500845) (lf 130307497500845)) (lf 3195235))) (node (node (node (lf 13490266245) (lf 85767142006812) (lf 13490266245) (lf 13490266245)) (node (lf 1499191) (lf 10469621788) (lf 1499191) (lf 1499191)) (node (lf 1008925627905638600) (lf 9372026971011221946454) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 140204310323415) (lf 8560262110191096102934) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 12013707411) (lf 918834384642531382) (lf 12013707411) (lf 12013707411)) (node (lf 12685058221) (lf 9298239963929923944478) (lf 12685058221) (lf 12685058221)) (node (lf 6510338137) (lf 137998642053140) (lf 6510338137) (lf 6510338137)) (node (lf 3285391) (lf 1099008059235991600) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663780156267462668) (lf 783713206245113886) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 57730333745221) (lf 7822230229749414133804) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911047) (lf 16844980292) (lf 16040911047) (lf 16040911047)) (node (lf 3195205) (lf 9076870070726705397868) (lf 3195205) (lf 3195205))) (node (node (lf 1417261) (lf 116557896908878) (lf 1417261) (lf 1417261)) (node (lf 16309199059) (lf 112162400469046) (lf 16309199059) (lf 16309199059)) (node (lf 132507192058031) (lf 891789696731480076) (lf 132507192058031) (lf 132507192058031)) (lf 3539313)))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 1138823) (lf 1138823)) (node (lf 61026184060967) (lf 7822131141761518780444) (lf 61026184060967) (lf 61026184060967)) (node (lf 9003002018649834406036) (lf 8265105225299742343240) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 111225898279995991999184976) (lf 738668409583337486) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 9887797121270128132100) (lf 1144001175226966046) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9076653869361651826838) (lf 92369580572702) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728667) (lf 137998104920076) (lf 1728667) (lf 1728667)) (node (lf 114852565098911132447113276) (lf 90165322743844) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 117108525670533) (lf 963882476215304259) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819226783) (lf 954862088324022324) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 90168208523300) (lf 1892581) (lf 1892581)) (node (lf 3211543) (lf 127550328799300) (lf 3211543) (lf 3211543))) (node (node (lf 1400995) (lf 819749699845537836) (lf 1400995) (lf 1400995)) (node (lf 59928820162573) (lf 138550008840236) (lf 59928820162573) (lf 59928820162573)) (node (lf 1080992018976014504) (lf 1062958374113345606) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3539279))) (node (node (node (lf 11074183301) (lf 112159850332227) (lf 11074183301) (lf 11074183301)) (node (lf 62125695688749) (lf 6715398554930970476572) (lf 62125695688749) (lf 62125695688749)) (node (lf 103367511405016791359471638) (lf 123158993305676) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16309182643) (lf 9076870019049658892302) (lf 16309182643) (lf 16309182643))) (node (node (lf 7526974222789667537028) (lf 819749694678155308) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 94905178124558540946620442) (lf 9371756724247253647390) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101305037) (lf 1130537656284774412) (lf 15101305037) (lf 15101305037)) (node (lf 115457138711704186097745982) (lf 9076770951952484466724) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 14429905047) (lf 1080980466318344259) (lf 14429905047) (lf 14429905047)) (node (lf 46734412161093) (lf 1080976072030158924) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 1130537658029604902) (lf 7047258181) (lf 7047258181)) (node (lf 3326245) (lf 8560262136579375169606) (lf 3326245) (lf 3326245))) (node (node (lf 10847144907794593103878) (lf 1080959577745129518) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535523139599) (lf 1135002771931119662) (lf 44535523139599) (lf 44535523139599)) (node (lf 139104396091627) (lf 135247849717787) (lf 139104396091627) (lf 139104396091627)) (lf 3293529))) (node (node (node (lf 13356032135) (lf 139647641436227) (lf 13356032135) (lf 13356032135)) (node (lf 64324987297813) (lf 7896026204447548293148) (lf 64324987297813) (lf 64324987297813)) (node (lf 12691792317210438565960) (lf 16912449614) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1103514964915290292) (lf 9076897043945958047764) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 96217938911367) (lf 95668451000366) (lf 96217938911367) (lf 96217938911367)) (node (lf 9224227824150015983770) (lf 1144001175227056158) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6376054815) (lf 1071941932995690510) (lf 6376054815) (lf 6376054815)) (node (lf 17249067233) (lf 1044943972181000240) (lf 17249067233) (lf 17249067233))) (node (node (lf 1269787) (lf 774704907478728732) (lf 1269787) (lf 1269787)) (node (lf 1035937878814244998) (lf 16107503728) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047274567) (lf 138005084799024) (lf 7047274567) (lf 7047274567)) (node (lf 3424567) (lf 1108013059601662032) (lf 3424567) (lf 3424567))) (node (node (lf 12416524453) (lf 918844284810657864) (lf 12416524453) (lf 12416524453)) (node (lf 62127843434569) (lf 963869282075787316) (lf 62127843434569) (lf 62127843434569)) (node (lf 8855504637150434525356) (lf 1108015258624950299) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3228009))) (node (node (node (lf 1646761) (lf 1080949679992627228) (lf 1646761) (lf 1646761)) (node (lf 65424767508503) (lf 116558702215196) (lf 65424767508503) (lf 65424767508503)) (node (lf 761883) (lf 131956428636256) (lf 761883) (lf 761883)) (node (lf 1144050111280234678) (lf 7305658340891777351716) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 7748434236364146507923) (lf 12214362166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980091053) (lf 900814494748966956) (lf 16980091053) (lf 16980091053)) (node (lf 8657838169) (lf 1153002877058244628) (lf 8657838169) (lf 8657838169)) (node (lf 3449251) (lf 8560181064089500958776) (lf 3449251) (lf 3449251))) (node (node (lf 990895282651873420) (lf 954849992085504030) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 15638012103) (lf 100067101294636) (lf 15638012103) (lf 15638012103)) (node (lf 15503777959) (lf 127553751547972) (lf 15503777959) (lf 15503777959)) (lf 3342661)) (node (node (lf 26941055082509) (lf 138548129792078) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 8855392018564662329398) (lf 1744981) (lf 1744981)) (node (lf 1144046262788374702) (lf 8707754992490189996044) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3211639)))) (node (node (node (node (lf 1089541) (lf 3506559) (lf 1089541) (lf 1089541)) (node (lf 91277957943850287122169870) (lf 9297870667660967264284) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1761367) (lf 963882476215320652) (lf 1761367) (lf 1761367)) (node (lf 141303419363561) (lf 9002749776382260445198) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 95118293049483) (lf 95668787241006) (lf 95118293049483) (lf 95118293049483)) (node (lf 20938432564) (lf 6641602572536254922782) (lf 20938432564) (lf 20938432564)) (node (lf 1810525) (lf 891797947766325260) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345131228) (lf 7969885242734605287460) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10256632915856606773254) (lf 13690830915) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 140750240579768) (lf 12215189558) (lf 140750240579768) (lf 140750240579768)) (node (lf 1876131) (lf 91269867372582) (lf 1876131) (lf 1876131)) (node (lf 3391773) (lf 1044953867785797700) (lf 3391773) (lf 3391773))) (node (node (lf 10773348923200854310916) (lf 954857688666898476) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 100344237589254090412032012) (lf 100067235512366) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726059) (lf 1130537660177088582) (lf 15906726059) (lf 15906726059)) (lf 3375445))) (node (node (node (lf 4764852231) (lf 13087408206) (lf 4764852231) (lf 4764852231)) (node (lf 167133284016172) (lf 7822203199355556839452) (lf 167133284016172) (lf 167133284016172)) (node (lf 135804250415255) (lf 139651667968076) (lf 135804250415255) (lf 135804250415255)) (node (lf 64329148440629) (lf 7305649324896429572116) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 7527046286980976582788) (lf 94563235029036) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1548443) (lf 7527172388865490616350) (lf 1548443) (lf 1548443)) (node (lf 16980353237) (lf 747682759824424974) (lf 16980353237) (lf 16980353237)) (node (lf 9445881521099733975230) (lf 91264834207782) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 118208171532423) (lf 14362001475) (lf 118208171532423) (lf 118208171532423)) (node (lf 97926681079912863791333380) (lf 116559507521614) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 108862053597232) (lf 7852564549) (lf 7852564549)) (node (lf 3309863) (lf 8707908146763358076998) (lf 3309863) (lf 3309863))) (node (node (lf 100616656707719) (lf 918833289694380084) (lf 100616656707719) (lf 100616656707719)) (node (lf 61028197556295) (lf 8855401021365870575662) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104396091621) (lf 1130533263338471512) (lf 139104396091621) (lf 139104396091621)) (lf 3473755))) (node (node (node (lf 1384583) (lf 774704902311346204) (lf 1384583) (lf 1384583)) (node (lf 101716973625493) (lf 918820091125661724) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441764553) (lf 117661971955796) (lf 119311441764553) (lf 119311441764553)) (node (lf 69826975260727) (lf 7969732112650693017622) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 783713206245908618) (lf 11677491246) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8389107765) (lf 9298113863140357341214) (lf 8389107765) (lf 8389107765)) (node (lf 15101321431) (lf 85222083657748) (lf 15101321431) (lf 15101321431)) (node (lf 17248952545) (lf 130849266335792) (lf 17248952545) (lf 17248952545))) (node (node (lf 1286299) (lf 918820095554846748) (lf 1286299) (lf 1286299)) (node (lf 44535120453701) (lf 17047027838) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798663) (lf 101165472284728) (lf 7986798663) (lf 7986798663)) (node (lf 3309881) (lf 1108016358136594512) (lf 3309881) (lf 3309881))) (node (node (lf 1044936279962468516) (lf 13422952520) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 62128917192781) (lf 117659824472116) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 1130537662861443182) (lf 1957999) (lf 1957999)) (lf 3195245))) (node (node (node (lf 2885804043) (lf 774706001822973982) (lf 2885804043) (lf 2885804043)) (node (lf 93696104730989123407855638) (lf 117658213859356) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608356753915930) (lf 139654083887216) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1024123) (lf 891802890870849572) (lf 1024123) (lf 1024123))) (node (node (lf 10182981059645083369476) (lf 918844288233209928) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4228309023) (lf 1080958479844114476) (lf 4228309023) (lf 4228309023)) (node (lf 141302345474265) (lf 891797948437413910) (lf 141302345474265) (lf 141302345474265)) (node (lf 3178765) (lf 1107986671322398776) (lf 3178765) (lf 3178765))) (node (node (lf 855771350710796430) (lf 1144001176435408926) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 5302231115) (lf 8855355984270085161004) (lf 5302231115) (lf 5302231115)) (node (lf 13282160193960349040712) (lf 130852286480452) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3260743)) (node (node (lf 59926403915789) (lf 1135023663994601556) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327403610181) (lf 9371909859828724056118) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856946281) (lf 1152998479011381260) (lf 62129856946281) (lf 62129856946281)) (lf 3342711))))) (node (node (node (node (node (lf 286725) (lf 3391869) (lf 286725) (lf 286725)) (node (lf 846771849111306380) (lf 16107307120) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 102762089264516544363790356) (lf 7822338331533634011208) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856716849) (lf 6051207674188580175886) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7453250302387237781643) (lf 86866653634590) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135801968418983) (lf 9298239962830412316700) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810587) (lf 698136016963354636) (lf 1810587) (lf 1810587)) (node (lf 2056427) (lf 828752495953510436) (lf 2056427) (lf 2056427))) (node (node (lf 117108525670547) (lf 963880277192015939) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564855) (lf 918829992770109486) (lf 1564855) (lf 1564855)) (node (lf 140752589668568) (lf 747687708499165220) (lf 140752589668568) (lf 140752589668568)) (node (lf 3211535) (lf 108857020432452) (lf 3211535) (lf 3211535))) (node (node (lf 158336117096476) (lf 112161461502028) (lf 158336117096476) (lf 158336117096476)) (node (lf 1053954476615417994) (lf 8855392013067104190508) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132506789388489) (lf 138005219033156) (lf 132506789388489) (lf 132506789388489)) (lf 3391821))) (node (node (node (lf 4630683653) (lf 94567664214060) (lf 4630683653) (lf 4630683653)) (node (lf 131403384938639) (lf 963862689703706652) (lf 131403384938639) (lf 131403384938639)) (node (lf 48934106488855) (lf 8855392030659290234956) (lf 48934106488855) (lf 48934106488855)) (node (lf 140753663525096) (lf 1107963581578117134) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 95118293082253) (lf 13087604814) (lf 95118293082253) (lf 95118293082253)) (node (lf 1515701) (lf 7527082316872943042590) (lf 1515701) (lf 1515701)) (node (lf 6241820749) (lf 1130522263121756172) (lf 6241820749) (lf 6241820749)) (node (lf 2089087) (lf 1044925280483409956) (lf 2089087) (lf 2089087))) (node (node (lf 12282159251) (lf 116553870327875) (lf 12282159251) (lf 12282159251)) (node (lf 565315) (lf 963880282695057480) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 137999850012710) (lf 1990891) (lf 1990891)) (node (lf 3490079) (lf 1108013059601662020) (lf 3490079) (lf 3490079))) (node (node (lf 8412526040113757855906) (lf 1144008873016803372) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 129757137707210) (lf 7896125293534955274286) (lf 129757137707210) (lf 129757137707210)) (node (lf 68726792478765) (lf 127553751547984) (lf 68726792478765) (lf 68726792478765)) (lf 3408215))) (node (node (node (lf 1237127) (lf 131954482741360) (lf 1237127) (lf 1237127)) (node (lf 12282388627) (lf 7822230220953321111580) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061472918) (lf 1080981565829988430) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664576181) (lf 891794095449096212) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9961593105863866925062) (lf 11543273516) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 2056383) (lf 7896125284738862252062) (lf 2056383) (lf 2056383)) (node (lf 1826911) (lf 891797947900542990) (lf 1826911) (lf 1826911)) (node (lf 70927023841377) (lf 8781623047872106397734) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1515671) (lf 1144037459110920259) (lf 1515671) (lf 1515671)) (node (lf 98531217821735768226848834) (lf 1080980470076670036) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15638241445) (lf 138003205521456) (lf 15638241445) (lf 15638241445)) (node (lf 3457327) (lf 9076897071433748742214) (lf 3457327) (lf 3457327))) (node (node (lf 8486285992611741450374) (lf 900819990696493110) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100949364644900102929465358) (lf 138550143057966) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057627309) (lf 1130534363923857512) (lf 132507057627309) (lf 132507057627309)) (lf 3490145))) (node (node (node (lf 13490069637) (lf 900805692213452828) (lf 13490069637) (lf 13490069637)) (node (lf 9002857885867424759956) (lf 954848888547295260) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101272277) (lf 139652204838996) (lf 15101272277) (lf 15101272277)) (node (lf 13798732086116386390070) (lf 8707754997987748134934) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1543675923) (lf 12080144436) (lf 1543675923) (lf 1543675923)) (node (lf 1548461) (lf 9371909846634584522782) (lf 1548461) (lf 1548461)) (node (lf 17114587295) (lf 137998641954836) (lf 17114587295) (lf 17114587295)) (node (lf 3219847) (lf 1071984262045827120) (lf 3219847) (lf 3219847))) (node (node (lf 1946329101) (lf 1144000076923781148) (lf 1946329101) (lf 1946329101)) (node (lf 57730333745223) (lf 95669054717996) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257863) (lf 108859906113604) (lf 15638257863) (lf 15638257863)) (node (lf 3350935) (lf 9445831962804215513176) (lf 3350935) (lf 3350935))) (node (node (lf 11745452171) (lf 13691387980) (lf 11745452171) (lf 11745452171)) (node (lf 12396716473473078755400) (lf 9372080995515052818484) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 69826438094895) (lf 7305649320498383061004) (lf 69826438094895) (lf 69826438094895)) (lf 3375473)))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 1106053) (lf 1106053)) (node (lf 1062952877763625100) (lf 17046831230) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 102762974726248130400518164) (lf 963880277192065096) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129722499121) (lf 6789140487533087719438) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 42334217805837) (lf 1080950779504255006) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653869361651925158) (lf 774711505488019486) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826971) (lf 747682759690207244) (lf 1826971) (lf 1826971)) (node (lf 114852675792889672658419804) (lf 8560118002699601379364) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14295408773) (lf 112163272900684) (lf 14295408773) (lf 14295408773)) (node (lf 12819292335) (lf 1144009974139043886) (lf 12819292335) (lf 12819292335)) (node (lf 827427) (lf 1130512369127571492) (lf 827427) (lf 827427)) (node (lf 3195157) (lf 1098987168514752580) (lf 3195157) (lf 3195157))) (node (node (lf 417827) (lf 1376400) (lf 417827) (lf 417827)) (node (lf 42336231399437) (lf 9371909854331165917228) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080992019110461608) (lf 1130522267014070342) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3359055))) (node (node (node (lf 1351813) (lf 98965710725172) (lf 1351813) (lf 1351813)) (node (lf 1071961176664260750) (lf 7822194192156302082076) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103367511432038939215151174) (lf 117661435084876) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443662547) (lf 1107963581578215438) (lf 16443662547) (lf 16443662547))) (node (node (lf 112710479093893) (lf 1597608) (lf 112710479093893) (lf 112710479093893)) (node (lf 499739) (lf 8855247890182446678046) (lf 499739) (lf 499739)) (node (lf 6241755165) (lf 1130533258238197772) (lf 6241755165) (lf 6241755165)) (node (lf 115457138711704186634747998) (lf 1107975676206120996) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 14429708439) (lf 138546787237955) (lf 14429708439) (lf 14429708439)) (node (lf 1630403) (lf 112161460961356) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 1062940781927301158) (lf 1876069) (lf 1876069)) (node (lf 3227941) (lf 1062958370958999622) (lf 3227941) (lf 3227941))) (node (node (lf 1368103) (lf 95667175931950) (lf 1368103) (lf 1368103)) (node (lf 1062970472097464460) (lf 954858784151945262) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68726792233005) (lf 130852286480464) (lf 68726792233005) (lf 68726792233005)) (lf 3178841))) (node (node (node (lf 11208351879) (lf 1597584) (lf 11208351879) (lf 11208351879)) (node (lf 31339638464533) (lf 9297969746852769595420) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106603593) (lf 15033172046) (lf 48934106603593) (lf 48934106603593)) (node (lf 1135041812513980628) (lf 9445705824631253565460) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 96216999387271) (lf 918829992434565166) (lf 96216999387271) (lf 96216999387271)) (node (lf 1400987) (lf 9371864810638310735902) (lf 1400987) (lf 1400987)) (node (lf 6510338079) (lf 1130531059349127182) (lf 6510338079) (lf 6510338079)) (node (lf 141304359002337) (lf 5369266224) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 14564139157) (lf 17046683715) (lf 14564139157) (lf 14564139157)) (node (lf 118210990497927) (lf 14362673238) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892455) (lf 138004547862576) (lf 1892455) (lf 1892455)) (node (lf 3211569) (lf 1062977062656868432) (lf 3211569) (lf 3211569))) (node (node (lf 11342766245) (lf 1080963975791640630) (lf 11342766245) (lf 11342766245)) (node (lf 53331750412365) (lf 8265042163909842763828) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127393965) (lf 1130534364192292972) (lf 139104127393965) (lf 139104127393965)) (lf 3309923))) (node (node (node (lf 1384593) (lf 954848888547205148) (lf 1384593) (lf 1384593)) (node (lf 31339772796951) (lf 1144000075715428380) (lf 31339772796951) (lf 31339772796951)) (node (lf 778333) (lf 138552827412566) (lf 778333) (lf 778333)) (node (lf 140204310192311) (lf 9076843001849941131286) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12013723795) (lf 100060793167926) (lf 12013723795) (lf 12013723795)) (node (lf 12685058205) (lf 138549069316126) (lf 12685058205) (lf 12685058205)) (node (lf 8657838175) (lf 1130522263658627092) (lf 8657838175) (lf 8657838175)) (node (lf 3293443) (lf 1108015258624950320) (lf 3293443) (lf 3293443))) (node (node (lf 846763051944411276) (lf 819742003264143390) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 57730333810761) (lf 98967589650476) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911015) (lf 118757658394692) (lf 16040911015) (lf 16040911015)) (node (lf 3227973) (lf 9076897092324469669996) (lf 3227973) (lf 3227973))) (node (node (lf 26941055131661) (lf 117657408553038) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916691) (lf 963870381587415094) (lf 14295916691) (lf 14295916691)) (node (lf 140203907735727) (lf 76971183210508) (lf 140203907735727) (lf 140203907735727)) (lf 3277173)))) (node (node (node (node (lf 1204359) (lf 3408255) (lf 1204359) (lf 1204359)) (node (lf 61026184060943) (lf 7895918118056491204636) (lf 61026184060943) (lf 61026184060943)) (node (lf 1098997070630109332) (lf 117661166649416) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 111225898279995991998988336) (lf 7969732108252646506510) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 86321394720907) (lf 94569274638371) (lf 86321394720907) (lf 86321394720907)) (node (lf 1515577) (lf 1080956280149770270) (lf 1515577) (lf 1515577)) (node (lf 2056395) (lf 828747552983023628) (lf 2056395) (lf 2056395)) (node (lf 141304224719085) (lf 972867685371641892) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 7822230220957683957892) (lf 1008918473160097859) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 17114325167) (lf 1080962877890625588) (lf 17114325167) (lf 17114325167)) (node (lf 1925349) (lf 1044925283906158628) (lf 1925349) (lf 1925349)) (node (lf 3277079) (lf 129749620490308) (lf 3277079) (lf 3277079))) (node (node (lf 1466531) (lf 900814493138354220) (lf 1466531) (lf 1466531)) (node (lf 59929625468997) (lf 139649520484396) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449976939) (lf 1130533262130511942) (lf 7449976939) (lf 7449976939)) (lf 3178833))) (node (node (node (lf 1105927) (lf 112163273441356) (lf 1105927) (lf 1105927)) (node (lf 167129056133164) (lf 7379481341585722294300) (lf 167129056133164) (lf 167129056133164)) (node (lf 103367511432038389123694614) (lf 131955086458956) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007157) (lf 6051207677487115059220) (lf 2007157) (lf 2007157))) (node (node (lf 7527046280383705464964) (lf 900827139401121836) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1564861) (lf 7527091324072197799966) (lf 1564861) (lf 1564861)) (node (lf 16980386013) (lf 1107970729880502284) (lf 16980386013) (lf 16980386013)) (node (lf 115457101795695841518534718) (lf 9445705833427346587684) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 118208171532435) (lf 14227767363) (lf 118208171532435) (lf 118208171532435)) (node (lf 55531042086981) (lf 13691584588) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258149) (lf 101165472088112) (lf 7047258149) (lf 7047258149)) (node (lf 3162407) (lf 8781623065464292442182) (lf 3162407) (lf 3162407))) (node (node (lf 10847144912192639614982) (lf 11678122030) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 61028331806791) (lf 8855392014166615818286) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507057873069) (lf 138005219033168) (lf 132507057873069) (lf 132507057873069)) (lf 3359067))) (node (node (node (lf 1187975) (lf 711654507528044572) (lf 1187975) (lf 1187975)) (node (lf 93091568025198314593337364) (lf 100066027552796) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1549287205854937160) (lf 17046683726) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 1135041811574325428) (lf 738672806824542230) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 6420178585566483398790) (lf 107214061289518) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1548349) (lf 7896161313535881281566) (lf 1548349) (lf 1548349)) (node (lf 8523604047) (lf 1130534357884059662) (lf 8523604047) (lf 8523604047)) (node (lf 141304224686305) (lf 118753162035248) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 237595) (lf 783712106733486108) (lf 237595) (lf 237595)) (node (lf 8486466154191170060422) (lf 1135039058768003184) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274535) (lf 135250333057072) (lf 7047274535) (lf 7047274535)) (node (lf 3178809) (lf 1071986461069115472) (lf 3178809) (lf 3178809))) (node (node (lf 128105521160357) (lf 109960827093064) (lf 128105521160357) (lf 128105521160357)) (node (lf 62128917192783) (lf 12080234548) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007368015970476) (lf 1108015261108060268) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3260777))) (node (node (node (lf 900812294115606660) (lf 10469531676) (lf 900812294115606660) (lf 900812294115606660)) (node (lf 30239992635415) (lf 9298113862040845713436) (lf 30239992635415) (lf 30239992635415)) (node (lf 778323) (lf 138553498501216) (lf 778323) (lf 778323)) (node (lf 1112522164304265398) (lf 747687703466000420) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1220629) (lf 1135007169977540662) (lf 1220629) (lf 1220629)) (node (lf 16980091037) (lf 918828893258481708) (lf 16980091037) (lf 16980091037)) (node (lf 8657838161) (lf 747682760361295894) (lf 8657838161) (lf 8657838161)) (node (lf 3482023) (lf 1044936275599687736) (lf 3482023) (lf 3482023))) (node (node (lf 1302559) (lf 1080950781652107294) (lf 1302559) (lf 1302559)) (node (lf 15638143177) (lf 7527172396562072010796) (lf 15638143177) (lf 15638143177)) (node (lf 1908841) (lf 138004279394372) (lf 1908841) (lf 1908841)) (lf 3162439)) (node (node (lf 59926672416805) (lf 139647641436238) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933972369477) (lf 116560447045686) (lf 48933972369477) (lf 48933972369477)) (node (lf 1144046262788341934) (lf 1044912086343876620) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3252619)))) (node (node (node (node (lf 1409392645) (lf 3539327) (lf 1409392645) (lf 1409392645)) (node (lf 91277957943849737030778894) (lf 774711505353801756) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 48934106587207) (lf 1080976068271784012) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303419347177) (lf 9076536752677232869390) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 112710479093899) (lf 109964250382408) (lf 112710479093899) (lf 112710479093899)) (node (lf 12416639157) (lf 8855211861385427648542) (lf 12416639157) (lf 12416639157)) (node (lf 6510321749) (lf 1130512367516958732) (lf 6510321749) (lf 6510321749)) (node (lf 9445872513900345131196) (lf 8560181053094384680996) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10256777031044682629126) (lf 13691805772) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 140750240579768) (lf 1135007172930797622) (lf 140750240579768) (lf 140750240579768)) (node (lf 1925351) (lf 91269867536422) (lf 1925351) (lf 1925351)) (node (lf 3490077) (lf 1098997064119550020) (lf 3490077) (lf 3490077))) (node (node (lf 10773348927598900822020) (lf 1008900884195442732) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 100344827885064449117683724) (lf 9297978763947629002798) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943787) (lf 1130538759688732742) (lf 16040943787) (lf 16040943787)) (lf 3391829))) (node (node (node (lf 2617434119) (lf 116557896908867) (lf 2617434119) (lf 2617434119)) (node (lf 1466419) (lf 7895990175650529263644) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 9372081008709192351820) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329169461) (lf 738671708118220820) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1171471) (lf 107213927071788) (lf 1171471) (lf 1171471)) (node (lf 2056381) (lf 900806792127774750) (lf 2056381) (lf 2056381)) (node (lf 14832803997) (lf 85221681004558) (lf 14832803997) (lf 14832803997)) (node (lf 9445881521099197104318) (lf 972868784883105830) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 118209782210711) (lf 1135024762163740739) (lf 118209782210711) (lf 118209782210711)) (node (lf 97926681115941660810297348) (lf 123156577386574) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564517) (lf 138001997414448) (lf 7852564517) (lf 7852564517)) (node (lf 3326247) (lf 8781695123058330501190) (lf 3326247) (lf 3326247))) (node (node (lf 100617059360903) (lf 98965710815284) (lf 100617059360903) (lf 100617059360903)) (node (lf 61028197523471) (lf 117659421818926) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057823949) (lf 1130537661385048152) (lf 132507057823949) (lf 132507057823949)) (lf 3490139))) (node (node (node (lf 1646727) (lf 783715955829489692) (lf 1646727) (lf 1646727)) (node (lf 134702591025317) (lf 7822338307344378200092) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564384981) (lf 123159530176596) (lf 14564384981) (lf 14564384981)) (node (lf 65428660084791) (lf 8560027923010472411158) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 783713206245908614) (lf 1135002771931029550) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 4094009373) (lf 9371900839435329765406) (lf 4094009373) (lf 4094009373)) (node (lf 17114603743) (lf 1130504671472320532) (lf 17114603743) (lf 17114603743)) (node (lf 1157564759124345056) (lf 134148203872304) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 1302683) (lf 85771571281948) (lf 1302683) (lf 1302683)) (node (lf 48933166964805) (lf 1144052855092527228) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798631) (lf 138001057972280) (lf 7986798631) (lf 7986798631)) (node (lf 3359035) (lf 1108019656671526992) (lf 3359035) (lf 3359035))) (node (node (lf 1400875) (lf 112159850348620) (lf 1400875) (lf 1400875)) (node (lf 62128917192777) (lf 123157382692916) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826572574799) (lf 1108016358136594459) (lf 69826572574799) (lf 69826572574799)) (lf 3244397))) (node (node (node (lf 5033287691) (lf 878296495940796446) (lf 5033287691) (lf 5033287691)) (node (lf 135802102669491) (lf 9298122869240100470812) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827037) (lf 9372081028500401651824) (lf 1827037) (lf 1827037)) (node (lf 1040507) (lf 90165322580004) (lf 1040507) (lf 1040507))) (node (node (lf 10537312403) (lf 109956397858851) (lf 10537312403) (lf 10537312403)) (node (lf 8523341879) (lf 11544100908) (lf 8523341879) (lf 8523341879)) (node (lf 1153045214564942040) (lf 137998776270870) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195149) (lf 8707908139066776682552) (lf 3195149) (lf 3195149))) (node (node (lf 999886538786652302) (lf 94569275457580) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 7181279307) (lf 112161729380396) (lf 7181279307) (lf 7181279307)) (node (lf 1621353597059760200) (lf 138004682096708) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3293511)) (node (node (lf 90673421238059478307651596) (lf 1144030863249358932) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48933972254741) (lf 131953610063926) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856946257) (lf 9445705820233207054348) (lf 62129856946257) (lf 62129856946257)) (lf 3449251))))) (node (node (node (node (node (lf 548871) (lf 3416479) (lf 548871) (lf 548871)) (node (lf 1062952877763674276) (lf 1135039057157390448) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 102762974726248130400632852) (lf 8855355999663247949896) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 70926084186217) (lf 675618014800035854) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1155085) (lf 954849988058832926) (lf 1155085) (lf 1155085)) (node (lf 135801968418967) (lf 138548935098396) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827027) (lf 698139315498287116) (lf 1827027) (lf 1827027)) (node (lf 2072701) (lf 7305739405685070168100) (lf 2072701) (lf 2072701))) (node (node (lf 10537312389) (lf 13422362691) (lf 10537312389) (lf 10537312389)) (node (lf 1564847) (lf 95668786544686) (lf 1564847) (lf 1564847)) (node (lf 140752589652184) (lf 90170355744804) (lf 140752589652184) (lf 140752589652184)) (node (lf 3244303) (lf 972886377069330500) (lf 3244303) (lf 3244303))) (node (node (lf 303139) (lf 116559508013140) (lf 303139) (lf 303139)) (node (lf 1679437) (lf 116559775957036) (lf 1679437) (lf 1679437)) (node (lf 132506789388457) (lf 108862053679174) (lf 132506789388457) (lf 132506789388457)) (lf 3440973))) (node (node (node (lf 4630814725) (lf 107213927612460) (lf 4630814725) (lf 4630814725)) (node (lf 855780147877691534) (lf 11275567132) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 65426915254295) (lf 116561923440716) (lf 65426915254295) (lf 65426915254295)) (node (lf 1990771) (lf 891790796914212878) (lf 1990771) (lf 1990771))) (node (node (lf 112710479126669) (lf 116561320149076) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416622761) (lf 810734799580200990) (lf 12416622761) (lf 12416622761)) (node (lf 8389369941) (lf 1044920335097200652) (lf 8389369941) (lf 8389369941)) (node (lf 70927023792239) (lf 1062939679261327396) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 14429642899) (lf 117653516173379) (lf 14429642899) (lf 14429642899)) (node (lf 581699) (lf 1008916278968844360) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 1130522264866586662) (lf 1925315) (lf 1925315)) (node (lf 3277089) (lf 1108015258624950340) (lf 3277089) (lf 3277089))) (node (node (lf 8412490009117514285188) (lf 819750799357165614) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 120960038027404) (lf 8855355985369596788782) (lf 120960038027404) (lf 120960038027404)) (node (lf 68727060930637) (lf 138004279394384) (lf 68727060930637) (lf 68727060930637)) (lf 3424599))) (node (node (node (lf 1368199) (lf 1179683) (lf 1368199) (lf 1368199)) (node (lf 8929043885775664726162) (lf 7896017197248293535772) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798001593970114710) (lf 14362001486) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664461525) (lf 8560181044298291658772) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 87420906365067) (lf 13087637548) (lf 87420906365067) (lf 87420906365067)) (node (lf 1466539) (lf 8855355976573503766558) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 1130512367651176462) (lf 6510338135) (lf 6510338135)) (node (lf 70927023743073) (lf 9076861025044543668262) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 1777815) (lf 16107044931) (lf 1777815) (lf 1777815)) (node (lf 98531217785703672605851654) (lf 14228455508) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443613413) (lf 127553751547952) (lf 16443613413) (lf 16443613413)) (node (lf 3506479) (lf 1044953867785797712) (lf 3506479) (lf 3506479))) (node (node (lf 8486322021408760414342) (lf 918834389206007862) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100949364644900102929432590) (lf 139649654702126) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127590605) (lf 1130537662458789992) (lf 139104127590605) (lf 139104127590605)) (lf 3514795))) (node (node (node (lf 1384581) (lf 918820090991370268) (lf 1384581) (lf 1384581)) (node (lf 9002839869819446395028) (lf 963856087936253980) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564368585) (lf 131955757547606) (lf 14564368585) (lf 14564368585)) (node (lf 13798700558169410289718) (lf 1071939182068891670) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 82814444134824463330082835) (lf 1135006070465912884) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1548445) (lf 123155906297886) (lf 1548445) (lf 1548445)) (node (lf 1144037465621446814) (lf 891797948303196180) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3227907) (lf 1099005860212703280) (lf 3227907) (lf 3227907))) (node (node (lf 4093878293) (lf 92369581113374) (lf 4093878293) (lf 4093878293)) (node (lf 48933703852101) (lf 7527082324569524437036) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638257831) (lf 138001997414468) (lf 15638257831) (lf 15638257831)) (node (lf 3547567) (lf 8781713156148537688168) (lf 3547567) (lf 3547567))) (node (node (lf 15772016811) (lf 1135019265948090444) (lf 15772016811) (lf 15772016811)) (node (lf 5839167571) (lf 7896107283534492270646) (lf 5839167571) (lf 5839167571)) (node (lf 110621361578709332567834702) (lf 738667310071709708) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3457393)))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 1144052853481914492) (lf 1433647) (lf 1433647)) (node (lf 1098999269854716114) (lf 1008916274136858696) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 70926084153393) (lf 738668408778031118) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 9887652997285959254020) (lf 10603749406) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 9076653869361651925142) (lf 900812295054622750) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728715) (lf 1130494775330652172) (lf 1728715) (lf 1728715)) (node (lf 114852675792889672658288700) (lf 8781478931584518651940) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14295670933) (lf 954875276826345539) (lf 14295670933) (lf 14295670933)) (node (lf 12819292319) (lf 900818892795478068) (lf 12819292319) (lf 12819292319)) (node (lf 942183) (lf 90165322481691) (lf 942183) (lf 942183)) (node (lf 3277077) (lf 1107994367903711300) (lf 3277077) (lf 3277077))) (node (node (lf 1351843) (lf 783720902826508332) (lf 1351843) (lf 1351843)) (node (lf 59928820162629) (lf 123156845821996) (lf 59928820162629) (lf 59928820162629)) (node (lf 1049465172316979368) (lf 1044943975603830854) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3408207))) (node (node (node (lf 10000375941) (lf 109960827043907) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664227982) (lf 7895981168451274506268) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 103366625961301253300994070) (lf 9298122895628379537484) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880275) (lf 8781623034677966864398) (lf 16577880275) (lf 16577880275))) (node (node (lf 112711552966797) (lf 783720904101576748) (lf 112711552966797) (lf 112711552966797)) (node (lf 1007677) (lf 98966650126366) (lf 1007677) (lf 1007677)) (node (lf 8389369885) (lf 1071941932861472780) (lf 8389369885) (lf 8389369885)) (node (lf 115457138711704186634747966) (lf 1153011673150914596) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 12282159239) (lf 139646433083459) (lf 12282159239) (lf 12282159239)) (node (lf 1663171) (lf 954875282463555660) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 1130533259983028262) (lf 7315726437) (lf 7315726437)) (node (lf 3260709) (lf 1071965570347958342) (lf 3260709) (lf 3260709))) (node (node (lf 10846928735012479320070) (lf 954858788178526254) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129757137707148) (lf 963865983540903982) (lf 129757137707148) (lf 129757137707148)) (node (lf 110016824881924623630630956) (lf 138004682096720) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3211609))) (node (node (node (lf 13355835527) (lf 138548129792035) (lf 13355835527) (lf 13355835527)) (node (lf 64325255864357) (lf 9371756723147742019612) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332287348809) (lf 16107044942) (lf 53332287348809) (lf 53332287348809)) (node (lf 1135041812513980596) (lf 9076861015148939018260) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 96217938927759) (lf 918829986596020270) (lf 96217938927759) (lf 96217938927759)) (node (lf 2056363) (lf 963857187447881758) (lf 2056363) (lf 2056363)) (node (lf 6376054863) (lf 1062934733740933134) (lf 6376054863) (lf 6376054863)) (node (lf 17249067261) (lf 127550328700976) (lf 17249067261) (lf 17249067261))) (node (node (lf 1777849) (lf 1144052852273938499) (lf 1777849) (lf 1777849)) (node (lf 1035945575462789314) (lf 1144031964371599446) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449944167) (lf 130852286480432) (lf 7449944167) (lf 7449944167)) (node (lf 3244337) (lf 1071984262045827152) (lf 3244337) (lf 3244337))) (node (node (lf 12416524455) (lf 12214992950) (lf 12416524455) (lf 12416524455)) (node (lf 62127843434573) (lf 109963242962996) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298240007368016167116) (lf 1099008059235991579) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3178857))) (node (node (node (lf 1646737) (lf 963856087936163868) (lf 1646737) (lf 1646737)) (node (lf 31339772698647) (lf 7896161312436369653788) (lf 31339772698647) (lf 31339772698647)) (node (lf 761939) (lf 139652339056726) (lf 761939) (lf 761939)) (node (lf 1144050111280365782) (lf 9076861016248450646038) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 14161207443) (lf 954863182198366262) (lf 14161207443) (lf 14161207443)) (node (lf 16980091061) (lf 139648580960286) (lf 16980091061) (lf 16980091061)) (node (lf 70925010280529) (lf 1062934734143586324) (lf 70925010280529) (lf 70925010280529)) (node (lf 3318163) (lf 1108016358136594480) (lf 3318163) (lf 3318163))) (node (node (lf 990878240020267148) (lf 900806796556959774) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12101460473106039095364) (lf 9371756731943835041836) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16577781959) (lf 118755510911044) (lf 16577781959) (lf 16577781959)) (lf 3260741)) (node (node (lf 59926672416811) (lf 131951059927118) (lf 59926672416811) (lf 59926672416811)) (node (lf 14430134419) (lf 1080963973643878454) (lf 14430134419) (lf 14430134419)) (node (lf 1144046262788374758) (lf 1044912086343778316) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3309941)))) (node (node (node (node (lf 1204363) (lf 3441023) (lf 1204363) (lf 1204363)) (node (lf 61026049777679) (lf 8855148809891132719132) (lf 61026049777679) (lf 61026049777679)) (node (lf 1098999269653364884) (lf 131954818023496) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 132507192107241) (lf 8560027918612425900046) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 95117487743115) (lf 94569275613228) (lf 95117487743115) (lf 95117487743115)) (node (lf 171527639580724) (lf 11275583518) (lf 171527639580724) (lf 171527639580724)) (node (lf 1663131) (lf 85221546950668) (lf 1663131) (lf 1663131)) (node (lf 141304224653533) (lf 1044925280483311652) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1237015) (lf 1008918479804039244) (lf 1237015) (lf 1237015)) (node (lf 17114325151) (lf 12080971828) (lf 17114325151) (lf 17114325151)) (node (lf 1990885) (lf 1062939682415673380) (lf 1990885) (lf 1990885)) (node (lf 3293463) (lf 130849266335812) (lf 3293463) (lf 3293463))) (node (node (lf 1351717) (lf 918828891647868972) (lf 1351717) (lf 1351717)) (node (lf 59928551661581) (lf 98967723868206) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 1071965573368102982) (lf 16040960235) (lf 16040960235)) (lf 3211601))) (node (node (node (lf 1543626759) (lf 10939924558) (lf 1543626759) (lf 1543626759)) (node (lf 1369155862660497452) (lf 7527055294175667142684) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 135804250415303) (lf 9372026965513663807564) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727329415253) (lf 6789140490831622602772) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 7527046286980976582794) (lf 918828892922937388) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1548467) (lf 100066161770526) (lf 1548467) (lf 1548467)) (node (lf 15101304989) (lf 698140415144149006) (lf 15101304989) (lf 15101304989)) (node (lf 141304358953199) (lf 8781695104366632828964) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 118209782145171) (lf 1135023662652096579) (lf 118209782145171) (lf 118209782145171)) (node (lf 46734412128261) (lf 1135019267558703180) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852630117) (lf 10402431024) (lf 7852630117) (lf 7852630117)) (node (lf 3211559) (lf 9002983994349209714758) (lf 3211559) (lf 3211559))) (node (node (lf 88859811120685952352403462) (lf 1135002773273673774) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535523106831) (lf 116559910174766) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104127639725) (lf 1044953871208480856) (lf 139104127639725) (lf 139104127639725)) (lf 3391835))) (node (node (node (lf 11342585991) (lf 92369916755996) (lf 11342585991) (lf 11342585991)) (node (lf 101716973740197) (lf 9297978754052024352796) (lf 101716973740197) (lf 101716973740197)) (node (lf 1549291054346977352) (lf 1144052852273938510) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 2023543) (lf 7305649325995941199894) (lf 2023543) (lf 2023543))) (node (node (lf 711647915559436422) (lf 954858784151855150) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4094074925) (lf 8855392005370522796062) (lf 4094074925) (lf 4094074925)) (node (lf 6375989279) (lf 738675560972320788) (lf 6375989279) (lf 6375989279)) (node (lf 17249050865) (lf 127550328799280) (lf 17249050865) (lf 17249050865))) (node (node (lf 253979) (lf 819740903752515612) (lf 253979) (lf 253979)) (node (lf 1035945575395639430) (lf 1144046258022760560) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927751) (lf 140747891277872) (lf 7449927751) (lf 7449927751)) (node (lf 3211577) (lf 1099008059235991632) (lf 3211577) (lf 3211577))) (node (node (lf 15637749925) (lf 963880281084444744) (lf 15637749925) (lf 15637749925)) (node (lf 53331750395977) (lf 1135006070466002996) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298226494919463764140) (lf 1108015258960576620) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3309929))) (node (node (node (lf 1138699) (lf 1134992876326379548) (lf 1138699) (lf 1138699)) (node (lf 34638307581975) (lf 9371900838335818137628) (lf 34638307581975) (lf 34638307581975)) (node (lf 778315) (lf 139653010145376) (lf 778315) (lf 778315)) (node (lf 1144050110474928310) (lf 7969741127546529169444) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 46732801187861) (lf 1144014369366499382) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564735) (lf 94569274916908) (lf 1564735) (lf 1564735)) (node (lf 106390194929471084095537232) (lf 85222217875478) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3514795) (lf 1062950674377605176) (lf 3514795) (lf 3514795))) (node (node (lf 2080563215) (lf 10604380190) (lf 2080563215) (lf 2080563215)) (node (lf 127557845983430) (lf 109962706092076) (lf 127557845983430) (lf 127557845983430)) (node (lf 13282160193960349040712) (lf 129752774836292) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3211591)) (node (node (lf 33538393350157) (lf 1080980468466057300) (lf 33538393350157) (lf 33538393350157)) (node (lf 64327403610195) (lf 8855401025763917086774) (lf 64327403610195) (lf 64327403610195)) (node (lf 1144045712696983726) (lf 1062926485121794060) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3277175)))) (node (node (node (node (lf 2483134469) (lf 85771571191836) (lf 2483134469) (lf 2483134469)) (node (lf 96218744414351) (lf 783718704608559132) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106587159) (lf 13690847308) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153054011731837160) (lf 7969741115451901263886) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 86321394720901) (lf 112161460944931) (lf 86321394720901) (lf 86321394720901)) (node (lf 12416639145) (lf 94568603549726) (lf 12416639145) (lf 12416639145)) (node (lf 6510321741) (lf 85221547048972) (lf 6510321741) (lf 6510321741)) (node (lf 9445872513900345000124) (lf 8781541981979301953572) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10256777044238822162438) (lf 1135019264605519939) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 17181425852) (lf 918844286421270600) (lf 17181425852) (lf 17181425852)) (node (lf 1990887) (lf 137999849914406) (lf 1990887) (lf 1990887)) (node (lf 3522845) (lf 1108004263508508740) (lf 3522845) (lf 3522845))) (node (node (lf 99517413531813) (lf 1080958478233501740) (lf 99517413531813) (lf 99517413531813)) (node (lf 100344827939109294114947084) (lf 7527172397661583638574) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 1153059506604736582) (lf 1941613) (lf 1941613)) (lf 3424597))) (node (node (node (lf 4764917767) (lf 117657408552995) (lf 4764917767) (lf 4764917767)) (node (lf 3691421747) (lf 95667980976156) (lf 3691421747) (lf 3691421747)) (node (lf 8191327264458147414166) (lf 1080980466318344270) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 64328208916533) (lf 891794094777991188) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 43433863667727) (lf 954857684640227372) (lf 43433863667727) (lf 43433863667727)) (node (lf 1564851) (lf 109961766567966) (lf 1564851) (lf 1564851)) (node (lf 16980353229) (lf 85221681168398) (lf 16980353229) (lf 16980353229)) (node (lf 9408965512754617893054) (lf 1062940778772955174) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 118209782145159) (lf 1144031961552699459) (lf 118209782145159) (lf 118209782145159)) (node (lf 97926681115943859833552900) (lf 1376334) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6778560549) (lf 10402529328) (lf 6778560549) (lf 6778560549)) (node (lf 3457325) (lf 9003056051943247773766) (lf 3457325) (lf 3457325))) (node (node (lf 127005875364007) (lf 1080962876280012852) (lf 127005875364007) (lf 127005875364007)) (node (lf 100949364644900102929465414) (lf 9298122879135705120814) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057823917) (lf 1062977065811017832) (lf 132507057823917) (lf 132507057823917)) (lf 3318163))) (node (node (node (lf 13490266247) (lf 783712101566103580) (lf 13490266247) (lf 13490266247)) (node (lf 134702322458773) (lf 7896125283639350624284) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709622509769) (lf 131955623329876) (lf 123709622509769) (lf 123709622509769)) (node (lf 69826975162455) (lf 82468741185558) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 783713206178758790) (lf 98961281540148) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8389107757) (lf 8855401012569777553438) (lf 8389107757) (lf 8389107757)) (node (lf 15101321375) (lf 81368424079380) (lf 15101321375) (lf 15101321375)) (node (lf 3162371) (lf 135247849717808) (lf 3162371) (lf 3162371))) (node (node (lf 1269907) (lf 1080949682140479516) (lf 1269907) (lf 1269907)) (node (lf 57729259987013) (lf 783720898397323308) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 1130531062167699512) (lf 6912794663) (lf 6912794663)) (node (lf 3391803) (lf 8781695132953935151192) (lf 3391803) (lf 3391803))) (node (node (lf 3154485291) (lf 954875280852942924) (lf 3154485291) (lf 3154485291)) (node (lf 12396644407632502292552) (lf 131953475846196) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 69826572574767) (lf 6051171644292049518604) (lf 69826572574767) (lf 69826572574767)) (lf 3309933))) (node (node (node (lf 9597722763) (lf 819741998096760862) (lf 9597722763) (lf 9597722763)) (node (lf 135802505339063) (lf 9371909845535072895004) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810643) (lf 139654889193596) (lf 1810643) (lf 1810643)) (node (lf 2072827) (lf 972867685371478052) (lf 2072827) (lf 2072827))) (node (node (lf 12147925139) (lf 109962102161480) (lf 12147925139) (lf 12147925139)) (node (lf 4228243487) (lf 1135001675372658732) (lf 4228243487) (lf 4228243487)) (node (lf 123709958095064) (lf 972862741730230294) (lf 123709958095064) (lf 123709958095064)) (node (lf 3244301) (lf 8781695115361749106744) (lf 3244301) (lf 3244301))) (node (node (lf 999903581552459926) (lf 95668787085358) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 5167996939) (lf 954857684640317484) (lf 5167996939) (lf 5167996939)) (node (lf 1621357445551800392) (lf 134148203773979) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 3342663)) (node (node (lf 90673421238057828838834188) (lf 14362476630) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 64327403610133) (lf 138550679928886) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129856946225) (lf 9076861010750892507148) (lf 62129856946225) (lf 62129856946225)) (lf 3187075))))) (node (node (node (node (node (lf 286739) (lf 3441021) (lf 286739) (lf 286739)) (node (lf 1062944631225090188) (lf 1144046256412147824) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102762974708232082422267924) (lf 112163608428616) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129722695761) (lf 6125057700878335901710) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 42333143932939) (lf 963857187447791646) (lf 42333143932939) (lf 42333143932939)) (node (lf 135802505322663) (lf 139648446742556) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827019) (lf 1130484879725854732) (lf 1827019) (lf 1827019)) (node (lf 70926889558125) (lf 828752496758816804) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12147990677) (lf 112161125417036) (lf 12147990677) (lf 12147990677)) (node (lf 1564831) (lf 963865989043896366) (lf 1564831) (lf 1564831)) (node (lf 843877) (lf 90170355908644) (lf 843877) (lf 843877)) (node (lf 3260687) (lf 1044943972181000260) (lf 3260687) (lf 3260687))) (node (node (lf 319523) (lf 123156577779808) (lf 319523) (lf 319523)) (node (lf 44535388921925) (lf 8855401020266358947884) (lf 44535388921925) (lf 44535388921925)) (node (lf 128108474212521) (lf 138001997496390) (lf 128108474212521) (lf 128108474212521)) (lf 3457357))) (node (node (node (lf 1155205) (lf 95668451541038) (lf 1155205) (lf 1155205)) (node (lf 1071961176664260774) (lf 1134999475544096796) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426781003847) (lf 9298113888429124780108) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986913395) (lf 8707754993589701623822) (lf 7986913395) (lf 7986913395))) (node (node (lf 112711552868493) (lf 131952670539811) (lf 112711552868493) (lf 112711552868493)) (node (lf 1515689) (lf 7822230222052832739358) (lf 1515689) (lf 1515689)) (node (lf 6241820701) (lf 1130531059214909452) (lf 6241820701) (lf 6241820701)) (node (lf 69826975227999) (lf 1071946878650286116) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10671546503) (lf 131948912164931) (lf 10671546503) (lf 10671546503)) (node (lf 614467) (lf 1080973873006903368) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 1044926383417786406) (lf 1925283) (lf 1925283)) (node (lf 3178789) (lf 972886377069412422) (lf 3178789) (lf 3178789))) (node (node (lf 8412526037914533249156) (lf 900815592649981998) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 129756131049612) (lf 112161863598126) (lf 129756131049612) (lf 129756131049612)) (node (lf 68727060930605) (lf 129752774836304) (lf 68727060930605) (lf 68727060930605)) (lf 3473751))) (node (node (node (lf 1630343) (lf 1335440) (lf 1630343) (lf 1630343)) (node (lf 1482805) (lf 8855247889082935050268) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 1135024762163740750) (lf 1777753) (lf 1777753)) (node (lf 139104664461493) (lf 1044916484390387732) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 96216999387275) (lf 1144008871808360492) (lf 96216999387275) (lf 96216999387275)) (node (lf 1466523) (lf 112160789856286) (lf 1466523) (lf 1466523)) (node (lf 6510338127) (lf 85221681266702) (lf 6510338127) (lf 6510338127)) (node (lf 70926889525345) (lf 101160438923312) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 1515669) (lf 1135039055815114819) (lf 1515669) (lf 1515669)) (node (lf 98531217821732469624815622) (lf 1135023665605214292) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676901) (lf 138004279394352) (lf 15906676901) (lf 15906676901)) (node (lf 3522863) (lf 1071975465952673872) (lf 3522863) (lf 3522863))) (node (node (lf 8486322024707295297670) (lf 100065222443062) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100949364644899552838074382) (lf 9372080992216517935150) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127590573) (lf 1130538761970434152) (lf 139104127590573) (lf 139104127590573)) (lf 3162467))) (node (node (node (lf 1646725) (lf 918841536836894748) (lf 1646725) (lf 1646725)) (node (lf 9002857885867424645268) (lf 1080949679992717340) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101272265) (lf 9298239994716249522262) (lf 15101272265) (lf 15101272265)) (node (lf 140204310421719) (lf 1107967979624726550) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10134659219) (lf 1144013269854871604) (lf 10134659219) (lf 10134659219)) (node (lf 2072765) (lf 131951999451166) (lf 2072765) (lf 2072765)) (node (lf 1843297) (lf 85222083919892) (lf 1843297) (lf 1843297)) (node (lf 3260675) (lf 1071986461069115440) (lf 3260675) (lf 3260675))) (node (node (lf 6241361941) (lf 774706006990356510) (lf 6241361941) (lf 6241361941)) (node (lf 57729796874309) (lf 810742496161595436) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577847527) (lf 10402529348) (lf 16577847527) (lf 16577847527)) (node (lf 3178821) (lf 9076861061328427384936) (lf 3178821) (lf 3178821))) (node (node (lf 8633859947400709554314) (lf 1144026465202847820) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430150867) (lf 7896125297933001785398) (lf 14430150867) (lf 14430150867)) (node (lf 140203907735787) (lf 7969732107153134878732) (lf 140203907735787) (lf 140203907735787)) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 1597573) (lf 1597573)) (node (lf 26941189316623) (lf 756691609286066204) (lf 26941189316623) (lf 26941189316623)) (node (lf 990910679573217428) (lf 116561655005256) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 62129454063665) (lf 7305649321597894688782) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9887797112474035109892) (lf 1134993975838007326) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 9076626847213796245654) (lf 918826693564137502) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056403) (lf 85221546786828) (lf 2056403) (lf 2056403)) (node (lf 114852675792889672121417788) (lf 891802890871013412) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 99516339626117) (lf 954875284275494988) (lf 99516339626117) (lf 99516339626117)) (node (lf 17114325175) (lf 98967321428020) (lf 17114325175) (lf 17114325175)) (node (lf 106994141370981130044981282) (lf 90170356006948) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162391) (lf 118753162035268) (lf 3162391) (lf 3162391))) (node (node (lf 1368227) (lf 810742500590780460) (lf 1368227) (lf 1368227)) (node (lf 44535388872717) (lf 131952938975276) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080992019110232232) (lf 1130531063107223622) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3457359))) (node (node (node (lf 11074117765) (lf 112161125957708) (lf 11074117765) (lf 11074117765)) (node (lf 8781505959233624260750) (lf 94568469331996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215151126) (lf 9371909871923351961676) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880243) (lf 9076861011850404134926) (lf 16577880243) (lf 16577880243))) (node (node (lf 6346382602072256233604) (lf 878297596391964716) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 516123) (lf 9297969747952281223198) (lf 516123) (lf 516123)) (node (lf 15101305045) (lf 1130534357749841932) (lf 15101305045) (lf 15101305045)) (node (lf 115457138711704186634616894) (lf 8560262117887677497380) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 14429642887) (lf 1008922871206674499) (lf 14429642887) (lf 14429642887)) (node (lf 1728707) (lf 1008918477992099916) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 1071947981182058534) (lf 7852597349) (lf 7852597349)) (node (lf 3309861) (lf 1098987168514834502) (lf 3309861) (lf 3309861))) (node (node (lf 10847144912193109418018) (lf 963865987433283630) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 44535523139655) (lf 11677581358) (lf 44535523139655) (lf 44535523139655)) (node (lf 110016382146554406048989228) (lf 138005084799056) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3277145))) (node (node (node (lf 11208417415) (lf 138548129792067) (lf 11208417415) (lf 11208417415)) (node (lf 64325255864341) (lf 7822239228152575868956) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332287332425) (lf 1144046255204073550) (lf 53332287332425) (lf 53332287332425)) (node (lf 1135041812513849524) (lf 9076870022348193775636) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 96217938911371) (lf 918841538044854318) (lf 96217938911371) (lf 96217938911371)) (node (lf 2056347) (lf 10603839518) (lf 2056347) (lf 2056347)) (node (lf 8523604055) (lf 1130533258372415502) (lf 8523604055) (lf 8523604055)) (node (lf 17249067249) (lf 108857020432432) (lf 17249067249) (lf 17249067249))) (node (node (lf 118759605059732) (lf 92369446895644) (lf 118759605059732) (lf 118759605059732)) (node (lf 963880284776317062) (lf 15033761888) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986815079) (lf 134150821412912) (lf 7986815079) (lf 7986815079)) (node (lf 3424565) (lf 1099005860212703312) (lf 3424565) (lf 3424565))) (node (node (lf 15637749927) (lf 1135007171320184886) (lf 15637749927) (lf 15637749927)) (node (lf 53331750412361) (lf 112162266251316) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298240007368016167084) (lf 1130537662727225452) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3211625))) (node (node (node (lf 13490266257) (lf 963877533110681628) (lf 13490266257) (lf 13490266257)) (node (lf 65424767508519) (lf 8855392004271011168284) (lf 65424767508519) (lf 65424767508519)) (node (lf 761931) (lf 9372081014206750490710) (lf 761931) (lf 761931)) (node (lf 1144050111280365750) (lf 6789149506826970382372) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 14161436819) (lf 1008906378532118582) (lf 14161436819) (lf 14161436819)) (node (lf 12684992669) (lf 9372080983420424912926) (lf 12684992669) (lf 12684992669)) (node (lf 6510288977) (lf 1130533258775068692) (lf 6510288977) (lf 6510288977)) (node (lf 3350935) (lf 101160439021624) (lf 3350935) (lf 3350935))) (node (node (lf 990895282651873428) (lf 918821195066474526) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 14564270279) (lf 7896026213243641315372) (lf 14564270279) (lf 14564270279)) (node (lf 16577781927) (lf 138003205521476) (lf 16577781927) (lf 16577781927)) (lf 3293509)) (node (node (lf 59926403964941) (lf 1179726) (lf 59926403964941) (lf 59926403964941)) (node (lf 8929188018558074372242) (lf 12214452278) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1080995317913796782) (lf 891789697402585100) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3162487)))) (node (node (node (node (lf 7158066364012550996100) (lf 3473791) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 91277957943850287122169894) (lf 86871887822876) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1098999269854716052) (lf 139651399532616) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 141303419363565) (lf 8781388847497343172622) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 112709673787531) (lf 107213927809068) (lf 112709673787531) (lf 112709673787531)) (node (lf 20938432566) (lf 1134999475678314526) (lf 20938432566) (lf 20938432566)) (node (lf 9224371956932425629850) (lf 137998105083916) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304224653501) (lf 891802891542118436) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 47832447049751) (lf 1080976068271767619) (lf 47832447049751) (lf 47832447049751)) (node (lf 12752224440) (lf 900819992307105846) (lf 12752224440) (lf 12752224440)) (node (lf 1876163) (lf 1071946881670430756) (lf 1876163) (lf 1876163)) (node (lf 3326231) (lf 134148203872324) (lf 3326231) (lf 3326231))) (node (node (lf 10773348927599370608674) (lf 94567664304172) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 100344827939109294114947140) (lf 819750794927980590) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726091) (lf 1130534361642156102) (lf 15906726091) (lf 15906726091)) (lf 3244369))) (node (node (node (lf 2617368583) (lf 9664315459) (lf 2617368583) (lf 2617368583)) (node (lf 167133284016174) (lf 783712102304301084) (lf 167133284016174) (lf 167133284016174)) (node (lf 119311441649815) (lf 138552156323916) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727329415221) (lf 738671707312914452) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 7527046286980775231620) (lf 918841537910636588) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1548459) (lf 9297978755151535980574) (lf 1548459) (lf 1548459)) (node (lf 14832804045) (lf 738675560569667598) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099734106302) (lf 9076861023945032040484) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 100615985488007) (lf 1144030862041055299) (lf 100615985488007) (lf 100615985488007)) (node (lf 97926681115943860034904130) (lf 1144026466813460556) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315693637) (lf 16844881968) (lf 7315693637) (lf 7315693637)) (node (lf 3260711) (lf 9076770970644182138950) (lf 3260711) (lf 3260711))) (node (node (lf 100617059377319) (lf 1144009972528431150) (lf 100617059377319) (lf 100617059377319)) (node (lf 61028331806735) (lf 9298113871936450363438) (lf 61028331806735) (lf 61028331806735)) (node (lf 130307900154029) (lf 1130531064315183192) (lf 130307900154029) (lf 130307900154029)) (lf 3440987))) (node (node (node (lf 13490069639) (lf 107213659275292) (lf 13490069639) (lf 13490069639)) (node (lf 103916265447589) (lf 109961632350236) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709622509781) (lf 8855401042256591503444) (lf 123709622509781) (lf 123709622509781)) (node (lf 69826975260759) (lf 738672807629848598) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 783705509597364358) (lf 963865983540813870) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 4094074909) (lf 116558836432926) (lf 4094074909) (lf 4094074909)) (node (lf 8523603999) (lf 1130494775867523092) (lf 8523603999) (lf 8523603999)) (node (lf 17249050849) (lf 129749620490288) (lf 17249050849) (lf 17249050849))) (node (node (lf 221203) (lf 900805697045331996) (lf 221203) (lf 221203)) (node (lf 1646665) (lf 16912810108) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 138001057873976) (lf 7449927719) (lf 7449927719)) (node (lf 3277113) (lf 1108015258624950352) (lf 3277113) (lf 3277113))) (node (node (lf 15637881001) (lf 1008916277358231624) (lf 15637881001) (lf 15637881001)) (node (lf 62127843418185) (lf 116560312827956) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298240007367613317292) (lf 1130538762238869612) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3342697))) (node (node (node (lf 1006739467) (lf 1144000075715338268) (lf 1006739467) (lf 1006739467)) (node (lf 65424633159703) (lf 8855401011470265925660) (lf 65424633159703) (lf 65424633159703)) (node (lf 680011) (lf 138554572243056) (lf 680011) (lf 680011)) (node (lf 2056315) (lf 828752495148138532) (lf 2056315) (lf 2056315))) (node (node (lf 10182981046450943836164) (lf 918844280247222339) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4228309039) (lf 954857690277511212) (lf 4228309039) (lf 4228309039)) (node (lf 141302345490649) (lf 137998776172566) (lf 141302345490649) (lf 141302345490649)) (node (lf 3547567) (lf 1071957873766563896) (lf 3547567) (lf 3547567))) (node (node (lf 86441664369572064459407374) (lf 1134993977180651550) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1663051) (lf 918828887218683948) (lf 1663051) (lf 1663051)) (node (lf 1621357445551800420) (lf 138004547862596) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3227975)) (node (node (lf 59926672416781) (lf 14228258900) (lf 59926672416781) (lf 59926672416781)) (node (lf 48933972369429) (lf 117659958689846) (lf 48933972369429) (lf 48933972369429)) (node (lf 1974385) (lf 1098955282677628940) (lf 1974385) (lf 1974385)) (lf 3309943)))) (node (node (node (node (lf 4630618117) (lf 86871082819614) (lf 4630618117) (lf 4630618117)) (node (lf 131403384971407) (lf 900812294920405020) (lf 131403384971407) (lf 131403384971407)) (node (lf 52232775720983) (lf 1144026463994495052) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507124990184) (lf 972855590743572494) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 95117487743109) (lf 112163273637964) (lf 95117487743109) (lf 95117487743109)) (node (lf 1515703) (lf 95668115193886) (lf 1515703) (lf 1515703)) (node (lf 8389402717) (lf 137998105182220) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513899808129212) (lf 9002902910864219226148) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10256777044239291965446) (lf 1144026466477916236) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 17181425848) (lf 109962437705800) (lf 17181425848) (lf 17181425848)) (node (lf 1892547) (lf 1130512369261789222) (lf 1892547) (lf 1892547)) (node (lf 3359007) (lf 1062977062656868420) (lf 3359007) (lf 3359007))) (node (node (lf 125906229502117) (lf 11543904300) (lf 125906229502117) (lf 125906229502117)) (node (lf 100344827939107644646129676) (lf 900815588220796974) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68727060930667) (lf 118757658394704) (lf 68727060930667) (lf 68727060930667)) (lf 3473749))) (node (node (node (lf 4765048839) (lf 131952335257712) (lf 4765048839) (lf 4765048839)) (node (lf 12282405043) (lf 6715425576528734748700) (lf 12282405043) (lf 12282405043)) (node (lf 9076798002144061571222) (lf 14227767374) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13724904574675183108148) (lf 81369229721620) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 9961448981879698046982) (lf 1008913530458210348) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1564843) (lf 918821190637289502) (lf 1564843) (lf 1564843)) (node (lf 14832738461) (lf 78073580519438) (lf 14832738461) (lf 14832738461)) (node (lf 2105473) (lf 1071947978161913894) (lf 2105473) (lf 2105473))) (node (node (lf 1237141) (lf 15033172035) (lf 1237141) (lf 1237141)) (node (lf 1630279) (lf 138549740404814) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 16844980272) (lf 15906709733) (lf 15906709733)) (node (lf 3506477) (lf 9076843028238220197958) (lf 3506477) (lf 3506477))) (node (node (lf 6715398561535624495238) (lf 12080775220) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100948774286038799349235726) (lf 9371909855430677545006) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104396091597) (lf 1130533264412213352) (lf 139104396091597) (lf 139104396091597)) (lf 3375457))) (node (node (node (lf 1187973) (lf 878297595318222876) (lf 1187973) (lf 1187973)) (node (lf 6936804533563976614036) (lf 8855355975473992138780) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101272279) (lf 9298239993616737894484) (lf 15101272279) (lf 15101272279)) (node (lf 69826975031351) (lf 1107967979624464406) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 9731956877) (lf 963869282075697204) (lf 9731956877) (lf 9731956877)) (node (lf 8389107741) (lf 117658348077086) (lf 8389107741) (lf 8389107741)) (node (lf 17114587351) (lf 85222083821588) (lf 17114587351) (lf 17114587351)) (node (lf 3187075) (lf 1071975465952673840) (lf 3187075) (lf 3187075))) (node (node (lf 1269899) (lf 10470162460) (lf 1269899) (lf 1269899)) (node (lf 48933703852103) (lf 7822203208151649861676) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040927463) (lf 1130537659237564472) (lf 16040927463) (lf 16040927463)) (node (lf 3506491) (lf 9076843038133824847960) (lf 3506491) (lf 3506491))) (node (node (lf 11745468587) (lf 1008918476381487180) (lf 11745468587) (lf 11745468587)) (node (lf 12396716465226540220488) (lf 138550545711156) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129856700463) (lf 6051207673089068548108) (lf 62129856700463) (lf 62129856700463)) (lf 3162479))) (node (node (node (lf 11476770955) (lf 900806791725080606) (lf 11476770955) (lf 11476770955)) (node (lf 101717107859607) (lf 123155772080156) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810635) (lf 16844980251) (lf 1810635) (lf 1810635)) (node (lf 2089211) (lf 1044925280483147812) (lf 2089211) (lf 2089211))) (node (node (lf 14295408787) (lf 109956397858883) (lf 14295408787) (lf 14295408787)) (node (lf 8523341871) (lf 1144008874627416108) (lf 8523341871) (lf 8523341871)) (node (lf 1153045214564942040) (lf 1071941933532561430) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3260685) (lf 8781713129760258621496) (lf 3260685) (lf 3260685))) (node (node (lf 999903581552459918) (lf 98967321968692) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 7181295691) (lf 963864884029276204) (lf 7181295691) (lf 7181295691)) (node (lf 1621357445551784008) (lf 138005084799044) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 3375433)) (node (node (lf 130303739125901) (lf 1080987065535823968) (lf 130303739125901) (lf 130303739125901)) (node (lf 64327135043605) (lf 139650191573046) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856913489) (lf 9076870017950147264524) (lf 62129856913489) (lf 62129856913489)) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p25109 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb940b550aba1462c5a850d0a921411d260d882370e921cca854c071214f01ac4ec50a5856e0892851c30305120ad418b50a19652427e036898aa13b008c1fd80e3067604743b387fd0e1d426e13681b2a123424482a455b830e156a84cc5930b5d425e10681731db1425631782d0a127038c08e509182e640b2847c51f0a42005a846c20d01ad41be837877aa1170ffc754435588320d52844c7ff0f92143a843c5df18f1409e0c781c48ddb1bb43b747ef8ffa1fba2adc55b204d421614081c4a10716542f750818c2a157c2f7505fa0be17320f2c1e505a141fe0c3855d036541f610781b0a0f7083406e50798ef641bc0d8507784463a9a83ac31509c611ba839cfbb0ee941c60c3826d023241140d9506f8f7a1ce2836c14d028e3a8471d842301c64152835c487074541a629185f4a0cf15ec832d00b0f99418e10881b0a0c3173c82fc5230c95110e191853907f20cea220c441090a110a82ec0511fc5416e1f3843ea0b30fec19d50578a623a4282ac325068e046c3898778a0a715642148346852315b40238352851f0a3c15e82908ceb009c06f8674a0a300d40ba811aa09f15042c64021830a0082826c1872091412e1848f768e0b1fcc38250498aa600ec0d9434d86560d32823c18701c609b40d9811d208b1cdc389c7e10e25099e026835084cb099c15a8264a08712bc820c4d909f93ee60288fb8a07f04ac270843ea07b10d41a646638a9e14bc31385750f9a1ff43f786628ca718ec538464f895e118427e45d78ca6145432745d38bae144c2e9503b90121cf63f3873c8e831d943a050398aa215ea81bc1dd043109f603e80ae84f709f413d82d0838f0c3418881c6a06b0c2c1444ef39de63bdc2fc8ef49f0b086433d8f84a06701f406b4ed980fa034a33ac07d0165039e073807d002d19c6338851d0ce93b5e76b8ed90bf23b527edc56f038d14161828fda8a07141423d85029037206c3b0c2b10eca1d823fdc2790ea320543fd875082e305640b8503180fa02c2817c15f02b202c2816c07d01a940ae35a85eca05306440f08016a04f09bc0d95025860a0c5a811c55d068b0c941a247eb864a00fc1a3472d8e5a1f843f5502185720b2c101501f831e15ac294501d8fa21d363f9874ca03715e40d890198be21f323a4c7fd0e91405e8058792a02b077c1125013876a274a808c401201f201c3cec7fb0f3918b629486810c5a125a806c49f0d150ce61918338a0171ff43b95009890612541d24199830a06624b2c17512c9401e11285ee8d1719e434550058abe1622315c6810c55400e191853106ce0ce2315c62b092d008612585330042066a800c53106d215ea7ffc379093a0e6205cc4e3062a1aea05ac0b5001a02e22f9c30d0be519ae25b83a48c8b19fc26f866b0d71190632286410a513ff616e85ab0d1d11be0ad817c8743136c7fe439b873611bc1d04ffd8cfe1b447fdc3090d751a7e25e869e8dc719f434e869f0c5215142944321831a00ac2a4825b03a2069a18fc32105660c7a370c0090dc61b827fccf7b0f7d3fde2b683548dd318042a6857c8dbf1d4c3ab86df0dd21fbc3e986650a1215ea7fac4b707513fce11f828a8eab1ca43aa46bd8cfe1af27f8c7e10ead334e0ef82028fdb1ffc38547df8ffa1f7a376c6ed0fd933466698cd1092d3fbe3de876e8e531ffc39447318ac63fa2377c6ef0e613fb600b808382be020a3d7c7e10f5d3fae195834e9fd30cac1a84fe78ad215c41134fe386563f8a7c3c2b704551e3e7c3878e9fcb16542f64fe38ae20d427f0c18f038d1e2e177816e82231e2c40887be8207044408180169fbf03fc08580169fbb148c3264fdb83be08aa0b7c4bb02dd3f6625b840e9faf0cac1aa4fd5854e3e7a7e9c32b0ae20d527dbc1591f6d3f460c78571038d3f3e172831c9f9b1dac37ec7f30df93f2e173831c9f9312ec08484169f8f0a9c5ac4fb582b23ed27e2c8110f153f0e3b68fc18fc21c323edc7f30fb53efe25883a49f7b19f434f4fbb8ffe1da27dcc57103891e8640887a08f531c643e046f38de61e3a3d2c7c50f511bc637887a49f5305647d44fb7897e3ed617281709f671dbc3de872e9f630b8c7cd40ad897e02b27d4c4c11f511ade33f86b69f5f00140008531067215ec7d6c7690ffe1f3a7d5c15b02be03527d4c2f302e13e9e2ca85ce8fc71f8c309474f8e9e1fec403459183be089a2c7c58f0a2216427d2c51d0a4617b2407c5110a2617b23f1c80f10221f8a3f2c6f30fc93e4616d8f909f473dec4004fa18cf6134c2ed86aa9f3f0b8c18b4f9d854e0c5a7bbc2a31eed3e6e0ef82089f330adc11347478cf21d1a38cc8050e3105fe068817e9f2f0cb419784969f2b0f942174f938b4e07ea7c8c4ad0b4e1a3a7c7c23f1f1b077c17482d09f170bac7c4c1071ee11d1e256868c8be7056c094817c8be31ff439940db8be2146c2f940d981b2004406d46f78dee1d1a3e3c6df0f8e143a7c2cf850d613e1e3f388169f0b205c3a1c7e70e853e0e07380169f03056c0bf4f7f87ce1042401c80510051c7e408871e9efb2064391c7c50e453dee408880e9ef30c5c15a828a85430a847bbc2e1062d02b60ac80ad05de05c237ac6f50e353dd64cf808b13c505be0ac810902dd3dce291851b02b605f409581290ce53dc60ac816e9edf3db461983cb18993db61e983d91839) (q (ReplayFast.packedGroup 6 0x6ce1b486de80eb3a441b4807482cf001409f836f1d42059c7398571000e3a441ab832b000a010c71d83fb07de1da43ff87ad06a905f62a98187038a06ca0b3ce9106de3a841ab8075800e154c002813f0dbe38ea002c075008a395c0b3803d1d2e15c47f4817d1cae059c01e8e9706ae01d401a8e110ae239ec0028e87008a063c038845320ee070a0bece5702ce00f474b807504d201c420b4167800a01d4022817d0dd215c45b4416582ea047c14b82830e29046e10382b7041501e6079814e800b046c0028ea100ea011472b803d00f23a5a08dc0051d4201d4022817d00f315c41b78fe8800b01d40e6818f1cae01e401e8e971f7209a40228571000a343c7558425028e38ec7f480070a9e0d5c2848e9080f301d40e6818f02fa3ee41348d0f1d56395c2128007028e38ec3b18e9080eb395c7398757000e00ec0be87d71d220c8c1ab873b1d42011c1958553030e3444686814700da38ec07183fb07de008c3b787670eda1ef43fe87e10e721b74387870d001242d407b80751bca059c0b280791c22046c0da82771fee3aaa0dac03b030e06d484b81188237106408d817301a901ee2fc857480f300ec0ba905100f601e408c841f083a09cc13a875f88f20ac43af87ba8faf1cec750803b02fa011c003903d028e38ec3eb803b030e424c82290488faf09dc755856d1fd11d8e191853106d2427239dc03b02fa001c2a9901b1d5609dc73d904d0e761d8c3eb8ea3000e15dc30090911d4d40f619590ac8eaf395c7398e8704da001c385904c8dd340f47508e57000e3a1c3748e73030e154c13690490e761d8c3eb8756a15b106421282911d551ba6374905d02f91ba6038909e88a71ba4003435586aa114a1f7c02307dd40f60be80071d46406c755854f21223a9c81e8e730ee639ea848c36f20cb011c82bc5691fd140f61b7905ca0370dbc195903c9f1f0c2c7c7471b8e360ac43afc7c50ebd3f6e0ba80c09d47415c0034d0f808a073475244518ec61cea0bec17d08a23a8474b813f1cae108c00383630aa20c941a3877b0f7a1f543abd0011d2111460a4817d800e3a5c3ab836302fa15440a18e5708a23a423f8c163011d1d5e3ab8ea08d6b159c35a4773830e0844300901a8eb740642bc4757829a05f674b817d0fe11b7e01190011f5a0fba0bec0071d2e05f41ae8e9082fb05f43ad42218ab6071680c857a82fb3a1c74b87731ce601140be8e87000e39ec3b98e73031e09c4755856f038a09a474885310eae0882138c55104e210a436f8296838f063c0e3817897cb41942bc4773800e41e439d87630fae3a4429890388443001c2a887d31d4615e20bec07100d638ec0718e87000e3a5c2a8857303b242b4110817d08324242110c1151a1e38440ba877312d905f6038806b01c6045403e90b91fb608840be8eab04e210a45f2417d9a1e03540be84e30ce13f6e0c780070aa23f6c76c8eab02e610a482a50b9836e40ca856ce3b1a1e37940b190aca143063c140856f03813a960c78ea4a07b15b481e50598f821e6e402879a87df0c8c298905881db18ac24b80ed07dd0cee191833aa13714bc2bd5085830e06ca83cc1870aa6426a836c1870f56085483c46b58d6a19b2823c18f208d1ba637487d30eaf1f843ab8296a0c7061c831504784fe3ee2815c55320f93f5e0268fd69d5b14c42a686010af13a962b790849d47001c2fb86090c1a18047528ead1d4e165481546878d0e31da1a8cfad2071001e75180070ac60cac850835706a13aa62b18b6986ae3fa25b2c03b208d1d662b1871786560d46023835085071ef43ac4007800e42841418e96800f3a1c00380451ce6010c72b87171d2d1f663ff87d8954f14e41ff863e800f3a5c85080070507053414147018ffa1c023fcc1f70a6e0e5484c40079d2e001c3f8d0a105070a0c7504749830e1d2238bc03f0e2d001e74b8145000d1f2626d8500800f001c7398e87007e395c38bc26d0e161cca003c7171d42001c01e875b828a395a38bd0a105070d6c7484007828a001c7518565031e42841ab8283039e163c0e181c506160a3415a82c50456186418c4283800e3a8c2b2818f21420d5c0e7858d0b1e070c0e2904f06163aa428a8e571c223a1c687814902f238ec132817520da093c553831f0d9e116c3364007828a001a08ec8110eb60ac2003cea30aca063c743832521420d5c72b82831d5615642148271039e16340e1904f0a5614fc1118ea91d4a3a9c31385930cca1fc43fc87ff0ec61f2438b850f000e0472141ce7b1d4615940c78e8721420d5c0e7858d038607148278e910a7e08741418ea91d4a42e401480271c7609946f2820720da093c1ca81f716ca2da425b83aca1733a8c29f8ea51d52145c73d8e8721420d5c687807301be031c0a48de5040e005c71d826503ee03c4836824f07d62da285bc3090d9e0c7283ec18720f9422e314866ca0db15048458e908fef14fc2ca86150ba11ec612783ff01f11eae2aa83bb06891dce18381788e6709b483f470b8e661ff43a98296882f063c7dc4413882611f420b450987f6008c22987ad0f621ffc3de87690fee0cec284866488a3108c192803d068e1dcc3fe87ab0eea1ffc385814720da38ec071802307f603dc0c08450a16b007c07183fb02c603da859c3450187030c382c7050eed42c625d816ca15f144c2f750ad92ae) (ReplayFast.packedGroup 6 0x378c1da857e811f001435a81670292060c72b80c106460f7401a8077003e0e3c2bf83b51c7239ec071808f0df21bf4350876b0a160ce22bfc8fd13a6240402f80530afe15f60ba8aba87c70ffc60140c187ba00d46f08e371d1e01dc071801b02ea0c941da80c10e0623ec37043dd9bbe3954729857d00ee007c1c783b50072023c37c86fd20161dac708418383061ff471d88048307395c148803507ba0d641da8de11c6e01dc00d816302ea030438187070dce1bac04783d503050f7601a8e8f1bc639ec00f838f00ee05d404786f90dfe1c0437580c1079e060a148ce5506b2394a0b3c6b5000a1ddc0b38ddd1c1a380c70982911c1e00f421183dd1c2a00143bb877887bb007c2a887f320e60d1a0b3c1671c7600143bb86b507ba3a6472c83b502ea302c55d842902f205ec2718eb1061a19c21eec00502ce38ec3bb86b507ba1ebc739817507c639bc73b85031cfa1f2c035896c87c7303473e8aba87bb00146ef8e551ca613bc1da838f181a300425883a5090e13f20b3ce57000a1ddc35a83dd006a0f8c1da87af02cd0f8e7478e9b1bc639cc3e2801f0fe61dac374879707c51ebe1da842318150f766ef8e591cb6395472984ef076a0e3c00f87f307ba1e26374876a82cf3a4c7578de71cea007c0b387f28eef1e24023877b0eee3a4c1b38eae8ef3384c35a8e031c76383c21180e113a91156707803d084615441a387790f5e13bc22a42919c060a4470d8425182515fe0bd84851c6915f67198dde8a0f15fc283857c9cfb13740bd4e7b9bc6058c71c4e7781c2275a719c1631c6539d66f38e5900ee3f6a4ebc9d7202639ce2778e989cdf0edc1da8e9c8f671ecc4e94e57808e3faa71dc0470ef538d60bc817b057a0afc24380f11fd9385e1c080829a17342468584969c230ce42838344900b383c1ac8e0c8fcf3eb43ff47e1a0321ffa3c3c7e71d360d9c747477786d60d9474a46b58086001435a8feb0f0e1f840a281431d12382c74284ef06be0ed460685030f963a34284858f0eee17dc40247e1839e075c73b8e6f1c163a1401b83b50fc237961ac8e828f0f010c7f586b5000a05140a1813f0f0e3a247058e8b1d0a38d401c8551076a0d143ba8fbb07de3a0a688c7ff0a62008c3e78fbb0675343674d8e0f1ce239e43cb8553102217c43e687ff1d1d2da62a88344902300dc81548058dd20f823ffc5310af109162b482448ffb38541b38e0c8ff3405c1f047f58c1e180c75a47f3871e400a3f3c36106b23a523f0c55d041e1eb63d6841e8f8b0e3c74746b580863fac35a81450f8a2ca23ebc7c30b1d1f2e30c858e8f8b1e2400246b58d6a429a3dcc093002d1ad635a81cf00863fac00281450f0d1ad603586b48f6f3e943364739901e401235ac7b70526076400280431fd6274c4ea81450f661ee41da873909de10844eb8e1b0a061b443e18fa50d691ee62af82931d3213bc4eb831f0da21f0c3dc47b7800a010c7f587b68f871b6418f47bd9026200c39d473985261ce23ddc4dd1f011ee640785888f6f05143c447399c260ed439c47b38f661ed61da83b31c2d1ece7078e9d076e274a3c3c7871d320d84757469980721a642ae820f0f5b1df422881b08f5715ac0e147898f561e2474c47ab86ca0d7c74747979cf2183c74d40099f82002239cce7d03b239d43bd820f006e3a642ae81b10e721c3c1a2878986b23a4a3c3c36b06be3a6a3c1c57104891dee2b1824482cb00d40b240ed9f2e03b23b9c03d20a91dbe2a990708edb154c3b942218aa608820e3c15b038d1da62aa906c8ecb0b747c947638bfa1fe23aec32520a51cce01f87328eaf19e47fe474787963ffa348c6790d21065e0c28196833706140cd416982a605a219bc323066d0cf6191833c82ef05540bb41ad830e06b21a3c325068d06c60c381b0835f061c0d7417f862205fa356c67b0d591ace33d86b28d5f19ec35746ab8cf61aaa39dc6791f211a3633c868c8d1f19e434746b18cf61ac21f7c36907dd1c763b2871c8dbb1f1436e47258f8a1f0a38ac7c50f111a7e3de869e8e1f1ef43bd470d8fce1e1a35dc8050d750ac640282b081cb20140724709900a1e0a36fc8110dbd1bee3f087f48dd71f8439246e98fe61e5a373c7ff0df51a863fe86a08a1f1f2c28744798f6e11e2372c7b908f11b7e3d984788dbb1eec23c46bb8f6a11e2158c75d0561039638480e480131b9c00446b98dca0022350c6dd00111a7e37580088d3b1a4c2a290608d37148c2e746998aba00fc1da83448c8b0564858450980721eaa22bc4572085114e01f907e85230cac14842678656099a20fc03f2045107633e869e87070c147cf43558cfe3fea078c15d01e1079e0c881e686a719fc35c434f8cfe1aea0e1c18f038507060c781c0865b0cb41c1416b82b205aa0b6c15902d906a60c681a8834f06340d341a3831a068a0d2c18d034906fe0c781be868719f434e430f8cfa1a6a162c67d0d31091619583528327064c12241a1831a06820bdc15b02f505e60ad8178850719f4350427785be1d1a13ac30f0c8902e633f80b8841701447e84207807200fc70341c5858a0afc145407582c6257a003c551064a419c1a14005800e01d474b8005027e38ec0a28ea10aa20d8c36f8e90836b048400b41678e021d9a03ac167000a010c7f18e7302ce0cac0028043069e001c21b80751d41))) (q (q (ReplayFast.packedGroup 6 0x3d9c30f81c30616090c300828d028e393407883fb07d627d208dc04101a61e1c7b480091bfa009c039835700fa39b47b08dd71ba60cfc01e84230aaa0d1c22087751f76046c7b380790aca3c9475b81c30a7a009419c821d070a02cc81882ef0409046e7b48eeb0ae6180430f8b4881a700246fe8e6d1ec2046c75b81eb06ae09ac76281cd039e3d9c29980d31e8200f4211855104e20d1a069c18f06ae01f4020802706561ebc79286750a9a3da43c4822301a509ae1ab811b1d6e09ac7a083711e4a3d9c3d785530ce909ae01d807d0082108c2ae83470efa11443cb41eb9ec239b40048dfd02363adc0208eeb03d63c040e681d71d8a3d9c01d853304d63d042208363052f108c4ea426b84d61db43f0426b86d63d5a0facfe91e81060e2af818283d701040138e6d02363adc03e81eb0ea63fc42f887d304d607d47b381cf1d8a00ec84681ac83eb0a4c75b80411dd615cc29981d921721e240fa8f6884d70104775826904da3b140b387891ece3da429981f58c0215342bb41eb852e09a40f5826d1ece073c76241eb85263adc0208eeb0ae607643c48f690c02153479281f50ce9046e0e881cb03aa3c047628f670076154c83c85f10f9a400479240099cda3d840048e2f03d609ac08d81d1039607547808ec51ece1ab601d907904da1c2a08dc0851dd63adc08d81f1133d0c8629e81991f660cea135c041010a3bac039802b1e4a3adc08d81f1132607d61b28f5683d702140388f251eae0e9c1c78982801300240c2c0bb08a900260048e6d00e2259203cc5650a86409c0e181a71f1e0692004c0bb010a39b47b080091c9a00a40a38f0102ea11544b6831f0d7e01e407bc2e3062e023615f820880f33bac7368175011a3adc05d8dd11baa01e40fa81eb01ee3ddc0d081d51e4a0da47b340f785ea0c14181830912d225ac4bc821304d6206c356408d817602140ca81f1023601e622a896680133bac03b8e6d006a0214071801b00f2058c0048eb7023606140f88823011a1bf435c40099cda038c7b081d100560c840398f6b008e0ff47a0844101ee0c94211883d00111f8682b8f688eb31d647a047c58e52066a3dbcfd31d891ed608a8447067e0ed4211844113d51ece08382eb097e3dc233ac0250a6615e43e78fbb0e520ce40cc838503d219d23d7c7af1ead15f62a987b50f6601f406f80730afa1ebc3ff457d8f9e1f347dd85f10f563d041b78f6107de39340a3813f1e0215f473647b5804e1ece6fe85990f5f183c77543e19eae3c947178eeb075b154c1f043a7874e11fc1d647ad8aba00fc10883b30f591eae2ae803f0be21e5e84681b08f2b27f45008793889227da1a8c53106a2071a3c4c2230ad63f823c3c2230f5516663f381c681a7005c0698243061a0a320ffc29f062d01fe0ff859900fd142600f838f07be1e543c98fbb20163842061c0390a12084c06147798c1e17fc74047778ade070a37dc5750cca1bec3e9476f8f9e15d2388c51b0b9901fe03f81e68e0f0e1c36f4703860e0c72380c5670f6d1bfe3c481c68df314dc03b801f03ee02447e683388a43157c29f86150b15023e0478521213d1bae07190508dcf0e3480146e1804601dc1c787f08d6b0f6450146a1856e05c230cc52d0c0e15d22bec03b20f11486038808e88d312bc20743e19022183c3f043dd89de0f82148c551068a14c48334287862a138c7c04271a0161f3481c41c7803e1fca08cc539067503e6842906f068d03062b0858c811f1ad400280c11cae04640a4814d011e383c7008e0b01f201ac02981c70d4209c470a8565209e070c81382651c320c2c1278aa10fae0c5c5e582e503022902138c1c71c163824701860f164614841388b27022e1f0c70d8b17164a0a1c0c0831705ca287a0e3ce0b1c06381c13690aa81f303044ec408f8232395c060808f004e1ad40e380f900d60f74148800487bb39540ba852081f305340028167202639547428e7102ea09b44b680f91385071e0a68149000a071c1da83dd008a186403584690afa1a860bc830d062206fa234c46900090f760028149029a071c1ee8619a02600122bfc2e51ee1071e72a8e9b1c723a1401a80e302ea1dbc7388045038e01ac290ca8d08ab0c1c0bc41c792da071c2b587b28233395c08c8e0f0d6a380c709842308aa030400284ef1822140c60587b50f9601ac4ea44559cae030435a80050232380c70a84551c25046672b80c10d6a0464285c06b165111a61488e5487bb01ac1ee4119800a04640ba89d71cfa25b21eecd0d05230ed458f4119a026395207cc30d02f1030604786b5000a1ddc0a4814d1cae1e1c4028291006a05d430c83dd039e01142b280c1204e413c1348acf076a3a3c71c8e9f01c6008c12783ff023203e43f6871087bb1ddc0a681491cae1864148880502ea00d43c380270a1601ac029852108d20ed41ee8e3888d30a444028175159e05ec73e848508f610542344521a09e147c290855f1cde2b3c0bd8e7d090a15fa30ccde51d0915fe5678179057a03c400b8097183a0f5459d450b852220143bb8175029a052401a89ef076a38e474283dd9ce2038c1368e790232083c82281ac830718642c44167839e011403940c1808a15940e3408f8d6a00140b381490306023c6ee8e0d1c020e3c0b180e113a2255c25f816c811f1ad40b38149000a060c72b83dd011e) (ReplayFast.packedGroup 6 0x151c0d348fd85c623f2592c30905c61b3418e4261820e098a0cec19d04c21a4c1024261833a0982591c2e310212a861f3843c951b028c7d44a4189b2117c27f49eb80a603724ebc37907852756025801693a717743f147878a2a1e1a4e8c80b0e4a13d24e1c5c31327029c10447e38fc61ac24c3c4dd0be5208e33d865f047a208a4b6c2e710211f9e18887e68f1f1e3c1de496b8dae31da4b3c4d306f224024b2c5e30d61255e32f8c648e9f146c2c442538e9e094a480c6b10f1e0f0a47ec3090da20c7247dc6dd103120f63ce84009047206c3594811860a0c72402c30504551ff625a857e8fe7197c35747f185aa128c04587ed81ea05a23f3c0cd0f751f86153831e8f8b1b443dbc3091f9d1e46066822a8def1bdc3c847a58f4a20623dac56d0e2d1ebe38a880a8f570cb424b479790121c341ce4789814605c23c3c5230b991df601881a08ef70c040bb86af022a19541464775836e08923b9c4b51f691d7e25a81708eb30c0c14f831a8eab14f408f47538a861d2601581a48e6f01247c147318aba06c2389c3e50ebd03a607481928e17013482b411987fe046207cc41904d203e2375c6f30dc91ae602587868ceb148c328459b85ca0c5a136c03104d915f6027827f204d155e018854904ba069a2aac7a30855142e299811e88a30c0c7bb44378e9a08d21f0c59b03cd0c86299854d0c02046c08f41c98392411a069c54d0bfe0ecc0694299873a1c34372429183e208d2138c55720c509b60e9854304d709640d3423f849a14ec0cd4223847e0a320bec571038500ee30783610af10026004803b029a3c02073c3590d31034e5f2834480f3010406f807d0f5500ee00480791d8a034c7b38373007615743ac403b81ce00ea08fc01d03e20662073c0e7023e3ada073c0d31ece01e47628293001207540a28e6d051e09b458c403b81a63d9c03c8ec5052605f4736828f04da00ec39a872901ce3adc0ea8b1881cf3c9400480e7044505f60a2800881cf008c125819a807700ec136908481a73bac03c8ec50012154c0738f41008e0dbc069826b0aee1f342f8817d007639b421b8e5684d714c4792417d8aa606c410887e081cf3c9403c8ec5007e0024298835d02fa09b41384079801201e47b380e706ae0dbc7a08f571e4a0d446fe826b052200f4138c1451cd909ae775860f0aa201141d983b51ed238bc33a878703963ada111c1491c9907d63ce847881cf039c1358e4c81cf039c0e58eb71dd601e47b38533008a008439487cf04463d5c30785770aa207d2111c54b0ad615dc3008f6881cf039c00481491c9a2c54127824b1ed63adc015821d8a92069a03cc0e70012375c6e98373039e01e42b281491d6e413c7268f6b04a22c52073c0090446039c7b38373039e159482740e780123c9412382930a62039c75b821d1e820d7481c87d31fe20a62073c531008a039c138832084470a4c111826b04c90c867f18f4081cf00941ae80e7033509c6004835706de3d047929039004a1f143e7426b82920022111ceeb1ba6375c03c8f6703960114111826b204d088e6e98dd700f23d9c77581cb008a088c0e1826b8ad63da4300861f16a1088e11f829300120c2c0a2828c843b072c0228571082e05140e1823f06160a320f5c235035b407428341858a223fa20b3c10d1efd059609280f080f30754015804500f1046e394876e81cf1ca43e7903880133d5c7b08f2500120d9401ac06d0a1500267b080351e8200241af8f5680133d8400480e71d6e046c08fc53d1e49046e75b8f25004a046c3b886ef033604fc0a1811e8237009419d83fb0235047e780824b1c99039e0048f6101ce3d9c015816500e2047a0b2c043213e01ca073c02b001200d47a080431ec23bac6eb8dd303aa01e42a180731d8a0d5c7ab87ad09de3da44c3855f0a061b642c540358012010c7b08eeb006a00640158029004e3c9475b8e4d1bfa0fec0f880e703e205941b4832081cf0d5c190403580123d8401a8e2f0656010c77580e71d8a059c1ab83711e4a3d9c7ab85310aa6183c2bc85990f9e37f47dd807d0cea0fbc75b8e4d031a3e0a0b3c043023e05963988f66823f3d5c1b589d881cf010c2b88fe9031e0cac0218eeb06ae0dc47928f671eae183c28387cf1f760fbc0e38e4d01ce37f201ac0091ec23bac01a835706e23c947b38f570c1e141c3e78fbb07de046e09f8e4c806b010c7758073027e050c7268f01006a3d9c069811b1d8a072c75b824b00421d5414c411b806e083c2a9874881a718043f0403580861cc2004ceeb1cda00246fe802701a638bc01a811b1e82011c0b28f6706e2059c3bd80731d8a10640eb820f1e0209b40d687370e2605d408f416582363d0402381650a963fa40698e2f030a39b20b2c11b1e82011c069816508321edc20c82231cad059673680d31c5e00d4775821d1d8a083c0d887370e2607ac0a38f0104da0592111c35707c1087673680d31c5e08740c2c071030a259210ec11b20ba3d0208dc0d302363d820f5c6eb1c99046e7368e2f0f6a3d5a069c0091bfa009c7368f610082034c039835702363b1401d81eb1e82108c2ae83470efa11443998f01028e3934071877302e63b6410681b083d70d5c02083711e4a3d9c2be8f56823701040048dfd004e034c039807d1ec23bac0c787871ed2046c7a0832b06e215c420b80171e4a)) (q (ReplayFast.packedGroup 6 0xe941c785d10c3618546a68227069e232c48f85e3120d23160ae815f211d1a963528c0886430d6472d41f99a6a0c846a0802919b20fec2488483081e00ac6478d3d20120e3c0fc8b2c864334d464783210ac634e4015802906e634f4804838f06b207e458e432180520c82412c53f092a120c30a8595074a1742190c02b06e634d40a8853f191e34f4804838f0b1a07e66828cd905720b1c03081d71a66097c12589b882a30c8469a8321191e35240a8882503f200ac6824825890612541d58321191e35241ca82b9059608245bd432182a20ae41658209092a120c4128ca9075635d40158e9f0642231468a4ea1871e265268acd911b4e0e3c1ac8b728643209415c82cb041205446ba802b1d3e120c24a83ab19520c8482b88c580c63abc4ca48b582be056c385806301a90c864128151005634546ba8ca91b920c8445a8dbd06ce369a45ac82502a200ac68a8ca91b923aa4190c3211b7a0dc472d48b380ee0242412c2b9059608240a88495090600ac1d58e9f1d562dea37cc3950df11f763ee8fef06711d2e394874a868b1d3411c42a1886a0a320a8c2b9059608240a8815f02ba063400b8517035221ec16082a082a3054415c82cb04120574160815f116a3a9c74f8345044e063c4628016868b3a7c0ae815f1d423a8c1a28dc91a2a0844695818f002e20944598dbc868b3a840af815b01ba05740af8c81031e0d1400b4ea39d42057c0ad8cad042603746414e9f9d463a7c6544ea7892a120c1d54ea383e207dc68a4c819902084c1078d2e990312542458483092232e41088cd0916f057c0ad80dc916b0ae41658209092a120c6a488b7191d054615c82cb0412125424181511a92323c45a88b7875234140fc885f072234f245acc8f1a920ae41658209092a0574241815f031a21ec00b83ab1a6a0cac1ca8d39106622d403788f8916b0d740ea8d44915f346c1078cbc90f705740af887a82a3054415c82cb041212540ae848302be22bc0f981f71912063400b83ab192a0cac28b8c99034a3aac64e890b076a0d6464188f900de3eaa457c15105720b2c104849509060eac755885e90f706940c68517002d217e0ae815f116a22dc00b47d59f5605740af870f8e1e005c03588968e1f01ac44a434582b622ec45b887b017a32f41ca8c8282a305740af8151002e35d415c82cb0412063468a8ca903e2125424183ab1d5e22d20a8c2b9059608247518d2b195217640af815b065635d46c8801f0aba00fc0a88d1503e214f40cc83450e4d054628b81a502a207546de43458be241f40d8907b19990546695832b1b2200fc2ae8d75003e3204165815102b20b041ae85310faa3fbc387833b0672071c1a2834709460e2c1f284cd0d761e341e180bb041e089442f808b115d1f562ae87d50076369a751c49502ba120c0af818f002e145c1d58ea719523ac47518d149d6335d40f888b71d5f0e3c6d348b383e2073c44b4825904a0cac6c88d7506ba22cc03788969d4f120c24a83ab1d4e120c24a83ab03e622dc755ceab192a0e3464e45778e521f3c2bb4ea78a2e3a9c0fb88b71d570e541c88d669d4f3224751c1cb03493a860ae815f115e22b400b4e9f83e632222f4c5e91fd10cbe197832b08793a767d4802d1ced3a6e0998139002d3a66264867b02a6128435d4e97893a3752323c5b90b6214a2321c6430c8e14a209dc30d09c204ec2374e958a3a14443284e93861a04a40bc4e9189c204ac0bd4e8f877e1e9e37987a69d1b1384095846e826f0c3409b81789d0f116c74345978b2e0cb273dc2f3068538361808e0c9bc713046f14e77898239da116c4c11cf508a611682bf04513a2e08486449c330bac70c4757893a27443ab4e8987ca1b7a741c5eb1d053a1e084840e838b06dc0e2822687e70fcc36f4e85827e0a32741c313069d3a0625a8f8a9cfb20543574e7b820e39da73cc0a51f511b2e25984db0d96140273bc2f31ee139d6052816c9ce7136422f84fc9ce30c243688e349c2b12cc70a4e6f8db2140a736c305044d07062b781c09cb7429c5944e598d7e0c7a72ac3051f39394e17281fe9c9b0b9c36b87589c77052c2814e3985ce3ef271bc2e70dae0c72359c4d70602197c3594e3585c20a8c18d41fb846207742d4808b03f516f62de88069c670c0426b86b09c5f0c24366831a9c370a7c8124e19820e05aa3f1c3d90fc51bde2a381a4843302f410c86f707851c761828f768d230b6c3f8863b0e3a203434846758a8a19d42e84e158dae3ef2709c4a90d1d274e11889d29c2318bc0744e0f85c22042359c1170d6638367be81769c171b443e44249849205a2704c39d08ea13d2703c0f302d5380e0db82269c030b9418d4dfd8daa0c7a6f3c0a51f6d37960ee823103f51a462d584a90d21378e1798fbc9bc33dec5f24ddf89521d5a6eec2f302dd375e31d82529bab0de41ce45bd8f3a10122d9c5bd0b6614a25f2c4d317c907fe18181fe9ba70b6431d868c9ba30a7418b4d0d85de028c0b580fb020a014c0359029164d027e25884fc812b027c04a4c1189aa0c045f24c0d8aca1622605c5dd0d61025604a80168f5f1b7c3ce8387870e10020dcc1b905111d463d7839684f309e43a886ae98070de41cb425385b2094c3464bcb85de2f2a1f5c3eb01e12f962ed86b0979712d43c44b27814605ac1048203020a2c9a59dc203164f) (ReplayFast.packedGroup 6 0x63c0ae815f065615c400b80691fd1030e64e8d671b56368c00287550a9a180429885768033081c007818f003a05740af858d003232746d58da30c02030c195817d002e083401580050a1610dc39540c3840e00646d18dab1ace327400e815f02b636141ae80c3198e00d406a4019801e054400c854700560a460d388c508a2409a00cc01d001e081c2c684950906063c1d2815105960ae41018621003200a4369857102fa083437f82911d42018c7f442919ae2341c6bc82910e96142a37fcca5192a0d9c37f46d3892a120c1d28af50a331464369838f1d42018c5b9835906ce3632369cd61076635e2310c15d02be005c42f85170a4a17542e888bb0c420f2c36988be8b1b07a4397858d0a111cbe015887a8b1b0d3c2c68367194a07c4689458d831e0d3c0ae815f0b1a15ec1958017003200a437f81f11a261fd468b854d0b311bfe0ac8c89194a32b4642853d0c1e15346888ead07f61f3c650872906de066c07a8a1e8b1b0d3c0ae815f067e10fc6448ca5195a146429e88a3163e034c00b803900c63eac641443f83e20e3c6898d170dfe10fa284cc9d03e200121a7c8671929081e16582c1001e15940e781c30456057c0ad80d500da003c2b281cf02a214fc2c6400f840e0d3c1038fab040e007442b82b90596080c00785090af601b4385457b892a122c2418491193207c4685450982b21f5401488b500c233944378c98840f0b2c42b857b003a054416082250a12081c640882510aa216c285872f1fde071c457485b9992083c69348559a06083c65b48258b2a4202103c50905820b2c11282b910ae080c0ac8207115a216c04590091195081e2bd82c105960894007849502ba120c0af83a510aa081c00b450985820b2c112800f0af6007464c8c8b1906083c195815d02be081c46280171fd222640378826840f125424183a5040e26a44d5897d079201a44d3420780c601845828b0107922c0a007c57b003a0b2c0ae82c102be003c2848225040e322c64183b5041e2c1446889ab00c2005a103c2c1059614241128495001e0ae442b82030af600742418897074a20941c788cf040e07c45b980631d41081e6818207196e15741da8077041e42ca467c15d02be005c42f890703e20ed465b489786b220966838cbd1a3607c41da820f16b914262bd834f0a12225c1b087f786b235c230bc06900c6253c4c1808b12f514260a882b90596215c1018824869f0b2c160834e801f0ae41658857040615ec00e8151092a0b0424185170a4a0e942e8800f192a322c1ac87ad195a185c18e400f8a120ae416588570406125424183a5001e15ec00e815f02b603543ea87f710cf07c468347f7871e0d6443345098a4a0ae416588570406054428b849509060e942e885f70af60074160822511f2233c64087f70a11215e2bd801d02a21254165815d0582120c0af818d00560e94462801710aa215c11288f9119e320484185f70c2a14264698d271972346c1b083b500721422469c55d041e32f41ac85991991233e46788d3071e0ed465e48f99916320c45bc3b5041e234a42bc57b02be057424a8483074a0634015801710aa054442b8c9506b2225e01a8faa90af057c0ae818d0056005c2a388970056056445b81d1034e096466f816310ad22de15c82c1062d225e1c783591066219e03688f890ab0cac15c8159058232646b0838f10ce058c6728147062d15ee0ae815f10aa3614195857b0e1f063401580168af71c3c2bd48558af60544160870f0a8e00ac6b388551eee069a387cc9d003a0b2c0ae82b902be080c00281f1116e1c3a44ac15d02be225444b8016916f0564014806119ce21be0b18a1a846f17dc11b485583aa01bc6d1874f86ba396a2bdcfab1a42327400e82cb02ba0ae4160815f044a331c1078829104e005c0158203000a07c44c645198a323262293c53f0c2a401228cc3b3195913b66bc8cbd0d72346a21fc60307660f7a148cd671a0e180c148434f844e22da197cfdd0b9d07e629f874f0ba1030e03b83bb018500760fc8d45069e0cbc64782cb05722c7421f818d031e080c6828d1903b20074299855309da15ec44a87cf01163eec19c8d34887f10fc0fc8d45069e2c7472d443f82ba057c036806700e2208400b432f869e07e46a28c8f02ba05640af843f163a050c67a832f1cb6051c0388cd902c613b400b832b10de108c69c44ed82b22152197c34f087e050c223815d0916057c197801703f235140c78d190aa6063415c82cb0406149c28c84ed02a110fe1a7844703f235142458491123e34646878d53028610fc487835706c61e0c69c490f921e245427d491f923e2c761b48d34923f154c487857b122b1f3c7dd80291a6a0fbc66c434f83f235141a78d41191e00ac0148d351a0a336469e81c70ee21bbc010814d1a65243e2988d3489f7153c2bd434f83f235140a882cb02ba0ae40af834f002e06340c785190a4e080c68c855309db34f46478495090634d41d283670b3217dc2e8434f9a7a323c24a84831a6a0e941c7891a83f3323c0a8849502ba120c0af81f9069e005c1958d351a7234f41d2838f06b223e427683731a8113b669a85250a7e120c248844709da186c2e686931a9e10341fc890e89db111c69e848b0906355427d84ed12290d3e15c82cb031a080c293818f02a214fc647849509160b042418d3d1a6a)))) (q (q (ReplayFast.packedGroup 6 0x8dc112897c869f0d5c03b82cb02b2122c160849102be01b405780b103d20e142db806900760114020804301ce089408f8445011e14cc12582919ac2359c68d8699197900ee0ac815f01620e1405781e902ba231401d8017069e14c4125829100090d3e6b382918c1e210a01dcfab0075092e012824a80d3341469a8025052100ee0c782c7106a01a401d834f1b0a36ac01f8768886f10dc007805700ba262a21bc35700ee009c01a83de845f08bc69e405586e601dc29f8437181a10dc03b853f200a01521d4c2cb057226344be81d50405015603b843f0a7e10dc276804101ce01542c740e7875212542458483092234bc6bc8dab1b2a039c66843a999020b2c160822707510666012853d033110fe007802700ee10dc29f843e89db0b2c16082271a320eec0078027087f23142c443bb9a7235340208cbb0776085402c8b04886f01dc30d82c105720c721efc15902be02bc2e180b08753056c06c89ab00d200ec1dd8d84869f348465c83b71a5d0b1e16582c1200d0a4603b815902be02c4057838503d20804682853d04970ce47d98198846f25ec1188988845f34841078cc683e300bc0f842078dda2a9a0e5c1cb1b4507c62a38201034907367d580df001d007624582cb058208bc248843d19fa32d46798cf919fe340421082150039072e3fb8d8c82fb002c013800e80cb122c08a8491088a0b0416582251a7a32ec69c8d191a9a354c032821508522eb208fc5670bdd02de24a8483074a003c02080471a7a32ec6478d351a720ed40f8407780ee369a048c15d02be063c028801680ef02442418495074601dc65482cb057205640af8027040a02da048c07719521254241802f074640bc06f80771952057c017815d012235240c680170656364408f8d2b05960b046668225116d024603b8ca9005e120c24a83a31a9240bc0238d910122047c695817d01be33320bec2cb058202ec1da820f044a015c5cf40918122011c0be409181220cac0becd7506b2364208fc0450396057c0ae818d00ee32a401780170a2e0a4203bc077199a021408f409182ba057c3874077892a120c04283a902ba057c03b81cd076e0ed46e48d91065615a40238fe91aea0dc400f838f1b7a071c3b586fd012207a4103801702fa20ba103c1590c2d073624a8483010a0ea40e680471b2235d40f8c38f06b2276c02b8c00839b12542418085075205740ac815f1aea0e3c483890b14b2005c014816319d905f602f806d02a323147f4411f8082054208dc4ad05be1a3a034c03b00cb0edc1da8d9480c701440be40619eea257a01dc4950916120c2488cc719a20ecc661402183ee182411a401d87762eb200cc01d00320d741b48d88803b35846b883631ad500666c6835b1b69003e0a8800f0032008400e8da3039e148200ec00f031e00846b3815d02be00ec00e802b002e0cac6c2835d104201b444d401d8042327400e800f003200ec2b581c3041a359c0a88595092a120c1d282cb0572056424882030a120014285889515e61cac01486170e9a2bc411b83310ba22bdc2a284148077003c0c780211ace14c464e81510032165424a8483074a0074165815d0572057c0e681cb04061424002811f0e521f3c01d80170656145c6c285d106ba15442fb87fe807700146ac82b9058e00a40308ce704be092c4c74021801e063c00e815d02be008401d81cf0396018c1958065002d018e0318d711a2636341c7801f03e214f40cc83591f660ce2031c4950916120c248860f0186018c0e385990ee21544377850b1a15018e6b08d070aa2142c299811a807700ec031806901870d841b38d6080d3018c01d800f003215ac0e1820d004217640d580691ac213b42a8803900ee0ed4859406982be0574007818f00d2005c00c86b90042125424183a5071e0384419406980c6007401d860f001e125424183a500321ae401082cb057200ac1018069071e071c3b587710dd21bbc1ef850b196e0ed46844063803a00ec00784950906063c1d280190ad6070c35c80210596057415c815f0656005c01580290406018c03481c70ed61dc437e86ef0a1632dc3708cd480d300ac0ac834f0c2e2bc2031c60f06ae0d9c2f4834f15f100ee0a8800f092a120c0c783a50032148435c801d00420b2c0ae82b902be35c41c7803b0656005c01582031a2607c45bd403b999235c40ae815f1b1a0d641da890b1802276c0318016804300640a8802100761484652403b803a003c00c80210d72320c0c7815d02be00ec0158017065632641da80e1107100ee0c78c9506ce183c641815d02be00ec00b832b19320ed4451403b992a00a4642803b1d4a32cc2a78d1107f60534650403b8052321464482b9058e324c12f824b161a018c4bf4021801e063c64a801d039e07340e58ca5192632241b3802100d2396a010c0250a620d9c0ae815902be005c1958c990aa200ec3e78fbb0e520cec0cd802107e2091c0898c848033003c00e815d02b2081c00c81cd0396030c21b8c89194a32b464a8c93004a14cc1b38ead0f9e3eec394833b033600841f88247190a00a40894437803a003c10380190396030c15c82cb0406125424183a5086e15dc28c834f0af60d9c21f4519892a00740078483031e0e94103801905720b2c0e58203018610dc0a8862100c214644cb45779b1a344c6e08d71076607c41c78b76886f) (q (ReplayFast.packedGroup 6 0x1fb244cc4bf020a2262410c1dd1041228e14f831e8caf045c32b451989c2146244cc0ab02d918b62b6862c8a2f121c28b4897854e37f244ac1dd05aa0ac243dc51d20d11c0e172870290df0bc416848678a8e173242fc5c10f120c3a42dce8d0ce1215e1818dd08823116c208485585b210da058c6372111009e01380b090870c1c7ce483f84860a3241cc307106b0b8c18e48338c5219ba2b1c5630a5120be15a828c905318a474a866e904f0c1c05b421f8d9e0c7a040c21f0101209614e831e90430bdc2ee84cf10451fee09490a2823f02e403b8f73023d195e17d865f0ff605420bfc6cf02fd0cbe2a2832e80e73a4c094865700e51fde2a181a68feb12b407a8dd68fe7144432647e98242064a3eac2fb17c91e261048205043b00bc10e47838d9205fa3bac305016d012e1158227009640b2176c2ed0c9212e414143ab896e0eac24684148edb1db4015825e8ee30b84812467383c6026c70b41918a46146c339418f8322063c113476d84be1d2c0d24769a07607f20f2c68303c91d063a087e88ebb0f9c22c875b896e10323aac51b0b9d013e3a9804f04491d4e11582250ad715ac81343e18016035a040c08107c11d2e12f854904c51cc618486cf1c691cbe1838f808e5b0c1c7bb46578cae0a32387c47b081d1b4e2478481081d17b62af86d28a4b134c480451f8a3e14942f6431b860e0c6a30ec6d50b82187237fc4870132020a377c6db063d1bb617d8de0809311bc0248f80892b125410146e190023dec0a846d38ac21af232bc56f0096070a31fc0412065011602287768c4308ac112856b0c2f0114813420b899e0dc20e0c1c1041606fc02784408bd31cb431f419d85da067220ec5bf083917262ec8655090516de2698964869704bc1a5844085d30cc41cd417f8bd602e20abc2bd02ad034617483111c323e2404c80a908f612040bf80d1002d06d609381b482bb04841f540d182ba09047c640cf81a2033a2ccc6bf1bbd06560ca825e8b1b3e0403e84908af7138c2f945778102124229ec64b04c50406080810f002d14ce25b83a28a4f0ffc68845199d3611ba28bc3810921142e28890ae819f033c00b4207840e0462284c4b7087e103227dc2270456012c81344ed8a2a1444339449583c2035a248c46f1f02012406b448b808a06fa0f3c08103cd095612a82d08907138c18a86bc887f12341d144378b4a384a1efc2ff13a50eee0738d0c84030734100404386c2010a1a8c36106a10eb61b3859887530d9c1d6437185fe302a047c4c5011d015e2a68056869f14bc27d42eb87ce3a1a130c3cb1d2d055e175826081cb055c07241b189ae06c20a8c2fb02a10c3601f8730858f12946e942c185ce38ba08cc02302310ab61778788807b00f43ae42ab860e1eea0bfc15b02fd0a5e172816e85230b9c70a424b898239ea11bc1d50ea508be02887828403138c05c80770be6159c33941cd860e3a320e5c4dd08c613fa059c1711d3a02ca0d8c3010d5d05f6176810d0c92098a0afc1b72069054626787f281cf028c70c40d39946328424b40c385d605ba05bc6d51f95024626e86d90a01023e2248f9480f70c2c3ba407789c60c541a9407382520c34144406f844e08ac03e89d480d312fc0b84065855a0aac372405d899a0f94747842c80af14b403d40558a8a417a021c03f01a500ee32b9088803b1d6c0d840198a620da43b6400f80aa003c00e804700aa006200ec35702fa23147f48019803236246c283651ac1006600c8d6b06be359a00cc35b06b2367a007c03502fa05740af801d001e00640c78017065600ec0e7882080330074007815b205a0074007817d00ee02dc00c835700d2057c165815d058208940218855104e20a400b404380320d5c03b817d003a003c05b902f070a057c0ac80af03d201a41ef815d00ba01bc19583711ae2359c00b860f107d007602d801980aa0b2c24582c1092200640078047008a01040218225087a007402b80731a8a34e467a8d4100ca0a5a039c0550032003c1608045059601041128057003a011c42d806500b22602032c22f06c20dac6c4405780b225f200ec019001e011c245849100aa010c21e82c1008a0b2c020822500ee149c02b8c81003a07544be4057858201141658041044a011c1dd8d18803b003c023804105820114165822519020ea44d389af13560d042bd401982fa015403b848b092202dc02b88c5008e01140208043087a023c02e80190abe15840738065003901760af8159015e07a4817838500ee02dc034806f0521015e03b817d016e015c02e807300760cac04882a703b100ee817807702be056405785b703d20e1405b83df00aa0064034803b1a2635c4037c53d049501760be902f00ee057c0ac80af0b6e02dc1ef8055008e01140208019058e039c034405780ee05f41ef902f02be056405785c90b11015602a804706de05f40a8405580aa015c72d80c31b0a0d746b3405580aa015c0e58e5a80af01540ae815f06ae10dc0be80571a8a36346d1805d0402349c0c78017039a33241da88a300de20e2100c05d0d320734664405d808a010469386991991015e03b82cb0582015c03680b7001e0114020822500b902de0ac815f016d017603b815902be017405bc201015d017600780b700ba01044c4897d0c1e08ba02bc2cb05820d3c00780b72042015c022805d0082) (ReplayFast.packedGroup 6 0x1c01d8d1d1156407a01dd00b0be20c940c384530fba196c32f87c716b6168459b40078a5a15446b486070af21f343ef87cf064a35ec1d985930bca001c450803a808701e40608d730a5a35a43418681031a0894294856f0ace34740218d7a844b074445540c180f206140e8818d0a8603046b486830d02226c294855f1af60ecc58f40c18a8601e46b4818503a21a0c340818d06a203042fd8d7b0abe147c29440c186322d4203cc35903a20cfc4bf80790a860cfc29b826d004603cc1ac818503a20634112898907e21b4c19d876720160dcc0a280c1129d089607986830d02120433e848f082a36bc59483ff16662d1c45285a50a5216045a14079867e09b401180f306b206140e884810cfa123c03c8549082a08942a8835d1b5e0ffc5a38b2d0b4a34421aec6e71f5a1ffa112cda51b8a0e341ff8b2c80f30cfc29b826d00460d64192818503a21a0c340867d0cfe063403c82251b4a0e3459a889f113a2cdc19c8b310b3e14a43b385fb0a9617c46e187c7203e159c6948dc70cb2114a112c079067e0d640e88225071a181c59842258aa20cfc13681850d0219f469f860906e901e619f853704da008c0c286810cfa17dc03c85510af234443e783f107fe3eec373835c80f317dc19f85370b3a09b40118359030a074434182cd0d020aec6d2838d113e0ce43b3876b00561f6c0d281e92132370c80f8209044a01e4694433f84da0d640c281d10d061a0433e818d067e36a42a385cd0bee0d446d2855106eb34441f883ff06bb192c6d743518d061a0418c8b28867f0d441d1833e81a736e40f880d2867f09b407983510da60cfc0c281d106ba15cc1ba8b2107f60ffc6dd435d84da03cc1a886d306b20cfc0c281d106ba26041ff8b21114a0dd429087ac86a309b41ac818503a211844be835106ba26041ff8b21114a14843d68dbe8a43074434186810cfa06340f88547194e14a42c085cc86bb07441c78b2d07fe373c4d385211b890d46136846112fa06141a8835d131a26024bec6810cfa25f2230c35903a22ccc0e8818508c20f2c59e4461965211845a747ff8aa2181c3ff498183a2373c0f88cb092ff0e34599426d83a225fc2ab848f090209b40a4840c863316044e9426d84da25fc0e885571b5e05246d083f9168909b60e8897f0aae0d6434182bb058619f44c0838d135e150c13687ad0b9a186c18c47ad8a8606140e886830d0206346e78d4b13aa14a42b2855f1a5a1eb46e549d5913622941b983f91b71274e4558528935f26bc0c28e5a935f0cfc0a48374934f37641d98b2a92ff33a44bf898186b20744599497f83a20e341c7856399de07c464343b987721b7a1d1c549074509ae018826a87470744340867d0aae1b4c325435983a2124c24083a503e20e8a117c14d062d06160c28563045e25fc6c583591b4125fe1b2835b1b0d08be6b28d6906be35ba0c2c357030a269c0e882c3059226040a2814d045e25fa4d3c2a11ae516be2c985f90b5d06164d3818506ae0da41b3818d0d021a0c19585290a9615c46d081450292053472b8d2319f633a46ad841916c906161ab80470309269e1508da506ca36dc2b1c14d12c90a860c685430ac508be20b82a1045d0d161a287d0931b3eb408c45279aba355c6af8cdb0c0e149a2b8c6830d020cac2b8494f99f600f46d946998d0219fc2b68435886a19b2337c6830cfe253a175c6810cfa096c17542259a52351c34182cd058619fc1128ccb0bea1a642b48d8e8abb135c70640f98aba00fc340867f0cda03e433745638d061a04195856293131a0433e864a8a3f19fc28f4981930235bc1b38da093030da41b58d6892ff33dc68e86ad1aad25f62a4864a92cb0b0c4b2497b86de396a0e8c2c303a2259615d8316929f15a42fa45358a6a0fe41c68336923f08342fa48ad8aa2154c68f452f8a6214bc6bf420f85ce22b201bc037041e007248ac915140a16ac4f049158b52169c4f2435d8a620d7481c490f85ca05aa00ec55300391fae26e830708dd087612d821c8fbb15743f54763872a007c3ee8762920f093478b49018b522bf247cc2e7061d14661838518915b1b5c1a1482385463ddc18f881b86121b6a3fdc2e303fd1b2618884e3050e11bc09080ce8b7f12844af42c58b7e1b24162477b85ce1b5420e45bd8cf6077440d83708b6f0b1c31d85bc82ef0c040bb431b853e1fea17cc2f911590b2e172831a82bb03fc0ae42b985fe16da0e5c4af03950856165800f0b3a0ae4104418f89ae1dea037c18f00dd084e17d882282cb059470e8e2d0422387a0b2c213042a3aea07ec0fd02c902be26484cb098a2b8a005c011001602ba2b8c5710a51234e72381631be50fb62a385d482cb0fb40b248d1893a126c4ee40b389823ea403e80b2919f128424e849b14b5232e636844918c50906050801682cb09040b248c5893e12744f2425d881e09742064257893e128424d8a7284ab095c12a48bf8a9a15e245dc3d50ead1e5627387948427084c1078ec2842b085476f4069814a01a245bc49f093a126c61348b588fa03c2131c2630c5214f63a5853c915f131421548ad89a2045c0bb4641897219041a1464d86e23e8c21b43e19f461a3a147c23d112906ee09681bb051d0bae2a4864c850b12ec17540eb850a03aa006c00d07c10356006800b01a903ae075862f8c5e064a3f6c2d7094e))) (q (q (ReplayFast.packedGroup 6 0x15d43e78fbb038e00641f780011302155c2b1401983a2124c2448481091e034a000c1850a9a000c2ff85310aea1f3c7dd81c70fa21ba4023802b06560d640e8818d0886000402881f10a8e15c464880191919014615d8481195603e466783b707b900de0e88481091e1b4c2ab840c805f06144bd4021803a0cac0018359030a074434182cd0d020b0c0c68dbf1ae607c42a38ca70ae214a46a3838f1a5215a46e1822704222e7403689a8803b0cac0018359030a1a0c3408481091e0634017801d1ae6370c1c685690a5215246e2897b1b6e10341fc8db70912120427e84ef184100760c2801d1af625ec0c680030c0e14b40158359030a014468e85530aea1f443a68d370c0e14b4023832b0576120401b8cc10cde03e41068021192d01460c686810d060cac2b485290a9235bc6bf80030c0e14b4023818503a2105c134896503923a9467b8d830a9e189c21286fa803b074416182c9003a105c028901b028a05341464051803a000c1c68051031a15c42a48dbb00060d640e88489090213f42778b2e80a3063400e85710a92123c240840d00060e341ac8c2507fe0fe4675814712c90076001838d0c0e16741958359030a074434186810902123c0c680510ad214a42a4801d1a62030402b8d24818334c4240848f06de052466b841507c502c60588534803b154c2b486070a5a1a0c33f85790f9e3eec3738001123e0072028c61f166100be00185fb0bb216741ac818503a20634015802f00a2187c060838d1661030629680470bf6176419582cd05760b0c24080c101f208ac6608063006e347207cc0df00fa40c400b80fb1ee103062ce82cd0576082464b839103ee2de2028c00306b20614060854900a102c67dd80b080a317ec2ec859d0902123c69b861f1aa20e34602836f00a2350a060c02b000617ec2ec859d06b20744161867f031a15c40d28d370c3e16441c68c35174a178c60d40b18f9e1862017c0030bf616746b9838d005e351a02bc40d07f23092017cd730bb20d640c28481091e187c602836f1b6e00bc2a48dc500a310341fc8c22805f0d642ec81d1058606342b887491a5216441088ba48007001c0c281d10d060b342498681059e122416184810cfa19fc0c683591b0e35a419582a11b4a00bc0018da90a8e17342d985710c5a34fc2a585691a46089c6d98dad04223ab45858b010f9a0d242f88b070cbe06ba001c02f03d235a40038d87054236942988323065606140e8868309260b3c2448481031a16740d98daf000636b42c985f90a9a015c3e787cd0fb216b430f88a70f8e189c31b8db31626067c3164003800e361c1508da5038600bc0c686810d06001c6c3832b0ad214a40cf82a11b4a01440d981e9030a074428387cf0f9a34fc00185531a46089403140039b5e35a47dd811919d236942988323090219f424780f901823684206844307f2000c19b8b471622168405840f99ab636946d78d690a620c8c33e8db30c4e03e420b8d23030e088413787c71f5e168458d40f985860b247424051800e361c1508da5036636bc01781e91ad214c463f818503a219dc11a8d23082e01440e48269050233ec6d986270a9e08e46d68d3f0c1215d43e687ef0cca106421280f9048908e62a786270a620c8c2c985f900ae198c3e787cd0d521a9c3ec8fbb21121fbc2d785ad0312000c0c5866507120e4c3448713067508d60038d87054236940d98daf0b3a00bc0f48d690a620c8c0c28481091e061c2a982351b5a164c2fc80570f9e1f6484485ad0c4e18d46d986990c3e103462e423583d20a846d281851a7e18243378225841a07aa0e1c6091a7d06ce0038d87054236941958d69030a074434184930d020b3c2448481031a15242ab85710c5a14a4674854b05d636cc69182c30592356c145826f162e06cc07cc36f1b4100be1ac802f193e06b407c8da8835b1a0c33e83ec81f335a41ca8b7b03ee34fa017c0071b0e0a846d281d1005e06942a48daf0a2207c46d48d690a620c8c1ac81850cfa03e45ab86810cfe06b421a8db2835b0d3c313854f0f9a06b457988930b421f1a0d6c5a30b5622743e340f99b5e35a4240867d091e368420683f9165a2bdc2d58b4681831a0433f843480f314c408c82071f7614343b740438d0619f430a85cc807b00ac24080df1f1640c2019c6830cfa219a018cc1b1802242c2c08528800f06140e886830cfe01e46b4800719c6155c01e8d730aa214bc0188c9703e235dc30385790f9a1f44805874d1a6e259413582590a221df40f48235041a00cc1d985f51af500ce20f8b691a3a00cc0e1403b80720ed45b4403180f234dc01e81d100f2001c67185570062061401d81e903ee1bdc6bb403d80f20d640c281d10d0619f40c68543018235dc1a885cc807735fc6b48d730aa2183c1a2909a800f01e41ac818503a21a0c33e818d000e35dc2a385d50b9a07a469b83511ae617dc0d68238800f01e40608d730aa206146b481d1008614442a480071b0600ec07c8d1c807735fc6b9852d0c0e15e43e98ff101e6343c30b852704d2093c14a400780f215246bf8511018235cc2968551030a35a430385790f9a402c079835903a20aec33e867f059200f401d800719ee347435c857d19821d2c29383b5049e2c3a021c0c100f235cc2968551030a35a430385790f9a0d640e886830d0219f433f80431b06) (ReplayFast.packedGroup 6 0x18cc20380f30ffa21943bd88708b3f20f423c446d8c660062205c4e11541101e203846d0815165619383290d75164e609844f18b1160619d86a1010515f607d833a8af32f6c62d863b18e50716185829d038915d626484cb15b510ee26484cb15d902ce17980b2852b0c2417384bd05290946177817080872a3473c80431bc5066e12885e903350a5621d829486cf10ec1b3435388760d4a1fcc43b07f1016e21d805a876710ec1d9433b88760cea120c43b0481083e21d820e877310ec1dc43b788760eda1d6c43b0759040621d8100836b10ec0da40cf8876033a068c43b01a10ea621d83a8874710ec1d1439588760e521c9c43b0725040e21d8102812b10ec04a40178876005a2b9c533091a3f622b8c16b02da0acc2b3c47b08dd158e25a84fc8ac30bfc7c2455f829a140a2abc4b51ce5154e7bd82ba8aa3127c4e882c68a9f08f4158454d817a27ba2a5c45d208100ae01581d881a7034c23740558d260152202c4a701ea101229bc29f0ce10fb60bd817908f60fb2247c0f302d10f7622483dc82cf116c0b340518046014215dc6c505750d76189848e85370c0c14d417789ae05da01bc6c7006d095616a88208427133c1094001800209521a9c4df06ba0d4a1b3c4df05ce0c2414ac6cd06ce0a5229ac2f10b96264a298c67d10dd14be11e86568a5b119c28143b58d86054201dc3b5007514a622e85028a4f045421642c5897a0b12290c4c90d61147e36083708a37178c05e86b28a3308f4135450d8e361fc221dc8a900d6211a13cc43b087a195408a82788a0f0acc1444493879a275a247c5eb0d79059e3248166891324544ca899d0b4a2682240c9ff079627b223bc3071c6d118633c84a50d75110e1cc8477080510d618887ba878b0d041e2441f862203340bc4387870e1b7a1b3c36706a50ece17284b50ebe107c7b8435d8cd2199c1ae43af8cf60ebc1d986bb10261aaa20fc7eb07f20aaa1ffc4db0da20c241a943fb89b6036a02dc06700b6005a1fcc07d005a083a1f7cf8107db0acc0b843678ace3ef42ca836687c701347f543e186021b045f243dd87ca131421643bb89621402107c20f0e6d0ee610786c8876f083c28c43ad841e1902080c20f020106d610781b4819f083c06740d1841e0342037c20f00dd0ea610785b28747083c7ef4395841e191a1c9c20f0c85040e1078102812b083c04a4389841e0eea1bac20f20510dbe107901e86cf083c371435d841e14a200bc20f002d00ee1b087f900750d661f28351894a16da0dfc777051a06fa1a7c80106933dec15c43459f4606c219fc3671cb50cf619e833f1772176c5df433f8bc6177c634433d98922eb42ee8c428483083c04b82408677083c04e87b8866f0334749432b8f3a1e1218cc4cf0cf60f9424d84f50f7e3dec3d086af0d5610ac15783b8861f0c443c842eb89920b3e1ed818706e10b3627080b085930b7c0b442c389c60a52111c30304450a6e14d8ff2857713241b842a185c6395214ac6cd06a909be3618dde84470a6c111426d860a166a135c2ff0b79096618486b6848b274401b4239860608de41781fe846b1b6c18e422b8db61d62112c29f0f85088605383a484233e8c6ef420f909601ac45541f7853e0e0a0f5c2bd1eed07a617188428163033405841d187c238ca0e4c2a70b35071e18486cd1f95070e06682868223044427a41b3879a0de43cb41af85e2170418741ad879a37520d2c4b903431b542e08e38833f0c54746418d897e39d20c5c2a3063d06261e58756830f3fe427a418589b210f208cc305202903e61888e8c81a711ec7b840c185c642da058c3111f0101e60c4818b0561015e2568751023501461ff833c8087144428d85d0807b0b94408403785ba169c24f868e8067261c42d40318f5213d2017ca250043060454a401d863e0c5c17386da803312cc10740078c0a1a1a001c65f16b100060018359000e06140e88683059a1a0415d818d0002150c1508d65005608dc3fb8019003a364c104838d0042365c018803d005d008634186810abe246c294401d800e0a846b2854300060d640c281d10d061a0433f818d03e200cc0218c9b0c36365c1c78d9d123614a42b085810d4a366a00cc00700020a8469d800306b217dc30580331b2500060008003000e35946c7801d1b260e340158359030a074415d8481031a34ec00c8c9b0042347c1d4889f198a010407c402f876e3312010c0071b1e0aec16183170006001c6b2801d1b2606141758d0f1b32366c2a780b1029a362a00cc6070a621d8c37c80191b2e1ae4662401d800e3594298800306b206140e881f1006606b464d85f703d2007c1c781c70ed63eec37e87cf1166331400c86b9117e365a00cc8ad0759000600e80210656000c1ac818503a21a0c34082bb090206340158047000200640288dcb0ad214a42a48dcf005e32ac07c8ccf006e352c1d48d2d00c6083402b81a103d207aa02bc185048e01e467782590ee100de001860f1a9500be0008019005e01446dc818d0d021a0c1958dcb0ad214a42a48dcf07f200dc0018359071e3092028c32b00060d640e886830d0206340f88547006614a42fb854b0ad20eb4657401986561a0c340818d1aee35ec2a385690a5100060018359030a06342ff80011aee151c0d685711a6e07a468e821103d500062a680030bfe06140e88531005e)) (q (ReplayFast.packedGroup 6 0x19ec0b084c30396015c192832702a6129c28085950f1a24941df83bd017617642f188d7060a3e1c408450180ae16da0b0c05712720584439864b099e19ec36c86d70d7e072c0a984a709fa12bc2ca88f11002204c4a489450a3e1cec46c81f7118505863688161096a0ecc2bf80f3129619bc23b81cb0b96129433c845d06460ca41938905111a112c0aa81f48987072c26184a50a02172e36b89488a03072c26184a5094e128c2808875123a1dcc052884e8a03130c0e584a70946117428088630c821dec432450185ce130c0e584a308ba246473c841d105a18b441b44c389861b444a586d90dae1afc02b89390396015c22e85f9099e19ec0e5845d120a25244a2861907ae0f4447188491232379c32386490aaa13f408a8655044623c2261c45d120a172c705894b0b96140426e84c30a06111c0e5832306520c9c33d866f0cc621cc0a984790aaa18543ce86550cbe045420188f101ea19da331c1cb06460ca4192857f05ca03cc3ac84030f321e84257842b02aa197c43e45cb8a06111c2e584b50962198c2598503088e199434084cd0792248448e83ff0d0719e432a85548d0312c448484b50966072c1eb8869125a24ac493830901820c7445c82e10d222372332c05712220f2449245cb896a12c433180570b96133c2db45cb8cca045443981cb06520c8c193867b08f21e7420180f50cde155432a80570b9619de11188e28cdf015c49c466580ae192449c466382a621941e486468cb7176432a864e895f0ca4193867b099e1b7a0e5c1cb1266252c36884af0f9119661ff865507421764494864f86520c9419384cd077a1e9c215455586520c942aa464b8da2252a0e5c1cb0b5f0a5c49941cb839621ca23bc057099e135c43683b3110d072e0e58933111a118c180850302a61afc36b86d91292251425684771251072e02b87eb130e0454499893911e2072c26785af0d7e1bc440a81508c9319ec26786148c8321c41e888688b7b128c195c3990656100a2d9c4d50b65015e22f80568ac70a5c486405789b2158c02b452986460c9c25487511bbd015e02b86171295015e02b85030db2251202bc4d90c8216f429486470bee1a8c33d864109b211741918329064e242447f83d70c920e5c3c086df09ae015c27fc4b30dae13fa324c59d0b4a0a44495464782a621a2294c5bd0c8e054c29486bf0d8213fc25988748c8f117432345bd893216f427f452982a60abc29488648c8f176c269867b064a0c9c2ca878d077a190e1e88e5a8b7b1b5c2de887509562472320c4d9013d185619483250c2917b62f685888c6f1e9c1e3462d87a22102313c3a3081d099e21e856d04cd187e33d8329064e189a30cc32306520b1c302c63b202117e672d85d5889624e22aac5950aa9174673b89488b9724e426786a30cf60c8c1948325064e19c4478865f08561e8c6c086ba8b6f134c49241f583ea100a294c325064e0f3426985b717c913f633d8329064e133c47d815088ef19ec194832709a6175222ec8490bf218b427e85d108ee0aac05d84dd016217e422e8447013e140c35f86d90a520b7c327861f0b9514a6193863688bb17e42e884dd01620aac05d87eb022a11dc27e83270c321174294809f0d7e1b64302863791b624ac48e89470bc60bfc1e685248c0b13f42e884770fd604542fc86190c0a18b626989288c0b13f416f85290db21afc2e884dd08ba027c23b864f0c3e17e42e5c67b02c2054c19483270dbe172c40086048c4f0ae426988fa8c3f12b425389348c3319ec0a98329064a25244948939095a134c30ac5950f4610b22fcc619129517a6404870d073d17963cd840289fb13f444683b310e5015e1918327125624b4484892711061b042d283b300ae21a22e8c88d09fb13f436b852c8b6f176c3c745af86520c9432f843289fb119c73789490c2a119c27e8503013e121c26184db0b5e16dc3fe81090ba116de33c815506520c9c4a285e90b6e12b436f88010bc917a633c815510261654256881c8b5f252427e8467013e130c24384850c2a19e40aa8329064e379c2d786df0d762004409894508ce027c26d84870a0616dc2f2c11b0b3a14cc2e845b790ee0f8443445af870a12b425285f910d63f64299866b021a029c19744fd8c2a16dc2d7861909fa11ec33c815506520c9c30f85e5095a0b7c2f4461f9f6a2f2c04289190cf20c8c194832709521b7c3c08801073e377c2d288c08bcb19e40aa8329064e2194438887710d212a42f244fd8c2a16bc30c867908ce0554194832709fa193c24c84b50dbe1aec2e588011026181416c82df10c221c443b871d06e22172302c605086e24c230cc4670c2f1b4428145af88ce16bc28145cb921a219416f86048b6f185c2db883710620f3442045b782aa0ca419385b71212172c2d9883b08c21e3230bc4d5106d185623386bf0a0516de33c815506460ca419384a90dbe1e041cc80850ee616da302c67906520c9c25285e98dbe20042f445f990ca1d6c43545f59262042443845e9928a10dc48c45e58602175647d8be48ba31afc0aa8329064e24cc49486d90da213544a2894b08c2204c60845cd87020e8a2e5c2970b6f16dc2dec4ad095221922dbc67902aa0ca419386e50de620dc2d9c325064e0ef42ec83a11082176c42845af89aa135c368892c8b5b169408d45a38da213fa2d0c3230032) (ReplayFast.packedGroup 6 0x3cc4398109039a0626499888d02aa07d209cc11502ed04ce1918329094a100a081c22310e6040c0998949129613041b34133844624e2081c1031271043e26381888207252c034849f0cf2040c0aa84cb0b2a1f04424810f09ea0fb46f3894507b22462087c6c707da2512081c069111a21243428679064641d409c8133050e0cec062846d020624cc49484c7121e03cc08781f507df238c2eb863b1af90fb618486cf1f9d0f061928327098e0ef2165c3d309e9088e4398849052e088a0bcc15d08da06d40bc422387de088c1658fa91cee3a7404980fb07820fe420383ed1109101e73b8fa901e602141918329064a100c3cc879f0f421c34457840711021d1c44144079cee03ec7d480851d3a0c8c02b8477080e197c474874711d5101e191892d0e8e24821fcce7701f603cc74e801906460ca4192892f1112100c02b84770f32250c47787a1099e197c21543c18032130c49784a312250b2e00c82cb093211ac23888b71f16129c4a042cb80320c8c1948325083a03cc08280fb0596223c4a0893508da11dc201828711e61e644a687a10cbe22ba165c41d01f60414079832306520c9c33c83f908061e643cf87a10e1a0b2c04280a3080e22041e08878880f024c1f6c46d07bb06d422a42cb820e03ec082801907ba222447083ed0862050435f82ca87bb03ec082832507ba045444683ed88da0fb21fcc019125e22142368477050e23b41fc89370cbe101a20ec90f013a024c446839f836a0db2111c3ef04460e7c4a484af09860c8c1948fa91cee03cc2be8403083a1e621cfc3ef095e130c1118323064e24d42b18fa91cee02142be841d0f020e641cf83d90b3a17d436a8de2883b13440aa8329064a0c9c3d086df083a10b2261c49b093a243220ec323064a1072257c22309a2055400c832306520c941938941125e244c7d48e77094615f407984030f321e8436f842d083b358c0ba804d197d088e268815506520c9c33c841d1f16039c24c86df0aaa18544008655022a045c111818b11d21664458441d8d0a19e42688155094e22dc30a8117095e107447144af9ca623b2253c019125e107447043ef9bce21221d0c171056611b40bc83ef024e0e840da446d819211b223bce93026e11b6062801688bb0c4406781788863129430c441d8cf20c8c1948327094a18ec2cf41f586460ca4193849b03e904de0648136880f13141948325115e155437882af1cf90fe649a86c3126d0f1e4a586c312910f062d5839e8207040c32243a1890e16021b6c3070ace15fa0e5c49b06460ca47d4890f111e03cc361840320b213d2046c3cb110501a600c893e80bb045483a4057a0ea3ea473b83f9050d006602b801900ba01a449e87c510d901a623b805d0032130c0e5808d10ee12d43b9857f05ca02140798161124201a4428416186460ca419385bc811b11dc261865880bb072c02b845d00ba240c2ea805d0032015c49e81610396129c19183290bca02320b0c1cb00ae03d473888de811b023402e8057003224f41d085d909861e344928325064e0f0426a80bb050e221a046c05d00ae006449e86cb12760e842ec81530986072c1948325064e11843c683bd1249017600c805d011a0db426883c7022e23d418181150396129c0a98161053e1d6472682b5129a1a0c14643c78396129c0a9832306520c9421686150f4619e43cd894d08da10021b6c4d10396129c0a9832306520c9436583ff0caa10ac2aa87a30cf21e6c2018e7101ea2392046c1cb08ba112c482405d88ba24140e580190986112c04680190986072c192832705561fac05d811500ba24b415580bb03960c9426183270fd6045402e84a706460ca41ff865508621e8c3cd840301ea39c446e408d91220e841ff85d90caa193c441401988ba396c00c841d0396129c0a984af0efe130c191832508960db200cc873003212c41e3841d099e05840e5845d0766023443f844b0cc5023600c84b10afe03cc1e3841d03961174191832902aa12bc3cc8407080500661e3841d099e058426181cb08ba0064280808d11ee219422584b50766198a046c3c7083a133c0e5845d06460ca404681550b421e043c287a10f3a149c25a83b30afe21fc079844b0805149e0e5845d06520c9443188530896149c3f545a182c2130c1918327072e0e642d580850ee6216441c8852811b0f1c20e816109860c8c19384af0f020e5c1cc859d0b5602143b9885905c6023441a450186460c9c48e88750ee60ecc042888f0732055425787808033107426181cb08ba0064203c44b1cb5006600c86330522167426781cb06460ca4192832708021e643cf87a1095e1c342168155072e04543f58880878f107423b81cb094a128c2678161064a0c9c20385f70a0216cc432891d076600f42d08881119a1e6405e85e31f8a0f1a2d9c1cb094a101c3bd88751bce213a280c92b0ef62422203c9290396128c20e84cf09860c9419384070f323f141df83bd0176176c15588711116245c6f385b2880f101c23bc1610b6d101e0e584a509320c8c4a480190c66101c079857f10e5107633d81610986072c02b83230a0221b423b84b5076615fc172888701e6172c25184a5122224ec73c841d0032249428185b30c66111c3c6879b080d172e02b83b3110e055425a857f01e605840e5832306520c9c23c879d080616de22385028a03))))) (q (q (q (ReplayFast.packedGroup 6 0xc4c2f5835d0cce19a41924099824a005a023c04709e213cc35f80ad05de0a5c05487e10eb20eb41f784c11cee3ea41168b25068603ec04c8829063e005c0a5834b1cb6260c4c283311e1d0fbe50486c714050f1e57586c715cd0eb603480c10753282c3618a08869f2bb43618aea808f0bbc14b80a9008e26cc1a78b25141607344ba80ad13c607ac4f7434f93660a5c4fb834f07520eb450543c187b212021dbc6b513c50eb618481c913150ea64df8a09058e20042a98a02869f0a5c4fb89b30182282c4df8a0913de098e1a782c683d70bf405e80b8808f3e2c1168107054603f470c847d08f6026400b812f008e11140f5826286eb0dd416843a1898e0f2c2a8439f873e28343638a06873f1b0c3628a0484a30264041847f04a101be0378fa501d10e6663286c518d9002e1d385330ae6002c2e643938bbe40da1b3c5df09250d56380822686a73e940c940cf8622077c17780a901a6117406781b50dfe3e02069c12101f6034a1a4c5150d350ca6233809e864f0ae462242c385862f62192c3a900963e6a191d03b0ec90c767d182c6859b02641cf42c38c763162142c6cf1d0505e6265817883eb07d400c42358a3a148c2f7848281530414054890e844729f415c8a648033006428741f580321a7a0e5c5e10d5615641de41a1819e19ca0c8c4c714c906363618c6c8313131c6244179898e2b320b9c2e502c30c1411a41338d8e3192081c6c318d5035e18a867d02b60b9c16186cd0402020484a807681a30c4421a846f0242033a05cc5e30796259a048c303053a166a034c4c103410176258809080b71b3c381402d8db200f200cc01900d20604250815306520c9c4468849039a24e449484c5005a252c0e19075050e236408a80bb00b61b3c36689451292177c33c83d30dd60f02016c02d003201a4250815309fa187c478833711b100b6034801906520c9c02e85d9005a252c74c878d09e60f04494402d861200b417386bf0639017601680b900ba0b0c03480190302223205cc02d003201a40c08827111902ae15f80b680bb252c1b38068805b02ac06886bf005a179c1aa825909be228c0c8402d81560c24494805d0d7e01a400c8353030213c4279802d1276223c03b865b017100b605580691252131c33c8939005a2232055c3c700d1017603484f10d7e006403484a102a60ca419283270156017449484c7129219e436186e512961bcc1de81810bb202e4446405d81ae144c28885150d7e0b9c02e83ad07261afc034801902a624cc47180f5030213ac0fa888d0cf608044a540d78a26144435f80690032054c19180d105ce0eb44a289330d8a252c08188f90726238c07a84eb03ea338406b82c08207144c06886bf0a220b9c1d68933015600642e385470b8a151446189190116058407980f511c60a8c13240d7829635b2068c06912921b1c4a240ab925201a41e983cb079e251448c85bb0d7e24142c1862280bb16e447c402d8032054c03484a10b2a1e8c35f80770caa0ca4192802c80b713341948325064e01dc05c86550bb218dc219402d80ba10ca00cc019127e21cc02d802d1266113c482806d1091023604d80ab002d019619d8fa880b7016c6ee894880b700b402d8297026613a427884ef02f2127c0468679088e0c8c194832701ae02141cc87810e1a1b7c032868d0c663f244a5832302aa040c0838f8b19ba11ec1fe88bd110a0264073831501a21242081c1031265035e27484f109de05e424f80d70b4a02347458e1902e6040c74588bd018224c20bcc49f011a19e41918329064e200440486df0e1a05541cc80851d1638640b9818902f222120c4c3230d0a0fba0b9c93711ce231c1778e0702e505e618a8e8d02f105ce19183290c760b1c8078408826705e44a5819f0266132c4464133833e24cc24f867906460ca4193888d1232055425f87b30dbe15fc47187990265016e016805b02e505e649c8449126505ce49c84490b5d04260b78e8b056a0acc04e809302f102960c680a5097e0422099c0f30c761022084c89901f60e8206bc32306520c9c1cb870d10120194347405b852e1b0c264802d088e24cc227810902563a34748810105660bd4188805b02e6013406b807d02e211f4099903e82e71b0c264844102671954357881310060b1c415405b9d22386407e807d00b62412084c4c9093e19e41918329064e04cc08487b31c32021440f81550dbe13bc3c08399106104ce09d810982661b0c264849f0cf20ca419386df021104ee07e8e1900a60cea099c155111904264008103858e238a080c1011d22041407d846c811b16ac294402d844621cc0818069021224e4424808d05ca1b0c016849f064e0ca4264867b02aa1b7c3df84f5100206340b580a3123209bc1e588b8820304ac7468e910ae20af415980c91ee222d419d408d81e6132433d802d02e60a140c4402d893e0c8c1938de7005a243c04280a3013a0402016cde7093e0c8c193808d010a00b4051810181260edc44088790b5617a4137408d81e6379c3618fb508f612ec0468881121a0c1c74882cd026601240628100811b3ed425d84c90276221404681ca827712ec23d80f30d860c9c09d83071d220b3402480bb018a040409988ed1246235417d85e307961492099c4310266237446483490f310d9e3628944821321cc2e882231272040c33d80690992) (q (ReplayFast.packedGroup 6 0x169c16e853a8bd704ec50b425b85b616a4045825a87b70f4c1ed8aba8bd30f4c56745e78bca2e5225dc6c7097517961ee8a9f030228f44d980e70ba1178624f803707b627422e8cf77057a17422eac6bf0315174615182e1020e141a215c8150cbe1bc4215451d8a3a1fca20dc813102e106c74c44c389862f3a108c21105710f7639683dd00d62c5220dc6f308350f7639689be83c302a40f083dc832718c40c941e78c7e1152040c28709c60c540f380811ee6120a2e6c1631c9116f611885bc885712840a983e508920c641d7c3af0855172e1e7844d09e9171e2248a7085770ae415d45c58cbe273215dc2bb14cd170e15d8a808b830de474c841b88360ef22dec4c90bba16a43f14501892214022ddc3cb09e916e626484c714d516de0358a248b6b197c1e983188447144c11145b3a10e314a2d7c223042229722d0cb85089e2dd2177c4a105dd167e32f81510f4a023a2ccc3d313e116564fd81511391164605385c3074d15de0938454849312b433c82d5011615dc6ef88011016047437a82488b0712dc31345778b56022c3b48dde8adb420c2888fa68727048c41f40bd817a0e4a205c2b501e10a2629a82bf05e20c5a0dfc1bf05110bb6338883308b615b420542739e7e3c8c1908f50834b12e417640ab8daa0c7c05581a484370c0433d81dd0bc602f41588273043515ce36a818a8a0f01ac3b6421385aa077410943eb856a141a121c24301fe0faa2b8c241074d1426147881283f70b6c0fd40d781ae0a1a1e8c4650a110f161e883c48ad341d414380c50acf017c0da426784ce3a42109c5e3042501ce035807285e713041798f711f52014c2be404f83be013a0b6c10502d9158e0298094809f0cdc188806b009d15660358b4e8aab014c00b454f810a386208fc4e3062a047a174c3d705d10a962608f8b1bba378c33a824a833b0afc15e82a5033912a625481d089af12ac2a743e389ae0f8a2a9c4cd1d11153e04581ac8a7717740e843e38bc602f42b0427384e605da10cc3cd09aa0862114c22906990bb6178828305da1e22114c3e30ad24174114419b85b2153a00dc01b0a76066a122c3d30489153640c8725076e13d22a4c1e3002d151e4b186c512b9074e0e98a868a732a043638a8484f720043d78806831b2a143618a86820706340818c6e84b3138c18a8577050d01fe1e5853880870fb4172830902b219fc3668de31cee3ea44b682c10086420c03f825905a209ec708453987b2310a293c52716c107d65fd82bb1349039607281f48a533dec28745279bbe2ef2157c67b06f2176c7d08be5077a109c15786ba8a4b0f2c219404f819a013c20f451382a2144c5184523879628da289c2b914d1143e0a88ab48a1b0ae45f74189898a0622282ca9f0bc62b3a280c3d314b113f63628c3289f70b9c3668810840b081457644f392da11da240cb930d8a2e3a23bc477090113ae06380cb002d13a61988c0289872f7c6ef8b6a88e3077c23840a3821e2b3a000c0a3000112ee1ec8756895f1c943a243358b52096e1ec821d0e7e379210cc23103ba0bf41bc85df0431087624e87250e2a3822102c6c515cd074e3628a80835f113c2a841a58daa0b9c0d785c1034a0824102821d0a92096c19a81d2894f22ec72d44a3879613d43df8f7b05722bb20c3c4c9030e1aaa248c3cb07b2299a240cc790d8e31f223bc6c50d8631da238c2e5164d0a3e17f867b051d00667f7801884eb1b3c13a446b9786377c5b14459941a377c4d14445898e1324568443f95d2377c54d4215958a0f6c55c41c18d82193205cc2ff0171008e01187b080c7018c0e041198c160462028c53900a100061c181df060a0854171800084f30bec13c43af89a60eba18cc449063110d60238994866b21ec32843338cf610d20fac335066607d221ac1dd086910c62d48430886b0b6c0a9823d0a1910ce0c382b8886308c4309441d93da26ac2ee89f28813116482d427f92ea15344d9406380c6428413f844086eb18bc1ba440785c6215a1fec9ef07a6280a0e9c2e30b82074c30e43f9989a2f042f18c7887ef2d643618b5683a7074c10242038d2a16d43d540018002080a1f9c47b20d50dbe2b68832805300a4207435383be0b8c59d8fb084a3144438841e59dae04647a586011ea504662fe86091e99004e18282e30a0a04640098fa5101e07941b74013860a077c3a9850500260d4a0f0c1e104a1059e25c8166878311f421f43bf94ae113c53843ad898e0de41e583be872f0f4c4de435d858e2a121a5c9ef079e2762177c49b14e1069e0d38aea84cf04ac2708267207d04f61778f70826b04f409a8016864b02143a3431393ba0f2c4f44253879627ba0b7c9f7141218ec4df412fa0ba1c2c2c84099825e0262025c9750302257a023c3130302257c023804b0d7e2c8a025c2ef02de011c0ef80ad02b20734273804b11a20c1459183830e3a0c9414986db0cfe0b4411d897502aa132c50489f713c6139c4df83c10cf218ec163855104a6202c1fb89ef06f21b721a1c37907e60e5a192c1f70e3a0c1405481df02b239dc7d48b250a6203ec03741a795ae049631d8aac809701a4504804705de07340928a0b008e1c74177816f039a27dc4ba804b10020b1c4df404b83ee0bbc72a871d060a02a40ef8f7b1c66176427d8511034e012c1014313839a25d2092c1df09be) (ReplayFast.packedGroup 6 0x15a407e8bb506b207340b380fd07ba0df45e28bbb089203d41f2839b06a22ec21cdc0f507ca0b6c1a88b9a86b303f40e6837b176a2f140b38bbb17320b6c5d742e185c215a407e83dd039a0d641be835d14e10df607e8073860e0a7c0ff82b500e50d7654382231026200c1ae4359839a03f43bd82e70432210c1ac837b85ce07fa1acc1911452088c40c872509ea0ba653483d315010b8607e8a3c85bb11241ac42db885605420c8c4c50321030e06184991f1616fc16d82e105463ddc15e850685b7030c24c8f8b05dd0aee280849085530f541e78abe85372ba41ec8ac8848b0fcc23742078b3228120d5c9f31346281c1228a0c81cf132410387d5159d030e39680c2806f27f44cf8037140e257426289ed139627d421583b4806f27f401b880110163dec39280e70892165209dc151149d039e26284f501ce0f4c0a889c68187030c54a81ab0e620b84151813b1eee0af438e8507048e179406183db215106ae0618ae7018606ac09d8a9d048e1c7404c829b098a178401a41ab8e5a06aa12fca03139a27bc2da8a0a8357030c0d5857315d506ae061825f03562baa12fc13b048e1c7404c825f0537113401a425f848e1c7404c84c50bca030c5768ae706e2081e40c87250bd213d209dc0c312e904364cb899113461f544ce40e5822e0f9433c84cb02aa0f642d284f5043a0a643df87c110160df41bd871f0f421c2421b900d05f2023c21682e907360aa431a82070cc200e407240c3a096030a041c0830482032c2f740c38276097c2e882470e3a02642f287b30546030c170810d1ca627340be851b13d104360c0810d13cd097e1708181048e0a8c38e85e50132257c7bb81ff057a097c2838a4f030229d428d8a6284bf091c04c8181042f2a1c0be8a52827704ec0d5c2a3058105f608b859e8277139c151857302fa08b40c08a71048e1c742f28573057608b412f81810276170c40a88170de21d0c54081dd05fa060426582310bba15840ba8217011e06ac32a865f0536294a09dc22d02750aee123871d0131097e0c0822d145d05f60be82bd00390976401825d139e1cec4e5425d94aa00dc5fd421b8f7e1f047bd88030436377c5598ac302a22b2a10dcab715de054457042198b8e29e20fecb8908922e120cec417033a409a07ec41f024e048419b80cd0622017c03580fc83df051483a4051889a2762011c0511f86008a0f1c1ef0235020e0f180c70702025c0414179898a05e20cec56f088106561e98bfa831313b42e7416789920622083cfe71fad03f62a4875281cf281c1e989f28133179c1ee82e1013203f408380c10ae63ddc4fe8103057e039c4e18adf030229f452e81eb14c9041e398857313fa1744228810315be06045168a7b14fa294416e821b14c903f604c85e707ba2b7c0c089fd01fa039c53c40fd81fa139c41140fd95be0604151822d058228b453b81d314fa077411883e314c902662f383dd02ce0674398809901fa041c0c5413b83022a1a083c6bf0276060410c40fd8e6203f41d482e105461cc40c0804701fa04340f5895b01fa041c70c808505c20a8c3988181008e04340f5867b05fa05544f88195132d043617e815512c6268c0838e1903ba021415d40fd830208b44af40998e620a8c07e82e10bce0f740fe8573069e0c5c15e82bf05ea0b6c1cf83e708b6043412f814f00be097404c856308fe020c56780bb01722bb21cfc7310ae60d3c2f5844515da2bac56b83f5159d0b6e1a7813b142e2bb454e867b02a60a8c24e82e103ba022c16d8aeb1bbe0efc40541fd87ba25d20cec19d030207f4825813b03a6086654381eb14d107f60ce818105fa055415182e1008e08641f7822d020e38641cf808503fa281c502899d0cf606521f7c54712ba25442de89628433257c15182c107de011c17e815505c2041c70c808503fa28144ce8679032b07740ca41fd808e08640fe899e8433011c4d0821913e1067615182e109ce067418f881b062d0efe37a848f0329067615182e1077e0c7c18b819d15290efe54e82a30582081457682ff0b7a2b9a0cac1951bbd0aee50684590cf2065616e85ab03290a2617f85bc82cf179c0b3818105120aec530813b13c50aee2ea877b0f661cc40c082a305c20aec7bb806d057a0afc72d89c30a0e0efc12b8a8708c229a215dc77b0f661cc4170804712c625444b082dd12b6086c0ff89548513060414486bf1c6a0c2427e87b303a50a260c0904b05122984116813b08690a2615184e70dde153c3d9818105460aec1448a2e85771ecc0c08a870576205c3a18a810f660bf411880bd14d1153e3d98181008e25744b18951046207741f1895a886b27844f28959086a153c0fe44fd89fa30e2120c0e100a609022fccc5d089e30520b3c5e707ba25d456382a305c21ecc0b385730e620c5c03682bd057e396c4e18507069e17e41ed4507821a141a1edcaed159e11842278ad682cf0a8c273904b0dde412c3d981670bea08140368e5b15ce11141ed8aed15ae2b3c22784328aab017c2aa446189920c8e1e7843283fb07741188323006d06564008809023a1cf411d819503f90fd60a9849d07960de415c84331026200c23083f504ed1856612844f180d086e0aa82b91026205c40c87430e46086a309cc63089e305a2fcc49f094228622fac4a109362842248c49114bd17be02f80168a77))) (q (q (ReplayFast.packedGroup 6 0x1e406680d307ba05b400c8079022602cc74889fd01a6033422484c9093626cc4f1852513dd034e089807901f227f4069817f889205fc50489e3074227ba0bfc0c3131e26ec4dc810f1381034e00c8e771d3a04fc06941138226006408083dd019a01e40b6c9ef1366098c504413b883a178c2ed89b08227006406680791cee3ea407d808d022627f40208e90822704043bd83fd0892132424d89ef086626ca080c89901a604840d081b481a70c4422e846f01f6034c242840a819b282c03cc019014a01e40668101176a044c6128b8518c2084461f4113860e0b940698e9d00ca11b42bb410198c6033600c83dd020204ec0668113064e044c00c813b019a126c1ee810102ce0294224816d0a4a0b944218b3c82db307415c881310060b1c61b41138276006408088cb014a30e4629811307b9033603c8101177601e41ee816d175e1124066416d80f202945d3413b85e60062089c3a118f903361d08bc281630f642a840798162107c066847b090e049c090833b0b0205b400b407381862daa01bc2230a2628ea00fc29f046d006601b801900f215ec00f899902260f74039815313ba27244d681dd05ee035c12489f88227006400f899900f200dc05a807313ba0c4c04580d702fe174c2448df4803f01e483a8115050e02ec0cf8019006e233c1ee807301ea27f4262844907ca0d4406b89e5003e27c2047c0b913d101e600c89f7003200dc467807300f2282c0e689fd07ba278c2628253022501e600c8073048a030c03c837b035501e600c8073048a030c0d580190eea097a039c95f003300dc00c81c3033e01cc03c83dd184a054c2bd80d718c2023c0fe8bb517e604360ee82f70491023e61f810f170901e60398019033e00dc52d8a2b14c6035c5398219021d01ce00c83dd033e00dc467807300f230ac06b8c6b0d222dfc0fe83a080f30f7407a9075050e045405d84c508920f941a88079003e035c628407987ba03d422483e506a2035c61b40738032067c01b88cf032201cc52e8a2d14ca0f2c06b8a7b04321d5a039c19120ea045414380bb14c229a400fc44907960de427a87bf1f8a1e841e185c9011d006600c801f039a316200fc01f003200dc4678c63184a01cc27780fd187e01cc2628379176a0ae42f1841a80e7054c07e83dd00e62df45d582ff03ba096c1248c3d104e3102039c4c5079610cc27a8b5f0f7e1f043ab8f7b1f8a2edc15788271765007e00c8037119e296c53a8073003e29b2039ce9101f202ec51c80b914c5007e53183cb0b8e132421984f514721efc19b8f7b0275006601b88cf00e607340b38019003e01e4086819501fa0974635869116c20fd45bf425d839a209c0fe8bbb051231920cac1cd1855061e3768800821b073407e810d030e0f2c03f8b7f104e1a44623418789ea1f0438c87f116fe10cc5b0410d9746306415c843310260f4c4018c29058e209c6164079839a059c5c58c2f18921fc41e587190f82232c27a401f818607345ec4019839a059c22483e507ba03d41a880fd021a044c00c83cb18a2209c7b74019983a19ec07a83e508920d4416b8153079e0f4c0c382ff0572204c40a87190f363a6403c86f10fda1014201837f075e18e431e801f0031061e5d488271749044e33d80f507ca11240a984f50f7e1f0436f87190f361fb4201838b174e10cc60e410d87ba03d41f2844906a207340b3810d0f8213d408983d90796313c4138c548227307c61d83d3104e30d2086c71918721fc45c940ed8a120ae2039c0fd00e600dc46783dd01fa07340868a7d14ba28ec0768a64821b16e40e68449150e144c40c872509ea0aec086882706b904362918a3481db02e405d8e9100d6288a01bc2ef032a27dc0ca82db006e067c4fe84c520ea048408a857b050e138c0a980c308920f9408680ed050a1b3c1ee800d00ee03d4089865506a233c421789a1139e26d43d1823d05ee2252086c19f13fa035c1f28449098a061c061825d021a274201bc195006e27dc122c449040f07344fe4037832a27dc01b82db032a030c3bd81ab839a27f41f289bf030f03d41a88a08806f065401b89f681130f4c2ed8186806f0e140ca82db058a030c04481cd13fa0f941838207006e04a4122859d0236201c3ce810d0c761012086c397137502260e689fd0186131427a87c1100609741f2879b080a18f431c855113421c643f68089109a281407a84030f7e3f147bd81ab1d3205440868e93017627c418c85db078a0dfc00cc3390cba006212ec9c1137a1cec4c7410d8f7e3dec3e0825d02190b1617381ff032a097e0e6825f13f903b618a907509c619fc0ad84bd0f060b1428b80ec803b139c00e42db92be06562b482e106b2054c1ee81cd032a0df416d8c6318b22fcc0a8850917090b6e0b38371064e112416d432798d60b1c4008f7b064d0b6e07a83e506a2314416d8bfc86e3232c63680f507ca0d4463e4195839a059c1ac815301fa0f7425e877b05ce0dec421819518c60e7c1b8839b102607f41478bf2873f2e0c61e8bf10426315a1cdc37110321c9427a83d3167106560b382d702a6065422488cb03fa319428c8bf6832b059c0a98b5905fe065419e86b11026206439284f507360f4c5fa828f170d0e6e5bf828f17d506561f2819506ee0dc40a88bec86ef204c38c8e990fda0ddc04283a4832b10cc16d819486b3) (ReplayFast.packedGroup 6 0x285c57580f505b9029600580a50ef629840c08ac6814b0b9c05280d705820a9c074c1811449035e0c081ff01a729c410b8a78817b060452440a585ce002c0618ac7155a2b5c56f8ae7142e12f40528aed05820a9c54a40a587ca0ddc1058151153e386c55a4089949a290c522817d147d01fe3028dde80ef12741ea8331089e01dc3e084f508ea11cc19540778e121e6c221405b80b22a52028c3cf035d00de09182428053016c632401d87a629a200dc2fd0462006c25780bc8037131c1654019898e16ea005c01d001600dc00c83f101860a5c0e6857b050e02d403f800d01121b3c03b820109da189431481a9005201443679075043e05042778e4b1ec637ec00d8eb2805300dc00580890d9e006400e8297016a00a2044c00b006e007400c829701ae0edc2e980b5091201846fa407f801600dc00e8019052e035c271828507720edc08585d3016a257c24485cd1be900a60308df8803b002c271831500920a1c2bd80d7039a006401b80290cfe056c0618051003a12341f482010d9e01fc1dc827d1fea15b42418f73031101fe246810b08260cbc299405183de002a014ce8b0202163200fc1290fd1007625b84970702160a005c037040e006414b800b006e267a005c037001600740448307141602dc4f1808b141209bc2d588090e1a09844f7400b806e0074505801f0ef6006401b84b712be282400589cd025217cc14f8485090e27bc1e7802913b1002e01b801902a2204c401811b0b3a002c1a5401f803200dc00e8a0b060e12dc20c895f00fe01440a889cd025217cc121848513de0ae400f89b280a300dc2df84c50032204c40c88030e4a046c27a859d0016014203fc77b1411007e22e801f0636042c2b7908b082900a6232866b0052079a005c465001500a6014807e803b00dc183801d054e262a044c03712bd0206226865f011101fe22e80ff029d01e677a81f31d8d016e2268c14806f15a400c805b021200dc03f8079010202941ee80eb17ce2fe45b78a511776054c17f80f8814b0cdc5fb408180f201fc00c80a501a6020407480eb16e2377c2d5808b100220247bd870d0a1a09845cb40e9803200dc03c80eb17d1034e03f80a5006e006408480ed01d204240758512814b01e403f8037066e02945f48b711bbe16ac04588090e1a09845f740a5866e01e400c810914a501e603f80370032016c08480a501fa0f74069810d00f22eea086c153171630bc0868bbe81a728b42d78a3a814b01fc24f86850cf200dc00c8109098a03f41ee823d05b204ac17d81511026205c40186f301a6054c158813708d6377c0528b80826f2e9c0ee8b7a825701fc07e83dd006e2f140768c3917260bdc0ee8153049103e60ee824881d3204c40180d394c2377c517407f80fe00dc00c80d301fa03ac5f48b7117fa2e6417f85bd104e2fea069c07f003202060758bfe80ff00dc00c805b01a601fc17d80fd1856006402d8c6b17122eec41385bd18c901fe0698269006e006402d80e918de2e2c617882701fa0cf4634807f010210c43a081fa80b7116c036805a81d304240ad8a7d15121384746812b08b60f9c748805b0cfa12e420482b3092e031417685970505034e01b80d301d203f42508151102e1bcc40984c501f22dec5c080a516c503e61ee84a102a61c241478baf17862e9c1e58379104e022c1ce85a9178103a60698019021203f4542801902120f7413484190ce20b9c413884301b603a450e40d381a631f2076c01902122a1a052c5e30a4a0f2c26285c0806f006405280fd07ba03ac07c8037177631b45fb807994f231145c4815301d900de00c80eb01f219c403c80fd07ba029401b813705fe05fc529850d16e2054c00c83dd05b2127c33c881310062254347823b0b3a0574029857082ff0b6424f865f02a2204c401868f0d1a167431983d102fe0a3c5c0811316e905fe0a98db114d20f3c52b41378032029407e83dd01d601e407c803702ce2ffc16c849f0cf208f417b8a871726314c0a981dd112a1d843e0880d0d1e1a342ce863307a2172c60b40378ce20b645e280371732054c16c849f0cf208f417d865f02a22d8c5d7881310060ac4347868d03da16743198edd07a20f3c5d04113889a118201bc4c50832127c51b80371026206440187250d1e1a342ce863307a2172c51940eb9d2604dc09480c5048617ba03cc01900f203ac63580f989c204ac22d83e7087a40fc02d836f0eb903ae07e807917860f740528c7d150a2ff40a982ff0cf608f40a88813112a2e4203cc079104e03f41ee80a501d603e417f81cd05ce0cf442185211026288c0a98bf7051e2e2207cc1cd05ce210c5a640eb81fa036c1ee80a5083219c406982e710862c64074c0e902a60544409828f15f503a6540865f0bba376c12a8a1a81a70b9c066c84316b101e641380fd00f207345dd4081839a2efa03cc0fd01b610643388bc5173203f432f8bc1175e0f4c2ed8f5880b70f9c133405782a6084a00cc01900f2067c07c89fd098a015c06688b700b6034c612808110161c943ca831309e9034e02b8c608103377c5c2405b803201e42bd80d3010203e483a831509c619fc0ad80c30b1a0b9402d890f05a203a4075823481f315a403c40d3803201e4066819f00ae070c0bf89fc819b41d4090831509c6012405284bf0202145c04683a480f3033403c89f6819b)) (q (ReplayFast.packedGroup 6 0x1dc039c06d16e9016600b807280a3006c0c08017145d00d615b88048037002c54e8017803627dc0288035011a030c00b801b001626fc05782d512ea055416388010cf201644d981dd05fa047411e89cd04ea05b4505405985ca029201ac035011a006c4fe8449098a030c24d800b141226fc16e855101e615fc25f897502aa01fc4f14035811a006c4fe800b018626fc01a82dd01ea257a00bc01b140602bc05b863b0186006c04680510bae169c00b85d3076e3d5200bc2e5097e22647db8f71013603ec00b8059131502de061801b137d02be046801b1411023600d808d112e262a046c01b1406030c00d8051001639dc7d48975137e03ec05780b7054e0b0415382d50996055450589b3060216f413589e3047608f404689cd025a0c0c0dc40b78036262a057c01b05ce029672a898a8147394c4e64089830225d2028c01b0016012a01ac9770302258200dc06d006a02240288e5307da0b946f3801b088e002c0618bd7014618543098593093a2b5c052830102aa19ec16a8c6117e6377c2d5823d1002074438f811d0bb2076c0ee8bb5060a395440282270176032c09c819c814b022401a889716890226036801b011202941538b44814b006c00580511bce17e404482e5204a029418481c91689029630a83d90b52184c2ba83df1769028e2268c0e8113113c72d405180a2060401a8a7080a3002c56b80358036113c01a401b8016014400d86cf07da1f84017401b80360144184800b0112379c0e48a9509962d4425d8b328113006c0058089014602940c08a70814b132c2a8818105d1028e5738a1715ae03d41a8806d08e6178472d40898016030c00e401b80360144184808903922d5a044c00b003603ac5754051815e02246f3806d014a028c26584a7180e30940288c1c815f028c265801b0112379c45b82e5186e31f45ab8e551786149462840a5803602246f380c317be030c5e7810f17a5028e0448de70036002c57580a3158d0226035800b005d00c60058a948037002c06182e700361dec3ba86d5216e02dc0ff831f0fc20bd4052801d01d20224563401d817a2ab200dc2f3003a03e400e82ef030200c451e801b14d100c61738e5514490076179801d001600c426f86cd052a25b45638a1715ce096c54f403180160b9c01885f5053e4094036804395da2b9c54f82eb157900c6061800b155a0b541738aed142e2b9c55a84c902a608f41358a9f1caa2a5200ec01d008600c405784cb01a60fb472980d718d6318463e817d17f9035e3ab83d50069034e0618043003a02bc0c08a490996055424e8a850eae29c453c807f87ca01fa057c0310086007424e83850016030c06b83ed1ca6086c00c8ace80b72bb42878ade8063010c00e849d0062016c05781550996034c18481c901da31dc3ab8c5d00fe0f945a440ed808600c40698309039202bc00e84cb09762d5a069c0af0996016c0188043003a1274273817301a603b43ab8c5d1bbe200433c815505aa01fc1f28c6917720c040ee811d047a2fd40488b4881db034c2738043006202bc1728c7b18ce317c0be822b17f5034e2738043006205cc05784cb05ca007424e85a907b212ec27a87c110061b6c3f0875901da2edc069852681db0f7c5ad40d3973605f45e340af8086007400580af098a2b7a057c0c30bae0e142e9849d015e10fc5748add1002201c2d587570f3a2b5433c812507ca37341c340af89762baa02dc043003a002c061805b09962f7425d8bde8063010c00e800b018602bc01881550996060407680d309762a12076ca6f097629ca069c49d15061d5c03f83e514ed01fe6ef88010cf21c1c03f4031806213145098ad30d222b82018c031142a12ec50c4031893a0e14069829b00622b62069c69109762b52057c05b0996060452584bb148d016e55484c5155e12ec5554043803a002c17380430eea1b5485b80b703fe0c7c17a805b014b051c73b405b8186016c044818101a5022650b8ad715da2a7c1998ab480b72ab40c080888087030c005801d014a016c02180af01da040463280c3008631e462e817d1ca62fea080c2d51f520214173849d0b520f6419a821d09ea20643e0870904c2394c0808b4b1caa2eea080c10117e60544631410185ce040472a8bae82032d640be8b1881db2f7473b8fa90afa0214021849d0b520f6410e84f510321f04384826117a22f845eb817d03620f7c5e486550bce0a7c0dd405b9cee3ea402d857c814b029407680f983022a02076c01d03020b9c07682c1054e2892076c0d3150e0a7c18085bd204a28f2052c01d0016030c5568adf098a12745738a1715ae0f64018c0310fe10076005801d1bce02941f68e53158e30ac07c8c24814b00740768101018602946f38c250996379c61b8c331eda1542080c0ed003a379c00580c315462b045648ac3098a1544036821481db00740058de701da394c0848101184904266f38c2a8203030c0218de701f330e40be8be881db379c56340a59bce2f3a00ec00b0186029412b801d01ae03b407581810cf2132c0aa8a6114e229e4163855107ca200436f871f1ef603e414f88a3060607fc36782b5150e063c18086af017619541c9824081f329e452982f9076229a2076c0c301790076052800b0186035c0c080a50186002c06b80bd01d6132c5408a71003a1542075c1811509035e5568ad715be) (ReplayFast.packedGroup 6 0xbc00f89e712de05f44e2402f8022002c056878b001e0c4a00fc04f0022002c00d8e5309de003c02389fd098a127c1f2802f003e012c409879b1006014431989bf0546055c7bb405188020e34345401f87ca0b1c00f880102aa14a2027c01100161e2c007801b008e27f4262849f0f2613d43df8f7b00970044005800f008e27f400680a3076a282a00fc679058e18ec13d401b803e012c542801f00221b5400585730035012e02880110095013600880cf0015007e017801f0087010c4af401f80a200440058fa91cee03ec00f8297045a3a740ac800d1ca6013418281df00de14c2026c0430022002c02389fd0f262344264854d002205440fa404b80d2002a024c0a71f6100be008800f001a282a00fc011015a002a006c043001a1c744df800d003e41d402681430705007e00684fb005e004400f800b008e0edc0bc80110016011c4fe88c513c6280c025878b0f2613d43e0880310aa282200fc04d015a012a006c1c7009e0f74123804d05c600bc1848011001e15ec83a812109c60124143815b0cfe096400682d106ea08d400f404f809a013c01780510022003c02b89750022003c02382970f2a02b445b89fd098a278c42283b713ee15444df8e531c32273404280e480af00440078a0280a300440078a08809f0044007804a809b004400540438022003a017c0110182002a00dc8350fc20afc00d40298b8a282a010ce2b1c0a10a4712401180221afc00ec7e11315004635f87e10022007435f8b151c1e0162008ce590d7e00440108029005e07340e382050302074a014ce79005100be00e81c70731008600886bf08ee0c247e78539004207340274021803a04cc00e8c6a802300843ba8011039a091c35f84f116122a540c08a251cee00bc0a58062805f1dd40e388a3052e092c6f18fa91cee20a474a857d0282052c2208395009a21ec0b2402187ee00440e683ed005d0046010801d0206209c021877b0d7e139c008818100a1004612580111bc5014600e8a788087007456f402187da007453c8569004100a654682a4803b1afc00e802909e6010c01481c30052007435f896d009d010e014801d00861afc4b685388053014401486c50d7e1f845ac4051803a1afc08f8043038e14e4027c181078d00a600e80290d7e013c3ac82e708ed013e014801d0086074c02783dd00a1013e00e80290086074c027805183020812027c01d00522f045fd804303a6054c35f8839189a12041098c7880531afc00e80290302047c5734029803a010c540401d803a1dd4014401d803a013c06080aa809f010c35f801d10720304027818c803b1afc0c586bf114600a441381c700860074021805102aa060451e8a2f150e29a41098a5280a32a7450b8aed159e2a7c02b8ab480531afc3f080290ad2010c017404f83020d3a014c6bf0051010e179804308ee1afc3db40438d7e0fb4014c31f054e0fda00cc3790aa61e0427440158682396a008c4e50b623774116854509820564328862b065a004400a80648027200c38c82df023605a42ce808501ed003e036808d0302003c00583091faa0b8c18b8a95028641d2007ce5b011a002c00c804f0086002c00c804f0026023427382e30ff605840c08ae7156a00a4227800f15ad00a6046800b0302013c25080e68033023400580190052010e0c08aec80530b8c066401980260234273801900521b6c3f08020805302340c0808d0026002c00c84a10086111c226844f15be2b5c1f384b9152a103c20682a70fc203fc349856301ed0066264800b0ff60b8c04684a1039a210c00c8029059e11345a5402989923134014832280332f045d78b9901022eea009ce5b001602340c0807f0026013c38e8aac8027002c03f804f0876025404681810b220aa456387fb07060c141508acf05262bac5768ab500a208f40098adf00b6113440c8725003101fe005807f013216440468181014a179c1548acf08761284219809b1595029622680591559026e21d84a10945026603f843b012a02340c0800b0942054c16b8591158e0aa417187fb159e0de454f8aeb15da2ad433c85050a4a0bfc15c823d1026205c158870910061bcc0ed868f077a16741ad8325041101fe0e6800b0b22023425082e30ff6210c03f80bb013230745d38c39022630aa04cc16709422cf41ea809918da0d0422681110759026605c8b99177605441a088170de60eb204ac7750156002a046c00b071216da028c1af15ad004e22d8012806303841c089ea8027077c31083e7018e032c09783a30e1e09e2007c1df0a6a0c141718e5516461c740e387fb097206942ce8693001e14c40098051018e032c01883a30822139203fc45501c2049c090809480ef1b0429d4073899a0f1200cc49d00310006000847080b3091c04c405181de064a018c67d0405006e178885e802f134c0e5400b8016060400d8017052e257a00dc06b0016005c0c082971449002e005897500d600c200bc017170a005c4cf801700fe005c00d8051018601646f384cb16d62e445bd855107aa01ca02cc181145d0146028801b002e071c3ba877b16f62d8c5c981eb170101460288017133d014600b8b8f00a2379c03b80590036132c0aa8017011a126c5c88b7b0cf20b1c1ec85a5100220243868343170102365c880b116f501fe03685a080ef01447d480851cee03cc6f3801716f6)))) (q (q (ReplayFast.packedGroup 6 0x2a12006c057001a1b44451400d80ae003c00d88a303fe1b64006896a8037003c00d81ff001b17dc0158451001a0c1402b8e3700b6000415b82e306aa06f4140866d0a2a0d242c581a30e02023405b81e5003e093477286071dd100ae0068305036e215c15b8354803f1de473f401b8002003402b87e70caa013402b87e7001a195400d88011ef6089463c81b115cd006e00d81f7006e007c5c7401b844a015a007c01b0002015c1828e37001a1954016800f150a2a1c0d8881310060b1c22b8a70801f00b40328057060a38dc0068655001e31f40d888130e121fec2fb8057060a38dc5c88049186e00ac5ab40498b52022c25581ad18a1003e0168065001a1954007881303620a7c0ff8131056a057c5ac400f80ae200c39d811b0b3a115c00082c7001e01245c2402d80ca006c02b87e7001a195450b8aed005a0c1402b8e370fce2bac2fb873b02362a742ce804900fd00b63f388011ef600b2032c05700021f9c006865508ae013614f831f0f8625ac63c8ae7009a317202dc51d211500ae02b84b1001a0c140db829d104a215c85182b700f6380c0328701101e00ac2a58182805b3e84567401b80ae02440168b5101220c1402b8e371bce00043f3800d0caa2d5c54a8b59068a006a000c057060a38dc3f3800d0caa114402d806914922ab46f3809100021f14261834516b101a602d830508a21afc7e78a4880b70a7c02b83051c6e1f9c006865508a20e0c18f87c30d7e1b445ee805b16d62f845ee865503621ef45ef405b955e2a64558873b10023dec7d08aa480b33b842fd8ee2808f12cc02b4043968a18ec58a401b90aa2cca007c855058e3092006c29f0616166c055831f204a0ad415b828d061e201408a80bb001a016c35f86d90da22a045438a17018629a2006d02505ce0c7c02c800d001e1b644b5400d80b20c7c00d8043001a1b3c03740438db21b4463c401b80b202ac81282b7100a02ec18582b5051a0454187831f0d7e0e0c00d86d906162e3c57381770e42200c1c9801f9bbe020c619401b863e02ac81282b7061e0c2c15a828d022a201400f86bf070602ec1858043008e05dc39088030726046c16382771bbe13ac2ce801b0c660204050810b075501660559025056e201405d830b056a0a3408a830f05ce0c7c35f8383038a030454a8059018605dc39088030e762e0202cc31f00b201a43688c5280b302ac0e28383204a0b9c18582b5051a0adc1878805063e045405d80c10d7e03143688b930172016459b40c58156071402540c18d7e314406080c315d5030600786d118f9007e0559025056e201405d830b056a0a3408a830f05ce0c7c35f8451003e1b643688bdd01822abc5f18bd50187157460840c188a202ac81282b7061e2ab4228831f003e1b645ee86d10156409415b880501760c2c15a828d022a0e0c0608b6716da15741f040c188a20c7c00f86d917ba1b440559025056e201405d830b056a1afc39d88010e3e3dec0c78be0803f114400f40ab863e0c2c02c9025056a0b8c17382d30d7e176406086d90da20c2c14581b70156030c0628901166903162d385a515e5030e6198af90b562d4a055c7e706160a2c0db80ab18662d545a984a9152502ae3f3830b051606dc2cd80c3145e2bf457f80ab1515030e3f3830b051606dc2cd80c3018a2a5c5078a8f01722a42062ce3310261c2440180c5023610dc51040c5966a289c26b8b3e818728a459b8b5b01722d02060d02506160ad414581b7009502f602b8010817312b404580ae816f3bcc05b8eff0c0e3bf205bcef3016e17fc77d40b78bf63bca058c421084639aa057c5a5036616b2056cbaf0bb62f12055c4ad03a102a626d85a2814b136422f84fe814717742d940738bbe01ca04ec1870e75026e776860b1eb1026615580c50ace1faa039c0630f4e01ca04ac06b0b1d0226288875480ff2b9c57585a5158d01f6244829100fe01f42d4808881271b64408408f839a023c00ec01d13f9023e047809308aa0db4064857c8127023c049809d0369023e18382e502d605c423d872f08de0314082820e811b04640f286030c1e3d92005c00b0af100ee005803a8113002c4ff4081801630c203fc00b13bd01f6005899a80df002c63840698016312a032c0c7026a1c02013c07d01be009a031c4cd07ca112c1a0842c80b7002c53f401982a612ac00c40598726020a02bc00b0ab10146036858e809f12c4110404d863a06c200ec01d1d02004200ec01d137d00f626e80d0803b007402686bf00790136008801d05ca0a5c72a87c5009e394c5ab8b5905b22c640268b44809f1ff418286d71c763802026c63b094a00ba025c00b169d011e0058b8c8087002c572401d80223a0400e89be805f1b84346401f80162f6a00ec01d0766004200ec011003a1ff436c8e3b0f850076008801d003e25a44b982970f8a25c44bc84cf0a3e1b0418e401f9366004400e87c5052e134400f80ad1406282c4fb899f094a01da00fc2d91406282c0e089e2803b004450486d70039006e0058c5a8023002c500400f801631ca006cc750017003400d8011001607a4008800f1315006e008800f011100360218011001e006c005804713fa1e2c05480ad003e01340f083dd017600bc07982dd001900be166890e801b003400889fb135a023c4ee401f8022002c056800f008e27f4006804f1ca6) (q (ReplayFast.packedGroup 6 0x2ac062809f008e03d406580f3001d01461538072806b017404f80bb00da00d405b8062806b01ac039805101be01b42ec8035204901b6036806b00e60334029806d013e03147f580dd00d601cc02880df013e014c05480bd01d9014605480e10126031c029806d013e03147f580bb01da014403180dd81ba03dc7a3808b1e5903de03d80851e6503767ae8f3b01063d32054c0b700b9024e04f848500a6024c1d180f68127014c04f80b901c2037403580730ee2014c036809f018a3fac035807300be175c00f8092813f02a404f806b00e601b406580fb01421c5a07dc06d00d601cc06680cb015201ac036805320ae01645a840a9815201ac039806d019a03e607c8f0f1e0a021478c40f981f23c9c3a78f4481f30c8419f8f30815301ac039806d0152020c0458081019a3c4205ed025001a15ac04d40a5814a02f207bc4690179013602680bc81eb155c05e401b803602f2079c6170179013e02780bc813f027c05e40ef87fe02f2076c3fb017900ce01980bc81d71ff405e40e98fd602f2073ce370179039615580bc81af39cc05e40d3852202f2068ce0b0179033e4c380bc819b1f5c05e40cb8f8602f2064cfbf0179031626c80bc818713dc05e40c188c602f205fc467017902ee26d80bc8173137405e40b78db202f2058c6d7017902be36880bc815b13e405e40ab896202f2054c0bd00d601cc03680a900fe02343eb8f28815302f4781807b0fae3c1a050c06904a1023e1828805056e08ba00bc74f1e59003e501895f1412005c505400980520022000c00f000100e601c89e280a301ac028408786063de203ec4ad02a619e438c88030336078c164402f847a12b416f802f049e195a02ec503017900e602e8a028033117c05e401180221a8c00b8a030db200643e182a30a06117c231814b005219c40b785d71ca226fc07a89f68033005c50182250021005e4f189ef05be1b0421b88090fca1c344008fc51ef6169433c84ab02a60de41f083cd0bb6134c00c8fa1002e0ae42498c030dbe18441de80870e9e109c01c80bf0e0a023a002c5ed000a163a03cc7cb000a060a004c07d0ba6002201fc58f000a1622012c025007e3ce41908f4a807f0cfc3a78f2a804b3c7c78480851e2500160e785870a221c5c0eb80a10a7e01e477a85411eaa150c0028f13004a08fc39385f11d7a16142c38f2b007e0c340568271015101e605585870a221c5c2a180a1000a075c29f8541015e1cd439480791d9502be0eb80a10b0e02b67638ecb1d723b3c040803f0e66114c769855b1cba09a476e843909d902ae29585410a7e02840eb8543000a07cc055872b0e9a1c9c2f885110b0e1c5c2c2806b140617f40568f151e5a3afc77b80810e663d1c0a28e64815b142c1068232815701e40cb89071ddd02a6106850b1ea501e6012819900f208fc76d81f31ea9029618280a9062e1ce47cc40a382ea2b5a050c585014201ac50140a180d6161c32189ee813b000c5a5409b8566429204cc0990116020479140999ebe1d3c78e400380062c62039d09f009702640a68143009601cc30b80a509b20a8c0a387fd053e0a4c7e38b15144a2c645ab86c1047a026c3fa87b520b62d1204dc4d91542061404d8b44813302645a8409b88fa1fd435f8a4080e702642c782a30096050c14f814d0136027472b8073169502761ff87eb05262a545a5809d17ba31e45fd85030d7e14ba04ec2931f8e2c5458c81170a5e197c3068e5e813714dc368801a8133012c0a68e6e8127024c04c8f1701023d2204cc08306423c6a049cf351e1601fc7974091810a1d3c78b408f86ae0d1a046c3691cb5022e1b18e5a810b0d8472d408386be396a040c35b1cb501ee1b58e5a80e701ec039407d8b3a01f202bc09900ad01fe1b28e5a80f702c473484291ebd01ce7308f31084a3cfa037c06f1405016604681e500b207942ff86071dcd01be09d841d0bbe26da034c0570dae157c02f406586e60252031c3f9014602b202fc0570dae0c7a02ec3d71cb5011e02384b3002100a601489fc807b03f401e801080b70cc472d404d89b61b441dd4019895a02ba005c6c1013900065e9804d034e002c5ef8bd7094a19e402d8a4905be000402f82c300ba23f426d86170da22dac23383bb179a2f3c2d5801880bf136422f8503013e185c35f86d9179e2f845ee85db0b4a0742000c05b149226fc0058bdf00be000416184d908be140c04f86d9179e0f345ee405f89b6185c368846707762f341e48bce800301340d38bdf001600045f0405b937e01340d384d502aa002c5ef8bd7094a19e43b984b50f8a379c15682e5010a39cc5f08bcf16d60b0c1bc85ab07ca016c14c8b95079a024c024405d97c2002c0d38bdf137e000602d8b950002010c00d8bc916d61afc36c809d17b9016e5ef8bd7094a002c28d8bc90ff62dac03b822500910136005804d0fce26fa026c00b09ba2f5c5ef8b95055607343f580bb058604540268bcf00ba0ca45ee8bcd00e62f4a026c08f1492054c00587eb022a2f7c0e682c3055602ec5e98bd707ca2f7c252867900160de426686e508f21bcc378836700c601245e686d90a5901265ee8c770c763172021c383054e077c00683050e3a188402f80df06a500de63c895717f500b604d85fd0bf63b72015c1a903b1007e0218b568037157c18f400d801a1afc451400f8ca6) (ReplayFast.packedGroup 5 0x204c03e829300262e02012c021189a015c5678c530832114415187710ce22fbc06d80630cbe00b40e84009816202dc07780088047026402a8f0d011a3cfa008c0111415008602c80a88023257c0088a088033053406580bf012a053406581450292053401080c1003202fc018802301be0e9c01d8027004a182c61983911bda02146f4403b817e006472b4023817e00640608021029a008c0a481450062395c01380250c1600ec0e3904b008100ee33880371c463c8c01d8f0c806301ac01880e103e2013c72b80a7063e017c34e806d002900c606f8031009f000c18f4031819212341c08030804705340ff8303001a0ad4029814500d606fa010c14d0042008c1d38097078205240a280318aaa03c415a82bd062d008e01180bf0032008472b833f064200c40128ed1029a182c0658c32806302fc0a6806b0199008e05f80190182008472b8321071a0e3c02d8df1028a037c73184550146389a010c021070a02fc19f8321018200640a68149028a01ac72b80590b1e01747308ef101c6008c00a831f00be03a434e85d7014e1c74018804e80b305340654021817e000c0a6831e803f007c05f8021004a419402c40218bee019200fc0bf00ea016400f860b0c0e3b3419090651da1007e05f80d30bae01d4010860900d201ac00f402180b2419401040758bee0252034cee50c163d3a02ec05d010a0cfc71e405d9c8a0c84720405581323cda010c0211da901062eb80490029000e001814500b9000e05b8002802b0054020833f06423cf2020cf0b010a3c82013cecb1d9a02147644017804201fc300801680433b3c3a78eca802b3d3c0488f2e8007008400180270ba602cc00a402780ba0524056813d002b008401380810006010402e81490072015479488d312b6006400a89fc80ab01543a78e4300ea37ba02acdeb00ea38fa020c05d0082052405681f9007e163c0ea813d04a2009c34b8cd30929008605885d3000602bc4c5805d000600644fe80c302f600e404084070ce20084150827e8007017400c805d0292000c05885d28007000c03487870142017403580c1029a015405782e30ff63e7c33682bd0a7a027400f8f5a800701a43c38081014202bc336808305c602bc034878700f6017403580c10ff6053402a8f9f057a14f4001801f04e602147a1408380d62d2a040c081069a02c412840818032017203fcf150c023b2a02ec0b70162094438b80b70162094401f805c80f7186c050803e80bb017407c404b854e012a039c231136501b6132801e80bb01b403d805c80db01b4041807f1e0d01b678880811e51017607c808b011a3c0a023c6431405003e00c805101ae))) (q (q (ReplayFast.packedGroup 4 0x8a4002801f011200fc7f28015011e005c0a480df11a60002002c5d70ce2001a001c009017e03040078021000a0064006801b0e3a02bc00185d70ce2007c003c03700923d6a002c021001202fc01c83050182004405d80af2096001459185d70ba602d40308df71be637d40038df88017003c4fe801d0026256a004c03500a2008418f80af1406002400580cf03fe0b8c4cf806f01b601cc013400b801e00d4028831f015e00a43388009004201bc06d800b01b20092005c051063e02bc0078671006a00a4010800900de036c7768a03003a02e407483070b1a04fc18b8dff1c9e0b8c0b1899f0462254a004c051063e02bc01a800f00420c1418b82b70012033c0728033007a00a408380670062008a004c051060a0c5c15b803507061dc4010800f063e02bc005809b044e00ec00480ab131603544078071014a00aa01dc30500a20c5c15b8227001e0c7c05780210e02021a005c03500a20e0c4cf800f063e02bc058800a801302bc33880088017008401a8a03003a262c0db89cd12be27bc504800b141500c601f80790aca39b2013c0d9004d00be13f8e28805b02bc18f402784fe3882012c27f1c61004e4f7801b18a6008435f80b1189a314402b84ad05be2b3c0128bd300262fbc3fd800d170201dc5d74013860212b40a8802f0a5e) (ReplayFast.packedGroup 2 0x4075814b04d9000618280e7000a000c05580d10002001e0108009017e011c00540058012001414f80071caa06dc0a283ea800f00044c5400580120304002871d0bad001600180ab01a2003c33880010e3a00140148f5a800b0024060816f0003000c00480bf0182003c010804d0032003438e80430bae)) (q (ReplayFast.packedGroup 1 0x1bc0174003801202fc025806b063e02bc0048019017e003c01081450006428c338809d0b1e3be47338ec10d5a3d42001c0010916011411c40018012) (ReplayFast.packedGroup 0 0x1200040a280e88003014401680030002008400380db01b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25109 : (runProg 6 (evenMask 217) (s25109,get4 s25109 0) p25109).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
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
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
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
  have Z6621 := (m.poolC false [39, 58] [12] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h20 h60 h68 h76 h80 h88 h96 h98 h103 h104 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25109 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3873,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1140,(R (R (R Z4895 u8 8) u60 60) u124 124),Z1140,Z1140⟩,⟨Z2157,(R Z5753 u103 103),Z2157,Z2157⟩,⟨Z2847,Z7039,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z232 65),Z4219,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1395,(R (R Z5187 u60 60) u124 124),Z1395,Z1395⟩,⟨(R u109 Z2316 109),Z5935,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7508 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z491,(R Z4560 u103 103),Z491,Z491⟩,⟨(R u29 Z1569 29),(R Z5330 u20 20),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6286,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3382,Z7725,Z3382,Z3382⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4789 u8 8) u20 20),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u109 Z1906 109),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2660,(R Z6561 u98 98),Z2660,Z2660⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3988 u8 8) u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1191,(R Z5079 u20 20),Z1191,Z1191⟩,⟨Z2197,Z5797,Z2197,Z2197⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7114 u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z286,(R (R Z4281 u20 20) u103 103),Z286,Z286⟩,⟨(R u96 Z1450 96),Z5237,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u45 Z2333 45),Z6074,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3209,(R Z7539 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u76 Z539 76),Z4619,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u96 (R (R Z1658 u80 80) u88 88) 96),(R Z5375 u20 20),(R u96 (R (R Z1658 u80 80) u88 88) 96),(R u96 (R (R Z1658 u80 80) u88 88) 96)⟩,⟨(R u113 Z2514 113),(R Z6418 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3462,(R Z7756 u98 98),Z3462,Z3462⟩⟩,⟨⟨Z930,(R Z4811 u8 8),Z930,Z930⟩,⟨Z1950,(R (R Z5548 u60 60) u124 124),Z1950,Z1950⟩,⟨Z2742,(R Z6604 u104 104),Z2742,Z2742⟩,Z3716⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4035 u8 8),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u93 Z1286 93),Z5117,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2239,(R Z5821 u103 103),Z2239,Z2239⟩,⟨Z2978,(R Z7251 u98 98),Z2978,Z2978⟩⟩,⟨⟨(R Z322 u8 8),Z4355,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u93 Z1491 93),Z5278,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2365 109),(R Z6132 u98 98),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3266,(R Z7610 u104 104),Z3266,Z3266⟩⟩,⟨⟨(R u76 Z594 76),Z4703,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1770,(R (R Z5396 u20 20) u103 103),Z1770,Z1770⟩,⟨(R u113 Z2550 113),(R Z6466 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3534,Z7789,Z3534,Z3534⟩⟩,⟨⟨Z984,(R Z4836 u8 8),Z984,Z984⟩,⟨Z2000,(R (R Z5581 u60 60) u124 124),Z2000,Z2000⟩,⟨Z2775,Z6658,Z2775,Z2775⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z179 68),Z4139,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨Z1355,(R (R Z5162 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2279,(R (R Z5850 u60 60) u124 124),Z2279,Z2279⟩,⟨Z3019,Z7364,Z3019,Z3019⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4451,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u96 (R u93 Z1527 93) 96),Z5301,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u109 Z2421 109),(R Z6195 u98 98),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3319,(R Z7673 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z671,(R Z4766 u8 8),Z671,Z671⟩,⟨Z1824,Z5425,Z1824,Z1824⟩,⟨(R u113 Z2603 113),(R Z6534 u98 98),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3596,Z7825,Z3596,Z3596⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4872 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2055 u8 8),(R (R Z5651 u60 60) u124 124),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2804,(R Z6949 u98 98),Z2804,Z2804⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3877,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1145 u88 88),(R (R (R Z4901 u8 8) u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2161,Z5760,Z2161,Z2161⟩,⟨Z2853,(R Z7083 u88 88),Z2853,Z2853⟩⟩,⟨⟨Z264,Z4235,Z264,Z264⟩,⟨Z1407,Z5192,Z1407,Z1407⟩,⟨(R u109 Z2320 109),Z6046,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3176,Z7515,Z3176,Z3176⟩⟩,⟨⟨(R u76 Z498 76),(R Z4591 u103 103),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u96 (R u93 Z1583 93) 96),(R (R (R Z5337 u20 20) u60 60) u124 124),(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u49 Z2492 49),Z6366,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3403,(R Z7736 u98 98),Z3403,Z3403⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4795 u8 8) u20 20),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1930,(R (R Z5496 u60 60) u124 124),Z1930,Z1930⟩,⟨(R Z2675 u124 124),Z6574,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3677⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3996 u8 8),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1197 u88 88),(R Z5087 u20 20),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2209,Z5803,Z2209,Z2209⟩,⟨(R u113 Z2921 113),(R Z7148 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z290,(R (R (R Z4302 u20 20) u60 60) u124 124),Z290,Z290⟩,⟨(R u29 Z1469 29),Z5241,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2337 45),Z6082,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3229,(R Z7543 u104 104),Z3229,Z3229⟩⟩,⟨⟨(R u76 Z544 76),(R (R (R Z4639 u60 60) u103 103) u124 124),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5379 u20 20) u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2521 113),Z6428,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3489,(R Z7770 u104 104),Z3489,Z3489⟩⟩,⟨⟨Z934,(R Z4817 u8 8),Z934,Z934⟩,⟨(R Z1974 u104 104),Z5557,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2750,(R Z6612 u104 104),Z2750,Z2750⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4039 u8 8) u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1315,(R (R Z5124 u60 60) u124 124),Z1315,Z1315⟩,⟨Z2243,(R Z5827 u103 103),Z2243,Z2243⟩,⟨Z2991,(R Z7267 u104 104),Z2991,Z2991⟩⟩,⟨⟨Z331,Z4371,Z331,Z331⟩,⟨(R u93 Z1495 93),Z5283,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2385 45),Z6146,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3292,(R (R Z7643 u88 88) u98 98),Z3292,Z3292⟩⟩,⟨⟨(R u76 (R u68 Z606 68) 76),(R (R Z4723 u60 60) u124 124),(R u76 (R u68 Z606 68) 76),(R u76 (R u68 Z606 68) 76)⟩,⟨Z1799,(R Z5404 u20 20),Z1799,Z1799⟩,⟨(R u113 Z2557 113),(R Z6474 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3545,(R Z7800 u104 104),Z3545,Z3545⟩⟩,⟨⟨Z1017,(R Z4842 u8 8),Z1017,Z1017⟩,⟨Z2031,(R (R Z5595 u60 60) u124 124),Z2031,Z2031⟩,⟨Z2779,Z6674,Z2779,Z2779⟩,Z3767⟩⟩,⟨⟨⟨(R u68 Z183 68),(R Z4159 u103 103),(R u68 Z183 68),(R u68 Z183 68)⟩,⟨Z1360,(R (R (R Z5169 u60 60) u103 103) u124 124),Z1360,Z1360⟩,⟨(R Z2289 u124 124),Z5859,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3042,Z7377,Z3042,Z3042⟩⟩,⟨⟨(R u65 Z440 65),Z4479,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1531 93),Z5308,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u16 Z2442 16),(R Z6204 u104 104),(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3324,(R Z7679 u88 88),Z3324,Z3324⟩⟩,⟨⟨Z696,(R Z4770 u8 8),Z696,Z696⟩,⟨Z1832,Z5436,Z1832,Z1832⟩,⟨(R u113 Z2613 113),(R (R Z6540 u98 98) u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3633,Z7844,Z3633,Z3633⟩⟩,⟨⟨Z1095,(R (R Z4876 u8 8) u103 103),Z1095,Z1095⟩,⟨(R u109 Z2115 109),(R (R Z5677 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2820,(R Z6992 u98 98),Z2820,Z2820⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3881,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1155,Z5066,Z1155,Z1155⟩,⟨Z2185,Z5774,Z2185,Z2185⟩,⟨Z2861,(R Z7087 u104 104),Z2861,Z2861⟩⟩,⟨⟨(R Z270 u8 8),Z4251,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1411,(R (R Z5200 u20 20) u103 103),Z1411,Z1411⟩,⟨(R u109 Z2324 109),(R Z6056 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3183,(R (R Z7523 u98 98) u104 104),Z3183,Z3183⟩⟩,⟨⟨Z503,Z4599,Z503,Z503⟩,⟨(R u93 Z1593 93),(R Z5345 u20 20),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2506 113),(R Z6371 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3424,(R (R Z7742 u98 98) u104 104),Z3424,Z3424⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4801 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1940,(R (R Z5506 u60 60) u124 124),Z1940,Z1940⟩,⟨(R Z2680 u124 124),Z6582,(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4015 u8 8),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1205,Z5103,Z1205,Z1205⟩,⟨Z2213,(R (R Z5808 u60 60) u124 124),Z2213,Z2213⟩,⟨(R u113 Z2939 113),Z7168,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z295,Z4323,Z295,Z295⟩,⟨(R u29 Z1483 29),Z5246,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2357 109),Z6092,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3235,Z7550,Z3235,Z3235⟩⟩,⟨⟨(R u76 Z548 76),Z4659,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1723,(R Z5386 u20 20),Z1723,Z1723⟩,⟨(R u49 Z2525 49),Z6440,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3496,Z7776,Z3496,Z3496⟩⟩,⟨⟨(R Z959 u20 20),(R Z4822 u8 8),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1981,(R Z5564 u103 103),Z1981,Z1981⟩,⟨Z2762,(R Z6621 u104 104),Z2762,Z2762⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4047 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1327,Z5132,Z1327,Z1327⟩,⟨(R Z2264 u12 12),(R (R (R Z5835 u60 60) u103 103) u124 124),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R Z2996 u124 124),Z7290,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z343,(R Z4390 u103 103),Z343,Z343⟩,⟨(R u93 Z1499 93),(R Z5291 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2395 45),Z6154,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u96 Z3300 96),(R Z7654 u88 88),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩,⟨⟨Z618,(R Z4753 u8 8),Z618,Z618⟩,⟨(R Z1814 u103 103),(R (R (R Z5412 u20 20) u60 60) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2578 49),(R Z6484 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3575,(R Z7806 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u68 Z1029 68),(R Z4859 u8 8),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z2036,(R Z5626 u103 103),Z2036,Z2036⟩,⟨Z2783,Z6681,Z2783,Z2783⟩,Z3795⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),Z4175,(R u76 (R u68 Z187 68) 76),(R u76 (R u68 Z187 68) 76)⟩,⟨Z1370,(R (R Z5175 u60 60) u124 124),Z1370,Z1370⟩,⟨(R u45 Z2301 45),(R (R Z5863 u60 60) u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3048 u124 124),Z7492,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z455,(R (R Z4503 u60 60) u124 124),Z455,Z455⟩,⟨(R u93 Z1535 93),(R Z5317 u20 20),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u16 Z2454 16),Z6231,(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3333,Z7699,Z3333,Z3333⟩⟩,⟨⟨(R Z721 u80 80),(R Z4777 u8 8),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u68 Z1854 68),(R (R Z5451 u60 60) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u113 Z2617 113),(R Z6546 u98 98),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3641⟩,⟨⟨Z1107,(R (R Z4881 u8 8) u103 103),Z1107,Z1107⟩,⟨Z2136,Z5689,Z2136,Z2136⟩,⟨(R Z2837 u103 103),Z7004,(R Z2837 u103 103),(R Z2837 u103 103)⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨Z35,Z3885,Z35,Z35⟩,⟨Z1172,Z5071,Z1172,Z1172⟩,⟨Z2189,(R Z5790 u103 103),Z2189,Z2189⟩,⟨Z2871,Z7092,Z2871,Z2871⟩⟩,⟨⟨Z281,(R Z4258 u20 20),Z281,Z281⟩,⟨(R (R (R (R Z1439 u12 12) u20 20) u32 32) u60 60),Z5209,(R (R (R (R Z1439 u12 12) u20 20) u32 32) u60 60),(R (R (R (R Z1439 u12 12) u20 20) u32 32) u60 60)⟩,⟨Z2329,Z6066,Z2329,Z2329⟩,⟨Z3205,Z7532,Z3205,Z3205⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4611 u60 60) u124 124),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u96 (R Z1654 u88 88) 96),(R (R (R Z5360 u20 20) u60 60) u124 124),(R u96 (R Z1654 u88 88) 96),(R u96 (R Z1654 u88 88) 96)⟩,⟨(R u113 Z2510 113),(R Z6402 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3452,(R Z7748 u98 98),Z3452,Z3452⟩⟩,⟨⟨(R Z906 u20 20),(R Z4806 u8 8),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1946,(R (R Z5529 u60 60) u124 124),Z1946,Z1946⟩,⟨(R u113 Z2714 113),Z6592,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4020 u8 8) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u32 32),Z5108,(R (R (R Z1227 u8 8) u20 20) u32 32),(R (R (R Z1227 u8 8) u20 20) u32 32)⟩,⟨Z2225,(R (R Z5815 u60 60) u124 124),Z2225,Z2225⟩,⟨Z2956,Z7206,Z2956,Z2956⟩⟩,⟨⟨Z299,(R Z4339 u103 103),Z299,Z299⟩,⟨(R u93 Z1487 93),Z5268,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2361 109),Z6118,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3260,(R (R Z7570 u88 88) u104 104),Z3260,Z3260⟩⟩,⟨⟨Z556,(R (R Z4683 u60 60) u124 124),Z556,Z556⟩,⟨Z1735,(R (R Z5390 u20 20) u103 103),Z1735,Z1735⟩,⟨(R u49 Z2530 49),(R Z6458 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3505,Z7782,Z3505,Z3505⟩⟩,⟨⟨Z970,(R Z4829 u8 8),Z970,Z970⟩,⟨Z1989,Z5573,Z1989,Z1989⟩,⟨Z2771,Z6636,Z2771,Z2771⟩,Z3738⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z4131,(R u76 (R u68 Z175 68) 76),(R u76 (R u68 Z175 68) 76)⟩,⟨Z1347,(R Z5157 u103 103),Z1347,Z1347⟩,⟨Z2270,(R (R Z5840 u60 60) u124 124),Z2270,Z2270⟩,⟨Z3012,Z7313,Z3012,Z3012⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4411 u60 60) u124 124),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u29 Z1507 29),Z5296,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2409 109),(R Z6186 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u96 Z3310 96),(R (R Z7663 u88 88) u104 104),(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4759 u8 8),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1819,(R (R (R Z5416 u20 20) u60 60) u124 124),Z1819,Z1819⟩,⟨(R u49 Z2589 49),(R Z6502 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3586,(R Z7813 u104 104),Z3586,Z3586⟩⟩,⟨⟨(R Z1037 u88 88),(R (R (R Z4865 u8 8) u60 60) u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2044,(R (R Z5640 u60 60) u124 124),Z2044,Z2044⟩,⟨Z2787,Z6692,Z2787,Z2787⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4195,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1383,(R (R Z5180 u60 60) u124 124),Z1383,Z1383⟩,⟨(R u45 Z2312 45),(R (R Z5870 u60 60) u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7503 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z483 u12 12),Z4556,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1565 29),(R Z5323 u20 20),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2473,Z6258,Z2473,Z2473⟩,⟨Z3372,(R Z7710 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R Z771 u80 80),(R Z4783 u8 8),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u45 Z1873 45),Z5477,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2651 u20 20),(R Z6554 u98 98),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3647⟩,⟨⟨Z1114,(R Z4887 u8 8),Z1114,Z1114⟩,⟨Z2150,Z5697,Z2150,Z2150⟩,⟨Z2841,(R Z7015 u104 104),Z2841,Z2841⟩,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3874,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1142 u88 88),(R (R (R Z4898 u8 8) u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2158,Z5754,Z2158,Z2158⟩,⟨Z2850,Z7054,Z2850,Z2850⟩⟩,⟨⟨Z244,(R Z4223 u103 103),Z244,Z244⟩,⟨Z1401,Z5188,Z1401,Z1401⟩,⟨(R u109 Z2317 109),Z6030,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7512 u98 98),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z492,Z4567,Z492,Z492⟩,⟨(R u96 (R u93 Z1580 93) 96),(R Z5331 u20 20),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6350,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3384,(R (R Z7733 u98 98) u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u12 12) 16),(R (R Z4790 u8 8) u20 20),(R u16 (R (R Z799 u8 8) u12 12) 16),(R u16 (R (R Z799 u8 8) u12 12) 16)⟩,⟨(R Z1920 u103 103),Z5490,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2666,(R Z6564 u98 98),Z2666,Z2666⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3991 u8 8),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1193,(R Z5082 u20 20),Z1193,Z1193⟩,⟨Z2198,Z5798,Z2198,Z2198⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7135 u98 98),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z287,(R (R Z4284 u20 20) u103 103),Z287,Z287⟩,⟨(R u96 (R u76 Z1451 76) 96),Z5238,(R u96 (R u76 Z1451 76) 96),(R u96 (R u76 Z1451 76) 96)⟩,⟨(R u45 Z2334 45),Z6076,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3211,(R Z7540 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u76 Z541 76),(R Z4623 u103 103),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5376 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2515 113),(R Z6420 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3465,(R Z7757 u98 98),Z3465,Z3465⟩⟩,⟨⟨Z931,(R Z4812 u8 8),Z931,Z931⟩,⟨(R (R Z1971 u98 98) u104 104),Z5553,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2743,(R Z6606 u104 104),Z2743,Z2743⟩,Z3718⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4036 u8 8),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u93 Z1292 93),Z5120,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2240,(R Z5824 u103 103),Z2240,Z2240⟩,⟨Z2979,(R Z7257 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4359 u60 60) u124 124),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1492 93),Z5279,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2382,Z6134,Z2382,Z2382⟩,⟨Z3267,Z7614,Z3267,Z3267⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),Z4707,(R u76 (R u68 Z599 68) 76),(R u76 (R u68 Z599 68) 76)⟩,⟨Z1786,(R Z5399 u20 20),Z1786,Z1786⟩,⟨(R u113 Z2552 113),(R Z6468 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3540,Z7794,Z3540,Z3540⟩⟩,⟨⟨Z985,(R Z4839 u8 8),Z985,Z985⟩,⟨Z2001,(R (R Z5584 u60 60) u124 124),Z2001,Z2001⟩,⟨Z2776,Z6660,Z2776,Z2776⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z180 68),Z4151,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨Z1356,(R Z5165 u103 103),Z1356,Z1356⟩,⟨(R u76 Z2281 76),(R (R Z5851 u60 60) u124 124),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R Z3021 u60 60),Z7365,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4459 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u96 (R u93 Z1528 93) 96),Z5302,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u109 Z2424 109),(R Z6196 u98 98),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3320,(R Z7674 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u16 Z682 16),(R Z4767 u8 8),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1826,(R (R Z5428 u60 60) u124 124),Z1826,Z1826⟩,⟨(R u113 Z2604 113),(R Z6535 u98 98),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3613,Z7831,Z3613,Z3613⟩⟩,⟨⟨(R u93 Z1082 93),(R (R (R Z4873 u8 8) u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z2056 u8 8),Z5652,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2807,Z6950,Z2807,Z2807⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1147 u88 88),(R (R (R Z4902 u8 8) u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2162,(R Z5762 u103 103),Z2162,Z2162⟩,⟨Z2856,Z7084,Z2856,Z2856⟩⟩,⟨⟨Z267,Z4239,Z267,Z267⟩,⟨Z1408,(R Z5193 u20 20),Z1408,Z1408⟩,⟨(R u109 Z2321 109),Z6050,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3179,Z7516,Z3179,Z3179⟩⟩,⟨⟨(R u76 Z500 76),(R Z4592 u103 103),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1590 93),(R Z5339 u20 20),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2494 49),Z6368,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3413,(R Z7738 u98 98),Z3413,Z3413⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R (R Z4796 u8 8) u20 20) u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1931,Z5498,Z1931,Z1931⟩,⟨(R Z2676 u124 124),Z6576,(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3680⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z3999 u8 8),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1198 u88 88),Z5095,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2210,(R (R Z5804 u60 60) u124 124),Z2210,Z2210⟩,⟨(R u113 Z2927 113),(R Z7150 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z291,(R (R (R Z4304 u20 20) u60 60) u124 124),Z291,Z291⟩,⟨(R u29 Z1471 29),Z5243,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2338 45),Z6084,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3232,(R Z7544 u104 104),Z3232,Z3232⟩⟩,⟨⟨(R u76 Z545 76),(R Z4643 u103 103),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5382 u20 20) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2522,Z6430,Z2522,Z2522⟩,⟨Z3491,(R Z7771 u104 104),Z3491,Z3491⟩⟩,⟨⟨Z936,(R (R Z4818 u8 8) u103 103),Z936,Z936⟩,⟨(R Z1975 u98 98),(R Z5559 u103 103),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2754,(R Z6614 u104 104),Z2754,Z2754⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4040 u8 8) u60 60) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1321,Z5125,Z1321,Z1321⟩,⟨Z2244,(R (R (R Z5829 u60 60) u103 103) u124 124),Z2244,Z2244⟩,⟨(R Z2993 u124 124),Z7277,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z332,Z4386,Z332,Z332⟩,⟨(R u93 Z1496 93),Z5284,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2386 45),Z6148,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3293,(R (R (R Z7644 u88 88) u98 98) u104 104),Z3293,Z3293⟩⟩,⟨⟨(R u76 Z607 76),(R (R Z4727 u60 60) u124 124),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1800,(R (R (R Z5405 u20 20) u60 60) u124 124),Z1800,Z1800⟩,⟨Z2575,(R Z6476 u88 88),Z2575,Z2575⟩,⟨Z3546,(R Z7803 u104 104),Z3546,Z3546⟩⟩,⟨⟨(R u68 Z1018 68),(R Z4845 u8 8),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z2032,Z5612,Z2032,Z2032⟩,⟨Z2780,Z6676,Z2780,Z2780⟩,Z3773⟩⟩,⟨⟨⟨(R u76 (R u68 Z184 68) 76),Z4163,(R u76 (R u68 Z184 68) 76),(R u76 (R u68 Z184 68) 76)⟩,⟨Z1363,(R Z5171 u103 103),Z1363,Z1363⟩,⟨(R u45 Z2297 45),(R (R Z5860 u60 60) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3044,Z7386,Z3044,Z3044⟩⟩,⟨⟨(R u65 Z446 65),(R Z4483 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1532 93),(R (R Z5310 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u16 Z2445 16),Z6208,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3325,(R Z7680 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R Z718 u80 80),(R Z4772 u8 8),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1835,(R (R Z5440 u60 60) u124 124),Z1835,Z1835⟩,⟨(R u113 Z2614 113),(R Z6542 u98 98),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3635,Z7846,Z3635,Z3635⟩⟩,⟨⟨Z1098,(R (R Z4877 u8 8) u103 103),Z1098,Z1098⟩,⟨(R u109 Z2116 109),(R Z5681 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2822,(R (R Z6993 u98 98) u104 104),Z2822,Z2822⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3882,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1158,Z5067,Z1158,Z1158⟩,⟨(R Z2186 u98 98),(R (R Z5776 u60 60) u124 124),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2864,Z7088,Z2864,Z2864⟩⟩,⟨⟨Z275,(R Z4253 u20 20),Z275,Z275⟩,⟨Z1413,(R Z5204 u20 20),Z1413,Z1413⟩,⟨(R u109 Z2325 109),Z6058,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3195,(R Z7524 u98 98),Z3195,Z3195⟩⟩,⟨⟨Z510,Z4603,Z510,Z510⟩,⟨(R u93 Z1594 93),(R Z5348 u20 20),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2507 113),Z6378,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3427,(R (R Z7743 u98 98) u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4803 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1941,(R (R Z5507 u60 60) u124 124),Z1941,Z1941⟩,⟨(R u49 Z2682 49),Z6584,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3689⟩⟩,⟨⟨⟨Z88,(R Z4016 u8 8),Z88,Z88⟩,⟨(R (R (R Z1222 u8 8) u20 20) u32 32),Z5105,(R (R (R Z1222 u8 8) u20 20) u32 32),(R (R (R Z1222 u8 8) u20 20) u32 32)⟩,⟨Z2215,(R (R Z5811 u60 60) u124 124),Z2215,Z2215⟩,⟨Z2946,Z7174,Z2946,Z2946⟩⟩,⟨⟨Z296,Z4332,Z296,Z296⟩,⟨(R u93 Z1484 93),Z5249,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2358 109),Z6094,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3237,Z7551,Z3237,Z3237⟩⟩,⟨⟨Z551,(R (R Z4663 u60 60) u124 124),Z551,Z551⟩,⟨Z1729,(R (R (R Z5387 u20 20) u60 60) u124 124),Z1729,Z1729⟩,⟨(R u49 Z2526 49),(R Z6450 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3498,Z7778,Z3498,Z3498⟩⟩,⟨⟨(R Z960 u20 20),(R (R (R Z4823 u8 8) u60 60) u124 124),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1983,Z5568,Z1983,Z1983⟩,⟨Z2764,(R Z6624 u104 104),Z2764,Z2764⟩,Z3733⟩⟩,⟨⟨⟨(R u76 (R u68 Z172 68) 76),Z4123,(R u76 (R u68 Z172 68) 76),(R u76 (R u68 Z172 68) 76)⟩,⟨Z1330,(R (R Z5135 u60 60) u124 124),Z1330,Z1330⟩,⟨(R (R Z2266 u12 12) u60 60),(R (R (R Z5836 u60 60) u103 103) u124 124),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R Z2998 u124 124),(R Z7310 u98 98),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z347,(R Z4392 u103 103),Z347,Z347⟩,⟨Z1500,Z5292,Z1500,Z1500⟩,⟨(R u45 Z2396 45),Z6156,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3304,(R (R Z7660 u88 88) u104 104),Z3304,Z3304⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4754 u8 8),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1815,(R Z5413 u20 20),Z1815,Z1815⟩,⟨(R u49 Z2579 49),(R Z6486 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3581,(R Z7808 u104 104),Z3581,Z3581⟩⟩,⟨⟨Z1030,(R (R Z4860 u8 8) u103 103),Z1030,Z1030⟩,⟨Z2038,(R (R (R Z5629 u60 60) u103 103) u124 124),Z2038,Z2038⟩,⟨Z2784,Z6682,Z2784,Z2784⟩,Z3797⟩⟩,⟨⟨⟨(R u68 Z190 68),(R (R Z4179 u60 60) u124 124),(R u68 Z190 68),(R u68 Z190 68)⟩,⟨Z1374,Z5176,Z1374,Z1374⟩,⟨(R u45 Z2302 45),(R (R Z5866 u60 60) u124 124),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3049 u124 124),(R Z7493 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z459,Z4507,Z459,Z459⟩,⟨(R u93 Z1536 93),(R Z5318 u20 20),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u16 Z2455 16),Z6242,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3335,(R Z7706 u104 104),Z3335,Z3335⟩⟩,⟨⟨Z724,(R Z4780 u8 8),Z724,Z724⟩,⟨(R u68 Z1864 68),Z5464,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2628,(R Z6548 u98 98),Z2628,Z2628⟩,Z3642⟩,⟨⟨Z1108,(R (R Z4882 u8 8) u103 103),Z1108,Z1108⟩,⟨Z2138,(R (R Z5690 u60 60) u124 124),Z2138,Z2138⟩,⟨(R Z2838 u103 103),(R Z7010 u104 104),(R Z2838 u103 103),(R Z2838 u103 103)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3886,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1174,(R Z5073 u20 20),Z1174,Z1174⟩,⟨Z2191,(R Z5792 u103 103),Z2191,Z2191⟩,⟨Z2877,Z7093,Z2877,Z2877⟩⟩,⟨⟨Z282,(R Z4276 u20 20),Z282,Z282⟩,⟨(R u96 Z1440 96),Z5218,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u45 Z2330 45),Z6068,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3206,Z7533,Z3206,Z3206⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4612 u60 60) u124 124),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u96 (R Z1655 u80 80) 96),(R Z5361 u20 20),(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨(R u113 Z2511 113),(R Z6410 u98 98),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3456,(R Z7751 u98 98),Z3456,Z3456⟩⟩,⟨⟨(R Z907 u20 20),(R Z4808 u8 8),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1947,Z5530,Z1947,Z1947⟩,⟨(R u113 Z2720 113),Z6596,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4023 u8 8),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1254,Z5109,Z1254,Z1254⟩,⟨Z2236,Z5816,Z2236,Z2236⟩,⟨Z2965,(R Z7207 u104 104),Z2965,Z2965⟩⟩,⟨⟨Z300,(R Z4340 u103 103),Z300,Z300⟩,⟨(R u93 Z1488 93),(R Z5269 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2362 109),(R Z6122 u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3261,(R Z7571 u88 88),Z3261,Z3261⟩⟩,⟨⟨Z557,Z4687,Z557,Z557⟩,⟨Z1736,(R (R Z5392 u20 20) u103 103),Z1736,Z1736⟩,⟨(R u49 Z2531 49),(R Z6460 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3506,Z7783,Z3506,Z3506⟩⟩,⟨⟨Z979,(R (R Z4830 u8 8) u103 103),Z979,Z979⟩,⟨Z1996,(R (R Z5574 u60 60) u124 124),Z1996,Z1996⟩,⟨Z2772,Z6644,Z2772,Z2772⟩,Z3739⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z4134,(R u76 (R u68 Z176 68) 76),(R u76 (R u68 Z176 68) 76)⟩,⟨Z1348,Z5158,Z1348,Z1348⟩,⟨(R u76 Z2272 76),(R (R Z5844 u60 60) u124 124),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3015,Z7314,Z3015,Z3015⟩⟩,⟨⟨(R Z351 u103 103),Z4415,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u29 Z1508 29),Z5297,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2411 109),Z6192,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3311 u124 124),(R (R Z7664 u88 88) u104 104),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4760 u8 8) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1820,(R Z5417 u20 20),Z1820,Z1820⟩,⟨(R u49 Z2590 49),(R Z6504 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3589,(R Z7815 u104 104),Z3589,Z3589⟩⟩,⟨⟨Z1042,(R (R Z4868 u8 8) u103 103),Z1042,Z1042⟩,⟨Z2047,(R (R Z5644 u60 60) u124 124),Z2047,Z2047⟩,⟨Z2795,Z6693,Z2795,Z2795⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4196,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1390,Z5181,Z1390,Z1390⟩,⟨(R u109 Z2313 109),Z5871,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7504 u88 88) u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4557 u103 103),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u29 Z1566 29),(R (R (R Z5324 u20 20) u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2482 u104 104),(R Z6264 u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3373,Z7718,Z3373,Z3373⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4784 u8 8) u20 20),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u45 Z1879 45),(R (R Z5478 u60 60) u124 124),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6556 u98 98),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3649⟩,⟨⟨Z1119,(R Z4888 u8 8),Z1119,Z1119⟩,⟨Z2151,(R (R Z5702 u60 60) u124 124),Z2151,Z2151⟩,⟨Z2843,Z7021,Z2843,Z2843⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3875,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1143 u88 88),(R Z4899 u8 8),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2159,Z5757,Z2159,Z2159⟩,⟨Z2851,(R Z7060 u104 104),Z2851,Z2851⟩⟩,⟨⟨Z247,Z4227,Z247,Z247⟩,⟨Z1402,(R (R Z5190 u60 60) u124 124),Z1402,Z1402⟩,⟨(R u109 Z2318 109),Z6034,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3158,Z7513,Z3158,Z3158⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4579 u60 60) u124 124),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R (R Z5332 u20 20) u103 103),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6354 u88 88),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3385,(R Z7734 u98 98),Z3385,Z3385⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4792 u8 8) u20 20),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1924,(R (R Z5491 u60 60) u124 124),Z1924,Z1924⟩,⟨Z2667,(R Z6570 u104 104),Z2667,Z2667⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3992 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1195 u88 88),(R (R (R Z5085 u20 20) u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2199,(R (R Z5799 u60 60) u124 124),Z2199,Z2199⟩,⟨Z2893,(R Z7137 u104 104),Z2893,Z2893⟩⟩,⟨⟨Z288,(R Z4288 u20 20),Z288,Z288⟩,⟨(R u76 Z1453 76),(R Z5239 u103 103),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u45 Z2335 45),Z6078,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3216,(R Z7541 u104 104),Z3216,Z3216⟩⟩,⟨⟨(R u76 Z542 76),(R Z4627 u103 103),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5377 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2516 113),Z6424,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3472,(R Z7761 u98 98),Z3472,Z3472⟩⟩,⟨⟨Z932,(R Z4814 u8 8),Z932,Z932⟩,⟨(R (R Z1972 u98 98) u104 104),Z5555,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2748,(R Z6608 u104 104),Z2748,Z2748⟩,Z3719⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4037 u8 8) u60 60) u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1304,Z5121,Z1304,Z1304⟩,⟨Z2241,(R (R (R Z5825 u60 60) u103 103) u124 124),Z2241,Z2241⟩,⟨Z2989,Z7259,Z2989,Z2989⟩⟩,⟨⟨Z328,(R (R Z4360 u60 60) u124 124),Z328,Z328⟩,⟨(R u93 Z1493 93),Z5281,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),Z6136,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3272,Z7625,Z3272,Z3272⟩⟩,⟨⟨(R u76 (R u68 Z600 68) 76),(R (R Z4711 u60 60) u124 124),(R u76 (R u68 Z600 68) 76),(R u76 (R u68 Z600 68) 76)⟩,⟨Z1788,(R (R (R Z5400 u20 20) u60 60) u124 124),Z1788,Z1788⟩,⟨(R u113 Z2553 113),(R Z6470 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3542,(R Z7797 u104 104),Z3542,Z3542⟩⟩,⟨⟨Z986,(R Z4840 u8 8),Z986,Z986⟩,⟨Z2002,(R (R Z5585 u60 60) u124 124),Z2002,Z2002⟩,⟨Z2777,Z6664,Z2777,Z2777⟩,Z3763⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z4155,(R u76 (R u68 Z181 68) 76),(R u76 (R u68 Z181 68) 76)⟩,⟨Z1357,(R Z5166 u103 103),Z1357,Z1357⟩,⟨(R u76 Z2283 76),(R (R Z5857 u60 60) u124 124),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R Z3023 u60 60),(R Z7373 u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z429,Z4463,Z429,Z429⟩,⟨(R u96 (R u93 Z1529 93) 96),(R (R Z5304 u60 60) u124 124),(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R Z2433 u103 103),Z6198,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3321,(R Z7675 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u16 Z683 16),(R (R Z4768 u8 8) u20 20),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1829,Z5434,Z1829,Z1829⟩,⟨(R u113 Z2605 113),(R Z6536 u98 98),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3620,Z7833,Z3620,Z3620⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4874 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z2084 45),Z5666,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2808,(R Z6951 u104 104),Z2808,Z2808⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1148,(R Z4903 u8 8),Z1148,Z1148⟩,⟨(R Z2183 u98 98),(R Z5763 u103 103),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2858,(R Z7085 u98 98),Z2858,Z2858⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4243 u60 60) u124 124),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1409,(R Z5198 u20 20),Z1409,Z1409⟩,⟨(R u109 Z2322 109),Z6052,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3181,Z7518,Z3181,Z3181⟩⟩,⟨⟨(R u76 Z501 76),Z4595,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1591 93),(R Z5342 u20 20),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2496 49),(R Z6369 u104 104),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3417,(R Z7739 u98 98),Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4799 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1936,(R (R Z5500 u60 60) u124 124),Z1936,Z1936⟩,⟨(R Z2678 u124 124),Z6578,(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4011 u8 8),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1199 u88 88),Z5096,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2211,Z5805,Z2211,Z2211⟩,⟨(R u113 Z2933 113),Z7154,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z293,Z4314,Z293,Z293⟩,⟨(R u29 Z1472 29),(R (R Z5244 u60 60) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2339 45),Z6086,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3233,(R Z7545 u104 104),Z3233,Z3233⟩⟩,⟨⟨(R u76 Z546 76),(R Z4647 u103 103),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5383 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2523 49),Z6432,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3493,(R Z7772 u104 104),Z3493,Z3493⟩⟩,⟨⟨(R Z957 u20 20),(R Z4819 u8 8),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R Z1976 u98 98) u104 104),(R Z5560 u103 103),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2756,(R Z6616 u104 104),Z2756,Z2756⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4041 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1322,Z5126,Z1322,Z1322⟩,⟨Z2247,(R (R (R Z5832 u60 60) u103 103) u124 124),Z2247,Z2247⟩,⟨(R Z2994 u124 124),Z7285,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z334,Z4387,Z334,Z334⟩,⟨(R u93 Z1497 93),(R Z5286 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2393 45),Z6150,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u96 Z3294 96),(R (R Z7646 u88 88) u98 98),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R u76 (R u68 Z611 68) 76),Z4731,(R u76 (R u68 Z611 68) 76),(R u76 (R u68 Z611 68) 76)⟩,⟨(R Z1812 u103 103),(R Z5407 u20 20),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2576 49),(R Z6478 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3547,(R Z7804 u104 104),Z3547,Z3547⟩⟩,⟨⟨(R u68 Z1023 68),(R (R (R Z4846 u8 8) u60 60) u124 124),(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z2033,(R (R Z5614 u60 60) u124 124),Z2033,Z2033⟩,⟨Z2781,Z6677,Z2781,Z2781⟩,Z3793⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),Z4167,(R u76 (R u68 Z185 68) 76),(R u76 (R u68 Z185 68) 76)⟩,⟨Z1368,Z5172,Z1368,Z1368⟩,⟨(R u45 Z2298 45),(R (R Z5861 u60 60) u124 124),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3046 u124 124),Z7390,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4487,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1533 93),(R (R Z5311 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2452,Z6214,Z2452,Z2452⟩,⟨Z3326,(R Z7683 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R Z719 u80 80),(R Z4774 u8 8),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1840 u4 4),Z5442,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u113 Z2615 113),(R Z6543 u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3637⟩,⟨⟨Z1099,(R (R Z4879 u8 8) u103 103),Z1099,Z1099⟩,⟨(R u109 Z2122 109),(R Z5683 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2834 u103 103),(R Z6995 u98 98),(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3883,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1167,Z5069,Z1167,Z1167⟩,⟨(R Z2187 u98 98),(R (R Z5783 u60 60) u124 124),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2867,Z7089,Z2867,Z2867⟩⟩,⟨⟨Z276,(R Z4254 u20 20),Z276,Z276⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z5205 u20 20) u60 60) u124 124),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2326 109),(R Z6062 u98 98),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3198,(R Z7525 u98 98),Z3198,Z3198⟩⟩,⟨⟨Z512,Z4604,Z512,Z512⟩,⟨(R u93 Z1595 93),(R (R (R Z5349 u20 20) u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2508 113),Z6382,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3428,(R (R Z7744 u98 98) u104 104),Z3428,Z3428⟩⟩,⟨⟨Z883,(R Z4804 u8 8),Z883,Z883⟩,⟨Z1943,(R (R Z5518 u60 60) u124 124),Z1943,Z1943⟩,⟨(R u113 Z2708 113),Z6586,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4018 u8 8) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1224 u8 8) u20 20),Z5106,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2223,Z5813,Z2223,Z2223⟩,⟨Z2952,Z7204,Z2952,Z2952⟩⟩,⟨⟨Z297,Z4334,Z297,Z297⟩,⟨(R u93 Z1485 93),(R (R Z5255 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2359 109),Z6106,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3242,Z7553,Z3242,Z3242⟩⟩,⟨⟨Z554,Z4667,Z554,Z554⟩,⟨Z1730,(R Z5388 u20 20),Z1730,Z1730⟩,⟨(R u49 Z2527 49),(R (R Z6454 u88 88) u98 98),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3500,Z7779,Z3500,Z3500⟩⟩,⟨⟨Z962,(R Z4824 u8 8),Z962,Z962⟩,⟨Z1984,(R (R Z5569 u60 60) u124 124),Z1984,Z1984⟩,⟨Z2769,Z6630,Z2769,Z2769⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4126 u20 20),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1335,Z5136,Z1335,Z1335⟩,⟨(R (R Z2267 u12 12) u60 60),(R Z5837 u103 103),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z2999,Z7311,Z2999,Z2999⟩⟩,⟨⟨(R Z348 u103 103),Z4395,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u29 Z1505 29),Z5294,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2397 45),Z6178,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u96 Z3305 96),(R (R Z7661 u88 88) u104 104),(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4756 u8 8),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1817 u103 103),(R Z5414 u20 20),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2587 49),(R Z6490 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3582,(R Z7809 u104 104),Z3582,Z3582⟩⟩,⟨⟨(R u68 Z1031 68),(R Z4862 u8 8),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z2041,(R Z5630 u103 103),Z2041,Z2041⟩,⟨Z2785,Z6683,Z2785,Z2785⟩,Z3799⟩⟩,⟨⟨⟨Z194,Z4183,Z194,Z194⟩,⟨Z1377,Z5177,Z1377,Z1377⟩,⟨(R u45 Z2303 45),(R (R Z5867 u60 60) u124 124),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3050 u124 124),Z7494,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z478,Z4511,Z478,Z478⟩,⟨Z1553,(R (R Z5319 u20 20) u103 103),Z1553,Z1553⟩,⟨Z2456,(R Z6246 u88 88),Z2456,Z2456⟩,⟨Z3337,(R Z7707 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u16 Z729 16),(R (R (R Z4781 u8 8) u60 60) u124 124),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R (R Z1865 u98 98) u104 104),(R (R Z5470 u60 60) u124 124),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R Z2649 u60 60),(R Z6550 u98 98),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3644⟩,⟨⟨Z1109,(R Z4885 u8 8),Z1109,Z1109⟩,⟨Z2139,Z5694,Z2139,Z2139⟩,⟨(R Z2839 u103 103),(R Z7011 u104 104),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z3979 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1186,(R Z5074 u20 20),Z1186,Z1186⟩,⟨Z2193,(R (R (R Z5793 u60 60) u103 103) u124 124),Z2193,Z2193⟩,⟨(R Z2888 u88 88),Z7100,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z284,(R Z4277 u20 20),Z284,Z284⟩,⟨(R u96 Z1444 96),(R (R Z5219 u60 60) u124 124),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u45 Z2331 45),(R Z6070 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3207,Z7535,Z3207,Z3207⟩⟩,⟨⟨(R Z536 u12 12),Z4615,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u96 (R (R Z1656 u80 80) u88 88) 96),(R Z5373 u20 20),(R u96 (R (R Z1656 u80 80) u88 88) 96),(R u96 (R (R Z1656 u80 80) u88 88) 96)⟩,⟨(R u113 Z2512 113),(R Z6412 u98 98),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3458,(R Z7752 u98 98),Z3458,Z3458⟩⟩,⟨⟨Z920,(R Z4809 u8 8),Z920,Z920⟩,⟨Z1948,Z5542,Z1948,Z1948⟩,⟨Z2734,Z6600,Z2734,Z2734⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4025 u8 8),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1255 29),(R (R Z5112 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2237,(R Z5819 u103 103),Z2237,Z2237⟩,⟨Z2966,(R Z7248 u98 98),Z2966,Z2966⟩⟩,⟨⟨Z320,Z4343,Z320,Z320⟩,⟨(R u93 Z1489 93),(R (R Z5274 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2363 109),(R Z6130 u98 98),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3263,(R Z7607 u104 104),Z3263,Z3263⟩⟩,⟨⟨Z558,Z4691,Z558,Z558⟩,⟨Z1737,(R (R (R (R Z5394 u20 20) u60 60) u103 103) u124 124),Z1737,Z1737⟩,⟨(R u49 Z2532 49),(R (R Z6462 u88 88) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3531,Z7784,Z3531,Z3531⟩⟩,⟨⟨Z980,(R Z4834 u8 8),Z980,Z980⟩,⟨Z1998,Z5575,Z1998,Z1998⟩,⟨Z2773,Z6654,Z2773,Z2773⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z177 68),Z4135,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨Z1353,Z5159,Z1353,Z1353⟩,⟨Z2273,(R (R Z5847 u60 60) u124 124),Z2273,Z2273⟩,⟨Z3016,(R (R Z7335 u88 88) u104 104),Z3016,Z3016⟩⟩,⟨⟨(R Z352 u103 103),(R Z4439 u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1509 29),Z5299,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2412 109),(R Z6193 u98 98),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3317,(R (R Z7665 u88 88) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4764 u8 8),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1821,(R Z5423 u103 103),Z1821,Z1821⟩,⟨(R u49 Z2591 49),Z6512,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3591,Z7819,Z3591,Z3591⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4869 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z2052 u8 8),(R (R Z5647 u60 60) u124 124),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2796,Z6887,Z2796,Z2796⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4207,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1393,Z5182,Z1393,Z1393⟩,⟨(R u109 Z2314 109),(R (R Z5872 u60 60) u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7505 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4558 u103 103),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1567 29),(R Z5325 u20 20),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6266,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3375,Z7719,Z3375,Z3375⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4785 u8 8) u20 20),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u45 Z1880 45),(R Z5481 u103 103),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R Z2653 u20 20) u60 60),(R Z6557 u98 98),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,Z3651⟩,⟨⟨Z1120,(R (R (R Z4891 u8 8) u60 60) u124 124),Z1120,Z1120⟩,⟨Z2152,(R (R Z5705 u60 60) u124 124),Z2152,Z2152⟩,⟨Z2844,Z7029,Z2844,Z2844⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3876,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1144 u88 88),(R Z4900 u8 8),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2160,(R (R Z5758 u60 60) u124 124),Z2160,Z2160⟩,⟨Z2852,Z7082,Z2852,Z2852⟩⟩,⟨⟨Z256,Z4231,Z256,Z256⟩,⟨Z1404,(R (R Z5191 u60 60) u124 124),Z1404,Z1404⟩,⟨(R u109 Z2319 109),Z6036,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3169,(R Z7514 u104 104),Z3169,Z3169⟩⟩,⟨⟨(R u76 Z497 76),(R Z4590 u103 103),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u96 (R u93 Z1582 93) 96),(R Z5334 u20 20),(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u49 Z2490 49),(R Z6362 u98 98),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3386,(R Z7735 u98 98),Z3386,Z3386⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4794 u8 8) u20 20),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1925,Z5495,Z1925,Z1925⟩,⟨Z2670,(R Z6572 u104 104),Z2670,Z2670⟩,Z3675⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z3994 u8 8),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1196 u88 88),(R Z5086 u20 20),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2203,Z5800,Z2203,Z2203⟩,⟨(R u49 Z2895 49),Z7140,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z289,(R Z4297 u20 20),Z289,Z289⟩,⟨(R u96 (R u76 Z1456 76) 96),Z5240,(R u96 (R u76 Z1456 76) 96),(R u96 (R u76 Z1456 76) 96)⟩,⟨(R u45 Z2336 45),Z6080,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3228,(R Z7542 u104 104),Z3228,Z3228⟩⟩,⟨⟨(R u76 Z543 76),(R Z4635 u103 103),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5378 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2517 113),Z6426,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3488,(R Z7769 u104 104),Z3488,Z3488⟩⟩,⟨⟨Z933,(R Z4816 u8 8),Z933,Z933⟩,⟨(R (R Z1973 u98 98) u104 104),(R (R Z5556 u60 60) u124 124),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2749,(R Z6610 u104 104),Z2749,Z2749⟩,Z3721⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4038 u8 8) u60 60) u124 124),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1307,Z5123,Z1307,Z1307⟩,⟨Z2242,(R Z5826 u103 103),Z2242,Z2242⟩,⟨Z2990,(R Z7266 u104 104),Z2990,Z2990⟩⟩,⟨⟨Z329,Z4367,Z329,Z329⟩,⟨(R u93 Z1494 93),(R (R Z5282 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2384 45),(R Z6138 u104 104),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3278,(R (R Z7635 u88 88) u104 104),Z3278,Z3278⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),Z4715,(R u76 (R u68 Z605 68) 76),(R u76 (R u68 Z605 68) 76)⟩,⟨Z1789,(R Z5401 u20 20),Z1789,Z1789⟩,⟨(R u113 Z2555 113),(R Z6472 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3543,(R Z7799 u104 104),Z3543,Z3543⟩⟩,⟨⟨Z988,(R (R Z4841 u8 8) u103 103),Z988,Z988⟩,⟨Z2003,Z5586,Z2003,Z2003⟩,⟨Z2778,Z6668,Z2778,Z2778⟩,Z3765⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z4156,(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨Z1359,(R Z5168 u103 103),Z1359,Z1359⟩,⟨(R u76 Z2286 76),Z5858,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3037,(R Z7375 u104 104),Z3037,Z3037⟩⟩,⟨⟨(R u65 Z434 65),Z4467,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 (R u93 Z1530 93) 96),(R (R Z5307 u60 60) u124 124),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨Z2435,(R Z6202 u104 104),Z2435,Z2435⟩,⟨Z3323,(R Z7678 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u16 Z684 16),(R Z4769 u8 8),(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1830,(R Z5435 u103 103),Z1830,Z1830⟩,⟨(R u113 Z2612 113),(R (R Z6538 u98 98) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3632,Z7835,Z3632,Z3632⟩⟩,⟨⟨Z1091,(R Z4875 u8 8),Z1091,Z1091⟩,⟨(R u109 Z2110 109),Z5674,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2815,Z6952,Z2815,Z2815⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1154,(R Z5057 u20 20),Z1154,Z1154⟩,⟨(R Z2184 u98 98),(R (R Z5771 u60 60) u124 124),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2859,Z7086,Z2859,Z2859⟩⟩,⟨⟨(R Z269 u8 8),Z4247,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1410,(R Z5199 u20 20),Z1410,Z1410⟩,⟨(R u109 Z2323 109),(R Z6054 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3182,(R Z7522 u98 98),Z3182,Z3182⟩⟩,⟨⟨Z502,Z4596,Z502,Z502⟩,⟨(R u93 Z1592 93),(R (R Z5344 u20 20) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2505 49),(R Z6370 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3422,(R (R Z7741 u98 98) u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4800 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1937,(R (R Z5503 u60 60) u124 124),Z1937,Z1937⟩,⟨(R Z2679 u124 124),Z6580,(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4014 u8 8),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1200,(R (R Z5099 u60 60) u124 124),Z1200,Z1200⟩,⟨Z2212,Z5806,Z2212,Z2212⟩,⟨(R u113 Z2934 113),Z7165,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z294,Z4316,Z294,Z294⟩,⟨(R u29 Z1475 29),Z5245,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2356 109),Z6088,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3234,Z7546,Z3234,Z3234⟩⟩,⟨⟨(R u76 Z547 76),Z4655,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5385 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2524 49),Z6434,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3495,(R Z7773 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R Z958 u20 20),(R Z4820 u8 8),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1978,(R (R (R Z5563 u60 60) u103 103) u124 124),Z1978,Z1978⟩,⟨Z2757,(R Z6620 u104 104),Z2757,Z2757⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4043 u8 8),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1323,Z5131,Z1323,Z1323⟩,⟨Z2253,(R Z5834 u103 103),Z2253,Z2253⟩,⟨(R Z2995 u124 124),Z7288,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z340,Z4388,Z340,Z340⟩,⟨(R u93 Z1498 93),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2394 45),Z6152,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u96 Z3299 96),(R (R Z7652 u88 88) u104 104),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R (R Z4752 u8 8) u20 20),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R Z1813 u103 103),(R (R (R Z5409 u20 20) u60 60) u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2577 49),(R Z6482 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3566,(R Z7805 u104 104),Z3566,Z3566⟩⟩,⟨⟨(R u68 Z1025 68),(R Z4847 u8 8),(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z2035,(R (R Z5622 u60 60) u124 124),Z2035,Z2035⟩,⟨Z2782,Z6680,Z2782,Z2782⟩,Z3794⟩⟩,⟨⟨⟨(R u68 Z186 68),Z4168,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨Z1369,Z5174,Z1369,Z1369⟩,⟨(R u45 Z2299 45),Z5862,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3047 u124 124),Z7490,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u65 Z452 65),Z4495,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1534 93),Z5312,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u16 Z2453 16),Z6216,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3328,(R (R Z7689 u98 98) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R Z720 u80 80),(R Z4775 u8 8),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u68 Z1853 68),Z5448,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u113 Z2616 113),(R Z6544 u98 98),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3639⟩,⟨⟨Z1105,(R (R (R (R Z4880 u8 8) u60 60) u103 103) u124 124),Z1105,Z1105⟩,⟨Z2133,(R (R (R Z5684 u60 60) u103 103) u124 124),Z2133,Z2133⟩,⟨(R Z2836 u103 103),(R Z7001 u104 104),(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z3850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3884,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1170,(R (R Z5070 u60 60) u124 124),Z1170,Z1170⟩,⟨(R Z2188 u98 98),(R (R Z5787 u60 60) u124 124),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2868,Z7091,Z2868,Z2868⟩⟩,⟨⟨Z277,(R Z4256 u20 20),Z277,Z277⟩,⟨(R (R (R (R Z1438 u12 12) u20 20) u32 32) u60 60),(R Z5206 u20 20),(R (R (R (R Z1438 u12 12) u20 20) u32 32) u60 60),(R (R (R (R Z1438 u12 12) u20 20) u32 32) u60 60)⟩,⟨(R u109 Z2328 109),(R Z6064 u98 98),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3199,(R Z7531 u104 104),Z3199,Z3199⟩⟩,⟨⟨Z531,Z4607,Z531,Z531⟩,⟨(R u96 (R (R Z1653 u80 80) u88 88) 96),(R Z5353 u20 20),(R u96 (R (R Z1653 u80 80) u88 88) 96),(R u96 (R (R Z1653 u80 80) u88 88) 96)⟩,⟨(R u113 Z2509 113),Z6386,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3430,(R (R Z7745 u98 98) u104 104),Z3430,Z3430⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z4805 u8 8) u103 103),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1945,(R Z5524 u103 103),Z1945,Z1945⟩,⟨(R u113 Z2713 113),Z6588,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4019 u8 8) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u32 32),(R Z5107 u103 103),(R (R (R Z1226 u8 8) u20 20) u32 32),(R (R (R Z1226 u8 8) u20 20) u32 32)⟩,⟨Z2224,(R (R Z5814 u60 60) u124 124),Z2224,Z2224⟩,⟨Z2953,(R Z7205 u98 98),Z2953,Z2953⟩⟩,⟨⟨Z298,Z4336,Z298,Z298⟩,⟨(R u93 Z1486 93),Z5256,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2360 109),Z6114,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3259,Z7559,Z3259,Z3259⟩⟩,⟨⟨Z555,Z4671,Z555,Z555⟩,⟨Z1733,(R Z5389 u20 20),Z1733,Z1733⟩,⟨(R u49 Z2528 49),(R (R Z6456 u88 88) u98 98),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3503,Z7780,Z3503,Z3503⟩⟩,⟨⟨Z967,(R Z4825 u8 8),Z967,Z967⟩,⟨Z1987,Z5570,Z1987,Z1987⟩,⟨Z2770,Z6632,Z2770,Z2770⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4128 u20 20),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1344,(R (R Z5154 u60 60) u124 124),Z1344,Z1344⟩,⟨Z2269,Z5839,Z2269,Z2269⟩,⟨Z3011,(R Z7312 u104 104),Z3011,Z3011⟩⟩,⟨⟨(R Z349 u103 103),Z4399,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u29 Z1506 29),(R (R Z5295 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2398 45),Z6184,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u96 Z3306 96),(R (R Z7662 u88 88) u104 104),(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4758 u8 8),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1818,(R (R (R Z5415 u20 20) u60 60) u124 124),Z1818,Z1818⟩,⟨(R u49 Z2588 49),(R Z6496 u98 98),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3585,(R Z7810 u104 104),Z3585,Z3585⟩⟩,⟨⟨(R u68 Z1035 68),(R Z4863 u8 8),(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z2042,(R (R Z5635 u60 60) u124 124),Z2042,Z2042⟩,⟨Z2786,Z6684,Z2786,Z2786⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4187,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1380,Z5179,Z1380,Z1380⟩,⟨(R u45 Z2306 45),(R (R Z5869 u60 60) u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3105,(R Z7501 u88 88),Z3105,Z3105⟩⟩,⟨⟨(R Z481 u12 12),Z4555,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u29 Z1564 29),(R Z5320 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2467,(R Z6256 u98 98),Z2467,Z2467⟩,⟨Z3339,(R Z7708 u104 104),Z3339,Z3339⟩⟩,⟨⟨Z750,(R Z4782 u8 8),Z750,Z750⟩,⟨Z1871,(R Z5473 u103 103),Z1871,Z1871⟩,⟨(R (R Z2650 u20 20) u60 60),(R Z6552 u98 98),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,Z3645⟩,⟨⟨Z1111,(R (R (R Z4886 u8 8) u60 60) u124 124),Z1111,Z1111⟩,⟨Z2140,(R (R Z5695 u60 60) u124 124),Z2140,Z2140⟩,⟨Z2840,(R Z7013 u104 104),Z2840,Z2840⟩,Z3856⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z3983 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1190,(R Z5078 u20 20),Z1190,Z1190⟩,⟨Z2196,(R Z5795 u103 103),Z2196,Z2196⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7111 u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z285,(R Z4280 u20 20),Z285,Z285⟩,⟨(R u96 (R u76 Z1445 76) 96),(R (R Z5232 u60 60) u124 124),(R u96 (R u76 Z1445 76) 96),(R u96 (R u76 Z1445 76) 96)⟩,⟨(R u45 Z2332 45),(R Z6072 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3208,Z7536,Z3208,Z3208⟩⟩,⟨⟨(R Z537 u12 12),Z4618,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u96 (R (R Z1657 u80 80) u88 88) 96),(R (R Z5374 u20 20) u103 103),(R u96 (R (R Z1657 u80 80) u88 88) 96),(R u96 (R (R Z1657 u80 80) u88 88) 96)⟩,⟨(R u113 Z2513 113),Z6416,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3460,(R Z7754 u98 98),Z3460,Z3460⟩⟩,⟨⟨Z927,(R (R (R Z4810 u8 8) u60 60) u124 124),Z927,Z927⟩,⟨Z1949,(R Z5543 u103 103),Z1949,Z1949⟩,⟨Z2736,(R Z6602 u104 104),Z2736,Z2736⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4034 u8 8),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1281 93),Z5115,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2238,(R (R (R Z5820 u60 60) u103 103) u124 124),Z2238,Z2238⟩,⟨(R Z2970 u60 60),(R (R Z7249 u98 98) u104 104),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z321 u8 8),Z4352,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1490 93),(R Z5277 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2364 109),(R Z6131 u98 98),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3264,(R Z7608 u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R (R Z4699 u60 60) u124 124),(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨Z1765,(R (R Z5395 u20 20) u103 103),Z1765,Z1765⟩,⟨(R u113 Z2549 113),(R (R Z6464 u88 88) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3533,Z7785,Z3533,Z3533⟩⟩,⟨⟨Z983,(R (R (R Z4835 u8 8) u60 60) u124 124),Z983,Z983⟩,⟨Z1999,Z5576,Z1999,Z1999⟩,⟨Z2774,Z6656,Z2774,Z2774⟩,Z3758⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),Z4136,(R u76 (R u68 Z178 68) 76),(R u76 (R u68 Z178 68) 76)⟩,⟨Z1354,Z5161,Z1354,Z1354⟩,⟨(R u76 Z2275 76),Z5848,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3018,(R Z7341 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u68 Z380 68),Z4447,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u29 Z1510 29),(R (R Z5300 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2420 109),(R Z6194 u98 98),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3318,(R Z7669 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4765 u8 8) u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1823,Z5424,Z1823,Z1823⟩,⟨(R u113 Z2602 113),Z6524,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3595,Z7821,Z3595,Z3595⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4871 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z2053 u8 8),(R (R Z5650 u60 60) u124 124),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2797,Z6918,Z2797,Z2797⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4215,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1394,(R (R Z5184 u60 60) u124 124),Z1394,Z1394⟩,⟨(R u109 Z2315 109),(R Z5922 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7506 u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4559 u103 103),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1568 29),(R Z5326 u20 20),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2484 u80 80),Z6278,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3376,Z7723,Z3376,Z3376⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4786 u8 8) u20 20),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u45 Z1885 45),(R Z5482 u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z6560 u98 98),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,Z3652⟩,⟨⟨Z1131,(R Z4894 u8 8),Z1131,Z1131⟩,⟨Z2156,(R (R Z5706 u60 60) u124 124),Z2156,Z2156⟩,⟨Z2846,Z7032,Z2846,Z2846⟩,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25109 ok25109)
