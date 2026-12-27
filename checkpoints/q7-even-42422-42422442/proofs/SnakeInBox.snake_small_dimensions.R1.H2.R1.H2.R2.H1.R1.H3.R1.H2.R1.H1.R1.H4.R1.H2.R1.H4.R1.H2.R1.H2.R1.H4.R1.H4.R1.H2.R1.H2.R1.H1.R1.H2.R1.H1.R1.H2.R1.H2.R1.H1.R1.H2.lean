import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s36564 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260709) (lf 135249057988616) (lf 155653)) (node (lf 1466531) (lf 1335374) (lf 114362497499206) (lf 1466531)) (node (lf 17248559289) (lf 138549069316126) (lf 17248559289) (lf 17248559289)) (node (lf 1153045214564942032) (lf 131956428636256) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 110511187370117) (lf 3359055) (lf 82472901722126) (lf 110511187370117)) (node (lf 15906218125) (lf 9297942723055982067736) (lf 15906218125) (lf 15906218125)) (node (lf 1044949476249747652) (lf 783720898397323308) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 108807456308923179341512744) (lf 1130494775867523092) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14161436819) (lf 702645109250031640) (lf 1153056754470141972) (lf 14161436819)) (node (lf 9002857885867424759972) (lf 7895981168451274506268) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5436448841) (lf 9298167915131978907694) (lf 5436448841) (lf 5436448841)) (node (lf 1657386792662171728) (lf 140754334285892) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 31337759301653) (lf 1135014320024813612) (lf 1153035864956862502) (lf 31337759301653)) (node (lf 499739) (lf 7527046288075924013086) (lf 499739) (lf 499739)) (node (lf 1108007568553853078) (lf 8265096213702441074752) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1693418338862825528) (lf 6124958618387998687240) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 1597587) (lf 3522861) (lf 6789068428839538032652) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 15033172035) (lf 134154378182736) (lf 88859811120685952352403462)) (node (lf 117111747322053) (lf 918833285130780712) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990851) (lf 10402988040) (lf 1990851) (lf 1990851))) (node (node (lf 3020136461) (lf 3359067) (lf 9002839848374808018958) (lf 3020136461)) (node (lf 16040452239) (lf 109961363914776) (lf 16040452239) (lf 16040452239)) (node (lf 59928551661581) (lf 8855337969871575646252) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 747687706351681572) (lf 1941613) (lf 1941613))) (node (node (lf 117110136283283) (lf 864780749122306076) (lf 8781695096670051434518) (lf 117110136283283)) (node (lf 105015777091735) (lf 7896026204447548293148) (lf 105015777091735) (lf 105015777091735)) (node (lf 131956429430988) (lf 109963242962996) (lf 131956429430988) (lf 131956429430988)) (node (lf 141303419314385) (lf 1130533262801600592) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 101165338640520) (lf 1135006073083625524) (lf 9076680890955053170744) (lf 101165338640520)) (node (lf 1466539) (lf 6715425577628246376478) (lf 1466539) (lf 1466539)) (node (lf 1827027) (lf 8855392028460266979400) (lf 1827027) (lf 1827027)) (node (lf 139104664527037) (lf 82472499068936) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 11074117765) (lf 3522871) (lf 7674674273965792755724) (lf 11074117765)) (node (lf 57727112224777) (lf 8264843990133075312664) (lf 135255500439656) (lf 57727112224777)) (node (lf 98531217821732469624815622) (lf 1135012667535654952) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241445) (lf 1130511268005314572) (lf 15638241445) (lf 15638241445))) (node (node (lf 918828892453707908) (lf 3211625) (lf 9003056021156922195982) (lf 918828892453707908)) (node (lf 16308936883) (lf 138548666662936) (lf 16308936883) (lf 16308936883)) (node (lf 130306960629957) (lf 8855446056262632734764) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057823949) (lf 1130512369261789222) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7822230220957885309060) (lf 864780749256523806) (lf 7305793448880598712356) (lf 7822230220957885309060)) (node (lf 9076653868811560468630) (lf 9298077833243826683932) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12544200348022960848916) (lf 123157382692916) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8389566549) (lf 16509747227) (lf 8389566549) (lf 8389566549))) (node (node (lf 8117414155484147122316) (lf 1080969471201927232) (lf 17181376568) (lf 8117414155484147122316)) (node (lf 8389107741) (lf 7379562407478526738462) (lf 8389107741) (lf 8389107741)) (node (lf 8389369941) (lf 8265096220299510841420) (lf 8389369941) (lf 8389369941)) (node (lf 3187075) (lf 8560036922513145774088) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208302727) (lf 3227973) (lf 127552744914956) (lf 11208302727)) (node (lf 1417261) (lf 810731499300388888) (lf 1417261) (lf 1417261)) (node (lf 57729796874309) (lf 117653516173352) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 1130504671069667342) (lf 16577798375) (lf 16577798375))) (node (node (lf 5435940877) (lf 3424633) (lf 9002839851673342902292) (lf 5435940877)) (node (lf 93091568025198314593222676) (lf 783712100156768284) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 100948774286038799349235726) (lf 8265006131814288850990) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856929839) (lf 1044936279022436408) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 118209782161559) (lf 94568939094056) (lf 1153055656032239652) (lf 118209782161559)) (node (lf 3825639449) (lf 131951865233436) (lf 3825639449) (lf 3825639449)) (node (lf 1098999269653250196) (lf 116560447045686) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1135041811574325428) (lf 1108019657007087732) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 532511) (lf 112163272900684) (lf 9002902928456405270596) (lf 532511)) (node (lf 4228309023) (lf 1008893184392675358) (lf 4228309023) (lf 4228309023)) (node (lf 6510338135) (lf 15033172046) (lf 6510338135) (lf 6510338135)) (node (lf 3277079) (lf 8560172030501967134728) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1106053) (lf 3260711) (lf 9003056017858387312648) (lf 1106053)) (node (lf 88255274414891845003001860) (lf 1080980471888609364) (lf 129755660517446) (lf 88255274414891845003001860)) (node (lf 614467) (lf 918828887084204072) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 1130484879457419272) (lf 1892581) (lf 1892581))) (node (node (lf 900803497552822404) (lf 3539279) (lf 90169483231246) (lf 900803497552822404)) (node (lf 61026049777679) (lf 7527082313574408159256) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044949476249747592) (lf 7822230229749414133804) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 131957033582820) (lf 1130517865612050452) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 46731190542357) (lf 918823944382414872) (lf 8560117995003019984918) (lf 46731190542357)) (node (lf 9002857885867424645268) (lf 94568469331996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 62128917192777) (lf 7896026217641687826484) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419363565) (lf 1044943975603830854) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1677893641) (lf 11678277678) (lf 8707908129171172032550) (lf 1677893641)) (node (lf 352283) (lf 9297933719155262193694) (lf 352283) (lf 352283)) (node (lf 761931) (lf 9298167925027583557696) (lf 761931) (lf 761931)) (node (lf 1024123) (lf 8559928836122088685576) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4630585349) (lf 3506479) (lf 8707529812508821061644) (lf 4630585349)) (node (lf 1035927981531652258) (lf 16107044931) (lf 8781695128555888640080) (lf 1035927981531652258)) (node (lf 125908377247941) (lf 1135006070465789992) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315726437) (lf 1130534357481406472) (lf 7315726437) (lf 7315726437))) (node (node (lf 81000834017453136196747268) (lf 3490139) (lf 7674737325460087685134) (lf 81000834017453136196747268)) (node (lf 16174669997) (lf 9298077831044803428376) (lf 16174669997) (lf 16174669997)) (node (lf 100344827939109294114947084) (lf 7896125292435443646508) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930605) (lf 11007123492) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 99516071190661) (lf 85767142006812) (lf 7305658340891777351716) (lf 99516071190661)) (node (lf 135802102669463) (lf 7822284264148849655836) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430150867) (lf 9298077846437966217268) (lf 14430150867) (lf 14430150867)) (node (lf 9445818464107210014928) (lf 1130537660848177232) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1286299) (lf 12080144436) (lf 8560181064089500958776) (lf 1286299)) (node (lf 2056363) (lf 7822230222052832739358) (lf 2056363) (lf 2056363)) (node (lf 1728715) (lf 9298167929425630068808) (lf 1728715) (lf 1728715)) (node (lf 9335178535360133824700) (lf 6125057697579801018376) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13221798021) (lf 3473723) (lf 1153022669072302092) (lf 13221798021)) (node (lf 10920940896786378440712) (lf 711652306692849688) (lf 17181802604) (lf 10920940896786378440712)) (node (lf 1035945575462789314) (lf 954873077803057192) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443547845) (lf 16845471756) (lf 16443547845) (lf 16443547845))) (node (node (lf 5301985295) (lf 3342701) (lf 1153055654555844622) (lf 5301985295)) (node (lf 8929043885775664726162) (lf 6641539521041959993372) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898132676) (lf 131952938975276) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057627309) (lf 16845684774) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 47832447000599) (lf 918821190502998046) (lf 114360215797796) (lf 47832447000599)) (node (lf 31339772813337) (lf 1080949679992717340) (lf 31339772813337) (lf 31339772813337)) (node (lf 12544308438262509764628) (lf 8265006136212335362102) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 139104664576213) (lf 1130533264412213352) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 122606218043535) (lf 12885450816) (lf 9076843020541638803512) (lf 122606218043535)) (node (lf 16980123837) (lf 8265006123018195828766) (lf 16980123837) (lf 16980123837)) (node (lf 8389369885) (lf 117661435084876) (lf 8389369885) (lf 8389369885)) (node (lf 3449251) (lf 7231952413996934955016) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355835527) (lf 3227975) (lf 17181016076) (lf 13355835527)) (node (lf 11068532865973856059428) (lf 1008889885857480728) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 12101532530700077023300) (lf 1135023662652096552) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16040911047) (lf 1130517865209397262) (lf 16040911047) (lf 16040911047))) (node (node (lf 106505) (lf 3539321) (lf 108861583835156) (lf 106505)) (node (lf 99517816152213) (lf 900805692213231644) (lf 99517816152213) (lf 99517816152213)) (node (lf 1712209) (lf 7822338317239982850094) (lf 1712209) (lf 1712209)) (node (lf 132507192058031) (lf 140754334187576) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 100615985488007) (lf 116561319460904) (lf 8560118003799113007142) (lf 100615985488007)) (node (lf 106115288719541) (lf 810734797835272222) (lf 106115288719541) (lf 106115288719541)) (node (lf 12617996332616565440534) (lf 9298167919530025418806) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 135805995245751) (lf 5460866824533992112136) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 6509797401) (lf 1080976068271767619) (lf 1153035866970128452) (lf 6509797401)) (node (lf 12953575583) (lf 7896161313535881281566) (lf 12953575583) (lf 12953575583)) (node (lf 6375989279) (lf 117661971955796) (lf 6375989279) (lf 6375989279)) (node (lf 3473693) (lf 8560181037701221892104) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597573) (lf 3424553) (lf 1153055654153191432) (lf 1597573)) (node (lf 1026919682631049378) (lf 14228414548) (lf 17181491270) (lf 1026919682631049378)) (node (lf 1663171) (lf 1135001672419213352) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 747682759421771784) (lf 1876131) (lf 1876131))) (node (node (lf 9597722763) (lf 3424597) (lf 1153011674090078222) (lf 9597722763)) (node (lf 11142328850567594819598) (lf 7084369463003828371480) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13758980235) (lf 98967589650476) (lf 13758980235) (lf 13758980235)) (node (lf 131957033566408) (lf 140754333892628) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 83418980732527781374738436) (lf 1134990677303123992) (lf 114359276273686) (lf 83418980732527781374738436)) (node (lf 65424633159703) (lf 8264925057125391384604) (lf 65424633159703) (lf 65424633159703)) (node (lf 101553901350691461298487368) (lf 7527136372163099492404) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 17248952559) (lf 1130537660177088582) (lf 17248952559) (lf 17248952559))) (node (node (lf 84122774184073) (lf 864790095440904244) (lf 9003074048749571244070) (lf 84122774184073)) (node (lf 1548467) (lf 7527055295275178770462) (lf 1548467) (lf 1548467)) (node (lf 680011) (lf 918844280381472840) (lf 680011) (lf 680011)) (node (lf 2072701) (lf 9076437670186895654920) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2483200005) (lf 3424565) (lf 90169349013516) (lf 2483200005)) (node (lf 31338833174565) (lf 5829873772398985314328) (lf 9003074071839315427408) (lf 31338833174565)) (node (lf 8412634141899923931268) (lf 918834384642424872) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693637) (lf 1130481581190922252) (lf 7315693637) (lf 7315693637))) (node (node (lf 95118293049477) (lf 3440993) (lf 9076734911060837531662) (lf 95118293049477)) (node (lf 16107552940) (lf 1080947480969461784) (lf 16107552940) (lf 16107552940)) (node (lf 114912724082829) (lf 963864884029276204) (lf 114912724082829) (lf 114912724082829)) (node (lf 110016824868412175078228012) (lf 1130533259848810532) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 117108525670533) (lf 1135014318951071772) (lf 9002758795676143108132) (lf 117108525670533)) (node (lf 105015642742935) (lf 105563585773596) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430134419) (lf 8265096207105371308084) (lf 14430134419) (lf 14430134419)) (node (lf 16443662515) (lf 15570108443) (lf 16443662515) (lf 16443662515))) (node (node (lf 1286173) (lf 12214362166) (lf 8781587028970692018232) (lf 1286173)) (node (lf 4362575917) (lf 98966650126366) (lf 4362575917) (lf 4362575917)) (node (lf 1663131) (lf 138551887888456) (lf 1663131) (lf 1663131)) (node (lf 141303419248833) (lf 8560027915313891016712) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 2617319431) (lf 3375425) (lf 108861046964236) (lf 2617319431)) (node (lf 7181033515) (lf 7084261376612771282968) (lf 17181884534) (lf 7181033515)) (node (lf 1035945575395639430) (lf 13422362664) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892455) (lf 1130534357749841932) (lf 1892455) (lf 1892455))) (node (node (lf 783713206178758790) (lf 3441009) (lf 6125057704176870785044) (lf 783713206178758790)) (node (lf 64324987412501) (lf 711654508266242076) (lf 64324987412501) (lf 64324987412501)) (node (lf 8707854107422429315212) (lf 98967723868206) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127393965) (lf 1071947981182058534) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 87421443301523) (lf 954870333990141982) (lf 135250937036836) (lf 87421443301523)) (node (lf 4362543159) (lf 116558702215196) (lf 4362543159) (lf 4362543159)) (node (lf 134705007206597) (lf 109963377180726) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664461493) (lf 140754334580840) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 999903581552459918) (lf 109964249645128) (lf 9003083065844430651448) (lf 999903581552459918)) (node (lf 12684992669) (lf 8265042151815214858270) (lf 12684992669) (lf 12684992669)) (node (lf 15101304989) (lf 131955086458956) (lf 15101304989) (lf 15101304989)) (node (lf 3383707) (lf 8560117987306438590472) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7305658333200028598407) (lf 3408201) (lf 9076842996352382992396) (lf 7305658333200028598407)) (node (lf 11611234469) (lf 6641602569237720039448) (lf 11611234469) (lf 11611234469)) (node (lf 110514274869385) (lf 14362001448) (lf 110514274869385) (lf 110514274869385)) (node (lf 15503777959) (lf 1130531059349127182) (lf 15503777959) (lf 15503777959))) (node (node (lf 1225023080049508360) (lf 3391869) (lf 9076734914359372414996) (lf 1225023080049508360)) (node (lf 103916265447573) (lf 1008892084880736284) (lf 103916265447573) (lf 103916265447573)) (node (lf 53331750412361) (lf 963865983540903982) (lf 53331750412361) (lf 53331750412361)) (node (lf 131957436268718) (lf 13154607172) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 6715326495144419672198) (lf 864785697394393132) (lf 9076626837863919976486) (lf 6715326495144419672198)) (node (lf 864792845495992472) (lf 86866653413406) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 135804116164759) (lf 8265042170506912530496) (lf 135804116164759) (lf 135804116164759)) (node (lf 135805928128694) (lf 7231754255613330292744) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 532505) (lf 13690830915) (lf 135253084520516) (lf 532505)) (node (lf 1581121) (lf 116558836432926) (lf 1581121) (lf 1581121)) (node (lf 123160269340830) (lf 9298239993616737894484) (lf 123160269340830) (lf 123160269340830)) (node (lf 3408159) (lf 8707800026287440527368) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597575) (lf 3391789) (lf 6789041407241773760524) (lf 1597575)) (node (lf 1368103) (lf 14362001475) (lf 1153056757825585222) (lf 1368103)) (node (lf 97926681115943860034904130) (lf 95662746484776) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892515) (lf 1130511267736879112) (lf 1892515) (lf 1892515))) (node (node (lf 13624270987) (lf 3408215) (lf 9002758783581515202574) (lf 13624270987)) (node (lf 11745419407) (lf 864774696573861912) (lf 11745419407) (lf 11745419407)) (node (lf 59928551710789) (lf 7379562415175108132908) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726059) (lf 10403102742) (lf 15906726059) (lf 15906726059))) (node (node (lf 99516071190675) (lf 734173611149213724) (lf 130851950936086) (lf 99516071190675)) (node (lf 101717107957927) (lf 8855247889082935050268) (lf 101717107957927) (lf 101717107957927)) (node (lf 132506252353737) (lf 9298023803242437673012) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175177961) (lf 13959913552) (lf 16175177961) (lf 16175177961))) (node (node (lf 828746454143238280) (lf 954862087988478004) (lf 1153056755678101542) (lf 828746454143238280)) (node (lf 1564851) (lf 8264925058224903012382) (lf 1564851) (lf 1564851)) (node (lf 1810643) (lf 1008916274136858696) (lf 1810643) (lf 1810643)) (node (lf 14020088513050138345532) (lf 8707529810309797806088) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 10000343173) (lf 3359031) (lf 7674593209172499939340) (lf 10000343173)) (node (lf 57728185999399) (lf 6715317487938654404632) (lf 1153056758496673872) (lf 57728185999399)) (node (lf 47834058006599) (lf 12214255656) (lf 47834058006599) (lf 47834058006599)) (node (lf 6778560549) (lf 747674506507804684) (lf 6778560549) (lf 6778560549))) (node (node (lf 774704907278172292) (lf 3162467) (lf 135249460641806) (lf 774704907278172292)) (node (lf 1466419) (lf 8855446045267516456984) (lf 1466419) (lf 1466419)) (node (lf 130306155323589) (lf 116559775957036) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639757) (lf 828753601303609382) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7822122132367603810436) (lf 774708756708950046) (lf 8707691955289546227748) (lf 7822122132367603810436)) (node (lf 9076653869361651925158) (lf 7822338307344378200092) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 46734814781461) (lf 8855401024664405458996) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224480056519836713138) (lf 15838961772) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 846763051944411276) (lf 105564055650368) (lf 129754720993336) (lf 846763051944411276)) (node (lf 4094074909) (lf 8264961087021922041886) (lf 4094074909) (lf 4094074909)) (node (lf 6510321741) (lf 1080976068271784012) (lf 6510321741) (lf 6510321741)) (node (lf 1157563658807279808) (lf 6789149491433807593480) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 2617434119) (lf 3522881) (lf 8707800028486463782924) (lf 2617434119)) (node (lf 11745452171) (lf 8264852997332330070040) (lf 1153055660864077932) (lf 11745452171)) (node (lf 40136939708425) (lf 1008918473160097832) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927751) (lf 738675560569667598) (lf 7449927751) (lf 7449927751))) (node (node (lf 95668115988614) (lf 3539313) (lf 7674674278363839266836) (lf 95668115988614)) (node (lf 64324987297813) (lf 8855148809891132719132) (lf 64324987297813) (lf 64324987297813)) (node (lf 61028331806735) (lf 100067235512366) (lf 61028331806735) (lf 61028331806735)) (node (lf 9298240007368015970476) (lf 1130511270958104632) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 100615985504407) (lf 1135014319085289502) (lf 9003056033251550101540) (lf 100615985504407)) (node (lf 35737953542169) (lf 8855446047466539712540) (lf 35737953542169) (lf 35737953542169)) (node (lf 990909030104334484) (lf 963870381587415094) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1135041812513980596) (lf 1108016360619688046) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 6509813789) (lf 1135017070347386952) (lf 1153056756886061112) (lf 6509813789)) (node (lf 4362592311) (lf 8855355976573503766558) (lf 4362592311) (lf 4362592311)) (node (lf 16980353229) (lf 1080981565829988430) (lf 16980353229) (lf 16980353229)) (node (lf 3408145) (lf 1153022668803866632) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4899282953) (lf 3391821) (lf 9076870017950147264524) (lf 4899282953)) (node (lf 12684992677) (lf 8264916047727113371672) (lf 12684992677) (lf 12684992677)) (node (lf 128107132035269) (lf 1135039055815114792) (lf 128107132035269) (lf 128107132035269)) (node (lf 7584161865) (lf 1130534357884059662) (lf 7584161865) (lf 7584161865))) (node (node (lf 12013707411) (lf 3506557) (lf 135249863294996) (lf 12013707411)) (node (lf 103915996881045) (lf 6420241642551826022428) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510223439) (lf 11677581358) (lf 6510223439) (lf 6510223439)) (node (lf 62129856946281) (lf 1130533261996294212) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7896026205551489900678) (lf 107213927071788) (lf 8560172046994641551398) (lf 7896026205551489900678)) (node (lf 105565532897432) (lf 1134993975837786142) (lf 105565532897432) (lf 105565532897432)) (node (lf 1108007568553951430) (lf 112163071557696) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986913385) (lf 8707493781512778776584) (lf 7986913385) (lf 7986913385))) (node (node (lf 319523) (lf 131948912164931) (lf 9076843027138708570180) (lf 319523)) (node (lf 17248559295) (lf 9298167906335885885470) (lf 17248559295) (lf 17248559295)) (node (lf 141302345474257) (lf 123159664394326) (lf 141302345474257) (lf 141302345474257)) (node (lf 3522847) (lf 127552476479496) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 155655) (lf 3309861) (lf 17180983304) (lf 155655)) (node (lf 1351717) (lf 639043) (lf 8560226107782356140102) (lf 1351717)) (node (lf 1153027620231151800) (lf 810742494416699432) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589668560) (lf 138553498501216) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 83572078723204) (lf 3408207) (lf 1153003977508569102) (lf 83572078723204)) (node (lf 130303739076749) (lf 95667712540696) (lf 130303739076749) (lf 130303739076749)) (node (lf 936859236700815496) (lf 7084360466799689891884) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132506789404873) (lf 1130504671472320532) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7748434236364146507923) (lf 734173610880778264) (lf 6789140491931134230550) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 8264916049926136627228) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 62128917192781) (lf 123156980039726) (lf 62128917192781) (lf 62128917192781)) (node (lf 1657386792662138960) (lf 1130517868967493702) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1677910025) (lf 11544059948) (lf 127554489745446) (lf 1677910025)) (node (lf 516147) (lf 7895981169550786134046) (lf 516147) (lf 516147)) (node (lf 9076798001593970114710) (lf 9298113881832055013440) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 206716105818168) (lf 6789041405042750504968) (lf 206716105818168) (lf 206716105818168)))) (node (node (node (lf 7158066364012550996100) (lf 3359023) (lf 7305577262904345001996) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 15033983072) (lf 135253889826896) (lf 100617059360903)) (node (lf 125907840344261) (lf 98961281417256) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990819) (lf 16845438984) (lf 1990819) (lf 1990819))) (node (node (lf 5167620109) (lf 3391835) (lf 9076626824669780443150) (lf 5167620109)) (node (lf 96218744414351) (lf 918817892102406168) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114947140) (lf 109962706092076) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792478765) (lf 1130494776941264932) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 86321931657349) (lf 878307490923020316) (lf 1153056754604359702) (lf 86321931657349)) (node (lf 135802505339063) (lf 8264961085922410414108) (lf 135802505339063) (lf 135802505339063)) (node (lf 131956429430984) (lf 918833285265195060) (lf 131956429430984) (lf 131956429430984)) (node (lf 17248952553) (lf 1071971067906097179) (lf 17248952553) (lf 17248952553))) (node (node (lf 101165338624136) (lf 1135006070465912884) (lf 1153029269094957112) (lf 101165338624136)) (node (lf 1466523) (lf 7084360459103108497438) (lf 1466523) (lf 1466523)) (node (lf 1827019) (lf 116561655005256) (lf 1827019) (lf 1827019)) (node (lf 9445872513900345131196) (lf 8559964864919107715080) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13221601413) (lf 3359035) (lf 101164465455116) (lf 13221601413)) (node (lf 57728185999369) (lf 8855139800492854706200) (lf 17181769832) (lf 57728185999369)) (node (lf 127008023060679) (lf 12885426216) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443613413) (lf 1130512367516958732) (lf 16443613413) (lf 16443613413))) (node (node (lf 1171471) (lf 3309929) (lf 9003074035555431710734) (lf 1171471)) (node (lf 12282388627) (lf 711654505716105244) (lf 12282388627) (lf 12282388627)) (node (lf 121509793800333) (lf 9298167914032467279916) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057823917) (lf 936839992360697894) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1237015) (lf 864777994370547742) (lf 107763145932836) (lf 1237015)) (node (lf 1515577) (lf 112160655638556) (lf 1515577) (lf 1515577)) (node (lf 12544308438262509879316) (lf 9298239976024551850036) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389566517) (lf 16509788278) (lf 8389566517) (lf 8389566517))) (node (node (lf 1302559) (lf 1080971125838446656) (lf 8707908139066776682552) (lf 1302559)) (node (lf 12953559221) (lf 7527136360068471586846) (lf 12953559221) (lf 12953559221)) (node (lf 6241820701) (lf 8855392030659290234956) (lf 6241820701) (lf 6241820701)) (node (lf 3195139) (lf 8707610875103090622472) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355786375) (lf 3293509) (lf 129751768203276) (lf 13355786375)) (node (lf 59926403964965) (lf 819738698689347608) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535120437257) (lf 639016) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 882783600545136654) (lf 15638257863) (lf 15638257863))) (node (node (lf 122889) (lf 3449251) (lf 9076626827968315326484) (lf 122889)) (node (lf 101716973740197) (lf 810733698323644444) (lf 101716973740197) (lf 101716973740197)) (node (lf 100949364581849158054887438) (lf 105564793733166) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 62129856897071) (lf 1130531062167699512) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 100615985488019) (lf 109964249595944) (lf 1153056755543883812) (lf 100615985488019)) (node (lf 4362543145) (lf 138548935098396) (lf 4362543145) (lf 4362543145)) (node (lf 1761367) (lf 8265105215404137693238) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 1130538762775740532) (lf 2023543) (lf 2023543))) (node (node (lf 794655) (lf 954875276826345507) (lf 1153030369411907652) (lf 794655)) (node (lf 4228243487) (lf 1080950779504345118) (lf 4228243487) (lf 4228243487)) (node (lf 6510338127) (lf 16107044942) (lf 6510338127) (lf 6510338127)) (node (lf 3375389) (lf 1153029265873731592) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 1153049057083326472) (lf 1138821)) (node (lf 88255274414894044026257412) (lf 1135023665269669972) (lf 130855172161606) (lf 88255274414894044026257412)) (node (lf 680003) (lf 963864884028997672) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 738675560167014408) (lf 1925349) (lf 1925349))) (node (node (lf 109961364447366) (lf 3244369) (lf 8560027918612425900046) (lf 109961364447366)) (node (lf 11142112669538808283150) (lf 810731501045317656) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1044949476249731208) (lf 8264952087519248678956) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1080992019110461640) (lf 16845537300) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 46732801155093) (lf 918817891968114712) (lf 1153022669743390742) (lf 46732801155093)) (node (lf 1499191) (lf 6715398554930970476572) (lf 1499191) (lf 1499191)) (node (lf 6510223433) (lf 8264961099116549947444) (lf 6510223433) (lf 6510223433)) (node (lf 16175194349) (lf 1130531063107223622) (lf 16175194349) (lf 16175194349))) (node (node (lf 3825410069) (lf 11677491246) (lf 8781695105466144456742) (lf 3825410069)) (node (lf 1007659) (lf 94568603549726) (lf 1007659) (lf 1007659)) (node (lf 761883) (lf 123158187999296) (lf 761883) (lf 761883)) (node (lf 2072827) (lf 8707502788712033533960) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1409392645) (lf 3522863) (lf 82472767504396) (lf 1409392645)) (node (lf 1035923583015338118) (lf 16912769148) (lf 9003056057440805912656) (lf 1035923583015338118)) (node (lf 117111747289221) (lf 12080021544) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258181) (lf 1130537656016338952) (lf 7047258181) (lf 7047258181))) (node (node (lf 95118293049483) (lf 3318163) (lf 108861181181966) (lf 95118293049483)) (node (lf 16174817455) (lf 112160387203096) (lf 16174817455) (lf 16174817455)) (node (lf 100344827939107644646129676) (lf 8265060173910305767468) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129722466349) (lf 16845668388) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117108257235077) (lf 963856087936163868) (lf 91270471270436) (lf 117108257235077)) (node (lf 100617327796375) (lf 8265006121918684200988) (lf 100617327796375) (lf 100617327796375)) (node (lf 16309199059) (lf 112162266251316) (lf 16309199059) (lf 16309199059)) (node (lf 7986913395) (lf 1130538760359821392) (lf 7986913395) (lf 7986913395))) (node (node (lf 1302683) (lf 1080971125167358006) (lf 1153030368606601272) (lf 1302683)) (node (lf 2056347) (lf 7896017198347805163550) (lf 2056347) (lf 2056347)) (node (lf 2056403) (lf 123158724870216) (lf 2056403) (lf 2056403)) (node (lf 141304224686305) (lf 6789140484234552836104) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 7231862348606289805445) (lf 3506491) (lf 7674728317161321299980) (lf 7231862348606289805445)) (node (lf 10920940896786378424328) (lf 6346391613663047041048) (lf 135255903092846) (lf 10920940896786378424328)) (node (lf 963880284776317062) (lf 1008916274136809512) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443547813) (lf 1044920335097200652) (lf 16443547813) (lf 16443547813))) (node (node (lf 43433863667727) (lf 3285391) (lf 1153056754067488782) (lf 43433863667727)) (node (lf 1482805) (lf 7084261378811794538524) (lf 1482805) (lf 1482805)) (node (lf 8117504253868195217548) (lf 138550008840236) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127590605) (lf 1044926383417786406) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 47832447049751) (lf 918841536971112478) (lf 127554355527716) (lf 47832447049751)) (node (lf 3825655861) (lf 10469621788) (lf 3825655861) (lf 3825655861)) (node (lf 134704470319301) (lf 9298023804341949300790) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664576181) (lf 1130534363923857512) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 855771350710796430) (lf 13087801408) (lf 1153049060304551992) (lf 855771350710796430)) (node (lf 12685058221) (lf 8855301933377975222302) (lf 12685058221) (lf 12685058221)) (node (lf 15101305045) (lf 8855446073854818779212) (lf 15101305045) (lf 15101305045)) (node (lf 3482023) (lf 7305739390291907379208) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208417415) (lf 3293511) (lf 8707908114877520871436) (lf 11208417415)) (node (lf 11068532857727317475340) (lf 1080947480969150488) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12101424440460528091144) (lf 14227767336) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16040911015) (lf 10403037198) (lf 16040911015) (lf 16040911015))) (node (node (lf 5435924489) (lf 3187075) (lf 114359142055956) (lf 5435924489)) (node (lf 134702322573477) (lf 918820090991149084) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750412365) (lf 8265060175009817395246) (lf 53331750412365) (lf 53331750412365)) (node (lf 131957436268774) (lf 891820488761327684) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 118208171532423) (lf 131954482479144) (lf 8707691956389057855526) (lf 118208171532423)) (node (lf 101717107974297) (lf 819741997224230942) (lf 101717107974297) (lf 101717107974297)) (node (lf 12618104422856248672278) (lf 123157516910646) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 135805189939383) (lf 6051162634893771505672) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 532509) (lf 1080976073842098252) (lf 127556503011396) (lf 532509)) (node (lf 12819292335) (lf 8265096195010743402526) (lf 12819292335) (lf 12819292335)) (node (lf 15101321431) (lf 8855446078252865290324) (lf 15101321431) (lf 15101321431)) (node (lf 3490077) (lf 1153030365385375752) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138823) (lf 3457321) (lf 1153056753664835592) (lf 1138823)) (node (lf 1026915284114751620) (lf 14227767363) (lf 9003056051943247773766) (lf 1026915284114751620)) (node (lf 1728707) (lf 11543085096) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 1130494775062216712) (lf 1925351) (lf 1925351))) (node (node (lf 11476770955) (lf 3490133) (lf 6789149494732342476814) (lf 11476770955)) (node (lf 11745452199) (lf 8264961083723387158552) (lf 11745452199) (lf 11745452199)) (node (lf 15772246155) (lf 7527091331768779194412) (lf 15772246155) (lf 15772246155)) (node (lf 7449976939) (lf 828747553654112278) (lf 7449976939) (lf 7449976939))) (node (node (lf 83418980840616371656237074) (lf 10939990040) (lf 8560226081394077073430) (lf 83418980840616371656237074)) (node (lf 93694038668630720082395158) (lf 95667980976156) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709085556937) (lf 864790089736650804) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194321) (lf 1130538759688732742) (lf 16175194321) (lf 16175194321))) (node (node (lf 101715094462613) (lf 864790088998453300) (lf 1153051258119880742) (lf 101715094462613)) (node (lf 1548459) (lf 783713201815928862) (lf 1548459) (lf 1548459)) (node (lf 614427) (lf 8265060189303468556360) (lf 614427) (lf 614427)) (node (lf 14020088513050675347548) (lf 1152999579059339272) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 4630683653) (lf 3473717) (lf 9002749775282748817420) (lf 4630683653)) (node (lf 22542605918217) (lf 702645107438092312) (lf 1153051260938453072) (lf 22542605918217)) (node (lf 8412670170696942895236) (lf 1008906378532012072) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693605) (lf 1130484879725854732) (lf 7315693605) (lf 7315693605))) (node (node (lf 112710479093893) (lf 3473761) (lf 127552879132686) (lf 112710479093893)) (node (lf 131954281660588) (lf 10201186328) (lf 131954281660588) (lf 131954281660588)) (node (lf 130305886871749) (lf 1008900880974069804) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091627) (lf 1098968476816801819) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 117110136348821) (lf 10940022812) (lf 1153012775078117412) (lf 117110136348821)) (node (lf 135802505322663) (lf 8265042150715703230492) (lf 135802505322663) (lf 135802505322663)) (node (lf 16309182611) (lf 9298113875234985246772) (lf 16309182611) (lf 16309182611)) (node (lf 16577880275) (lf 15570526312) (lf 16577880275) (lf 16577880275))) (node (node (lf 1946329101) (lf 13087719478) (lf 9002947957855609290808) (lf 1946329101)) (node (lf 4362575901) (lf 7084369466302363254814) (lf 4362575901) (lf 4362575901)) (node (lf 9224371956932425629850) (lf 954875276826361932) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304157569248) (lf 8707601867903835865096) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 4764803079) (lf 3408193) (lf 8707754992490189996044) (lf 4764803079)) (node (lf 11745468587) (lf 711652309242986520) (lf 9003074085033454960744) (lf 11745468587)) (node (lf 1646665) (lf 112155421147176) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 1130537656284774412) (lf 7449944167) (lf 7449944167))) (node (node (lf 86871016292486) (lf 3457393) (lf 90169885884436) (lf 86871016292486)) (node (lf 31339638464533) (lf 7822131141761518780444) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854109071898083468) (lf 7527091332868290822190) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298240007368016167116) (lf 1130537658029604902) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 100615582834835) (lf 1080971123556745246) (lf 17181212708) (lf 100615582834835)) (node (lf 31339772715033) (lf 8265105201110486532124) (lf 31339772715033) (lf 31339772715033)) (node (lf 121510330671253) (lf 918834384776822838) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664330421) (lf 1130537662727225452) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8191210140077751713934) (lf 954873085252239432) (lf 9076870042139403075640) (lf 8191210140077751713934)) (node (lf 16980091053) (lf 109961766567966) (lf 16980091053) (lf 16980091053)) (node (lf 14832804045) (lf 138552156323916) (lf 14832804045) (lf 14832804045)) (node (lf 3211529) (lf 8707691939896383438856) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122313) (lf 3424585) (lf 1153049057351761932) (lf 1122313)) (node (lf 11611234445) (lf 7084324427007554584600) (lf 11611234445) (lf 11611234445)) (node (lf 128107132035271) (lf 1080987063388209192) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076870068535266164902) (lf 1130533258372415502) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1204243) (lf 3416479) (lf 127553281785876) (lf 1204243)) (node (lf 101716973625493) (lf 1080949679992406044) (lf 101716973625493) (lf 101716973625493)) (node (lf 62127843434569) (lf 1008901980485697582) (lf 62127843434569) (lf 62127843434569)) (node (lf 131957436235950) (lf 16845930564) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 7895918115861830975622) (lf 864785690951942188) (lf 1153022670817132582) (lf 7895918115861830975622)) (node (lf 105565532897460) (lf 963857187447570462) (lf 105565532897460) (lf 105565532897460)) (node (lf 135804653068487) (lf 109964048269376) (lf 135804653068487) (lf 135804653068487)) (node (lf 1112522164304265398) (lf 7305541231908302716936) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 794649) (lf 13691805772) (lf 17181474884) (lf 794649)) (node (lf 1441187619047702584) (lf 8855401012569777553438) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843297) (lf 131955623329876) (lf 1843297) (lf 1843297)) (node (lf 3440927) (lf 8781587002582412951560) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204363) (lf 3440941) (lf 8707502790911056789516) (lf 1204363)) (node (lf 30239724216359) (lf 14362894422) (lf 127557308317776) (lf 30239724216359)) (node (lf 97926090784102505085681668) (lf 11677319208) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990891) (lf 891797947497889800) (lf 1990891) (lf 1990891))) (node (node (lf 13624500363) (lf 3424599) (lf 1153012773601722382) (lf 13624500363)) (node (lf 16040452263) (lf 8265006119719660945432) (lf 16040452263) (lf 16040452263)) (node (lf 59928820162629) (lf 8265006130714777223212) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 16845553686) (lf 16040943819) (lf 16040943819))) (node (node (lf 117108257235091) (lf 878288799225069596) (lf 135249997512726) (lf 117108257235091)) (node (lf 101717107957911) (lf 9297969746852769595420) (lf 101717107957911) (lf 101717107957911)) (node (lf 1080987069898653896) (lf 105565196386356) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 141303419347153) (lf 16846028880) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 84122707067016) (lf 954870335466537012) (lf 7305793459875714990136) (lf 84122707067016)) (node (lf 1564843) (lf 8855220868584682405918) (lf 1564843) (lf 1564843)) (node (lf 1810635) (lf 1080973869248528456) (lf 1810635) (lf 1810635)) (node (lf 114852565098911132447113276) (lf 9002677715489687502856) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11074084997) (lf 3408183) (lf 8560036924712169029644) (lf 11074084997)) (node (lf 57727112241161) (lf 7084252369413516525592) (lf 129757942218856) (lf 57727112241161)) (node (lf 56630687899719) (lf 954868679756480552) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906709733) (lf 1130494775330652172) (lf 15906709733) (lf 15906709733))) (node (node (lf 918820095354028164) (lf 3195235) (lf 17181032462) (lf 918820095354028164)) (node (lf 3691421747) (lf 9298167903037351002136) (lf 3691421747) (lf 3691421747)) (node (lf 114912724033677) (lf 8265105209906579554348) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127639725) (lf 1130504672680280102) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7822230220957885309074) (lf 774706001822973982) (lf 8781478931584518651940) (lf 7822230220957885309074)) (node (lf 9076653869361651925142) (lf 7896125283639350624284) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51132995510293) (lf 117659824472116) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007157) (lf 16846258284) (lf 2007157) (lf 2007157))) (node (node (lf 990878240020267148) (lf 954868685058244672) (lf 130854232637496) (lf 990878240020267148)) (node (lf 8389107765) (lf 8855256897381701435422) (lf 8389107765) (lf 8389107765)) (node (lf 8389402717) (lf 1135019264605536332) (lf 8389402717) (lf 8389402717)) (node (lf 141303352131776) (lf 7305658325498614562824) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 4765048839) (lf 3547567) (lf 9002947933666353479692) (lf 4765048839)) (node (lf 15772016811) (lf 8855148807692109463576) (lf 1153056760912593012) (lf 15772016811)) (node (lf 57729796874311) (lf 1080976068271767592) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986798631) (lf 747682759824424974) (lf 7986798631) (lf 7986798631))) (node (node (lf 783713206178758790) (lf 3252619) (lf 101165002326036) (lf 783713206178758790)) (node (lf 93089501971846011145191444) (lf 9297870667660967264284) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 43435743043599) (lf 7527136368864564609070) (lf 43435743043599) (lf 43435743043599)) (node (lf 9298226494919463764140) (lf 1130512370469748792) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118208171548823) (lf 10940039198) (lf 9076843009546522525732) (lf 118208171548823)) (node (lf 4362543157) (lf 9298167905236374257692) (lf 4362543157) (lf 4362543157)) (node (lf 1098999269653364884) (lf 1008906378532208694) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1135041812513849524) (lf 1108016358472204398) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 253977) (lf 13422362691) (lf 7674737355146901635140) (lf 253977)) (node (lf 4362592303) (lf 9298077834343338311710) (lf 4362592303) (lf 4362592303)) (node (lf 14832738461) (lf 14362001486) (lf 14832738461) (lf 14832738461)) (node (lf 3457297) (lf 7305793433487435923464) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40134926082057) (lf 3440973) (lf 1153055654421626892) (lf 40134926082057)) (node (lf 11611185293) (lf 8855211858086892765208) (lf 11611185293) (lf 11611185293)) (node (lf 114912455598217) (lf 16107044904) (lf 114912455598217) (lf 114912455598217)) (node (lf 7584161833) (lf 140747018821646) (lf 7584161833) (lf 7584161833))) (node (node (lf 14161191059) (lf 3539325) (lf 17181081620) (lf 14161191059)) (node (lf 134702859460757) (lf 6641602571436743295004) (lf 134702859460757) (lf 134702859460757)) (node (lf 7583965263) (lf 8265096203806836424750) (lf 7583965263) (lf 7583965263)) (node (lf 62129856946257) (lf 1130534361507938372) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7896026205551422750854) (lf 1008900880973979692) (lf 108862791794726) (lf 7896026205551422750854)) (node (lf 105565532881048) (lf 10603528222) (lf 105565532881048) (lf 105565532881048)) (node (lf 999917328870719638) (lf 1008911876090347584) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986913337) (lf 8781280757807751200776) (lf 7986913337) (lf 7986913337))) (node (node (lf 1351843) (lf 131954482479182) (lf 1153049061109858372) (lf 1351843)) (node (lf 12953559225) (lf 123155906297886) (lf 12953559225) (lf 12953559225)) (node (lf 1153045214564942032) (lf 131955757547606) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178789) (lf 129751499767816) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 155659) (lf 3162407) (lf 8707908112678497615880) (lf 155659)) (node (lf 29140078370853) (lf 1597518) (lf 1153035867104346182) (lf 29140078370853)) (node (lf 565315) (lf 864785690750451752) (lf 565315) (lf 565315)) (node (lf 140752589652176) (lf 138554572243056) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 900803497552822404) (lf 3457359) (lf 6125057700878335901710) (lf 900803497552822404)) (node (lf 8707709974640019669132) (lf 6715425574329711493144) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560226109437932765320) (lf 7379508371979579588652) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789388489) (lf 1130511268542185492) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1220629) (lf 810737553325326360) (lf 90170020102166) (lf 1220629)) (node (lf 9002839869819446395028) (lf 8855211860285916020764) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510223437) (lf 138550143057966) (lf 6510223437) (lf 6510223437)) (node (lf 1657386792527921232) (lf 13288824902) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 3825410071) (lf 11543273516) (lf 135251071254566) (lf 3825410071)) (node (lf 516139) (lf 8264916051025648255006) (lf 516139) (lf 516139)) (node (lf 778333) (lf 116561118134336) (lf 778333) (lf 778333)) (node (lf 206716105719864) (lf 7674485120582419595272) (lf 206716105719864) (lf 206716105719864)))) (node (node (node (lf 1409359877) (lf 3408175) (lf 7674512144379207122956) (lf 1409359877)) (node (lf 127005875364007) (lf 1135039060579942512) (lf 17181573200) (lf 127005875364007)) (node (lf 112713432342661) (lf 954862082686615592) (lf 112713432342661) (lf 112713432342661)) (node (lf 8929278100447367282850) (lf 1044920334828765192) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5167751181) (lf 3440987) (lf 1153022669206519822) (lf 5167751181)) (node (lf 8781505959233624260750) (lf 7822338305145354944536) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344237589254090412032012) (lf 918828887218683948) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129722662957) (lf 828752501791981604) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 99516339658901) (lf 900827138327379996) (lf 6789149506826970382372) (lf 99516339658901)) (node (lf 101717107859607) (lf 100066027552796) (lf 101717107859607) (lf 101717107859607)) (node (lf 1080987069898653896) (lf 8265060178308352278580) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16175145169) (lf 1071971068778758224) (lf 16175145169) (lf 16175145169))) (node (node (lf 237595) (lf 1135014320561684532) (lf 7674737348549831868472) (lf 237595)) (node (lf 2056371) (lf 7527082316872943042590) (lf 2056371) (lf 2056371)) (node (lf 2056415) (lf 117661166649416) (lf 2056415) (lf 2056415)) (node (lf 9445872513900345000124) (lf 8707538817509052563464) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11074183301) (lf 3391803) (lf 8560117989505461846028) (lf 11074183301)) (node (lf 10920724715757726105608) (lf 9297861658262689251352) (lf 134156257230956) (lf 10920724715757726105608)) (node (lf 118210990497927) (lf 918844280247222312) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906676933) (lf 1130517865075179532) (lf 15906676933) (lf 15906676933))) (node (node (lf 3154370575) (lf 3244397) (lf 9003083042754686468110) (lf 3154370575)) (node (lf 16308953267) (lf 6346391615862070296604) (lf 16308953267) (lf 16308953267)) (node (lf 130305886822541) (lf 123156845821996) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091597) (lf 1130517866820010022) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 30238650343447) (lf 878307491057238046) (lf 108862657576996) (lf 30238650343447)) (node (lf 35737953558581) (lf 963856087936253980) (lf 35737953558581) (lf 35737953558581)) (node (lf 12544308434414017740820) (lf 131953475846196) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7852433461) (lf 16846340214) (lf 7852433461) (lf 7852433461))) (node (node (lf 2080563215) (lf 1135012667535679552) (lf 8781695115361749106744) (lf 2080563215)) (node (lf 12953559213) (lf 864777995108745246) (lf 12953559213) (lf 12953559213)) (node (lf 8389369933) (lf 9298113888429124780108) (lf 8389369933) (lf 8389369933)) (node (lf 3219847) (lf 9002758780282980319240) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134610055) (lf 3162439) (lf 134149814779916) (lf 10134610055)) (node (lf 59926403915789) (lf 864774695634141208) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259970569) (lf 1008922871206674472) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 1130511268139532302) (lf 15638257831) (lf 15638257831))) (node (node (lf 5435940873) (lf 3473785) (lf 107762072190996) (lf 5435940873)) (node (lf 101716973740181) (lf 819740897712603164) (lf 101716973740181) (lf 101716973740181)) (node (lf 100949364644900102929465358) (lf 8265042160611307880494) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856700463) (lf 1130533261190987832) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 118208171532435) (lf 112163272884264) (lf 7674674288259443916838) (lf 118208171532435)) (node (lf 4362543129) (lf 774706000279437342) (lf 4362543129) (lf 4362543129)) (node (lf 65426780905495) (lf 117659958689846) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986896983) (lf 140754334679156) (lf 7986896983) (lf 7986896983))) (node (node (lf 6510092319) (lf 954875276826345539) (lf 114362363281476) (lf 6510092319)) (node (lf 12953575607) (lf 1134993975838097438) (lf 12953575607) (lf 12953575607)) (node (lf 6376054863) (lf 16912449614) (lf 6376054863) (lf 6376054863)) (node (lf 3391773) (lf 7674737322161552801800) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204357) (lf 3326247) (lf 1153051256106614792) (lf 1204357)) (node (lf 99517413499013) (lf 1135023662652096579) (lf 134153707094086) (lf 99517413499013)) (node (lf 1614019) (lf 1008900880973791272) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 1130493675550572552) (lf 1990885) (lf 1990885))) (node (node (lf 109961364447364) (lf 3375445) (lf 9002749776382260445198) (lf 109961364447364)) (node (lf 11142328842320922066958) (lf 8264952076524132401176) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 5302231115) (lf 8855247897879028072492) (lf 5302231115) (lf 5302231115)) (node (lf 128108541542600) (lf 1130533258775068692) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 46732801187861) (lf 1080971123154092056) (lf 107762206408726) (lf 46732801187861)) (node (lf 31339772698647) (lf 7084333436405832597532) (lf 31339772698647) (lf 31339772698647)) (node (lf 7583965257) (lf 9297978767246163886132) (lf 7583965257) (lf 7583965257)) (node (lf 141303419363561) (lf 1130533262130511942) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 31337759285257) (lf 13087653934) (lf 9003056034351061729318) (lf 31337759285257)) (node (lf 94905178124558540946620442) (lf 6715398556030482104350) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778315) (lf 131954281152576) (lf 778315) (lf 778315)) (node (lf 2056435) (lf 8781289765007005958152) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2483134469) (lf 3375413) (lf 6125057699778824273932) (lf 2483134469)) (node (lf 1035927981061849222) (lf 16912449603) (lf 9076843033735778336848) (lf 1035927981061849222)) (node (lf 8412670172896167502018) (lf 864791188308672552) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258149) (lf 140754333794312) (lf 7047258149) (lf 7047258149))) (node (node (lf 112710479093899) (lf 3375457) (lf 114358739402766) (lf 112710479093899)) (node (lf 16174817453) (lf 954846689524039704) (lf 16174817453) (lf 16174817453)) (node (lf 100344827939109294114897932) (lf 9298077842039919706156) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792233005) (lf 1044925283906158628) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117110136316053) (lf 1080971123422527516) (lf 8560036937906308562980) (lf 117110136316053)) (node (lf 135801968418983) (lf 8855301932278463594524) (lf 135801968418983) (lf 135801968418983)) (node (lf 14295916691) (lf 963869282075787316) (lf 14295916691) (lf 14295916691)) (node (lf 16577896691) (lf 140751447654427) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269907) (lf 1135007169977540662) (lf 114361557975096) (lf 1269907)) (node (lf 9224227824150015983770) (lf 8264952079822667284510) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728667) (lf 9298239987019668127816) (lf 1728667) (lf 1728667)) (node (lf 141304224686273) (lf 7305649318299359805448) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1105927) (lf 3522875) (lf 107761535320076) (lf 1105927)) (node (lf 1400875) (lf 6420178589958019465240) (lf 135256305746036) (lf 1400875)) (node (lf 1035937878814244998) (lf 1080973869248479272) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15369543845) (lf 1130531059214909452) (lf 15369543845) (lf 15369543845))) (node (node (lf 96217938911371) (lf 3375473) (lf 82473304375316) (lf 96217938911371)) (node (lf 31339638579237) (lf 7379409283991684235292) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707800064226900869260) (lf 7527082325669036064814) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127590573) (lf 1130531060959739942) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 47832446984199) (lf 86866653634590) (lf 129753378816036) (lf 47832446984199)) (node (lf 35737953558569) (lf 8855392004271011168284) (lf 35737953558569) (lf 35737953558569)) (node (lf 117112149942421) (lf 105565330604086) (lf 117112149942421) (lf 117112149942421)) (node (lf 134706483601589) (lf 1130537662458789992) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 999886538786652302) (lf 918844288233209928) (lf 9003074058645175894072) (lf 999886538786652302)) (node (lf 12685058205) (lf 9298023791147809767454) (lf 12685058205) (lf 12685058205)) (node (lf 15101305037) (lf 9298167931624653324364) (lf 15101305037) (lf 15101305037)) (node (lf 3514795) (lf 7674674271766769500168) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355901063) (lf 3342663) (lf 8781695091172493295628) (lf 13355901063)) (node (lf 11068532865973856059404) (lf 10200875032) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 114912455614661) (lf 1008923970718318632) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781959) (lf 16845488142) (lf 16577781959) (lf 16577781959))) (node (node (lf 663565) (lf 3219847) (lf 8560226080294565445652) (lf 663565)) (node (lf 134702322573461) (lf 85767141785628) (lf 134702322573461) (lf 134702322573461)) (node (lf 62127843434573) (lf 112161863598126) (lf 62127843434573) (lf 62127843434573)) (node (lf 1080995317913796782) (lf 1130512371275055172) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118209782210711) (lf 1335336) (lf 8781478932684030279718) (lf 118209782210711)) (node (lf 106115288719513) (lf 864777994169024542) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804116164807) (lf 131953610063926) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805928259798) (lf 6124949611188743929864) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 794653) (lf 1135019264605519939) (lf 129755526299716) (lf 794653)) (node (lf 12819292319) (lf 8855392005370522796062) (lf 12819292319) (lf 12819292319)) (node (lf 15101321375) (lf 9298167936022699835476) (lf 15101321375) (lf 15101321375)) (node (lf 3522845) (lf 114358336749576) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204359) (lf 3522857) (lf 6051171644292049518604) (lf 1204359)) (node (lf 1026919682161262724) (lf 1135024762163740739) (lf 9076843028238220197958) (lf 1026919682161262724)) (node (lf 1613893) (lf 900815587817930792) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 828747552714588168) (lf 1990887) (lf 1990887))) (node (node (lf 13624254603) (lf 3539285) (lf 7674593210272011567118) (lf 13624254603)) (node (lf 11745452175) (lf 100065759117336) (lf 11745452175) (lf 11745452175)) (node (lf 1053954476615417994) (lf 8264961094718503436332) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040960235) (lf 1130511268676403222) (lf 16040960235) (lf 16040960235))) (node (node (lf 83418980840616371656237060) (lf 10201096216) (lf 8781587010278994346006) (lf 83418980840616371656237060)) (node (lf 93696104730989123407855654) (lf 7527082315773431414812) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 132505178579145) (lf 7822284277342989189172) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419347177) (lf 140754334302278) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 101715094462601) (lf 918833285130903604) (lf 9076870032243798425638) (lf 101715094462601)) (node (lf 1548443) (lf 7822203200455068467230) (lf 1548443) (lf 1548443)) (node (lf 104576584825608356753915930) (lf 8855355999663247949896) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14020088513050675347516) (lf 7305577260705321746440) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 4630814725) (lf 3506485) (lf 9076536751577721241612) (lf 4630814725)) (node (lf 57727112241189) (lf 6346382606463792283672) (lf 9076870055333542608976) (lf 57727112241189)) (node (lf 8412670172895966150788) (lf 1080963973643681832) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564549) (lf 698140415009931276) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552835717) (lf 3490145) (lf 130851414065166) (lf 112711552835717)) (node (lf 16107700398) (lf 116558433779736) (lf 16107700398) (lf 16107700398)) (node (lf 112713566560397) (lf 7896161321232462676012) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057873101) (lf 1130537657895387172) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 117110136283269) (lf 10469531676) (lf 101166076067876) (lf 117110136283269)) (node (lf 135801968320663) (lf 109961632350236) (lf 135801968320663) (lf 135801968320663)) (node (lf 8929188018558074372242) (lf 116560312827956) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880243) (lf 15570264168) (lf 16577880243) (lf 16577880243))) (node (node (lf 85837127663780156267462668) (lf 918839888039215168) (lf 1153035866164822072) (lf 85837127663780156267462668)) (node (lf 8389140541) (lf 819741998834958366) (lf 8389140541) (lf 8389140541)) (node (lf 1810525) (lf 963882476215320652) (lf 1810525) (lf 1810525)) (node (lf 141304157569216) (lf 9002749773083725561864) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 1543626759) (lf 3440961) (lf 114358605185036) (lf 1543626759)) (node (lf 11611234443) (lf 7822131139562495524888) (lf 1153055660595642472) (lf 11611234443)) (node (lf 44535120453701) (lf 954875276826345512) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274567) (lf 1130538755796418572) (lf 7047274567) (lf 7047274567))) (node (node (lf 95667109314694) (lf 3482023) (lf 91269397528596) (lf 95667109314694)) (node (lf 64325255864357) (lf 7895918118056491204636) (lf 64325255864357) (lf 64325255864357)) (node (lf 61028331806791) (lf 819750794927980590) (lf 61028331806791) (lf 61028331806791)) (node (lf 9298240007368016167084) (lf 1107976778201088038) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 118207768879251) (lf 1134996726899245086) (lf 8707908128071660404772) (lf 118207768879251)) (node (lf 3825655849) (lf 8855401011470265925660) (lf 3825655849) (lf 3825655849)) (node (lf 134704470204565) (lf 8265060179407863906358) (lf 134704470204565) (lf 134704470204565)) (node (lf 134705544077493) (lf 140754334613612) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 253981) (lf 1080973874818842696) (lf 9076897063737167347768) (lf 253981)) (node (lf 16980091037) (lf 7896125284738862252062) (lf 16980091037) (lf 16980091037)) (node (lf 16980353237) (lf 14227767374) (lf 16980353237) (lf 16980353237)) (node (lf 3293449) (lf 8781478916191355863048) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2751668233) (lf 3457353) (lf 9003074034455920082956) (lf 2751668233)) (node (lf 15906218155) (lf 7379472332187444281368) (lf 15906218155) (lf 15906218155)) (node (lf 114912455614601) (lf 1135030259721961512) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908841) (lf 1071941932995690510) (lf 1908841) (lf 1908841))) (node (node (lf 1543675923) (lf 3441021) (lf 129752305074196) (lf 1543675923)) (node (lf 134702591025317) (lf 1134992876326158364) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436465225) (lf 1080959575597367342) (lf 5436465225) (lf 5436465225)) (node (lf 131407344877742) (lf 1044942876092203076) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7896026205551489900690) (lf 900827139401121836) (lf 7305793449980110340134) (lf 7896026205551489900690)) (node (lf 864792845495992472) (lf 1008893184392364062) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 122609976533143) (lf 918839882334961728) (lf 122609976533143) (lf 122609976533143)) (node (lf 135805122822326) (lf 7674476113383164837896) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 794689) (lf 116553870327875) (lf 8707908145663846449220) (lf 794689)) (node (lf 12953575609) (lf 117658348077086) (lf 12953575609) (lf 12953575609)) (node (lf 1585320401457348688) (lf 138552693194836) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3473695) (lf 9076734907762302648328) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335435) (lf 3457325) (lf 8781289767206029213708) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 1135030259721961539) (lf 129756331606096) (lf 88859811084653856798556166)) (node (lf 97926681079912863791333380) (lf 819754091852234792) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 1130512367248523272) (lf 1925315) (lf 1925315))) (node (node (lf 7453250302387237781643) (lf 3473751) (lf 101164599672846) (lf 7453250302387237781643)) (node (lf 12819226767) (lf 9298023787849274884120) (lf 12819226767) (lf 12819226767)) (node (lf 44535388872717) (lf 105564659515436) (lf 44535388872717) (lf 44535388872717)) (node (lf 15772246187) (lf 747687700647411739) (lf 15772246187) (lf 15772246187))) (node (node (lf 99516339626131) (lf 89620666974236) (lf 17181098006) (lf 99516339626131)) (node (lf 135802102669491) (lf 98966515908636) (lf 135802102669491) (lf 135802102669491)) (node (lf 123159329734856) (lf 8265042163909842763828) (lf 123159329734856) (lf 123159329734856)) (node (lf 17248952557) (lf 1044949473161969744) (lf 17248952557) (lf 17248952557))) (node (node (lf 101165338640532) (lf 1008905279020490804) (lf 107764488110136) (lf 101165338640532)) (node (lf 1564827) (lf 9297942726354516951070) (lf 1564827) (lf 1564827)) (node (lf 2056413) (lf 13422411848) (lf 2056413) (lf 2056413)) (node (lf 141304224719085) (lf 1153002877594271752) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13221568645) (lf 3424567) (lf 9076545758776975998988) (lf 13221568645)) (node (lf 31338833158153) (lf 7526974227183351070744) (lf 130857453863016) (lf 31338833158153)) (node (lf 47833655336967) (lf 1008911876090232872) (lf 47833655336967) (lf 47833655336967)) (node (lf 16443580645) (lf 828747552983023628) (lf 16443580645) (lf 16443580645))) (node (node (lf 918828891447050372) (lf 3309923) (lf 8707908115977032499214) (lf 918828891447050372)) (node (lf 12282405043) (lf 123155503644696) (lf 12282405043) (lf 12282405043)) (node (lf 130306960662733) (lf 8855401020266358947884) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307900154029) (lf 1130511269750145062) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7822230218758660702340) (lf 810737553727979550) (lf 9002839860469435924516) (lf 7822230218758660702340)) (node (lf 9076626847213796245654) (lf 8265060165114212745244) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 64327135043605) (lf 8855446060660679245876) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389566579) (lf 16846274670) (lf 8389566579) (lf 8389566579))) (node (node (lf 990895282651873428) (lf 954868679756505152) (lf 134152767569976) (lf 990895282651873428)) (node (lf 4094009373) (lf 9297978755151535980574) (lf 4094009373) (lf 4094009373)) (node (lf 6510321693) (lf 13690847308) (lf 6510321693) (lf 6510321693)) (node (lf 1157563658807279808) (lf 7674593206973476683784) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 9597689991) (lf 3178821) (lf 9076734909961325903884) (lf 9597689991)) (node (lf 15771984011) (lf 9297870665461944008728) (lf 15771984011) (lf 15771984011)) (node (lf 44535120453641) (lf 1135019264605519912) (lf 44535120453641) (lf 44535120453641)) (node (lf 6912794663) (lf 1130494775464869902) (lf 6912794663) (lf 6912794663))) (node (node (lf 1006739465) (lf 3375481) (lf 8560117993903508357140) (lf 1006739465)) (node (lf 93091568025198314593337380) (lf 86871887822876) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232104501263) (lf 864786791201767470) (lf 52232104501263) (lf 52232104501263)) (node (lf 9298240007367613317292) (lf 1130517868027969592) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 100615582834823) (lf 10603749406) (lf 1153049058962374692) (lf 100615582834823)) (node (lf 31339638497305) (lf 123155772080156) (lf 31339638497305) (lf 31339638497305)) (node (lf 1098995421161226388) (lf 12214452278) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1103514964915290292) (lf 140754334629998) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 4362330137) (lf 13423370312) (lf 108864805060676) (lf 4362330137)) (node (lf 4362592287) (lf 112160789856286) (lf 4362592287) (lf 4362592287)) (node (lf 16980353181) (lf 1080987063388209230) (lf 16980353181) (lf 16980353181)) (node (lf 3178773) (lf 7674728314962298044424) (lf 3178773) (lf 3178773)))) (node (node (node (lf 79791760605869319544422404) (lf 3457357) (lf 1153056753933271052) (lf 79791760605869319544422404)) (node (lf 15906218149) (lf 94568200896536) (lf 15906218149) (lf 15906218149)) (node (lf 128106595131529) (lf 16912449576) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129453998121) (lf 140754333843470) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 12013723795) (lf 3383707) (lf 9003056024455457079316) (lf 12013723795)) (node (lf 134702322458773) (lf 6715389547731715719196) (lf 134702322458773) (lf 134702322458773)) (node (lf 53331750395977) (lf 116559910174766) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856913489) (lf 1130537660042870852) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1253401) (lf 1080971124496269356) (lf 8560181054193896308774) (lf 1253401)) (node (lf 516157) (lf 6420241643651337650206) (lf 516157) (lf 516157)) (node (lf 1108007568553951382) (lf 1135012667535769664) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986815033) (lf 1152998479547695112) (lf 7986815033) (lf 7986815033))) (node (node (lf 1368227) (lf 138546787237955) (lf 1153055658179723332) (lf 1368227)) (node (lf 141300197728441) (lf 9298239963929923944478) (lf 141300197728441) (lf 141300197728441)) (node (lf 123709958095056) (lf 138552827412566) (lf 123709958095056) (lf 123709958095056)) (node (lf 3195173) (lf 130851011411976) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 8781695088973470040072) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 1008922871206674499) (lf 127556637229126) (lf 88255274378863047984037892)) (node (lf 581699) (lf 900814488306286632) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 1130480481410842632) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 109960357789828) (lf 3490127) (lf 6789140487533087719438) (lf 109960357789828)) (node (lf 1433647) (lf 7084360455804573614104) (lf 1433647) (lf 1433647)) (node (lf 1044945627757707400) (lf 7527082324569524437036) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1080992019110461640) (lf 1130512368053829652) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 29139004497941) (lf 864780748853870616) (lf 101165136543766) (lf 29139004497941)) (node (lf 9002857884217955877012) (lf 9297933718055750565916) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7583965261) (lf 7084369478396991160372) (lf 7583965261) (lf 7583965261)) (node (lf 132507192107241) (lf 16845946950) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 31337759301641) (lf 13087637548) (lf 17181229094) (lf 31337759301641)) (node (lf 417835) (lf 8855211861385427648542) (lf 417835) (lf 417835)) (node (lf 761939) (lf 117660629778496) (lf 761939) (lf 761939)) (node (lf 206715971502136) (lf 78074452492296) (lf 206715971502136) (lf 206715971502136)))) (node (node (node (lf 2483101701) (lf 3457327) (lf 8559955859918876213260) (lf 2483101701)) (node (lf 819750800901554310) (lf 16107462768) (lf 8707908152260916215888) (lf 819750800901554310)) (node (lf 117111478853765) (lf 1008905279020367912) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876069) (lf 1130531058946473992) (lf 1876069) (lf 1876069))) (node (node (lf 42334217805837) (lf 3473755) (lf 107761669537806) (lf 42334217805837)) (node (lf 12953444525) (lf 8855355973274968883224) (lf 12953444525) (lf 12953444525)) (node (lf 100344827885064449117683724) (lf 7822338316140471222316) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68727060930637) (lf 1130504672546062372) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117108525703317) (lf 918820090991370268) (lf 7231871364596804927524) (lf 117108525703317)) (node (lf 135802102669479) (lf 7527136358968959959068) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839167571) (lf 8855355988668131672116) (lf 5839167571) (lf 5839167571)) (node (lf 17248952529) (lf 1130534362313244752) (lf 17248952529) (lf 17248952529))) (node (node (lf 253979) (lf 12080930868) (lf 108863999754296) (lf 253979)) (node (lf 1400987) (lf 810734799580200990) (lf 1400987) (lf 1400987)) (node (lf 1826971) (lf 8855446071655795523656) (lf 1826971) (lf 1826971)) (node (lf 9445872513899808129212) (lf 1153003977105915912) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13221666949) (lf 3440955) (lf 9076626823570268815372) (lf 13221666949)) (node (lf 10920940896786378440740) (lf 85772107743256) (lf 135255768875116) (lf 10920940896786378440740)) (node (lf 127007083520135) (lf 109956397858856) (lf 127007083520135) (lf 127007083520135)) (node (lf 15906676901) (lf 10403020812) (lf 15906676901) (lf 15906676901))) (node (node (lf 5301854223) (lf 3309933) (lf 9076870019049658892302) (lf 5301854223)) (node (lf 16308920467) (lf 6420178592157042720796) (lf 16308920467) (lf 16308920467)) (node (lf 130306960629901) (lf 9298239971626505338924) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104396091565) (lf 11141341222) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 47830836387863) (lf 918823944785068062) (lf 8560181053094384680996) (lf 47830836387863)) (node (lf 31339772813353) (lf 1008892084881047580) (lf 31339772813353) (lf 31339772813353)) (node (lf 102762974726246480931749908) (lf 138550545711156) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 68727329169461) (lf 2097403) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 86441664369572064459407374) (lf 12886237248) (lf 9003056044246666379320) (lf 86441664369572064459407374)) (node (lf 12953559197) (lf 7822284265248361283614) (lf 12953559197) (lf 12953559197)) (node (lf 6241755165) (lf 116561923440716) (lf 6241755165) (lf 6241755165)) (node (lf 3416479) (lf 1153012773199069192) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11208351879) (lf 3211591) (lf 135249326424076) (lf 11208351879)) (node (lf 11068316684945203691532) (lf 918817891967893528) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57729796874249) (lf 1080980466318344232) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577847527) (lf 1130512367651176462) (lf 16577847527) (lf 16577847527))) (node (node (lf 663567) (lf 3506553) (lf 8560172037099036901396) (lf 663567)) (node (lf 134702591025331) (lf 864776894657396764) (lf 134702591025331) (lf 134702591025331)) (node (lf 100949364644900102929432590) (lf 109962840309806) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192090799) (lf 1130537659237564472) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118209782145171) (lf 13086867496) (lf 101166210285606) (lf 118209782145171)) (node (lf 3825541145) (lf 783713199668396062) (lf 3825541145) (lf 3825541145)) (node (lf 12618104422856248672326) (lf 8855446061760190873654) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7986667575) (lf 140754334695542) (lf 7986667575) (lf 7986667575))) (node (node (lf 237593) (lf 1008918473160097859) (lf 8560226106682844512324) (lf 237593)) (node (lf 12953575599) (lf 10603839518) (lf 12953575599) (lf 12953575599)) (node (lf 6376054815) (lf 8855401042256591503444) (lf 6376054815) (lf 6376054815)) (node (lf 3440925) (lf 108860778528776) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335429) (lf 3375401) (lf 9076870015751124008968) (lf 1335429)) (node (lf 810742502000967812) (lf 1135023667417153620) (lf 135253218738246) (lf 810742502000967812)) (node (lf 1630403) (lf 1080958476085461032) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 747672307484549128) (lf 1876163) (lf 1876163))) (node (node (lf 1006739467) (lf 3391829) (lf 9076536752677232869390) (lf 1006739467)) (node (lf 11142328850567594852366) (lf 98966247473176) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15772262603) (lf 9297969755648862617644) (lf 15772262603) (lf 15772262603)) (node (lf 131957033582792) (lf 1130537656821645332) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 83417800140907063963435012) (lf 1134996726496591896) (lf 108861718052886) (lf 83417800140907063963435012)) (node (lf 65424767508519) (lf 7527055294175667142684) (lf 65424767508519) (lf 65424767508519)) (node (lf 7584096337) (lf 100067638165556) (lf 7584096337) (lf 7584096337)) (node (lf 16175194345) (lf 1130534361642156102) (lf 16175194345) (lf 16175194345))) (node (node (lf 3825410057) (lf 819754099167117364) (lf 1153049059096592422) (lf 3825410057)) (node (lf 1564861) (lf 7084333437505344225310) (lf 1564861) (lf 1564861)) (node (lf 778267) (lf 138551351017536) (lf 778267) (lf 778267)) (node (lf 2056427) (lf 9002650693891923230728) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4630618117) (lf 3391797) (lf 6789140486433576091660) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 16913031292) (lf 1153049061915164752) (lf 8486322024707295297670)) (node (lf 7822338331541218279556) (lf 900819985864507432) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852630117) (lf 698136016963354636) (lf 7852630117) (lf 7852630117))) (node (node (lf 112711552835723) (lf 3408225) (lf 8781587005880947834894) (lf 112711552835723)) (node (lf 12886327468) (lf 963853888912998424) (lf 12886327468) (lf 12886327468)) (node (lf 114912724082885) (lf 112161729380396) (lf 114912724082885) (lf 114912724082885)) (node (lf 110016382146554406048989228) (lf 1130531060825522212) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 99516339626117) (lf 1134992876326379548) (lf 8707610890496253411364) (lf 99516339626117)) (node (lf 135801968418967) (lf 9298023790048298139676) (lf 135801968418967) (lf 135801968418967)) (node (lf 16309215443) (lf 12080234548) (lf 16309215443) (lf 16309215443)) (node (lf 16443662547) (lf 140754334384208) (lf 16443662547) (lf 16443662547))) (node (node (lf 1269899) (lf 12215148598) (lf 8560226100085774745656) (lf 1269899)) (node (lf 4362575925) (lf 9297969747952281223198) (lf 4362575925) (lf 4362575925)) (node (lf 2056395) (lf 131954818023496) (lf 2056395) (lf 2056395)) (node (lf 141304224555201) (lf 90169080578056) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1006706695) (lf 3350935) (lf 8560172032700990390284) (lf 1006706695)) (node (lf 3154485291) (lf 6641539518842936737816) (lf 17181868148) (lf 3154485291)) (node (lf 8486466154191170060422) (lf 1135017065582231592) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041038983332) (lf 1130533258238197772) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 96217938911367) (lf 3408241) (lf 1153003977911222292) (lf 96217938911367)) (node (lf 31339638579221) (lf 7526983236581629083676) (lf 31339638579221) (lf 31339638579221)) (node (lf 8707854109071898132620) (lf 8264952088618760306734) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307497500845) (lf 1130533259983028262) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 84023517546404981246148614) (lf 954849988058832926) (lf 134151425392676) (lf 84023517546404981246148614)) (node (lf 35737953558553) (lf 9298113862040845713436) (lf 35737953558553) (lf 35737953558553)) (node (lf 134704470319253) (lf 8265042165009354391606) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664461525) (lf 1130538761970434152) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 999903581552459926) (lf 109956397858883) (lf 1153051259327840312) (lf 999903581552459926)) (node (lf 16980091061) (lf 105563719991326) (lf 16980091061) (lf 16980091061)) (node (lf 16980386013) (lf 123158993305676) (lf 16980386013) (lf 16980386013)) (node (lf 3547567) (lf 101164197019656) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13356032135) (lf 3375433) (lf 9003056020057410568204) (lf 13356032135)) (node (lf 11068532865973856010252) (lf 6420241640352802766872) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128106595147973) (lf 1080981565829988392) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781927) (lf 1044920335231418382) (lf 16577781927) (lf 16577781927))) (node (node (lf 663561) (lf 3375485) (lf 9002947938064399990804) (lf 663561)) (node (lf 103916265447589) (lf 954848888546983964) (lf 103916265447589) (lf 103916265447589)) (node (lf 5436465229) (lf 954858784151945262) (lf 5436465229) (lf 5436465229)) (node (lf 1080995317913796782) (lf 1130517868833275972) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118209782145159) (lf 1597480) (lf 9002839861568947552294) (lf 118209782145159)) (node (lf 106115288703129) (lf 918821190502776862) (lf 106115288703129) (lf 106115288703129)) (node (lf 118211661586583) (lf 138550679928886) (lf 118211661586583) (lf 118211661586583)) (node (lf 135805928259766) (lf 6789032397843495747592) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 6510092317) (lf 1135019269370642508) (lf 134153572876356) (lf 6510092317)) (node (lf 12819226783) (lf 9298113863140357341214) (lf 12819226783) (lf 12819226783)) (node (lf 14967038111) (lf 123159530176596) (lf 14967038111) (lf 14967038111)) (node (lf 3359007) (lf 8560226073697495678984) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335431) (lf 3375405) (lf 6124958620587021942796) (lf 1335431)) (node (lf 8412526040113556504708) (lf 14362632278) (lf 9003074066341757288518) (lf 8412526040113556504708)) (node (lf 46734412161093) (lf 918829986595848232) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 882790748243132424) (lf 1892547) (lf 1892547))) (node (node (lf 11476787339) (lf 3359063) (lf 8560036925811680657422) (lf 11476787339)) (node (lf 12819226791) (lf 7527136356769936703512) (lf 12819226791) (lf 12819226791)) (node (lf 1679437) (lf 100067101294636) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 1130517865746268182) (lf 15906726091) (lf 15906726091))) (node (node (lf 86321931657363) (lf 13087473688) (lf 127553416003606) (lf 86321931657363)) (node (lf 93696104730989123407855638) (lf 8264952078723155656732) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132506252353741) (lf 8265006135112823734324) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057856721) (lf 13959299099) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 101715094446217) (lf 98961281540148) (lf 9076897053841562697766) (lf 101715094446217)) (node (lf 2056381) (lf 7895990176750040891422) (lf 2056381) (lf 2056381)) (node (lf 1827037) (lf 112163608428616) (lf 1827037) (lf 1827037)) (node (lf 14020088513050675216444) (lf 81372987424776) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 9463472261) (lf 3522869) (lf 1153011673955860492) (lf 9463472261)) (node (lf 31338833174537) (lf 6420169582758764707864) (lf 1153055658985029712) (lf 31338833174537)) (node (lf 1630279) (lf 1135007169977434152) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 738667312957390860) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552966797) (lf 3514795) (lf 134149948997646) (lf 112711552966797)) (node (lf 16107700396) (lf 117657945423896) (lf 16107700396) (lf 16107700396)) (node (lf 130305886871693) (lf 8265096202707324796972) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057873069) (lf 140754334023716) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 6641530511650192507012) (lf 13087506460) (lf 8560118002699601379364) (lf 6641530511650192507012)) (node (lf 7010591510958326464662) (lf 918820091125661724) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1744981) (lf 8265105214304626065460) (lf 1744981) (lf 1744981)) (node (lf 16309182643) (lf 16846225512) (lf 16309182643) (lf 16309182643))) (node (node (lf 121506572181645) (lf 918839882200670272) (lf 127555697705016) (lf 121506572181645)) (node (lf 4094074925) (lf 7896026205547059920926) (lf 4094074925) (lf 4094074925)) (node (lf 6510321749) (lf 1008918473160114252) (lf 6510321749) (lf 6510321749)) (node (lf 141304157438144) (lf 1153011673687425032) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 4764852231) (lf 3473729) (lf 8560226075896518934540) (lf 4764852231)) (node (lf 15772000427) (lf 7895918115857467949080) (lf 1153056760107286632) (lf 15772000427)) (node (lf 57729259987013) (lf 963882476215304232) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 140754333827084) (lf 7047274535) (lf 7047274535))) (node (node (lf 95668115988618) (lf 3506545) (lf 8560036929110215540756) (lf 95668115988618)) (node (lf 64325255864341) (lf 8264852999531353325596) (lf 64325255864341) (lf 64325255864341)) (node (lf 44535523106831) (lf 8264961095818015064110) (lf 44535523106831) (lf 44535523106831)) (node (lf 8855504637150434525356) (lf 140754334040102) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 87421443301511) (lf 1134993975838007326) (lf 8781695104366632828964) (lf 87421443301511)) (node (lf 3825655833) (lf 117658213859356) (lf 3825655833) (lf 3825655833)) (node (lf 1098999269653364932) (lf 112162400469046) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1135041812513980628) (lf 1130537662861443182) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 4362330141) (lf 1135017065582231619) (lf 1153055657374416952) (lf 4362330141)) (node (lf 1564735) (lf 8265060166213724373022) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 1008923970718318670) (lf 14832803997) (lf 14832803997)) (node (lf 3244301) (lf 9002839845076273135624) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4899151881) (lf 3375437) (lf 1153051256375050252) (lf 4899151881)) (node (lf 130303739125901) (lf 7822194189957278826520) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595147913) (lf 15033172008) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584161895) (lf 1071934784895041550) (lf 7584161895) (lf 7584161895))) (node (node (lf 10134659219) (lf 3473789) (lf 134150351650836) (lf 10134659219)) (node (lf 134702591025301) (lf 10469310492) (lf 134702591025301) (lf 134702591025301)) (node (lf 62128917192783) (lf 1135002771931119662) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 1130531062973005892) (lf 1974385) (lf 1974385))) (node (node (lf 7896026202252887867526) (lf 918841537910636588) (lf 107763280150566) (lf 7896026202252887867526)) (node (lf 101717040857240) (lf 1080950779504033822) (lf 101717040857240) (lf 101717040857240)) (node (lf 135804116066455) (lf 8265060184905422045248) (lf 135804116066455) (lf 135804116066455)) (node (lf 1112522164304265398) (lf 8559919828922833928200) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 303139) (lf 123151745400899) (lf 9003056050843736145988) (lf 303139)) (node (lf 141300197744825) (lf 8855446048566051340318) (lf 141300197744825) (lf 141300197744825)) (node (lf 141302345490641) (lf 8855446079352376918102) (lf 141302345490641) (lf 141302345490641)) (node (lf 3490079) (lf 1153035862943596552) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597579) (lf 3506477) (lf 1152999579327774732) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 15033720928) (lf 130855843250256) (lf 88859811120682653817520134)) (node (lf 97926681115941660810297348) (lf 900818886352863272) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925283) (lf 1130517864806744072) (lf 1925283) (lf 1925283))) (node (node (lf 1155085) (lf 3490135) (lf 8560117990604973473806) (lf 1155085)) (node (lf 16040583343) (lf 105563317338136) (lf 16040583343) (lf 16040583343)) (node (lf 59928820162573) (lf 8265042159511796252716) (lf 59928820162573) (lf 59928820162573)) (node (lf 9224444023324234301610) (lf 747687708499165220) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117108525670547) (lf 819740898585133084) (lf 8707908120375079010326) (lf 117108525670547)) (node (lf 105015777091751) (lf 7527091322972686172188) (lf 105015777091751) (lf 105015777091751)) (node (lf 131955422757064) (lf 8855337974269622157364) (lf 131955422757064) (lf 131955422757064)) (node (lf 16175177937) (lf 1130531063778312272) (lf 16175177937) (lf 16175177937))) (node (node (lf 828746454143238280) (lf 1080971125033140276) (lf 8560172056890246201400) (lf 828746454143238280)) (node (lf 2056383) (lf 95668115193886) (lf 2056383) (lf 2056383)) (node (lf 1810587) (lf 8265096218100487585864) (lf 1810587) (lf 1810587)) (node (lf 141304224719037) (lf 6124994647185017716744) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 10000375941) (lf 3473719) (lf 1153012773467504652) (lf 10000375941)) (node (lf 57728185999397) (lf 7895909108658213191704) (lf 134155988795496) (lf 57728185999397)) (node (lf 98531217785703672605851654) (lf 1080969471201902632) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241477) (lf 1130504670935449612) (lf 15638241477) (lf 15638241477))) (node (node (lf 918828892453707914) (lf 3178857) (lf 8781695092272004923406) (lf 918828892453707914)) (node (lf 12148170899) (lf 131951596797976) (lf 12148170899) (lf 12148170899)) (node (lf 130306155323533) (lf 117659287601196) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091621) (lf 891803996086911014) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7822230220957683957892) (lf 810734798842003486) (lf 1153022670682914852) (lf 7822230220957683957892)) (node (lf 9076653869361651826838) (lf 8855355975473992138780) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12544308438262509879364) (lf 9298167918430513791028) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7852679253) (lf 16846323828) (lf 7852679253) (lf 7852679253))) (node (node (lf 990895282651873420) (lf 1008911876090257472) (lf 135252279214136) (lf 990895282651873420)) (node (lf 8389107757) (lf 100066161770526) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 7896161338824648720460) (lf 6241820749) (lf 6241820749)) (node (lf 3162371) (lf 91268592222216) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134560903) (lf 3195205) (lf 1153035863212032012) (lf 10134560903)) (node (lf 8633859947400709554314) (lf 86871619387416) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259986953) (lf 13690830888) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 828747553117241358) (lf 16040927463) (lf 16040927463))) (node (node (lf 122893) (lf 3408249) (lf 8707691946493453205524) (lf 122893)) (node (lf 93091568025198314593337364) (lf 774704900767809564) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 61028197523471) (lf 7822284274044454305838) (lf 61028197523471) (lf 61028197523471)) (node (lf 1957999) (lf 16845832248) (lf 1957999) (lf 1957999))) (node (node (lf 118207768879239) (lf 13087522846) (lf 1153051257985663012) (lf 118207768879239)) (node (lf 3825639465) (lf 9298239962830412316700) (lf 3825639465) (lf 3825639465)) (node (lf 9003002017000365523092) (lf 8265096208204882935862) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298262528114529304756) (lf 1108019656671526939) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 6509813785) (lf 112155421147203) (lf 8560181070686570725444) (lf 6509813785)) (node (lf 4228309039) (lf 963857187447881758) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 1135030259721961550) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 107761266884616) (lf 3277077) (lf 3277077)))) (node (node (node (lf 110511187370119) (lf 3490125) (lf 7674521152677973508110) (lf 110511187370119)) (node (lf 12684992653) (lf 783709903281045528) (lf 12684992653) (lf 12684992653)) (node (lf 128107132035209) (lf 7527055302971760164908) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047028777) (lf 1130493676355878932) (lf 7047028777) (lf 7047028777))) (node (node (lf 14161207443) (lf 734172511369134104) (lf 9076843000750429503508) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 7527046286976412385308) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 62127843418185) (lf 117659421818926) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722695761) (lf 1130538759554515012) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1677910037) (lf 1135001672419401772) (lf 8560226090190170095654) (lf 1677910037)) (node (lf 499755) (lf 6641602572536254922782) (lf 499755) (lf 499755)) (node (lf 1108003719927611542) (lf 12885540928) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7852597305) (lf 6051171642093026263048) (lf 7852597305) (lf 7852597305))) (node (node (lf 1400995) (lf 138551552344142) (lf 1153056757691367492) (lf 1400995)) (node (lf 17248559293) (lf 131951999451166) (lf 17248559293) (lf 17248559293)) (node (lf 140752589668572) (lf 9298240000213807661152) (lf 140752589668572) (lf 140752589668572)) (node (lf 3227941) (lf 134149546344456) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p36564 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34a9bac1ff04aa008a9b9c65f0dd54dc6187821ea6df005c312536d8cba10fa377c29b0cd61bba21fc407087d4dae926877f237d4da633486eaa6cf101c02d8440a6cb0a8406c5363857a0eb29b0c77b236d4d7e02381388fa723b43e9535d8de222fa9adc0150036034a747cee705a63a3a9acc53f17db23d4448c8e311212d365a681d517d949be3c4926ea6af1cdc1d653558c4a1e3439985b295d32ba40f68c4aa6a72d640ea8bf6a6a3197c344534f87b60fca470c8f50f061f263e488e0883b101420e486591d621929a6c59f0b62132a9a5c1f7040d1e563c487948f271e243c953498f120eec3ca53418f1a4d029a3c2e707594d16202862b08c210729a1c27507594d0639785b28c5b0b4c316803104114cfe3a987a4a67b03dc09c40c1839e0fbc06c40bf817e002c060480587da201299dc5d30842132a99cc74f0e921892256c3bf0d5a1e620e7c1ab039d129e253858909594cde2e286a724dd4cd696387f2a667290c0ed8ad8a663291c997c1db15b94cb60f981ed03c628c2595cb2b148207ac54d4b2b83ce07c459547a78bb21e9a0a0c78b0f4a1e9c39686430c4904ee09d800d028102360fd803b0c960bd410a408b811a002404547c5808e10ba3e1c0070f8a1f0a995c69b09294ca604a84b101791146036840f0aee19b422853278c7e10b2992c1fd064a08b2991c7270a454c8638980d8a63f1c94239868ea63b152c2a885b2a63707f4332822aa63318f43445317858a0eb298ac5d3099d4c4e8c193118efa4612987c2bd06714c368d6921b0efa488a985c26105654c2607b8176a60f42e4859877d21394c1620681fb0092008a981c4b90e3e1482980c5290b654bfe32284c1086939d673c8e750b654bf632680490861218e45588628ffb23b43fe52fb8cc64bd297cc0f9075902760d7809c852f0a5c14983aca5ef0264069444b881e112a97ac40f08994bbe20792eea5e70bac32587310ebd1fd627087cb0fe94bc634a86eaa5df19c422652ed8cde08b2975c0f702e14ba628985fc8fd717443f552e787a206f2440c88111fa22b2972c131023e008a971c11b0256008a970c61b0eb106f62eb81bca5bf174c2ac52dd8cda4b6e2078450a5b3103c3388450a58b06a4962422f83fa19c411752d78b9a144c26547d791b61f5a961c1a925854b5647e88808fbf232c3ef48c591b62312969c72d0ead20de2e684ca8f9f1f3c41b52d18f161e9a967c8ed10bd4b36338822c912f231446d8860910b23f444b47cb8f96221240cc8f310314b2e93588aea593225c47e88ee913f22dc44f52c78f92226a950c1a925414b162ed92c3878e06fa959c8631156200a932c5db24c94a862ee92b299cf217c47688c0959b06ac0d780d29047145c28985f70b9a13a44118acd01b236bc6738d9d0dca4a841598d7324ca4b060f58b34a5434a842e687af1b621f1c6519265166a10043478c5103ce4abc33d8aa1238a20141aa8d50a5670f540df52b18e860eec3cb4acd8a2e144c6d785cd0a26145c56692b125660f0c200868f166a3144930867b024a46dc1b38aa0a567144c9598c5106be3482959c5130a2e2b34200868f256646da95fc83111c623d295ec66725721dba95dc6610d0d1a46304876e8d1f1a3c3048690a573185430d86eaa56f182430586eaa56b199c3b752b1959a144c28b87af25614ace33d8c50a5634ac46d748d38f96234a942c3bd25094ac62748db10f1217241e082a718a2328c33d86a925121e62957c1d517a54a561dc9294959b208c28b85130bee17343da8acd255b07ac6b94acd9ae64ab40d481ab15994ab659a878b251a0f540df9261254a4a8c25880ad0b6603ec0119293255707845e952a986824a9e1d082a4a54b02cc0df52a383fe08041d652a18186031c9398bd2a53f12442d9529d8f160f4c36887a8a53719ec3814a758f1229d294cc05d010e002c069529780ca034a3e8c7d110720c5a94ac7890b921d0c3cb47e591e61f92478c8f107e54a4e06781d0a52303fc0e7528f90a620be479882ea51b104420985b2a517149c2a15289a4da1c12943c6a904d94a162e486a90f314a0e15e928184a60f2c1d64acd83c22b3293fc78906b61d0c1f9879511e349ac42947c78f120efc3548701119a233c3e887c7110223c43cc858524cd32661e6812524c132160df81bb079a04f25e0c2bb062d29d62e48796917304b40d14805835605640e746f38c9210ca378c8eb1009036637886130de5035e06b801301b1208e28983f9104607846b948238a26208c1f68bd29047144c28b88231b5d21663e788589047144c4118d5090571f3c41548238a260fe453a8d7303d6208c1f78bd2904717341eb8d7306a20fcc42887d110460f5c6ce8ce7019232123e0c7c11172181a53ac5cd0a26145c53a8b35076635ca53ac38f24ca29d41d88bc107de0aca53ad265193207c41d78a74a4fb05740d0482791aa209a642c6e5051e093c59a9265194529d6932926114ea0494642527b87ce1ed293cc28f119a49de47e8822a4eb03dc011527383560742938c5290ab549be380879924db233c935c8f311e149a602e80d28fdf23f43f747f7916e1fda933c58909c949960d480b70fd70f440df47cd8f9a1faa931c61b0c160f542ee9261037a1ea4092875c837b06a409381bca4c306a40de525f8dca1c0a92ec48f0991) (ReplayFast.packedGroup 6 0x104499547a78f161e9a316c23f0c591f1620687c4a5ff103497f5327881a4c9a992c06b26491fae0d487ea820706b408147398f1a1ce212fc1ff04bd08ae0fe822a845307f41144495882212520dcc1a9037106ee0d481ba838306a40e0421783f6085a10ac1fb042908460fd8210842707ec109422783fa089a217c40d085d10d620684348d3f1e3c34f47a58f161e923d1c78b0f45113e207844e859308041644535882614d2107c1fb041d07360d581cc83a706ac0e941cb8356072a3d4c78b0f5129d61e08a7488631034218442d881a10b219ac06b066951163369444a7e701ac9f9541183fe5042a10c067284108be037822ea5fb103497e529d8bb24a72a3ec4bb086151ee1d0839b067151e60118617045551de2948578a8eb0544011547385da0eb2a38c06103fa0a64115484b8b2a0e3442588a8a8df19a497a546d80c2020aa0ac645282951ae15a9281056d4a0e1f59282909722dc425484f80c25002406c84f101951a6200837aa85308e4a1454678b3215e2a32c491099d0c6618c83aca8c71c7414252ed80ba4bb2a30c6670ed9517602f945ca6bb4d74340545f82ee006c06a545d82ee003404152ed8106002c06a433583fa0cd497653eba7d61a02a2dc5a90b0551660fe83270cde08a2116c1fd045a08ac18c82968dbb176c36e540183fa5002a2bc8af111f23cc4475455a68216cc07f8534a8a70a0415b52d980de4b62a28c0fb0b654f0e9f6876c8aa7154c9e1441f880a107a10fc1f9043d50a60fc86572851504634c9410a89f0f3c1d6485f8c86217a966c1fd2599226e2ca889b11c62292966c3252599513604a85b2a80319bca00544b8cde1db2a24c6970b65511e3ce86d28fa71f4c03e54138ae6504aa22c40f00da15dc227414f80b2053aa21c663089b103c031844ca8831c3c345543f8036036a421c8fd10860e32a01c663280550f6330868d0c1a1dbaa1dc29501ad50e632c84df087d50de396876ea86b103c3318477089950ce0fe92cca863064404445618072020a2aec55d0b321582219c40d086550be2eb81baa85b1984344542b8b52168c2bc5429861a087aa0ac40d00865052a13c29507590bc617882e50759509634986aea8470aac06a542185324c6aa0fc6170c32008aa0ec31b0759506e14380d4a7e34fc443554198c765032a0bc01b001a02e2a0ac4c50861130e26184b50b65500e31f9402a82715b42d95411852a09d404b825ea81f05840d053438e620eb2476c32d06660eb245dc8ed1176181a3d0c6d30dae1e849a1540d8e321a22a05c1fd04595026331846f0c7e1a329b8c63b0d11196e0fc80510cb64dc2a03c6950dad501693d83aca80711bc3435401864e08b29ffc4050052107a984c19326114ff638a8688a7f71604369485f8e5a1e743ab45758aea16ca3e9c7d310bd4fe6396876ca7ef19943918688a7eb07e432e821ea7e71994992427f84fe09cc1d653f19156202a9f7c5a309914fb630d86eca7d7219445f45818c361d5a2bfc57f0b4216029f4c06f25dd4f9e294857c8de7103437953e580fa1f5645587d4867f19b4031844e867b0cf41cc833e919700dc9d0462d83ee18b2404c75705821d6a224c1f908911f86006800902e1112632b8059043d06062078448829f07e407a8181061a087c0a7880911961f82184c06908990c16184839106094f8e2e593e18bd617f2966c06f25994f7e0ad85ef0af94f7609385d70ab54f6e289876082f300dc0418013017905d60bc801502e94f660fd8041041d4f5e07b81368ec3172c2fe475b8ec218343ad46dd803602b464246d98dba182c36c53d58b9e14643d58600a7a7144c2e684d2a7a31e242e280a5095a1ab49e7c26d279b23dc40ec8d51039360e3a187451b054f2e3da86029043216c41053c983e64e0a9e3c24f051d4f163268216a78715342d947c789f61f1a9e0c09101714efe3968758a77b1cb4324875883a30e541c785ed03a10c8e2e787b4863b0c8c18e83aca7774eec48381e112054eee0ed81f112814ee61f58336a7674ecc84e53b781ee05ca9dad3ab20854ebe27d93aea76742cc3bf90b6a74b4e349d253b190f223cc44153af81921b948574db789f6143c2838db6a75b029459e53aba0ca1dfc8304207a756486a016c1f7005a099410353aba4421dfc8d653a98e5a4ad29d3c0f702794e966c581f115794e8e04880d4a743024405e539f8f161eda3bac5a507591dc63b886150ee94e6e9cd939d83ce07cc5ae539b957a4e0e0f68a46a52306ac94885b2a667047c9c14a5ba6662ae40f18a5aa667076c0f98bf694874ccc0f38a4303aa296a998d33103aa297a9cbd397153e4e660ed8bcea72f07c49cac1e114bd4e4e0f58a46a723079c598538f81aa09540488284a71b07d49c5c1f3153d4e2620685cb0b9a10d2520c1f303e2362a302d32d1481180e30285970c0521361c6885b109920f6471883ca70f1d9c54a4a59881a192421a85d70aaa4982520d3851482075452c538583b6079c56b53838bae4982528d383270a07d40f18a50a70b4e0c52c81e115354e0e0ed81f303e22f22595c76f0eda0cd42bd4329865215ea0dfc1a9037d28ee59581f503e607b451d53818bda17f29bfd37f03e207840f58a30a6ff4dfc51d81d514a14dfe0ed81e715954df604880baa6f706bc0d480baa6f314ac39c53778122)) (q (ReplayFast.packedGroup 6 0x56e6478958cab6f13b492f48938a86224c47355b58a5a040aac9d5931ae522563f68894ab67216447455918f565642ad8c313038a0a2aad6c6470429564e1e295a92b261ebc95795a71669564eac995a92b5a0f149578b35037a17449308105024a0f14aa08d511a420aec6d18db10e8e0eec2e0834b2b5f0b7c41888f50f2d56b61e287b11b5e4abc6d88b35037a49946d18d970e82170428386a70f2623dc4698c512b5719ec38255a983c636aa599c1e31665569e95085dd05024b42ad2c5290af5568e3a28782862b086c18a55a1891a1392acfd497099d56760968302ab371834aa955998a3e180a6d6cd1f1b5a36843a38c4d0d1e1d6caa8925523ae458412081972021565e1af87450cf6471aacac5072525564e0ed8aa0ab231b1c968558f91f222942fa558d8b82216aac5c2f70eb5562603692eaab0f17b440255858cda0602ac1d3410eb91f460a187d08feb17a40a584390fea071aac0d2bf05bd55fe34e8494aafb17043a08796aaf71d0453a5579826649825afc6ad16bd55de2e894a8aaeb16842ab55738576210aab8c5eb0bfd029e1db85bf014e55be08681b4aadb172c2ff556b90562222ab4c7c911e9559e336844caacb21fc47c55638c960842ab0c8f50f921e1aaafd0b3038a445aaaec4950b65556e2ad85572ab3011ca20555783664392aaac6430eb2554e30d86d2aaa331341af8d1eaa9f0114107554d8d5a41daaa5c7cb09c155263208210aa8f174496155458ba206faaa1c06d089555061f2836d080554fe1f58319054954f60c893b6aa771904a9cc03b0425523623b948caa6f16642a792a4836f00fc09f81a9036e16ca93ac06524e954d632e821ca89f1d743ab82bd289d151e450888d0a8d54ce07c82c8a87f0194a1f817aaa631efc412828ea96314f4a58552f8f96228aa96c70f01b154ae30d875ca7db18549f655298082084aa93c64d0092084aa92c3f90759548e2399502aa171934a8555218bde49caa8fc3ad2a3b1cc4164551b956213ac55c45679132159aa8cc043085d545e326804908695456014807caa27186c305875caa230a64158550f808a0bf4a78550d85ea0852a85c0490865542614484d2a7d7194c37e84d527d55246023949091d7010c4755507895221f4451550585e6085231bc2d50c6d540e03692faaa0318e420e46378c6e0822a7fc7250d1d53f6247869ea9f70af419d54f98ce208aaa7bc27107594fae9f5843ea9eb00cc1698208a9e7150c4488594a9e3192c10a54ef8b2e15f2a76c60925e953ae0969270a9d30554081408980be065404454e78c82084aa72c5cb0ab2538e2d085fc8aeb15bc2ba54e18c9a0852a6fc03d08f6021aa6ec27b0425536e02f81950105536601d820ea9af017c0c88082a86b018ca1a54d5807a11f404354d384c20adaa68c125079a52962ed926089a7195c11d821c899b13342cd84d2a837197402d86f128360872882d4a5220909de1d682770d325302a67c81d1089533615e82fea99719bc115425b84b61892a64c3c30601531e0e2856517bd53163cf875a8aab155421a54c38c261b4aa60c09304bd52fe2d08558a97b4adc9a847078cbe18ec3838688a977176ca54534589364d12a5cc287056135665ef81451ab150a618d817680b30164a1454b78cd24b6aa5ac5cb0ab152ce2e684c8a8ab00bca2a54b18c6a107aa57c38f068152b601e94ab8c7e10c2346c6610d1952a61e39260a94f0fa40e55089a93e4222a52c56522a1528e15f810299ab33c40a58cd4a9430184043549f81ce4522a4ec037010d526e2ed81baa93315642d484caa92f168c2fe549580c24cdaa49c5ed039952462aa86f2a91f018c225548d80c64ac2a45c49101394aa61f592a897430d541af8ba0a9130714881548780be021aa42d3f10c5600cc46092cf083d51f632a843ea7e318ac34053c5a7e24f12a2ac49d268951063228430a7a31c8c34753c3a57251829c2c3ed26c317b4939533f8ba206ea80ac0e701da405299bc29b0cd608aa599c1d516654c46338844ea563198c22747a18c861e82952d28d28a92cae3378b2aa5271e2499b4c8583523212943c66727854a161df93d0a4c74c448b348fd8f1e498a479c3bf250d23ae206947c91c700dc04148db80ba020a46ac65f288122f63bc9360916f07cc9c244ad8f1212b245ac78b267d22ae2ed92a48f371e243cd420b83ee082a104c1f7041106d60d281b48833101420c441b880a106a0e3c1a7038d08860fc82208883101c220421d83f20872454c3ef2525229e3c4928490b71e2495847978f121e5a3ccc7890f31210642d8840902b216c40a47f990b61fe23f6c85b0fd9212645b8848914b22dc45a4893916e224a443c8b7110d21fe45b887e90d722ac435487d91aa21f243ac8d510e9204e46a88128fb723543ed487391c621ca418c8e3106120464718810908f23cc42347bf91e61efa43cc8f310f1228647e88a0907323f441c488b91b6222a003c8eb000d181e45e86068b2b22942ca48a3914e1652450c8a10b2921264548594908f228c2ca438d908e0e32422c84907191efe422838c800f1efc00354838c361b52a40c65d00b6135c21f542f835250baa3fc669030150e602b9438a7eb17449c053c580b64fd219fc40f067d0c262078308a6f307ec9e246338f1a4de2016c63300594db602d936ca657) (q (ReplayFast.packedGroup 6 0x5a5c73580812c1e39d67638ea89cd70c440d681af035620ccb349659260a3c72188d697035601fc4199697032a01fc02e806100c60c4400481970b3e16b4b3796691e3a5724046855a8623169c2d6857b074e0e741d181ab0c761c1c34682a506823a641888ed51cb63afc7688cd589be531a188cf050b4e16c42cf85ad035633547ac8e75062215940e28bb699ab06ac73582898512137c66a8b92ad3300ecb0756978352169c2cf81ab2d1e17fc200937ead2b10042ff56938e3218ec36b5667835a06bcb335691835a06bc30e861f00455a3e0d481ab0c093c76b478f1d01ce39bc11a8e5aad1f452472cc0e71cb13b1e79982351d8d3c7676182351e395a3638c868eac1f09f4b07568b80ca2b32b44c7250d115436325950cad0f1c9428f5685808612ec9bd5683806e02eab40c2a101ad59fe2d881a90b3e06bc05f80b90086132206dc29901b5598e0d681af2cc559f60358325044d59eea8682152cf30bcc2ad567780d2034ab3ac62904761a0206dc1af0356019c06d567380ba2b32b38c5c907821e62b37d65900c659a2a7cc06f29f159b60378671259a4b6ca00857cacd7385c712468b8c761a2a0a7c65d029d38d60a280a11c6959a67788f3308ae3c12b33c60f0c22008ab2cc645007a11ecb2c5665835a06bc206803d0045598e0fd803b00455986346857cacbf05840cf560b8cca1a22970d2e10da9386e022960a9c2f386c22b8e16acbb011c9eb565b881a103c2434327864e1dbab2cc4b90861507e0d681af283d595e1878c1c916b17541e788b4acab0bd410856538d6a1b0431256518c8a190c2ab469b8f1e1a6c2d9564f8bae026404885b3072e06fab26d2a1007e4aba0b5c16502d6008ab25c5290ab1582e17e960aac93103420884c88ea316e4aed474b8e961d44312564787da17bc0b681ceac8b1854304875cac87122c241866325b559061f68159039558fe2f7815b039958f627087cb113958ee2f7815b039d47ee1f681690395479e3249491086609be05981c084d709bc1bf826a9fdf479c7f78459240547a6231846120153f8e8f48fe308ce47eaad8c7892b6158e63a19258ac6f0f543d255e98bba57a2957c5dd255d58be40482feabdb0ec4af6562d9f66455411d912ea57f4afc170562591ea58464189614ac17192c10b53cf8bba4f3aa17c127285d4aae1e69610895b16e4ac784ac906720cc9558d729093123442455fb8a4e2282ad8c8490f3156a60938558ab47057c0d05489a912421aac9c35b2b4555462e88c98a79f0494957c3d524c136b61ea92a1097e1e9a6d0c743077e1aa43ca88f511ee20c440e95fa9b27027c2544d1f8f6a17fa599c6ad24fd20ce41983c71665339615d8316905b20e4416483390662cca650c5cf2c152cce9578b349067564c5e995b12b522ccc0de85d12a8e49840918125041e20cc1b684010c06041404f8ca12c4a36b2650c5171b2520ce2e89261024a048c10781052a8e027c0de8ce519423134aa88da11a3e0edc3a282052c2a44f4419875b103a58bcb054ce58f6233946cfc5170c0533962e89261024a0414aa3809f0f625504672960b0d42328c6908c51107a35426c9c71f2c4233966908c511b2e35446d88ca30d5a20f2599cca316660f1c0de81e31b4e312c6cf82ab19ca58b41278d9324c2041409296371a39364e2ee85db1b52364c1df87410d5a4f3caf55637876e08143a296152bbf577c13356358cde08a2b19c09f03714a161279284ac5714c408155a997a658acad4563187ce0ac2b17c6a104dd58b604f80a5258a364ab15d5932b62328c9578b35078e06f42e8954724c204946908da3020a58ac6a882bb076e1bdc1a5874505be20c447a957d2c4a36c2b15c3b72c4e36c43a3957d11ea20c4b0a8c50ac5300e4043562787921ebcaa056258f5e5884b069623897e180ab10c3c925a1587e1e1836f080558760338226a17b447c0e290bcac371d0429395d3aba623d2b0cc7cf0f0d585e41882dcac2b0edc102835f05c1584e36f9292ac2304940dc560f8c8e084aab5c0cb0fdb0a3cab584e4814f0ef405387470fda23ecaf5560d8f5e1e94968952b8c8654ac36b560b8f5e4b42b04c5c50f31581e39a9532ac0b238453a55b19542076c5e9484580d6089a41ec3b705760d1c10282db2bbe09ba414c6470421209e10d83e1034e0e34422883d104e56c23fbc7f71051580e10d828aac034afc16e55ff8b9655c2afec5850f311636254858d0be957ee10282692bf30e1c16e55f7878e100aafac5b70be957ce10895f18c96191c3d455ef84de577c17055ed849e09b2af5c6ad0b8a1e6aaf4c3d525a1579e2e284acabcb1afc9949582abc70f540de55d58762575442983f3070a0e0caf0c26d05be577e418881aabab206441795d4abbb0fcc1c182deabb7123425455d98a4e15aaaebc5eb0c015756136838705bd501e32194068f9f1f3c47455d39122150a361c22327711ade36186b70c49564eac98bd28f0b23743c255d18f0617d445288e6ab230f4cac855cf857a0c0aae6c5a3099d572e08282e0ab9319142194849909223e2478c8f10f2d571e3a395aeab270784ac955c5aaca128aae1c67b0f0957062e887eb24c200fc0558117004556fe15d95af877656ba18bc3e10bce052c3b381c7062e1fce41e87f2ab23173cac855bd8c9210c2addc5d124c1) (ReplayFast.packedGroup 6 0x4c11357338cc25ccc3b757558b4602ac04e57538b3a1ba27f2c4571fc95d4615e83368953141c254574f839e0194939574d879604bc05881b8ae97020c471803903715d269d181caae8f2fb43c957458eae0c02ba1c05f02e15c7601b80849f8f5c747e357419dd23d441218e2cae7f19bc033822a8dc31d04370573d80ba021c00580d0ae7701749d157398cf21c0ab9bc7e100be020ab9ac5350b655cce3068688ae631b946f0572f85d20eb2b96c2bf07595cae8b98fc7047a44ca1a9c21b06a63ee2b94c05f02ed5c9e03094caae4b0ab43d9572380c2502ab90c01301755c7e1f79280ad23175cb4856358012089a117d635045e089c035857eae3b3edc11a900aae370afc07b82feae330ed43cb571782b60672b8ac36b12455c4e350826cae2313bc6ee46e199f6086c6af425184a21b84147570f87360a12b86c6c50f4d5c2e2cc857aae130174032819aae0f19e4382570584b20eb208ac15f022711142bf4001822a000408957038b3216a42685701840252b2b7fc5972b99095e3c78257075951d60ab9474adfb017404356fb82a256d2b7cc45f235d5bde27a843909c15bd60d196f3a90e0672b78c52927b95bbe03c867f04955bb60d682bf25015b0e06796c2add7579cab2968c84df04bc13756e9862a210447d56e7a5565b9693980912d515b8e3ab8302912f225c35756e1823a04bc01156df814621f4aed56dd86c60d4461956db8ba65a7ab6cc71d099d5b5e21084ccadab0c14a93855cada70d8c1b28a68ad1b1714356968cada3007c06956cf8a7a5212b66c16b039d5b2e24896a8ad930d445dc56c787420e4c1d3825aad8b0e841c98300ad8703340115291839e4a440bb56c186020c0c0228212ad7f234c42b56bd8d5232aab5dc4fb2b5552b615f80229b03599c6c048a98bb60f34a5688ab24c222a436e811d00455ae612c82a4acff167c2d8967f099d5ade021848aad634984b5881be84b74a8c12d83acad6b0104a7356b380d2121ab58c03f01795abe0df9261007e4e82b56c40d081e1202b2ad655060d5aae1d692a304ae1892b54c1cf24e6019406a54f787960b8ca7b56a7808610d2b52c01b02ed5a8e3998624ad430184113569f88421322b4ec09704bd5a6e210855cad2f0b8c1d65691826607029b7c5d726dd5a3605295db89de576ab1ec6ad2c7953f612b94fcaceb13ec380566f87da0eb2a6ec04129b9599e1e694acacc31a9c28392892c131a9cb04565587420a12b27c28504a60ad2b1ec0a504d958de25495f990fe207aaf5c125079a0702374c3cd24c11b9e37386e90c491fd61f087f4aa6f16a4a9b4ecb88b63b2aae0c6572ce9569e0d4964e8dbb002c36e51e78c92479a768c5292b511d4627587509b430d7c6d04e179da2385aabcc3d32b4d54260289508a85303f4a145501806a5402a9ac05b2a6954f63259654a96300cca5854f580be54f2a63c3bf2bd552b62eb9578a8870fa49b0527f876a49fa9b5d36b0ef21df48de48ab835222aa454c1ab115150661e381bc9deb0bb477a45558c921552650c3c9194150362ee9636a80311f4a56531180de4c429bcc04926f14ff61f4963aa7f757e413353eb8bda17fa9f2c1bf2c9a02f29b7d261037e0244972535d8b9a4d3628b85faa3cf10b42ed91e69c930f44ae04e479c92391c2d9534b879a06f2982c5ed0f621802977c15907da0cda7acc3b52af93c7636887a6898312cc26085b29e131794293963d0ad13bd607c951c89a701442694555808e1552775c47d28853b8602f80f7032205da76ac64327f53b4622f84651dd53b2e02d93ea9d8f4d7410e4ec3806a18e49a54ebf80d22b3275cc01926dd3ab69f288029d5318e4a7a4ea580122b3274fc62b08390a0e02082829cbf18ec9fe4e5b88021ed272cc0452c1d38f6024960e9c5f38bc7104e11850212fc05f439d873a389470882391c29382e72d8e0b1c2208c470a49459cb22514712439d873a38f272dce5b047a08dc74f4e5b9d7208cc7524e2f81c603a47174e599cb23b2c1198eac9cb308ec1208e9e9c7b3b8411d8eb8928b384411a8e0a8d173c2422c8ef4873b090c11b8eca862306ac1ce883306221a2c0fe80612cca4bbcb34492382c20672345c7190cca1a2a188c39d1c7a5a6418889232d1a25121cece3d2d320c442d3859f073a248c4a2847f0bfa396c11891492d1e01fc5668e589cb7167c2d385fd1d865a3c03f8acd01ce396a1cece5f073a0e5418884030e3a01840d485a70b3e06ac75480370102290c30285fd08fe2b3433d8ebe9d530e741ca831108061c74b4c8e3d00c207f4b3281a9035e599ca0f969128e208ac15380b90dae4d3423f8ebf047e3aa272fc06103fa06b40d481af03564dfc48d8081004538f618881af035638f49348e5e9c7b0c440d481af01be38f401b8281017139ae38382a48507191c1418212923706a40d5891a928b3ab41188eca9247248c11f82391d3d248e75282351d710c462d385ad03565a5c0ca83111cd607f4a0096650afa39d449193112cd220ca491c1fd035a06a40d781ab0102507c011940b06da246e491894503d6246a491c1d503c2248a73ac665283139aeb4b81950b4e16b47358e750c7611dcb30948c9ceb0c44735840f2cc639d275fce4b01be39ba74cc471010d39ae1888acd06225a5c735863b2d1a0204a0f940c9cd7)))) (q (q (ReplayFast.packedGroup 6 0x20ec41f88390fca204c46e81b5048e0b643c0429196ba07ac6c581e7157a07545fd83e904920f2463b93fd2a8235acbf287712c3e35047008cc51f821e8c10290351bc24eb427d87a71c224522124ce011c0609246c581eb03e207841da8b5d157a2fec148926525ce373c6f785070b8a1a9caca97311a060fbcb1d8de10a4237e424685e51e5a149cad84291856e09267018e0105220b3c9328dcf0a0e171435382492f0a31dc370c79324da56aa124ce011c060a4416792651b9e1a9c2e28507054e0f1c55e81db17f65d6c1a18c7700ea19ecad59661119e23441dd926b102235043c982492cce0da437042cf8522380c7008cc50d520b3ca0c8def0b825e14b74824f1a060f9cb0f8c771b423502bc2d4190e8237bab74ce032f0a5e2cbc942cf9c06380466286a905220f1c55e81db17f60ac46f097cb18ee13ec03a82cf258a403425f8ff68523380c5ae81d503ce2fec55e83e927fa587c6a09865078a0a9caa084031a0631dc6b5980506860aec14897e52dd161965ae81e7157a07545fd83e92c3e35047018e01198a368463b5843b0c60fbcc218ef503960eb412c9474aadf0ee4ab75863a55e045cc219640b0c3081461e556f8b8655bac2fc2272d4201ac0cc5711834a069c56b53ada75a02fcb88985d8a42417aaf7c205076e57bac2dc6430ebd56be3a381052b5d611e2ed8123308d61660af805d03415b362f796ccb0af00dc0cc42cf8db25af4b8885211fe10b360d282cd059e06d2c2ac67b2cc16046c0882c8b0a731cc1028cc0af9f558c41493d926f2553cbe758518e8234c2b18d63108051e8eab188290f45613e04f92a0a5df4bbcc26c2992c81612e1d782deb0931aa493f5847816606eac22c3af0762322ac21d64d2d8561061da8798b07f14bc2d953558cda4d52b65c5a32d9560f612783b70f7d1e6e1dd879ab07720bc16f58398016006c09e45f18be216cac1bd2af2c9a04f2bdfc58b0f313736b5e8dcd19861aac6ff56bdaf7e1a9cb5e57bfaf7e330278ec3d31e3960d61e983acb05f174c268982f099d60ce32386d28dc7007400b80d08cef1b8c33b87028f071d9c3c152c78fc60eb2145c38705724b1c14558318036005406a48c9901a2322c17c4210a4560b6ab295dab0574b7c9de855a8b1f0a3c3f688250b1e1efac14c60b0eb1609e3a28decaae70f7cab958258e621d62c11c03f026d608639b85310591533ec1094cf1a2d60861ad834b1a91607e162833885bb0aec16e45338a661ce2c0ed63b0ee1606e30c861f0dd5606600d800d0175605e00d80bab02b1d1c2e0810b2b5d604e1dd960889cb123427784e4b017602c681561785860cea1c6d6170719604695c82a4b01f1a8439d87a8b01b198c312580bae623802a67c3511a1505b61f6816c859f0b4c16794cf04cd0b361db82ccb0131cb4b22876eb00f20c41c65805aeda340a3f1c52d0a560b22166c7e30fd2210c40e8387059a099a970c64325c15cfeb2081592e7e4bbab6fd6df11ed600e320821485234a546a0428d85220e1414658018c7a1a2430a8758adaf1454b6b55c78b920434ae357ff807204dabfec6090eb15fee0a882c8aff303f416454e180925382bfbc63d0eb15fd602e80d4afe7003400a8082afe30104a7857ef88ea15eabf6d7810f755fae020803f05fd5fa61e7976508055f9e6b597e58ece37e2bf1c17b03355f861d8826cafbf002409c578f879e5e3c3d457119b6e5c446e557dd8026002405e57db8ee24762becc01f002202e2bebc3cf0ea65f562ea87a8afa700dca5057d1885604d496f57cb87de5f2abe7c5d309a216a42af4d998a1a3662be6c03d099954a61e69528af975d2c067805f03955f26bd9803b05fd54062299500aa530494a9492aaaf8f185434457c585561ecabe1c063010d5f0630b86672d72008abdfc6ad1b955ef622184888f2b0964056948a84c7098c3ca57bb8d525e4abdcc42125bd5ede0b486c2af6b35ecb758d7691e7190c36a4841908223a23b9c66f0ee51fce1df86a911e64f343ca43138fe60c4abd9c2ff2f2a084abd8c05d26ed236632386d49043208446c42a385464ee2bd7c5290ba610842ab57ad8c761a24bd5c6130da95ea60b4816300454c062e99300af4f002406a57a59ad631dc10d8d02a75b4eb458180a319555e8e0058082aecb5d94a0657a180165aa2bcfc3e92dc95e764718037002602e29d6c0a127595e6e39e87c084df176c1e6826eaf331cb43488756af2f14c42d952c784320cda3e3c6e501921f1a2b5d2c70ad554a6bca952905fd5e5617f864b0605164643c888f094a164429f5793877e09b4bc8d3cd0f3559be15e966eaf0b5e14701578f8602191cb60578d877e55f2bc5c09f25895e2605286ad04d55e1e1279770af0b5dc46e75783807204e2bc0c5d90d8a1ea2bbfc06502e15df61278266aef7010c9e057798bde074abbbc7ad08055dd61f49272aee7174c2645771877e531c9e6963c82db17bc0b681d2aedf19b43b7576d87be35aabb5c7670a4e052c2b5573fae7e0ceabb4c3e317f53f065ae80a119893ea67dc8fa9047e3f02bb3c5ab0b3a1562bb2c2f7255d5d8e1e592af05ee5d82b90c8e3006e5c82bb0c5dd25420a043d4575f813a166c3d456d382ba1b0a54dd6d3187a0d9c54d575d8c2e1874375575b87d2100a824c0a320915d661cc8402aeaf) (ReplayFast.packedGroup 6 0x115ca5859238f1a1e2cc914f138f1a1e2c78987791e22648e17a93aca78b1e343b6876f0ac60c2c9e2865cb01b1e3c3c6840f3019648624b991f808209ec9d048d98e3e23629ffc78f0b5e0eac2d2859d1dfe3bb420793548fa71f4c9ff591d8efe3cfac8dc78d0f161d5a0c6c18d1d156466250841cb22f1c9c3da48d98f1e1e2c13e88d8aa2b1194a8a59159e6e117c71159139c463c1c22c8ef2b2233bcc2308f1ab21f15ec3b84f679dd21df47b34f039e06116c2308eec9e073c0c22b8eeeb207640c76f590d9e0e115c779539f8bfa4e7ac85c77d1dbd6426304876cb20f1e3c3c681fb081a193431259058efe3d4ac81c77d1e896406a8585132a2d63861e498e0b1c7172cc71569780c25a5ac7fc1392c3e04fac7ec3c7037163ee17993d89d8f195c76358f986fe0a3ac7bc1cf106563d62f683e9039d609e0148631083d5ba6c1396e8afe30bd4bf8543180be00e4a1858f3b1e64842b95d72b046e08c47db58f3a00611648f958f1891e133a042c05d01095ad613d9526a6cf09ecb5a465d8cba4d9ac29d1492366436616c90d8841700d41054d3db0a634f27dec2311f7963be1e386e2b1db07b456c58eb8bd65692c74d8c329393ecec748fb31fa608c47e158e9b1d208f411b912eb1d344e4119916ab1cf174c2ab51cfa39e457c1189192afbf0054bef58e5878662cc2014c118d563042c71c5570b4217fab66c3e92d9963863d787a4aca3172c9385449aca21b4c3c79448b1bf19ec1aa8786ab3b0af41b5959cae332384b8c43818e8217143c485270bc257d445688af111e49ac29f87970f260e0424c88a0b1bb234c45958db87921eb4b8658d9868a0fca44fc89f11cd635e3318180aba756343a395d28423083c10880090c12502abb0c3d32ec15dae2f3976aab53175cad446dd83521b72bf2c3e12fc963561e3975aadf7046cb7d45338b964faa163c2c70a652cce1df8b32ac1b173cb0653fb876e4feaba9c1a905e65d4c1775701879a5b84b808306b1a73f7c2308ff8b1a30c04a4882feb19f0efc3cb547983fa51e2c66c76d067953a608c94e8b197192421a58c981de039c7c858c79fea038c85853b780d64edac62c06d089d630e0098009017163063388624b17f177495782fd316d5a9e26296a6b17b0cd42bc58bb84ba1a7a7e4cfc908ae3f2a8cfd19f08b246a2b2ad655085d62e6c5098a39fbe628c7fc58b7879e1ea2c5ac39924e562ce1cc838f060162c600d800d017962be2ee87a8b15b025c1d657ebafd64f0282bd0ed0366415ac55c00d057e0484bd95691879a5a42319c2c10c6562a623291e4acdf06acb3758a7adc24982c50d8a123d6116490358a5b1423f7cc51c4571fcd628622f846523b953a629894e8b13f0584ba8589da5fa10b43e286490609626e2ee92a101224f922c0c6430b021b6ac4cd6c10c2a1d5ac4bc63d0c820c02c4ac1f303da28cac49c63f0865624617b9780b11f2cc40518d78b11b1d9c88d588b8b7a16e42db8b38acab0124b2a5889879e1d2c3d4588783e6078c524412f879a04bc02181b8b10b04e4bd95883857e0e941609734b103176c264587f8ab2156c3aa8430958b028c56254e9857e53a2319c74d0c6561f6096813501055aae1e596aa98771d342ad4c05980a30eac3dd2012436117c7f658798aaa0c02c3bc64508595a9e32296a6ac5f0f2cb17587580720c1ac39c0632d2f00ec0435169814a0284567512580765bf2177c2ef2d2d29960cd82f30341298e531835114c93ec60c881ce9f533ec48969125046a09047d4512d9f62090c11c8fa8a24b3eac11d91249f633ec48968231047a3ea2896d16904663f427d8d137225a08dc7d85871b0e261cc11a82411f7d61ce7d7823b225561c68a58ff90466460ab2ac3cb0086011cb2a586f87420e4c183586d8aee073ac35c2bf0232040ac34c15b0af5619e03280672ea161961e681a9295b4a8ca5683acb0a318543048756ae8b07ec1009744b08719fc3c357458c461844ba2582783ea078c5b656e386061cb4b52d7952dc5310600996a4980b31041df8c04987730ecabe8c40b00b0054004813eafcb179c0a581c6ae0f13fcb8357a78c42183c3ae482d87ba2fea16fc82d05bd437682281b321b9501ea0694072bd15e8ea93882927b21332bc9c5d526721e92bc5c1e117595e160ae822306795ba661e81e116e95a8e9ec954f037157be102913cab630cb414b5595837a1d729d6c64b0eb149b693698271a7d49b63a198509da3175c76846e38bae06fa068c6e301a218927e0c0b1024606e23d3c32f0f4d3cb63a3810d1f353ae602e97a301a5237601b937c91a3002cbd3483f832a073a41dc00b0012034a41cc03b0105204e94696a30b65034675c801f01a11f9633d91368f4f03f4167431596b607ac6c442cf8e6a0b22148c34b23ad09262909058848f092412395790492091c957964d281a0f540d4878b143e288c6628291157a045c1678d8b03c22fecc2182b2859f3314124824705222af49e78d412542027c95781052bd21a841ea95411ad620f463b4291a542027c95781052bd21a84a06873b07aa07c40ed8d8b17f65d6c1a1976518ee57bc6a04247849238045ae81d503ce07ac5fd8abd1b160fa49fe83c92c3e55042018d411ad60d0c1dc82bb2fca31dc33d82911e3a0a9c6e78d03300a028c2e3821b062a)) (q (ReplayFast.packedGroup 6 0x127c37f8c5b1e021c447468efa92cb1cac3178e9505121e3c3c581fb0c8231246238ef912ce1b4a384c62f0e563bbc74a878f072e16743c5810512ca3be414186470da639040e087091df613540d98aec8e131c247804965851231443958c491dee1954144862f1dde10dc24289650c12192c4b48eff18ce4f1475e4c679dfa3bdc082884f0efe5b3a4b4c72b189264524b2cc490e563bdc4b28ed91dfd25963958c491dee18a43178eef0f1e1e340fd89650c4a19bc3338ebd1d963bea4b2c62f0e563bbc74a896912c9311e777878f0f1a258c312865f1df613546234c498c5e1cac3208eef1d2a317c4b4c49f29ba39024b3ceef0f1e1e343418f010c4a1c3477d84d512cd1cae3178e95189238cc673864118921cac082862f1d2a0a240fd89692ece646a4b4c1050f1e1e342ce878b0b56157c794994f0a7a651463489690d4e18943418c6699cf31243958033020a18bc74a82890b3a1e2c2d58e3f0c96157c729865519ce3ca429e8c6918aa1a9ca424ce7a68a339cca34e539e3e3d3424d853d18a938fe624862f1d2a38fc7198f1e9c7f38fc624862f1d2a394c24d86ff18b5394e624862f1d2a537472284a118bd38fe62486310e5600cc31782890f1a1e2c37b8e3f0caa1a04a4288c10a6e14f496793451ca538fe37b8c490c621cac019862f1d2a10dc1448f1f1ea2126c622841d090a218401d88c504260984a1287111e953126395862f1d2a0a243c7878d0f16312479086470da61bdc71f8f1f0caa521429b853d1ca71d5c7944c498d1a1cac08297670c5e10dc1448e530cea1204624853d1e7d394e39581052ece18bc74a843705123d5c729853d189225a4240993b0f1e1e343c581fb0506191c72686250d061b4a7abc49d18aa14f47a98f570e0e3d32ca3c6550dfe4fc2729cf530506394a719c49b18bd1cae395950f0b5616742ab8e32b20b09ec0bc4e338e56543c3178e95086e0a243c58e331e526414ca88e45328e1214ca65947aa1e3ca43c59955328e3c82caac64132a71e3c3c58e3f0da565463178283180e3c82ca7c78b329b31243a08c4e980f18bc74a843705121e2ca6e827b0c8212146278c450d5a301ac82ce330e5601143178e95320a391413d994b841e05e4ca4c125017d6416719862f1d2a1cacc828f212a1e3ca43c599478942651662e874118a964660179918b20b543c794878f0f16191c36995051dba38fc3bf8f1e9c7f1c547974e338e5638cc24d849d320a38faca1c7151cad64ee3209933a9ba393ac82c0450c825374b078e4e9c7f127424d950f326638fca8782831dca64147a44e3f9c7e394c3bf8e4cb267543c317843705121e2ca8282f30c8e3d4cca1994109093d5e7ab8e8d89aa314a719c62f1c651cae3178e890e5638ce74a8c5e8e57126c24e8e8d050638ca317c62f32661cacc9ac77f1dbd3d963c599349e1716bc2d2859d0b56236478543278f1a19bc1934e9190ce4b3c7484e2d9c5a1a02317cf650c5e10dc144878d0b4a16742d58f371de63d1432a99230aae3cfcc9d99451d165414304876d06521dbaca2c4370f1a16ac2d28b2b1d92016ca58853d10ba1bc4432936d0cba158c9e187711e7a0c2c11086e51be5650e6278c490e8e307aca0c03b05e6065cc9fd7f3027964ee3938f469e173ceca6e8f0ab2673cfc346c64b0d19645676c8ef69ecb1cac7b299138ef264eac85c78b0f653d96c85872a9dc73b343b1839f074a3b8c19c8237061e30d2377c78f0ddd38b6716823b1dad3a467b28f01324a3a42a82c0452a095e6e3bc868d1e7d3c0e41187b28e573cdc317cf030c82236439293510d12582c3308f3d0d1a3cec317872b1e8959e6bcd885c8c5f18c43178efc8e571a4c32884070f163b2479f81f90e563d1c45d87b50802201c76f865b846e196a785c4a11c8d3c0e7118e9788fe53fa346c78d0f16543cbb387568513114cc9982890d1a4bf4c8948d58f1e1e2c38b86d28d1b1a342298e972a4e1a3c13d88d49d2f1a3474a85af0b3a23649b384d09d2b16bc2ce84cb0506132246ac5af0b3a2354a9384cb0e2e134246ac5af0b3a1b2439284ce8d1b1a341449933322a3c2a346d9330512388c22f8f06851364cc01d828930065384346990d1e151a36c99828929c200ecc01820f327e017413d868d08ae39c406f8e4c8d1b643477b4289873e64fc02e85a500be074c030993308a60ea41d285ab2cf26504c9e8f030c821a3446a83410b060a9474a84551cd23b1474b82891e4d3a561d4839f054a16940e98ebd1cca3a541448efab27b64e497e4f039e0664f2ca0d67932666504320864d1e063c2aca0d9332d3259e401d84530b5e1674109827b099e4bf47818f0b27a23c52b3cd93f073e017c03083a5328259e41a183371d923a6c1868239187159e6c9984530b3a16acc868edf2a160234b3c59419e6e114ca7f593f8076114c043593d9dee115478f59398b5e167471e96b5099d64cec9799331de664e43bc990b3277648c79f59398b4a103c0fd859d0f1e16bc1d5864d326f4d547a259358e4e1eca76cc77d0ef23b64c918efc8d5f1a4c37c86aeb26764bc232845330e6388ac98c77f1db964be79b980d83f61904c06592d8f1e19a438986eab257647476f56cf9dc63b647738e830dfe5b3ac94c029268963063c7878d081e6302c93c78d28955dbe3c6976eb24b) (q (ReplayFast.packedGroup 6 0x190402784e91d2a0a243c781fb12d253747868e430c62126cc8c8861118a181c37b86fb0c5d181e3c7878d284a3c3c32f870f13d61892046c04f005e023470e860701da390a303c03b009e13a474a859d188d106602784e90df9023604684190d1a103c3c785af075616942ce81fb1e763cfc3238779326d1066046804f09d23a544b48f48811b02347118f371de6018c20c93371e79106620c804f09d23a5407380ed1cf2647c7284419809e126c37f8ec903f61e343c7840f0cd21894325804f09d23a542ce878b0b56106411c8c5d0aae181c62a441983f61e343c7840f0cd21894325804f09d23a542ce85ab0aae106479f853d1e8e1c446e144199dbe6504745408d9c463bcc046864b1e6e16ac2ce8557009e126c20286530c521a4c2748e9505121e2c79f865b0832278cb3c8dc48cb714f474599413269181e3a08f3e811b3cdc01d821304f600bc0fd808d0076084c13085a5081e07ec2ce878f0b5e0eac9aa8629009e126c35788c710c65154bcd8e54809f013c20d44d38f161c9c72d404fb25e00bc0278f06883700bc783432784760144763404f809e3c6cc968f3c809f3c6c193804f0836194c30386f91c46134c967865d0c0e18a4017828903f63b7c1218681117e1bc43518efd0c9663049ff865b1d791a8e14480291d3e3cfc3258f0a8cbb3c6c193993489a7194c37c86290512230434082431dbd0c9e027841b0c0e1be43148289064e230445f92cf0de2648c32e84d31c3238acc8c94b11c0e1a8c70444d3b2464b3c30386290512134ca848ebd1da66464a588e3b1d021a8e13d98fa89a7181c36f92cf09a6194c349862905121bbc0fc823b00a2087c18586a28ddf3af472e991900d24e8c71d44d38c520a241d4839f050e0a942698ebd323200a471d99211d3d1a8e96786070c520a24c8999232ede3bfc7b18405304e1cfc45d43278c0e0a24c898f45064e3b24ae08e22809f106c30386f90c5200bc1448eed1c3a013c35192cf1182570476083271e251a8e14499191c8609ecbf893d91e220bcca588e86809f00a432986f90c520a2476d824327e2230446192cf0faa646474f8e43092e647c733804f031e545220dc02f08363c1a32ec5a50b5659b2317d3731e1d181e46c8f3a883711d4c39408d9db24ffa017c62f1d2a1c24779802f08363c7c0468f2912d219743038e4500824f6410986a305e63a24c92885d10ca0a24c8f8e6928723c9c95b87111e5d1a8e020821327b20e5c1d28edd2f2a090c70f99493209181e3178e950e123bcc017841b1e3e023479489690cba3c8432a84070512181caa782f33261181e315991910c61284794859d0f1616ac744855f0a7a329c4f18dc50d461cf4303465d84c23bcc317802f08363c7c31582891e42197479386930df209ec72284a1112e646232ec02f0c5e197413d8e448cbb00bc317841b1e3e1c2421b878f0cd63b1411d8e1f12ce037c734408d8c560a243c7864b12d253747908e450942646443088c50cba09843578f270cd63b1411d82390119197632582132a7a00ec76e82431c3d023670f808d1db9106e317802f1d2a1904ca98641005e3bcc31782890f1e1e340fd8f2108363c9c32c86930dde189433086651e563b1432e93671c8919760fc8631080e646442e88650f821d9432e46ef805e18bc7908ef30c823a54a6e8e45094227ca20dc02f0c5e106c3868f2e88371e3c9b9402f8f1e00bc20d865f0e1e1baa20dc02f1de6106c24d849d0dde1c243178e9505121e3c4b487110cd63d247278ecf04f65374c8f823927b2192c7398ee505e63a4439546ef8c5e3a5431a8e4f256e537220dc02f1de618bc74a8c49083618d47a493650dde3b3431882891ce24adca4094dd10ce39349679918883731243178e95086e0a2420d802f18921bbc3178e950c6a1c243c586ff1d9e3d5411c8e5b1dc931260178711189200bc384862f1d2a10dc3c7866b1ea2039c633991f1c7608ec4b38e0698cf0ea41cf8e5d1c6208e413d8e6127b25d4c05f4c498dee00bc3888f510f1e00bc3358ef301c2515496788c1189119ae14d866b0de93126779862b0caa18bc21b82891cfa259c71646fd9d2a25a2017c02f1e79106e2408d94805f18bc7798e9509aa00bc20d8c490c6a3d2437e8db90c5e3a547798437005e135420d8289189218d47a486fd1b3612142ce849d1c9e0104623c27b320a083c64c80be8c6b1e3c3c59832883718bc74a89690dee18bc74a8ef3086e00bc26a82890f161ca420d860929ba18d47a48e4f093a51546c88861090a222c01d8511042617cc15687b68c6b1354779862f1d2a18d220dc4d51de618bc74a841b0c6b126c6de441b89aa3bcc3178e95086e0a247a4841b1c9e1274a2a8d9110ba1214432872b26da39cca388ece883718bc74a804104f64e840738e72805f13543c7878d03f619040178a050c4900be32084d505121e3c3c6878b0cca311c3698c491d9e4db443392cf29ba393c017849d0836107429b86350eae3d4a624c49b0df636e2623c64105121e3c3c681fb0dee301c24d849d32660a0cca14c079b7236444f086830c4925a63c7878b0c8e09f436d496780760174240808692cb1bd477d472b80ae135ca3e47098e56259472082831df21c2474280450c5e3a5413d994b180d259639589651dee1c2474280450c5e3bbc74a960f1df2) (ReplayFast.packedGroup 6 0x1d9428c86030bfa16943d8868c912f169c2ff486790ce3dec071901c90cf03a406f8f8c90c3037c0718f788fab3e2c074901a8cd72b34717434d869a183c30b8688897b17ac2bc434d8d5e277433584bd081e103424085130faa0d344e5851309d228bc4f98a05076a1714353848d2c125bac0f588f7130e24dc43e8d930fd50d364e189fb13d628942e2840d08265bac4be81f103c207ac4868953125a561cad495510ba20f444d58a09133e25ac930834d057656ba3eac5cf0f1612f4346c9cb0822104c48d81e10b6617b44af466b8d5e2774207840d0a32120225ec6af0c2e183c00c80110faa12f43d882ad0556180c109822b0a32258c0438fa8897b1f54008866b0c061a3443094430bda0fa4c6a937d0bfe100c2e784bd078a219c51289ef1262260405186ab20c5219e461924890c3007c33580190d1a034c30e860f10c2328436b82a72176257c062898c90c31a3400f866b0032034c30e860f0da6492485d886110ce254c06389fa90c32784063894a8d1b19ac30185cd0a2617fc43085ed0d1919ae357840f081a19ac2e6882327021204419466b8f5e1abc30e860f081e188420686d30cd612044ea89d9139a1a9c41993810b961d5c4e98741248919ae3d7861d0c1e1b4c45d866b035606a479c889712a6075449648bb8f5e187430786d30032007c45d944301aa0a9c79d88c5945e230e46189eb0d5a25f2461c6a70d5225da45dc61d0c1e1b4c00c801f01a63cec44b895313f6031c736489793e6219e3538a2e8fab1f54432c4010c051f562078011081a007c20083fb10ca121c28987d529b6065cc7a889724c2219a44bc01f0ba2219eb41893720d2028c0ea894a90cb1abc008886513aa218434685ed0bfe173c2e885cd097a27649be8925139a1a9c051907690c31abc43048658032007c15580d510c3510c41947d5881e0064008840d0106121a3e0c2bb2b8d1e662f5857a8ecb1abc4ee473f87d25482377c78b0f6912f630e860f097a1bba39ec5ed0e5717442ff470f87de58ea37ec2650df91c262cb92608dff159481546af8022006422980870d5d1bf625089768d5f103420786fd3142114c30b860f0d0e103420786fd0d5e628439098f28dfb1abc37f86fd0e421c22386ca0f0e8a2692384c40f081a628a37fc40d081e114c30b860f314a1a1c7fc46fd881e1034c7946ef8b9e1b4a357c40f081a1abc7ef8fe708aa3fb2357c40f081a1abc22e846323b91abe207840d23ca116490046a38f221eca349c3ef24e51a3600c96d08cd7104420985f70bf216ca332c4651fc9197e1b5989e8cbb1724ae296708cb70fbc0e746538ca6278428189fa8ca713ac27b89ea8c6b1454b56431f806e5ada000c1b30316000218cc31f063118c630486130dad18be085810715dd181e6128ae3021229822a8c7532b39152e1df86a90b761e6228dc3c726dd106eac3981c8833190c3ce93be851319fc33c8b76831b1564ade855a811b1df4907407d8972190c21685510a961c6c3ce94490bee146a029c05318e619e462540538cf619fc6d3404f806a107a017c5cf31c100960278f1b0512106401288231e8d009620c808d2a1e3a2c01794e105ea3b7cc83865105124bf423d847908da14647118f371e0e18d40c680250486014c79d807d0c521f5446199030d02199c37c8f3c88333d947a3408d805e19342ce878b0b560234a82855b2a166404a8b85150f663d1a046c02f011a542c23c80e5b2563cda046cedf005e023423c991d1e6d0236017828925fa023479b991d0f163ba43938f02811b00bca708397074a0c0c096808b320e0a2476f8e2318a2199411b8ec8809f00bc0278e3d1e75013e04684e9005e641c32682890f1e1e340fd993d2d6a64e4027847d301a197c70e8e071c52127c37d84d5180d013e27485a50b3a17f401784e93272545cb5a80e50836181cc83878b0f66106402786670c5d03960179527055a13a4350878f0b4a1674318866b01c918c6274802f2a4e0ab435099070c62199c39486478b4a16749cf4631805e13a4c9c95170836181cc8386730e2218be7b38f508c0f00bc274993d011a11c4711408d8d4213a401799072a4e16942ce8073011a64f41568683091219a4072d39f0e51023603984e9005e641cc9e80e50df6181c24486690119181e32f8f3c81cb00bc27499392a2e106cb5a993d01ca641c326840d0b4a16740fd8607301a197c2fe804e8c0f01cc3c785af075616942ce848931824d547718f4e81cb13a42d2859d0bfa00bcb5a802f0b3a16bc03984e90cea1bfc350878b099e545c20d87b32e82039220dc02f0c9a01242ce85ab2cf5106637f8f5081cb316c24f8e56811b1bfc37d8f4a809f1e2c3d98e57009e127c6dc404f9eba135478a402f809e13a4017807308366034046848b27d10236046841b301a00bc02784e91d2a03940758e71323e3932046c08d005e013c2748e9505121e3c37f862908323af411d95c1064e22fc14386f10c0e127c72094dd323e1824732950912c9181e20d980d005e01cc02784e91d2a0a242458c448833013c04686ff005e0a24c9492cf11825704764408d8832013c0468ef9093a393c01784e91d2a0394c8f8e72811b00bc039841b301a013c274848b08366034017804f09d23a541448c4512d23d2411d93e91d9d00be046802f301a3874a9d82611dda))))) (q (q (q (ReplayFast.packedGroup 6 0x42aa31ac7b3048d18be29382d98b82574a16bc03d085d00b6a65833b044d009e013870d0c6a00b403ec78d0b4a16ac5959902805b4fa4013c70d0c6a3d1c46c802d05ae18bc7648edf004e388c01283a90b5e0eac1cb85a50b3a0e942d584651d563cfc7798649292201f447582ff1d163cec1428e4705a6099460140279c4600941d283970e760c0446c845f1d563c1c013885d0c6e1d943fd94450de2016474d42d78e1a18d446c8f4705ae254c38e87271dbe3cec2d7859d323a524478d8ef309920b624a9cf470f161ecc386863511b231343c58c4f1e8e1e3c2d2859d0bfa208c62286a71e761b4c321992a85af1c3431a802511b20b5a016c02d1e8e1c9c31a870d11b20e5c2d2859d0bfa254c4ac943124c22ba246cc02512be2364753495f804a08fc11c8ea292b316941cf98f692a764444a994913255254e01e88f3ade6022a16bc397074a0bfc60f88f305ad2546ab3857a922f16942d5976f321d00b63868635004a0e5c2ce878b074a16ac48b802d28620bfc357990291e71e342ce878b0b561d643ad86490ab11abe3ad93bd0ab100b64a588d90f1e16bc2d2839f0b3a1e2c1d285ab066e3b7c7648e9b061a016440387fd0c5a3a2ca488ef31d8609844798f3b005a391c0e788330d5e64340e2806326ee39b24a5c0251d55245e31a992b0e19236611f82351d75217676f82d51e7d1d961d2839f06723b7c76487651e891dde3bb885d190e1a9c646485d8d5a1aa469347779a52323c3558d428ecb08c4b2b470d9e6e4f447a342d98936311216bc02505b23a9c75a82d71cfd0b6674782d505b23a0a377c63b0e2a1b52357cbbb0d522ef231acf4709a618d2329c2872615191e012823b04823a8a31acf470802191a317ce2308ce3c6a310c4010ddd187664080c716f9185e6ed8cff0dca37ea307c78d0cc21db2303c49b186112862948556893f0814135449d9f963f4422d8fcc882718bc303434d869a104c82a849b2099104e24f84a123c90d3690e9063093a47b2008c34d0022288a208c74124b100460fa8010881f224443d40118022272a027c59d0b4a180200cc5972d5100461a68a23082618d40f194190022165c64c97a7009e5d841a684112f4e1c343d9924e8023013c0089265283210441a688d91386103c00c86170f664942207c4110c3a183c369834d1446194c4ac89511296254c35389aa80430f94207401f86d24c3a00cc76327fa25d44d94011809e0a9c01080190022007ca3c46178c2e18849fe876c88270d343b28a2288230ab4027440f86d253ea206cfc7046609048c7404f8c6a185c00c8917009e257c115404f922e4ff430b8621009e1db44ba404f922e4ff4008860f0426013c4d986170c421ddc8df9151230a08c44b7404f922e4ff44d986170c421ddc1f481ab0022183c10984110042006400f836f0592261c06a804f2f4e493438683c9284d013e1b78537081e0064206801f0d5e45448c2920f23e2104c31c8197009e400442e82332835104e3078621081a104a4c3c011294e536c4bcd00101c642e24bac36d02b20cf24afc61700326134a054917869a288c0f1895e918b16ec385d58f10b51bf62dd958f0a951b6e0ca857e8c6b0d3451181f3122d13c67fb8233230110461a68a230c3a183c207840d0f161abc38588c508221b6c27884810c6a1c8c7aa4635869a288c38584110df913c630e878b0c1e1b6c278897513b227343568f2088230d34511870b118a1abc2ce8411081a13244ee87190c6923162ce878b0c3a183c36a964911891c2e35789dd13e6596c385897905611c2e4c3878b12f20ea41cb839f069a1c2c30b801900220a94a36940b0f6655024c3c78b069a25e430e860f0daa27cc1cb85a5073e167400c8411081a007c4c384d12fb2148c069965b039e49840c8974a930f0d34290897993c21c9c207870b0d5e25e44e88e7d1e2a137c7ae49798e1627cc3c5861d0c1e18d436d89871cfa3d747aa84df12f127ce30b860f2d11278600c801f2845261e20787271e291bf6008801f017a00943c5840d12f213e48a48eef0dfa39124bcc9ff13c21ab44bc48c58c3a1e2c30786db0b3a28144628f20926f116c2338fda8e271eacb8696b08e171c2c1a68a2289fb127483544f189e2278427e89d089e313ac27889cc8e175d740fa89cb0e1627cc3898011003e1c441568987017a1414052905e8e175d74208840d0eca1c4c38598808e271c4cbae476583da24da386c7650e1925660f189588d17385c34549b393661d9c50d4a09a3d23f8a345c68b2cd52816208840d09d2132432949fb857a5eca4f7c45f1fb927ae43e88b293c71b14af449d58e86475a4e9c3690805270e30786210eb2599c3ab49ab8e82148491849a58eb258e24cfd40d0e3a1ea24cdc5c3131b1d1494549818bba0f54af4970d0d8e4f924b2c965233e3f424bec7ad0d8e58824bbd80705b525ae3b3917092d30f540e048c78786231a4b3d6090d4e23dc43e84a692cb3f2422f84652335258e3a088f092631eec123492d86aa086c8b8492586be57ba478c3b511e1246e1dd95b8921b17bcc3444138aba1d6420684130baa156246cc78b0352177494647658e821d92463c2bd06d20c0a461c2bd06d20f9419b48bb89d612b23b2c74313351a3645785f4869b1d941a685190c061ec434685d1139607ac49b468d869a) (ReplayFast.packedGroup 6 0x187c36a86231eaa243c4b0c9a51321243e00781ff002e00744878e67139925064a086a903c21cf449c49418c22187c36a86231eaa07840f889410eb249644d085331c81250600781ff002e007448789cd07de240a499c82301a62486123891d83ea271a47fc8f511f620c442c95dc90c30d6c1da927f26920e0cac0482381a638ca3dec0d305661c4c308861f0daa18640078017003a02e443087bd1ca625c449086a90142229c47b894111fe1f6c46983ef26c258ec4dc80c325b613ecb7580f120a6416438289b508be208a430ce530c22187c36a897112421aa4050907681a7034c1e283c707fe0fec389861f0c221b54007801d017207f40fd88611db2473a430c961123a1aa483b40d39dae24cc95185a510c2034c00e96a912b524ce06981ab12b5218606987130c3e184415386d5126606ac4308f3892671c4c308861f054e1b5476b81fd254624cc4b68ed91d463b3c1188ee492671c4c308861f054e1b542008e9b1eaa1aa44b040d392663b5c0e18017003a034c0fe81ff1b8524ce0e18ed70c3e1864308862301a2262430f86190dda03140ea8a01254606a44994a01940239e276cc6a913053b5e31186110c3e0fa430c83e701a20f941fc81fd135e256c4c4896d018a086c84d4e9b8c3218440fe8ed71d3608d43448f50921f0f34092890f25553b4e1ad88f09d970fbc7364ec9aa4e01142ae4ec7a86662f2762c5d90f510cc6198832b0759015603692da800f03d402a80068e131c240e74ec38c361b5a760c64d2a093af6004844a9d770254258932a91c316ec3a188e110b53ade28997729d6b0f54c5747d386da1dc2014c0290fa53ac6006800902ed38fe2e98e3e9c331eac70c499b821a266a757c1ab2e3d199623086649d0316847404db98072535a623c5ef188d29866dc8a60803f0f9400f44a18b9612822a8c3cf0aa1235631d88d4841718e41054eab8c7a4efa4b7c39b12dd1a5e25b86969d4f1af4a7e4ea3804a3ac2706c0251c193a7e0128eae9d37009475b42cd877a0b3274ad74f25210a2e1c1828a9d2319bcbe048a9a9a222a2747c3c92c193a36c3b965493e70f344f94e898746620a743c5e52ded3a161df963c9d070094a7b4e818b5a54da177c02505dd39fe1a1912c92df0ea44b74e7d858a1ce2739c52d0ab139c61618153277139b63c598349c671c4c3da4a018dca2802389c7131c66271a389c71303ea287a734c3450576612a719c7131c66287c0f1895a9cbb157429a4e1f83da24ca4cfc3d50bba267a389c01d0b9e39741ea8e1f2b221c4a733c3ef2775387e733891303e2387a733ce1f07e239741ea8db91cce39a41f79761056539a670f81e112b5387e70f87af138d387e4e38e5d07aa36e4aa383e72af2387c1584e678c22188caa895949ccb0fac1a04e5d9cba256c730c1d51265397672d8e3383561e2c7194e5b9ca6271a70fc7ab1c3d395e7dd82351fd139560ca857c84030dbc1004e4787960bfa4c7c35b06a2263a44bc59f112d1bd637a8728840308040fd8e469c9307f410081fb06860d941ad8339122639244d34e5383d624ca728c5192701384e11a8e129c9b17043a097189c930e3c723c2ff025a5d12722c7610b9655d2721c2bb302925a62ee89689c831d0c49e4e3f8a2a5a7a71dc47b0ab926864d089998e862662719c3e907924a8a718ce311f9e062c7cb4e31831e062486d4e2b9c56060c0c490cc9c573e5c0bf8fa09c13063c0c19106870b23dc47d881d10b25f841c283f292130e5c9304907936a07c448448ff9c1223fc4834e0983e2079c49048ff83d623fa4a0ce091c562502716c5cd2b3d38ae0f5891890c31aa449c47d590c21f52714c3dd12b5381e0d385e91c0d387e007801d2b225c3405e4e1d8a2617ea70cc5cf26ba145c36295cc9c2f44148a24e0983c207544904e07891a541a6e2c5130c05370ec0d82a49b7306a43c583d52545282e28993f4921f003c00e80b9294a02f2482c9050e86243a4d0c9a10e8a282a6d3c38f066d26663a08998923b2584050891c9b2b13b4ad04d938ea653aa6c8c0a501462c22694d1b90ef64912693c50f09f22ac2551c5f31546546c5534aa389ee140c55140bb8026002405d4bc182960d2c3b383e11781339e15e86c2991b10e49074c818f1217044234c6787de4d8262dc3ef180d313e31e92d2989b09048b04c49878e1744aa28c4524c1257e939974f12bd311e29881650af93116c7a8b2b2885307e2ad965d0aad301e2f693610022073a5dec08100fe008a595c091007e0042574d273071e06fa530c5cf0bda0f5493095452c9a4d840e78091002128be034844a944b1a54334862494476324c634a1b899a4de48a44a0f8bd651da390c7210d1d281602196a7086a19243d446978d2e025424a4011802249d228dc0110a3527fe00896cc93e70044c5349e180225c024eec0112d552766008988893a30044a5649cd802261924e5c0112f25270e00896e093670044bd449ab802251d24c3c01130c522a600888a892eb0044b61425b8022096a4b7c0112d8d257e008936e92b3004472446b780221ada373c0110dcd254e008966282d700440b548d980224b8a42ec0112ca51d2e008874a8ecb0044972470d80224dd231bc0112671050600881408c4b004431240238022008a26cc71928a5135e26c90b509ae482a26cc4d509b2)) (q (ReplayFast.packedGroup 6 0x125c271851f27e913fe27189d709fe101420484a3094a1aac04f87eb12fd242e75e842e9113138c27f84ed139d20ae0eb89348ff34f84191860289c724a428c84e3145119761da85c513fd138e50189290ff2197450a890b09d2101c204893514c20f5c1f683ef1362262c1a880c90dca138c4448859105663e49a74a159252144c4f8865d145a0ed42e28a14942f07c448a4a15880a102428389ff8d4e5714b04492992161fe49fa8934921707ac32e487d939622642b444ab91ee21f4255465d8cba24a44e48a2d13fe1fe42f6860314221ec448547f98ff225724ffc7f91107220c4ae494d8bda1744300492993921fe4494465d8ff213a428985190cba2724494c95d12031ebc2e793ea8cbb272432e89f1080a101c204895d2886220c06185c70146129443b92d509c2179450c93fd1147079c48a488392b624d232ec405081227f44ef89f9129a1a9c4ad865d12511fe63fc81e113911fe645185cf140627d43c887af1b8a180c2ff89f109d217ac4ff88831112076c0ea80c710f21fe448049f38a324f82451c1db1145270605680b300c6008a4b3c5d10bf9249e2e68e1c9147078445185190c061ec44e448a3945a07840d388a31422168c2ef892712ce55dc08289c113d3284c2a3c789080a102c20485c10e82151a4e0d2651422168c289966708425b6c9708e4492cf144c3c481a70816102449a85c9114223bcb3886a12db655ec5094927945a078445185132795242e4f883c1080a28a42838966914727d4451890b09de13ec4f4490b93be141c4fc48a3834e102c20488a3136e277c485892713fe27cc640888291471e240d38405081610242e288a110ee128c25286a7013e2704aa388a292cf028c4b34a118b9a4ba2504c30d22f5280624888d8924f5064451c8a30b92171449348a38f12069c205840911461f2c4ff81d5125127fe2038409018e13824fac5e9140527ce3c481a70816101c20489e513ea17142f480c72a96228a4d6c40508161d042e093591eb124be3a085c10a7d24ae2058407028e15a248fc73b005d24064808a15125e2444bf283c72a8226b2480c40519420f2435084a7013e551c49589012fca550448f45878bde56922a4c3c326c515162a285870a9127864f080c9018a2f8a4f0ccf5018e2e6a4ecc91303a5273662b8c0b0d5631ba4e5c4090816211a4e3c4210ba6049cad48823293214b4295885d015a260c341848a93871ae431249bb86a20d5c1a58a8693732ecc0f18d48936b17b449981ce93670ec41f949af87aa626a4d5c24f2d1a57e474249a7a01e474c11b919481133ac404449a5a416159488c49a193423f3c1199134934308c411b8fae9333011c21946e3804604dc09e80ab0dc526460229802931f0f440df498984a60a924c3c399254d003e0078b2a9307003c5de4975801e28924b8c00f18b525b60078c0692c3003c622495f801e257a4adc00f1891004600780108a37003c28d4959801e27fa4aac00f13e5251e00789e09283003c4ec4813801e204a49ec00f139524e600789c29267003c4d94921801e26aa48ec00f130d24660078e909153003c4544913801e25d235bc00f0d6d1b9e00786e6921f003cb32416b801e05aa46cc00f11b12176007885c8e97003c3a54765801e1d92483c00f12b118de00786368283003c0a04625801e1892011c00f004524169a187a492072f9c5a581d71afd208e71f85a92f711ef610293fa8ebf165c0e747138a32180a311c5a10abd187e2e893e08c3362cc7d883048c2358b4308918904664012308c241046a3f0a206c7230e3257a2100cfe3141248bc2328ff683f75cac8b9913f04663f62069c231231d03468e59173046a44fa028d18722a608cc801401d881a3f1c899823b22b9005e354926e801f1c4c3088623003a014410082ad002e100439183ff07f21c7400781a9254616742d780272d6238fcba2875f134264ac7a640178402003c1e38051002e188c308861f05561864068896d055a07ec4c4898312b6078c0ed80c5143e244c2e895512a8210444d3876f135e285c1028767211d003e38980510402005c311861112da0ab400781fb003a02e47308955127224640f380a11206034c49e8e41040a1d6481940d384021c4c06940178402014415583e90356005c00e80d52d524d842d292a3078e387c50f4201923a080236ac5bb2b1e5632100c201143d1b4e1b1896284031c4c5158201122607c44e342018402554472d420180a21c4c30886230eb2271c7298201133214dc36a420180a21c4c4e38e530ba2104410086110c461d6436986d58ba21ef436a85fe8f7b174439385fd0dab28442d093dc882317ac20893e08da7170430c86230eda38a44788e49131d104639385fe8403271c1008e5283ff172c0ff420180a207f62e885ed03fa4faa0ffc5ed0a6607f639385fc81a70f0c1004051944e01443898a2a80a31c4c06987b501a6396c38980d30daa098430f861103fe07ec1e892650da60a1449086110c3e1b4c20883b5013e07f400b81fb0f7a0b2caa888e3120e1a9c283966112ce457c8c9900d046a00d410581f100a2119475647bd882217443de86a703c24fac4a347bd8c22188c3ac925903e226840de89048823184431189b50d4e1044b3389608823184431189bb0eae104236ac0d30e260acc3de8823126625044b886a90c22) (q (ReplayFast.packedGroup 6 0x22343fa809f08d6178444489e512531414438468d90f21a32444c46b0bc224bc202840b0a82223c45788890bea14144ca446b83ba281c4f3846b113f13bc4fb488d824a049c0ee888d024e049444f8105125e24a40fa89bc92531784202840b0a82223c45785050be91fd6092812710ea1fd444fc9e5113e26523fac125024e07743fa888d9252281a3fad2c30b2e049c2f085050fea078c1c0894e8feb07741f481cf0286064c3fa98d51e2e1c9c290487583ba1014205840713da287428285e10b7224ac0828127141a1504235888d013e0294442897f0ad20f440a181f503c606fc4e2887512ad24ae0ee8a1d127e63f4495493f83ba28742dc85e10a0a101420584070812027c2528877110a15a40a181f503c627142798956925f07742dd85c513cd21be0ee886f140e16fc4f34929913e267243dc87b112224ba48fc92109e521be2db85b913c91386251886f0676078c27094190676247c0fa8942923f50640ee8405080e06f4c23942f07220e3c05696fb1242008c0e5806900ba1edc8f18feb097603bc90244e194260cec2f0891f125216ec2f085db080a102c203840929a2611c0fa889f132624fca5492c3020a02b427089969253255c5068929125707d44e24929b08e16dc2ed84050816101c20494a92586041405689fd09c3150449084f9111a529c96a80c309c1247e0f1833a91470fbc48981ca913f1704444486f8946227cc6d9419255e041419d85e1080a102c50985b70a82223c457886f2be9227e0ee8a21113b07d44e444a389462452441c4f3129d21c643885f490eb0fa43af487193d61292437c50f09f227e23fac78913d11d8e3dc82468acf0f1c1f4895e8a8f0f542ee8a0512d2011c2aa84350c8a3ad229fc9331dc113ce1f4875f2951138ea2b85f4894707740f98a2088d307744d689be867728840eec4a314320cec23485671252077427184070812276c49a8883078e280c06387f51e1226c40a39541122911ae202840b0812273a19dc9f10a8e179c279833b028e245219dc9290a8e179c279814b13620f940a181dd0b860694234836d2a82589c1c88a2d08d60cea279c1dd0b86069449484050816101c2b484f311321e244478a2d123e14fa2a3c95d0ace24a40ee84070812510cc7a80c302863c2450144698ace151c49487af03ba138c4ed8a2d126a228cabd84691315151e49481dd03621744a5481050ec627c444181a70bce151a3b1c9290f5e28b22b3c92909c6159c4ed850d1145159e274860288d71e243b1856688d349ac43841dd83ba27242358a13126a11a40d284e313b6128c50c86030f5e228c5018a2d0f1217244ff446989c6276c2518a190b96079c48a8469145a1ebcb1393eb0ee226c44ae8a030ece052c6469543223511a62518a1909c6276c0f3891509d206943c485c908d2257429988a313fe280a234c4a31432138c4ed84050816101c20485e709e6159c450814b10de26c44c5846906da228c3be91c08acf102c203856688d727c450981b109c65064b33846b0f5e228c5168883122a276c4d483610cf21d0c2f3892b113e1e1a235d4190ba206c427185ff0c06220c48a89db0bbe13a4495889d10ea11aa4f8c4a3143127a62e284f293af1ebc78e49cf8b7e1294207854093171014203898a930b17ac3d8934c925f1014205892e9277173428b85fc8a8b123c31244ff8ec6272a251c5eb09fe15142e885ff125221f44f8895b145a228c2e284e310661a9c28084050812128c43c88cf2e0d228e3d88a2890fb173c3d785fe89ff13fc2a2c54503aa24d22a2c1dd139225749fe88a3126913fe2f585cd0bfa13fc2a2887d125307744e4487d8b9a17f42ff895b24ca0774202894312761ebcaa38957097612fc35491ec8a8b17ac2e685ff0bfa07744fa89c9034e06a427180270b9a17ac3d79547295212c408285b30a5227a451644ff8a2e28a20eec1dd125113ce205840710f907760ee89f1130a273c4eb89ad145a4abc08284f329a2285a279c4051352280c3a284f309fe15124ebca17142626144e786790dee0fc4af187b513ad26162e881dd145227c428b9381130927fe205840909e61794450886e93af101420392432422500c8f944f3880a101c33c84f308d1272e2f593e693672364011842b0ab1268e01385b2894f06042258609001210c20eec4a703ba28a43d589850e7a24a24c2c1e112b925c62bd89118cda0c22253c4a703d624d45018a2d2dd626149738a16894f129c509487387a21fac0559261016225c2415c5cf1055129e0ee891110e6129a488c49709c62442494c1eb12692446202840723e64844217842d001253b2444c405081656343a3935890e71eac514482b8f5617fa2b3c9cb0acd11ae202840700ee11aa32ec60b092913fe4478870894f26b451641dd91121974253892909fe077448844ff939e129c444865d125220ac33c83dd2aa2268c1ad84ff141a4b9c4bf86ab13665afc38244ff8cf2101420385bf09fe11a4439887a894f20ac44489cf13ae24a41ee8405080e19e425386a12fae26a41d7835b07e6215c43a8468894f2224415840513fe233c43c84a693ff5c1c4e749d7880a102c2038409142619e42df846910e221e444784a30a7e1a8439d8eb4939f138c4ed44a7b09e129a32ec40508121972415c82b1251262e33c8468925307ac49a895d0dee) (ReplayFast.packedGroup 6 0x68cbe482bd057d0c0e4f288f90f9a273408295cf06060afe15f819d034627de02f817a93cb281cabd8de6939b0f042e481b503aa28724aec9a9054e1f020d8c9a912ba273444f81b0939b37ec4ae89a9138e1f044e685ed14220a9c4fb47c1938e25744d489e50f82227c51447c1938e1f04514c1d517e928760508b82942707545ef47c192ba27944e385ed0f8237ec50889f6940f55ec4538cb493ef32fc6d288a70cf21aa428692888f8307744ae89a913ca17b450880272b0e510c1f489c7078a281c5098d3b1aca27dc3e08de89427561c2f681ab0b9a5aa404c8097258e16ca503c5ed14221734a2183e906de281c45c97a12df9281e1e283e903565aa404c80971d120eb24f2c9c7135227340d882ad03aa27920d8c95d13521ec44e381b103ba0fa415685332c3e02fc4f38a130eb641ea4e6c9cd1bf527f62009170939b271c1e08dc930aa31c24e3c95d03ba26a44fe89c716ae5064aa89577055649945098105139a34e46f38cbd18de0eecb12957c939b34ec65f8da118e1271e5ab895d135227f40ee89c70ba255441e382ab139a0a9cb5749cda8321d6c50982a7145227340638d2d196237646d08c60939b1b6486490c308021ddc4e6835f214127f64ae89a9138e2d5c4ae81dd13525064aa8875b2aa2506450980d7137a43243d880d90c2e43124e3c95b16ad26a66c381eb1b0e07744ae89a9138e28942f683ef24e6073c0668921308e2d5a4e3c9fd138e2d5caa88a2b25ce287450349fd93fa21cc5ab4a2b83c228a65ef8bd52dd62e0a513c3c10b921a9cb6f96089353361c0f58d8712ba07745ab89a9144b07845fa4a0783c2281a4d4d551135217b4ac38a21144a17046f44a25942623c44a483511a1128860de942f143f0e3cb724a1d8b8217146df4a19863e4df250bcd8703d62d5a4bdc351269d25766fc81ed16ae078c5fa81dd142a0fc44bd89f912b928566fc81f51b0d284e69d87471bd128361e88fc0940f25245d549ff878e28324fecddb197e5bac6e4497b9b0e37e40f68b5703c60774a0c89fd12f62e5c5c18be9077e093cabe89e511ee4b14a68881d013e2eac133820516e525ee0f189fd03ba50641f48a07258a5344b7285df12f627fa506c80513d65902503ccbf1b924a1467f4a038b0e4b124fecbf503ba50644fe8ddb09f2178c4ffcd3b0daa37a24fec9db2556049448fc0ab123d27e62ed92c5308e52a405681171242228a4fbcd65069634ea2c9c5932a6127d633d835f0f0d27c6a7084d0937b26f45cb80c917bd27b61388279075927ae2cb96ae93d31d1cbc349e793ce02940518b0093cf32a40508b3a93cb2e5c5ea92851705277e092819c93b7048c05898fc83bb077455b49cf8a321d824e4c78d262d271e1ee8bf490e7174443941dd83e226c2003c1dd000d1f0e0ee87c286fb0324372837c93632adc4d889c689531a9c25449c783ce2d5a1bec6a70a0e4a4c380837f06fa49e24dfc24f1d0926c64d889be938b11e42ab495d9b92376cb75895c937f076c5fa49bd818a031c67849b7aa321f1499f49b1936225fa4dac3cd122926c64ad8d86935b0b0c48949a987b633fa4cec9130f29265e0f68b5692ff25fc6fc49958bc62aba4c9c4f90a0a36d24c5d2c511564ccc0568933114525fe0f98ab692af13e44ab497b89f2376a4b9c5e31bb5257e0f181f314ad25761538cbe92af143c6ec494f857a4bba4a4c7431da5250e15e973e927f5874113806b294d24f633d961506be586249ac35b123524be01093b7003d24ae2f6882a92530fbc63381cf02a2244a48ac5d12a8a498401f83ed136a02449b048bba55e003c95048a18bba25f2284c5092e71227e2e685172609227695781172542593445180ad1241223610795631d9122261da929291071094b21433b8c9210b20eec1dd03da0cea43dc3c9127921de12c893288d30fa42f784690e7d074e2f7816b03a521d69478e6890e31984437c5690d11102e25d8546880b0f5420591e7080a25a23fac15f2542161e05680b3004515a631e863b1d6915060de838f2c75047e08f92ae89c3010c52c44ab8a2a271a098c09103365c2401b8022823f17bc294811f026212acad3816b004611142c344ab8bde14a42eb81a9039a49cc574816b073e5132251c5d724e1102e02394912b923ad2202d6a71d6907760ee8a21080a102c44e446b8bde1cfc1f492a1255e11a600781ce8817102c0f9891488174ff40f1895c880b101450c44098bc622ea203c53102ca0474a514405926a0cec25184e1080e102495785e1080a102c082812710de27942a0888f115e21dc2fa4409894613842f08407080a102428285b92542027c438440790ea11ac20384690bc224bc202840903ea26dc28285f5095a22bc4b9887907a258cc2524469880e11ac43a892f03ba279c0ee89bf08d2281c2eb856909561ab4973897a8957101420484ab308115a60ee809f014a07041e8897a880f11ac43a892f03ba101420498fd013e101c4f38569113e12922b4c1dd283221ec503440788d663f4a0c8875125e1e242b4892f0fea101c43bc4f913bd101e20381e31291101ea548597080e102427983e924e6050c0618f0913bd1fd62f098fd013e101420489288ad3178404f84050816101c20489e50a0a129443b8885114215a40d38143110511ae43a892f080a10240828127024a)))) (q (q (ReplayFast.packedGroup 6 0x540c2bc4e8d8c12530a742c5ad1cc133de0638cf69cf306b497c4aa98b7616e45544a53950603140648a529ccf26847df4e6580be5d2a730c5ab30420eb272dc0c719f12eae12a8baa9ca700941e282712a491e6eb00879a9c93639c17e92de9b2717546c94e43890200f42444e418cc250da71fc42d0c923a32719c5290af201b49f34e2987b22efa70fc2f52c9d3876331857e928317644a04dfd89f234ba597c5bb0b7a2cba6fcc7431a6925c60ad85ef12e24f7a6cdc2531d95142e27c850b0a1e366a6f4c03d2881379e0d697969bb700f4023819a9bb3542cae482849baf182421a4db580ca4baa677c0c5018e33ba683c15f02aa36d235dc6bb2a263ad2542c099092926ee54289bb1a0d2a164dd8a849b9305bc0b380229b8711142434dbf99ee031c5ce4a8586ca0d6c5424d0795220d846834d839b0634643a08d14985b0d5c6164db594ae4a826cec2c90c2a502a6b2cd651da135d62cc94ee8947592c9de84a29acb56f4b784d638c12198421a84868d9f0af41a046bd8d9e1af431249f1ab5a27c269cd8031a6f53842434d2d9afe03246714d098e82150a658c50f196133fe012972e93df3fbc33289ef23b533c60558cf0869f0d3c54a8345151d33d628584f91b3932c62828dd093b313e4658435987de27621a7c34f06b2343a678c0b102d51ce62978738997b02ac630c15f18c1295e0558a569977057c2bd806303350a462db8290996b16ec2dc8dd2996314146de4ca9892a186c309876e991b503475a86c70f7532061cd974f0e1905962f783ef24e6073c0b2891298db13e42828d74852316e46e3414f83da053c1488c0783c62b72351c5f30d45053e0a782a7180d31860aa8022988b055408b819c829f301c14881f303c631140a78a5e8b07078c52f414fae9a599c0f1926507a20a442f9856319324f3c092836f29d24aac2cc85970156315c011883302be142c0cc806100c6160cb7183992c3e0ab413d93d10a4a0a248a4920322fe444c8d790ed0462053a622c1e303e60a4452f81e3180e49941488c4511422f74a0c81e317e2078c5ff81e3173e078c5128be698b71c341d64c4583c60a4460081e324ca0a445ee8c07052250640f18bb117e231145f34c578046260cad14c498bc613acafa4c458bc613ac36a4c0785222f560f18bb783ea2f3a512c5050bc6271c44095f4852306ac2f79647144a0f44932829107de094c93981cf019a22ec0b580b12e9a06e44c780450b3a0a141d682a92b3654ca148ca25052217bc23583e9039e059439f93fd0be6301c5ea8bb69817143c36a4c0787d25d3c1e880d52dca002c37198fc97d31b945594bd58bde0fa40e781652e9e06acba6870d2dca4b0cc7e859d05e12edeb9298d4975702ac04e859b131d2e6e1a48e42852307d4148938a8d2f01a40114291ac7e056c51281f517362eacb1f96472c3a15042f785f30d2e0a443db92a10e4609ec9d1805d1f52310a5d5d63b07322834b1f815b0a820f44b2385ef17551a5e3dd82918d2e1d6c68d8d4d1b060a425d5c373080e4f3c64c812525561664055802300d2160cbcc827b060d2e6e203812502624aaa34bc1ab0bba4a84af4940d0d2e1b34ac1468d8d1a1d42512ca2516e707d40f68b30944b4ff49e447c183ba28543d780f9132e37e207cc1dd142a0f242ee80f9144a326496192af013e04145cd96212a821a843e0897d16e62e0e38f860296e72dcc0f18d371976358c41e8c6c96e72dcc5db8b83107a2eaa3e0c1dd1736503450a85dd2c422894a0c8c9901f21f045ea8bdf955e54aa5eac1dd173655e24abc15d0d865e14162876d0a6a59144ab8eb4977b5ac404983ad17673bd4a998eb50c1a3b0a5cdc1dd142a1ebc07c87c18f8237e2512c0f917ea076c55b4a178c36184c3b649578d2e17c2398c039327d03e60ee85dd142a0f244ad83e929524b0cb268a1712ae28940de830301f22274384891d11465f7429085470ee2064c0c896430d1e4c3207cc0f9142e0ac207cca1503ba1e2c2ee83e9295259341e48a25060606f464c92c3035202acabc892101f2529c200976104fe019cb22951d0e626332515d0b501c63ff2512ca1512b625fa07cc02301ee03e4ba482531cd9285e0ee85dd142a4b0ca5483e903520f243c598db0f5a25f44c089af2fba100c04994a7075a0c6c984495792ae28ac6fb4a15942a28946c34a15942a285a580c7ab130128560ee8a151736280458082b29737285c0ee8a1524ca4a840558d8703e25d84abc92af0bda06ac2e7878b0f3a2adc47e8117092a4d042d995e30a692cee82d904b0a7a4092595c2251cc92c063d5873c955f36b43014a878a26108424147878e8a1e1a500c3ef14c1208eb6b8e3f1046630c5004a578162008a516c67b2b56603c3c04a2b89f6375a136c0a50d5609b2514c6e5278d287639980ff0a69281e36686bb0c49271e2f180c913531b946ca495d83c607b456a47c183c62fd23b9c8ed0e6a1dca384c3ef04a60f4450683031146244c490975524e50c0e0a881170e110afe947984a83bb37f40d8c9a90f820aac0d889a90f82271c4ae83e703ba0c0c15f961f140d0afe1ff8401140e04b415f43038606281e50381d517062dcc6d08baa940f07545f949e58c1a520a181c1dd07860dbc18149cd8b9a17dc28989a286070c0c39d8a7511f21f344e68105057f) (q (ReplayFast.packedGroup 6 0x13842f69443055a273c0618ab314fa2a842468e8727625a32270c4e12661105620a89011581105627084150b09138611682ab12b6396c5598a8309c215ac56044e18f620aac4ad80d7078e551cac88ca1005e5f7427086030a321c5cb8e883308963982207caab045a103c1558ab3150615ae4d582ad14f9103e2078ac1082b2404998440f81f255dc0829547013e2ad45608ab30b7e328401786a10e76576c207928a845b2aac55f8415045a15ac5608a470bd3289c559456bacce2b0454786a70b8a141c42d88f711a656ac5364415845a15ac20a8ac08b0b29740ea8a448ad755dc082822d03ba2afc5608ab50b8a1a9c3a09747251508b65558901045a4cc2272ca3303aa2922116c7af2af2551c0178ca10c861ebc2e783c90f165ac431886d701261a541168abf1f2e29f42f48a8286ff149c684428f953e0a3c55e8aab272613942b593952cce17141da8a8f06b6216c47d8859269e0dfc7d78a7c8ad74e4c27293950b8a2ad42b58741142a591c54a83d906a223c22b5c5d10b8a2ad43a08f5911ea22449458105267e4984374809f07a22a3c53e835b0d5a0e12272d39512562b02252c1430ad510562e28789156e291c55a8ab30a4e17940d288492af50a3e5558a9f157a1c1455f8fc7051e0dfe9c9887315050a3e7e3828701b2141c5f4888907b60a1c55993931582123406487eb07a2027c0558915152a0d4454b8a1519e2524c06a805d00d210549a7837f075e0a3c3f68a8f104a49dc2c2966710f2233425285472b6e3cf433a8486882b0324246885110a6215c96a887911a61394adb85850cea19e42528aa1082a121a54bc5630ece1dc48e9976306e929ee2f295fa94e755943c94705957a3f1c7e48705154e29ecb758ab08e0b3f243828a7315322a5a382caab1f9229f41da960911ee234c40e86a70a0e1c140529789070a08fc5364fc995822a7c1598a0127252a663c88a989f8f297c790c1e1153d17a61f18ab289db17bc79043e389da17a41f14fc18b96156a7dfc39304b25ac2116c1a907ce100cbee96af045a0a92366c3d30d9a18f43d44fbd97d22a0a7d8c48b0cc6120a7d7d6eb15653e5e4ad8a5e91c31d9c4704f8d813e127e354854b279a127a7c3c5d50ea65e3a7bdc4f91b653d9e3d688a11ecd274e1e189d2992702846494f6787aa17740d4878b07d26354bf489af2d624a841bb94a7012650727b2c36929992bf612c8afc90ef21dcb3742db870e0b6a7b1c9d90be93d7666c89c71ab93d5e3b38c389ea72c4c4e38b4a94b7296c4594f51ac9a4e9c9574f3f8ece2efa6f3c149028e2efa4b9c5e112e52a7627b8b36946b28d40efcf5503e6077c54e81651bce07b4b758a472c9a2b026f3c1f315652a760a78a7c95332a64b758a9c9b2b1aac2909232983b178c6bf4bfd970e1ab45fe4afd87d64d8a540c0a515f929be3538ada94b7234cad54a4bb1ba17d251bd83b115d077e0ef8a3583e62aaa0efc1df10ff07cc54147cb9bce008a0efd38d03be07cc7aa846b1582053c7a843e3849e0f8c24686e52ad516362f98a5a83d316e4452887f0b19077e51a938d270607a40ef8add0e7e030c5a58b610bc61b946ca87cb11662d2c275c4eb0bc616e42fa4a35a71a28d45258a3708d629360f981e3149928de0f981ed146d292e51a814f03e62a0453796eb14fd28e60f18a4a946b4e347a987ad1eaa0fa42359647055a02fc60e81f3146a07b4c4a80a51e7e28e251ac1ed14693d560f985829ea7053c0f98a7d250a2b027a8d28514f92d7e3558b5e9e9f08145364f4d8d5a38127a5c4eb0a062d227a4c5bd16853d1e12797ba958b0294562469d8d3a12525c4c6a70d562e2279fc21b207d3cf6550841715692be605180a515f11a7634e83ac9dbb011c76e44a98b8a12a2044c19501110d5e1b3835699ff0be467f49df86de277a3fac1550fe915261f285489d6f108475b4e2987ba38a20d8c79103613cbe02e88e29d0316ac740438587620e12209c17d082522a60d488a88d8f0f4c36387a89e570f6c1ee8b9e9e5302740114f278bc62e4a790c16b039d3c7e1d8934e98933d649658c489e3b05ac0e64f1b99921a9c6654969892662ea10bc217008a01044b44c1dac3a307278bd36b247d3c561f289d29e2700f421a4d379a6e0072788ced91db6020a60ec16d2eae307262dc2cf18b53c3e2b486869e1b10942424ee99dd215fa785cef90d113c261f289c89e0f06540c9804b18c10b5616a90d89ddb08947764bef8e8a2fba781c0c916e13c0646c81a29dff0bac3ae4efdac8a1a2277dc18722213be622186610afd3bde2cb93ee9de716642cb857a9ddf1224241863f26a11a463068690983b05b4b1a81d286af0d5c1b08c1c9ddb1dac19e4ee98a5e1dba772c66d286d3b8e12a809c9dbb5104a4887a89db700f401c85589db3017c03195a49d9f14bc7674ed789f214146914ed3a7d2559c19e4ecf8ed239f2765c6af0ab53af63f080bb1d793b262de85b716a13b0e2bf852f256933de0628cf69cb73b0c0628e5a9d872f9c0648b9e9cc362847c3457d875a3984167857c9d7b605c0b84ead834615542434ea3a292399e7338fcd04664592733c23d1f7926864d08e67047a08dc89549a19342459a069c03d3195034606880d3047208fc8994e9ba2923a6c11f823122fd3a6e8d7823522c9034e069915c9d23) (ReplayFast.packedGroup 6 0x2c2286fd2c92ed5274e1f390df13a5296e1b783c30556437cb1845038d56140c52d85f4a21b07b45925107915e49ac60095e717b93c6e78d8caea20b1c7c39395e8958b2b148b48b80a1db010cade50dfaf8a1eda337d4330cde502a86dc2bd2da62bf408c50d9a5a65b0257ec1af15f94336c408ef728b5431695594d131625f740bd4a4d819a033c52650c385f651ca3bad27304b21dd282dc081033d414e0f68af69927028c6494f4b87c22a524aad4332e4619be337857e912b182430588948dbb176c36e89549e4f11749034f15a0023e842b28fe69dd3072c0e793c12dfd3b5eb7f80431ded385e79797cc9bfb00ecc3a4c49b12e5b02601c5630ee24e1c9284b97a22215949004b95857a0f0c14b88c2971f47c42b2910c96fb3ba42bd47958a525f42203c1ed16c1074e1f7840704de244c3ca81d295f713c47aa495f829662324aec3c31e29077e27881df12be07749e7895c83bf2bec0f184f103be053c0ec8c01250a2e2a0efc49703be4f3c4f64afb83c613c457d8bdd29a227b258ccbe70dca2ffa57dc4f110fd27b60f68adc90ff07cc52f44ad849e580a0f2cf4b167d0766668887f09e207640f28afb29a250640f18b91172a14141c08b971e4e053c2568b7c83df32642ce812503520dbc1e183e5057a27b4a6641e583b221fc2788b1903ca07bc563934b29a22e545c88c4917252c660f18b8e83b321fc27881d91a092bee0f181ed158d07665cf81d9279e2c4a526c119034528961b581610ed60cf4338857e90ff13c4526402d805a230a278c1f509e221fc6688ce303da416c58949ffb062414a43fc4f110fd13de30a97fc89e313dc86290c309e213dc4ff926525ce34bc6a28d2b144a34d24ffc4f109ee07d41568d1a8dfb178457d8b191636143c37e44f189e20ac2164c737059113c627884f7218913c686190cd07d20f1c27892af0f5a2604950975b0026064cba444f1a19a430c27b8dfd1dae27fc1e38e172d46300c49f90d9080213c286cc195032e13ca278c01d09e21c948a44e17878e635439387232d46300c49f8e9a9807300c6149285184137f686190cd27fa0f1c1f4830309ee176cc2392c5295202b42c3853f1242529c03480671bfa4ff407c83c721b21f4cb518e1718561004278c01d0e4a13c286cc3c731aa1c9cb518ea31855321e05180a1190d433627b81f51a3543160f68b1c9ecf636c7b350c389ee07cc547453f8a7e4286b9d94a6a11f019c8fd507786aa570a829c097004525ae0f6901a89ef13dc0fa81ed20a60fa49fe961f0f82416c4b54887914a221c93385f492d70dbc9fe83e9128624fc57b8771164a0d5410d896aa0b70fa464c85972dcd414e59893cf079a53440de8d8f1af236142829285070232740a781dc92ff03bc07390131196432a27bc1ed03ea25fc9c583e903e6291cb3397e9156a1eb455985b709ed40fe3728d7e92ff4e2c0f983c30be6291c560903f12fe412e2348a34a07f599c55a85bb207e2aac2828380a07f599c55a874124ca176c53e86e9319e0414b0d4be987d20da4c3391fa88d3176ca548469037d13de2f18a6d157e19ec5f484f714961c0a819c7671add40ae1a88e4c953b3d2c54e4cbf997e1d9c64b49958bc22652812cde50dca3812726c7671c99406e28784f91691403627c8b4aa00b00dc9e04ff7879e1d4cbf688b49fdf23449d04feb8f6e5f6a7f2c12525561ba405880ab0b2e24840e697f50331098e15d83b710a6098c41782dc90832f04420878292ef0aec1ef89769367174c4d942638f122144429884324d6098a134d79104d13f8eac68747021a4afa7eec35f210d286e8a4882914353f6e11d90848627052c18997e49f87054cb0b4545899a4c5421485449f6b3f0c7da9159047644c27e4c391295d040e1c881029f8f0034004817a9f8b3f4c0c490de9f873f0c11a82411f893f0e8c6823320113ebe7d78fc3047e08c48c44fc3a2aa08e48974fafa38644e411a916a846f3ebc11b823904863f0a11bd189046e40127d7d1c31fa608ec8b54f97b1a63fb279ec047086124ae4958b849e3b01b40b94e61970a24ac5d64da7a4da475a684c0f726bd2ac601683369137149c44d976a954f068417b819a953301ac0d047cfb1b6362a3c3c7cf0f0d2a5e44d95d894e724e49574a498722369a08dc2c3023656d2522c5ef1e3928ce3189370939f0da415e98970d12582c330801e93633ea463b499bae62340a4a0c01500126212495c20516e91fde26684cf0856124401140cb81961b94bf287f7278d0a3e1ad828e912b1b2c4a0421787aa1774af8821691135dac99a97e4910b25c4b1f4859a51e5852424c20518651fb641788531e3d1e161f6973e8e2f1afc3ae46d786d61b5a382d56f112a266a36bc2bd2a511a563b3976b110a1e122f4c7f12fc916162df96368ad70d6c9a74119823204a4011440f8bba3264af195e92a565032147c363184d08b655e828f1556103c11682ad095229f45598ac113560aac541440f955608b4207895b0ad6291c2f48abe8ad712a4560440fa66208b420787b10bd61caa270c71f194112a62f5887c881f4cc45559547013e08b420795ff2cce1ebc55f8a8f15822acc35398130b8a60b220ac3bf2cc1103e11685eb157e2ad4559848d0e5616fcaa3809f0f5e2b04353874114e612a2116caab045a103c1f884151362))) (q (ReplayFast.packedGroup 6 0xc60f682b1006207945928159100a590408d85a1019e03344d9403183da00c407981df16c503ce0e986fc80630ac40e98563061610ac5b983c9163a152c1f481e50ee2174c29b817d0be60a1caf98345294e073c06780cd0b42168c46c89b3001a03cc05c982f0d721e7431b912322c644043288299029a00c408891990fba1bc410e820516110d160e9830b08562dcc1e483e90f1607940d58151068a547400583ad0a160a54939450b82a2055c2d089b28857158c185877103ca174c0e9842b16e60fa41e4854b039e1ea42d0850a8857150c3c5830b0ac61dc42e981ab16e60fa41e487a9085624842a5855f0b421f8cc5692728abf174c285c557084212e428592228a970c2c459442b8ba6002c095842b0c465aa22a1c5d30be60fbc2a181cf0396168406780cd11b25a6c2af842b12265bec1c887a50f765bf420081988a870fbc3c5830b0356055c0a88b730792150c489892104b20eb46ce98108a870fbc2e981ab025610ac2af85a10fc60e26a139272868b0fbc0d581511242244ca8e877485b3221c47341e585b20e242a181e51bea32e46e3928519f907960f282d90712150c4d792af020a5904b1f80f90bc24a8404f84f10522371c67e8d61068a141415d83df0ece0d2c2fa94a70fa222b21a2ccb919fa35841a28d848a87150c1c484f105b237d46ea85bb0bc613e627c870a8a870b641c481f51b0a140ec6d82b089c714147bd438985b2079408181d3060637d465c8dd52dd6371a181c10307de06ac3c592af0bba24741ea81172d6209641d6951d09c5040ec23810302a22674490410387de228c0e781170606168408142d983ca0b640fa838927fa58fc3878d79193a338c4d792851b1d0e2616c81e501f217841c484f10a0616dc4ec85bd0bea1b544578ccb1ba620641db824f014a099c1028c7c8a07079416c80f9255e04141c484f10bc216dc4ec838b8a9617d21c4c5270bc216dc0e989d90bea22b44578819111e140c2a186d51996374c6f283b7014a123463e820504ce0e241c58a7a8a87074c6488d2f1a5610246a3450387de06ac3c592af0bba24741ea81052d62150c12c873b075a138ea068eb50e3a2eca16cc5b703ca074c2ed81f505b2158c9fe963b2c8e140c60e8c9d1afe0e3c6a68745076e13e493082bb069617d40828a3685b307d40f285db0b6e074c07c89730a4e1b7427887ed0d4652a408282d91bca263427c84e28fdb074c36e84f10b6e4abc08287ed115e17d428784f91bc6636c6bf47ed911e263236ec9f9113a346c351cd8f11c235fa2deccf911c234122a5d45713190d1612783af068a1fb478f8e6910a61cec40c97131d6909be3a2826e8a07346c9fe8d3a83cb414c0f681e516e64ff45ab41e583ca152cc4581d316e62d0c281964106da05643c145038bc2074c36e84f1017e158c3b888b31b2216f43d6907c83cb152c05f85f30e1e07944c98a150f82279c155985c83cb1c3c4b9854b03a62dcc28186dd0e1e25ccc4582ab03ca292c35145038e1e25cc0e986dd0a96622c5b982ab0a0522ce3b38b248a973b240f68b5116e622cc2a548e189f21b52459d3fd31b607742f081d30dbb2c745b1900d0da9152e5b993fd16ae2dcc0e985e10a9625ac2fa88b311a6238436e8b1c91c305641b6964103a61a8c3c1c8d1306204fc0ce46a386da0f24402859702b259049fe92ef05320b1419e876d2c8a1ea435084072b562bda2a5cb7327fa1a8c2a546dd880e302c5b1454b8a962d8a351c50316e516f62f0910d080e143c3a2834b0ece5742281c3c90a064442137c34b0f05077e1a588e083a7077c2de85b70b721a8c13781d30dba599c0f981e314a91b760ef85bd0b6e16e4351826f03a64cb2137c1f3147a599c55241d38d46074cb3393c883a71a8c0ef85b51d920f34930938d0dba0b2c57d811d04de228c5f481d32e5203e406788f88d47077c2de85b5059632640f186a309e22b72351c1df0b6a32642dc85bd168617cc4b786a306de44bc52d46a383be16d464c81f50d45274e2dc8f488d4717cc351496f83be16d464c8ec88d473fdc59741df83be1a8c9c641e5953a079243bc96f0d3d1d7e094808103451a8e3518c990b2e53449559667279e077c165887709e20fbcb1d875f24e625cc9d088cb025e010451685f30f6e274c4ec922493a717cc3db84e90a3a17d4457926b17aa01444e94bd5a59a4fcc2434a2d8d460b2c43b84f129a24aac64c859707de49cc4658a4c93a707d46024979806e3ea2452c1cf1dae3ba243bc1df17a91a8e5b981df8596077c57d82ab114a1a8c0ef83c3209603e41658afb0be621dc3d989d303e6300a43bc3c3209603e41658afb2f961e2c957964d023a228c489887711f31dc40f9938712f122960ef93c88d473d540efc3c305960dbc51681df09e25d6c15586a28a974444203879103ba152c47c88a51ec5414e0f68b509ec717848964017877e005a0efd13929a228b43c881e30596414c0ef85e11716441c7b150538f2217cc52d4a2d86de0b2c2f98a2d279e414c27897c531a9414e51681e3279e3002516c36f07860b2c888913907d213c4b1d975b0f82253c1e182ab0be6296c281c4070bc2140c0f6850f0bea22cc45888d30f92143c8868b4315ee1d9c1aa85d91459140e2f0850320a544e60f189eca25f04b43a996d4a25b25ac2fa511183da) (q (ReplayFast.packedGroup 6 0xa4598803107161c240f18bce871700c493292e70f22053c0ee81e3179e36146bc84f10a0a1b5216cc4990f250a46034806d294d01363848030805307cc014804d16e627e4523404d83c607cc0268d8f13f22b02026c04d114200c47b38a5e809b4abc0828a9f00624b9c9e78a4b029e361468d8c6d071603e2014c1e303e617cc0148d8f16c638145608c0111c2143c52594191082341406c8cb51ba637d42908de512e603e481289c70a4e3c942468f232a5d00a60f181f300522dcc2038a4712d62b740188af70cf6013494e873b16960a4459298df11ca234c38186e5054e2c4a148d3fd16ae17840188af7054e590458984f101861b9416c89f4809b2dcc0f98a4703c62b749fe8b570bc2274c5a185f5115a4b540f98a4700622dcc1538f528053078c275802901f228d44208a4b10fd00a6957810507aa593495081e303e617cc2b185090522292c93280ad152a2afc52f81d314fa143c54783b70ee24e1c15d838b156a4ccc3b2804d0b1e228c0678ee11446148c25d84bf08a63ad4923873b0d4a24f4800802923e1163e5598abf1506036437283df1eb6163a148c50909d607cc2f9829110ea14842b18771270e488a148c5e1255e04140189419279e0a442dc8709196213c42fa88ad25aa1d4443c838b1be521e62f082910bea22c43e48767071641dc63547519ada3d746ab45b983c62202284c5e10ac613ac95781052c9a4a840f181f30b72292c93280ad157e297c0e989330a1e2a3ca538ab30716030c55a898b0eca2a0c29f80690dca221c46b87030a1219d45508421090d16e627585e12542027c0f9899d10ea2afc55585b9156617d445688af25aa21e44e3875115061aac52d499d8ac64abc08283d5254206a40f1803128324f3c08b836d14ae09ccbb0815d1e1259143b6833d211e22065f8899d07162ec2275c1e303e6363454f8bcf00621c245258d7f19c635e42758881138d296e1538a7c935b0fbc4998225255226b41a0498b878e262a420d3fd1081295663d86e518c51b562f086d4945b28b45ce4a4f8726522a525d265006128d651a814f006128e601881d303c6293a51bc0311471209e51a8a37104e21d451ec70b03b928de0f18a5c945b03240628be493f30ab401847738ee6261a4f6c85d0a2a133a4f3c8b316ad07069ec954f0381276670794d91d39273e858907f0aca42a24d9c05f02e52676287850517b1164e64987bc8b1f032412785930b1d06ee9ec954f03750e3615d824f040a086c1a38ea1071910ae1db842a8a17142c5c549978ece35324c9c44b2a8601a40e5496f924207324a7c7890e8e53ca4a1c417106524162cb81be91ff4e1c55b42c9859213c452748f986a2343a473c15b03351c2e2f0870a86270aec1a3831291c30a9c0184111822226ca2a1c2050a8523161b5894e8fef0dac86d431387c20c4a2e9c5d30fed0ee61dc8fe2913b0f0c4e7437f8b820dfa3b9d9270ee51f8e1f687e290c31d0c43047b98f724d4a2dec3af0b7921d6551822c895b0f7c2564841878e412a2b5c3af0ad511a61e38468906b06ac6cd4827955208b20ecc1d9199d0b261658afa8203040416444a38bae128a3b9c3a10ee51fb63368d628fc70dac4a147dd8f1a241235fc3af11fd177e58986e5169500c60f180308a1708145bd41e98cfe0d7cab040318a1607a4018941913d916de4c1927d00450d16694924683d3078c0f442dd86be610a0f4c34503c607a40188bf083d300c40e981e90eb61f742db87472b1a23d441881e30a1600c416e836d237a0d7c5bd45b783c6300216ecb7b05ba2efa0f4c50b006216dc3d698db0fc64abc9508981020a027c04a81e3035250342ee81d32bd21afc3ae93410bbe1cec3508bb117ba1414afa81e9115e20d443c96150ea22dc23f1c1e30b6e142cc6d80bf0f5a00c48b490688b6f00c42db81e317fd16de0f181d3006216dc3ee92af020a1d1449e8b7a8fbb078c5d845b783c600c44f6438b8b6e17841c547d196322e7a3deca81163d1ee60f198ec8f0f47b487a853d24891dd6aa794d903451bf66fa86231add1b761af82050cf644f4aa491c68d47310c346c35f0f7919468fe937922c118de3a2835f0cfe1e1cb0a46238e8a0d2c42045f1818e35f2215c24f08550b761db820505b90b6e16d82668bc721d42dec3d931b1157e29a85f08a971aa46e9454386be5bba16ec34705b9142e0f18031176d10ae15d8347104d046e0a9811a822306bc088434580622e2a0f2c13f035a51420a6c1592ff504462e985b3092226ca079c5290bde056c2bd93e70cda06ac3c59301091e18dcbd798e712e21304bbc838f1d8900c601881e501e6506408840f38062285407981e482234ff44cb40f38a822dca018c03103ca03ccaf181d3196a0d14648811102990d1607981e52bc600c4a0c81f51af2363c0efd6eb1afd00c60f280f32832578c0188103095613c467a81f50bc223146c741118a0a32ba079c0f302222762079c1ed16e6044405f803103ca074c5a180f31b2217543d6905f0e3e58820a6c5e10e16332a088c03116e6636c0e981ed01e7178458e8b630b7640343854031806203cc0f29419029a04440fa8d8c829b07d464e41118a1e0794a0c85f32bc61ee436c8d9503ea35e2079c1ed006232c42f08b0916c22d2c5a185b91b221aac346403183ca00c4a0c81030565) (ReplayFast.packedGroup 6 0x1eacac8894d281a5794af4450b809a078cac3895b132e158c3b882cb0a0a13c62788509a4ca0aca282c7b50a661d6c6c1925a89e301344ad82b3255e045c95095e30ba21e2c2b185ed059606a435d80ab057f12542d985350e5e5d820f1c02903c6380c014804d2bc60fc412883af0596158c27882bf06fa533c9a788550f9200a4ac98dee857f4abc08292a12bc60f543c583af059606a41f681592c825d2403389af0d8a5e0447e873b2c8a53049fc83ad067a0ae41a182be89e300a495781052bc617741f88251075e0b2c2b186c70e7659142f193f91ad600a41f882510bba1b1c39d964d254202ac49092af022e295c08283af05960fb48478341051e0ae415fc2bf269d0946014893083c7013412880291c0600a40f187cf255e0f542ee96af04da0fa43d694a70326100a0f1c5dd12fa078a128c029009a158c12386350f76602c06c82510ee20df4925428ba5420f542ee81a917790946950815906da07ce85081a0809b09440f98f2b009a0eec1ad828b25ce252493f83f3171616242e286a910a22f745ff92d50956396c5f38e8717a50a2e795835b12362fc2128c1e103e70a2ca0c825117e2013414584f103e509460f9828b04a25064165804d0f221d6c06b850519de1d0c3d890c88a0b0134145941903e609441e387b12a820b2c3c8875b2a8e158c3a382ad2d46180c28b85190e4a5f744db844b293a089cc5c8fb5182a0c4c617428b85162f3a281c5d1024e24ec2d093dd0d5e13e44cb90b889f350bc0de81270236161c0ae819b00c23f22145c2af25ce361402681f30b82149c2e883d124c2041493285e7034e35e44a7848d1afd07ce128826d00520b2c02682ad28321e4493681f317322fac5c2824f2ee22f5c2ed84e7295107ce02682ad051607ca203c029080d13ae01480c7018a33ca145c02928320b2c3c8875b24da0f1c1dd83e506da5a8c14588ef2b1a32dc4928c64851700a42f381a70f121fbc93b84e32ed203140e381430516210c1278cc486fb00a4bf3425186fa0944275804d2aee0414a0c862f19f90df612884eb2832013427c804d06fa55dc0829547013e50643178cb9049e1d0c3f9437da8320df427ccdf309e3139cabb437da4ca55dc082862f28320df46e344eb84a2013415992e71b0a17441e8926109cf04143174251805201343c88634843f00a442d958d0b8a3702026c21f04a20132271c0291a05087e026821f093f0784600421f893e087c026838b0f565644af192a12bd2027c35081e117ba2f9c5c58bf1091a13bc2c295ec893f013424cc029081307845fd421f843e30040f0804c843f013410f825183c22e7a10fc04d03c24abc08295e307b60ebc5f88bff0ad61d1442888570bc649dc96a88d317ce179437280c909f628a44d48701051a4a6c381825109ce19dc31486b100b6232410f41f5818e07d2203c84919290e2e3d589e2809b00a402685db07160f1ca0c9265295204142038ccb1c0630046828df5018a10243d89541111235ba204ce051bea1d1449e8c7c880f4994281438b9b1e00a402683d51b16551493280ad16020aca195cd690627031444441f58a4e13bc2df8e07139e398c28c894283db00a46f0404d805201342f280d703ea0f1ca0c831303da380c6008dd31bea396c3d881a7091a16fc2938e7b2a82211c2f48d6e83db506406b85e5180234146e98e051bea396c06c81a7204a07b2189c3c701ae0b2c2b192a1255e593408b83130f5a2284aa0820f2fba05ec72d909121060cac0a5850a8657325c1028c388627506406b82c90f5e328401795792a550b2601480d90a4238049d78d0283eb363c06b92a12bc6027c0fa826d0f5657a43508bcf1b0a35e472d85270b7e13bc73d8e0684db00a46c541f581ae17945e78ce31b0a35e46c68e5b01b2069c81f81ed8a4e16fc24689a91cee54ba026c04d03da35fc6f283c70ac64a843d689af31625f74aa0817b1cb62f9c6ae814b210507ce0148bfb1a065e9463b8d6b018a0c4a0f6c1ed114237920f6cd7d03c700a4ac88d8a809b01346bf81e3283237520f1cde528320b2c95781051d1e00a47008dcf1a0633142df83b7049e09b440d88911319074e0148d7a809b01349738dd4809b35fc6f2804d17ce188c6ae414f805235ac3118bfa809b00a429392af2c4e5d840828e011b9e31dc39d85bf112627d2014c1f503da00a2018c081034100a601893c9006200a40a7804d055607cc0f1926503a62a3c0f192c5013e499455f8a7d093e29b20f1c1e3054e074c5388a8908122a2a0f1c1e30be614846938791108207741e397cb07ce06a416583bb0daa0a9cb5191490592175cc7785671f7e5ac4b5797dd0b4a529c1d68c4128520cac73382a514d6584c53342c9954a29dc2048aac83c707ccc43858d0592078c93292c51f1a28da164c2a71471078e3c88826829f0134014803103e6160c4208995029e16ec27c8ab2829f078c164404da71600c6018838b054e0e2c0188029009a0ab480d8031180e16ec3c8814f03ba1c2c2784381857a0f14aa0836d299a06740d18e5302ba254a026c38b00521e44018814f03ba4b9c5069265070201342788407020a18bc27185bb0f2200c40a78a3c86fb0df46ea4407923e63f21c0c03124ca00a40f183810a0a2f721c0c1e3006249945ee81e300624b9c5f880310f22053c1c081dc8717)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x207404f83d117161a345bd4387809a053c1f582b92b0e127a098c14f2b0e2f3c0ec804d029e0fac15c8505070e049c08d92e7285e32746bf96eb018e35e4281858700ca04c21c3c743077617441c38d85193a18bcabe810511ea23dc99f8831103a027c35144f9927613e42d0982a8a0b01340a781d907d6363c15cc5d103520f54af1959107161eac7df87dd281a1c5caf441d9829e14143c887b50e7a157c0ec85430ece2efc6b683dd057261246b092e7192d157e0ec89970a87158c0ec87710a0a1e443da92508a0b14140ec814f0a861ed40f0873d1801150e0268a012bc60784287cbbf04de2fc2282c1d9132e158c3b8814f009a150c2828d4b0a1e2f322a1ca01179e578c6a686231b09143e1a582bb0be20c5a15cc3dd126909be13795b30b7907662a1814f05720764ac3855f17fe2fc47ac95690a1d157e0f08543829e0ae40ec8d8d0ba20e1c64e8da118850e1e1e89261020a18bc6c242b9a5ce0ada0ecc14f2b0e0e1c5ff838703b2053cac382b918024abc0828b8b16f60c0c5f842b9809a0facac385d103520f44129926524c204145f8835b0e8a143c46f882f111e612c4c682b90b7e39b45ed450f8e8a27d45bd438783c207660ec95e31b1d076615b814f0ba2013448387eb07a249846c78563044606a41f583d104a6272413d97612c8a1db44379785032e61c4621414f8b76076402682ab029d0e0e0148e02862700a463b414f87060c4c02681d907ce50641c38103029d142e0148bfa829f00a40a78dee870f00a4123828bb2161ecc14592ae8707013415381d8862701340ec83130f220f1cbe29540862700a40ec804d05560db4153941906264abc0828383123a2fdc5c28beb06062dd21c1c1d9255e045c950836d0bba0f1caa0804d0556642ca0c85630352070c1c1895714050e0e0ec9419009a0f1c153954103864a8495781170bba0aacc85856303523efcb588f09012a157a189c02918ea330c6ff926d0eb61b72181c74512790b763a1826387760fcc478858b04c507660ec8743009a0c0c189826d03b20d6c08182a9070e00a41dd81e116ea24ac16e8bd109562fac48d958d070658021c3c02903c22e12189c1d90e8600a413681d906260dfc1ad8dcf070b1ab405283852bcd0dfe0148cc4862700a4026826d03b21c24416835b11e217146e7430383b200a43c8876285bb150c16e881511d10b661dd85c50d5a5dc41c3879a83b300a402684090e120c0c701404d809a0764aa88cd1057f076402682bf05b250644ad9551062655dc0829547013e0f1caa895410f62506469a8d450e8217041bf8f471122324447a92650f261a9c69542d983b20afc02682d92aa2256ca0c8313976234d41898d0e85b35544b138d46857f0764aa8804d0a16561c15f82d90a1e049c2b5450f9a6a40ac68742bf809a07642859551057e351c0ec95510a1e0aca15fc04d03b255446a381d9120e142c2f687eb01565d3c1cf801525ce49942b185d12aa206a435d82be85b3076402682d88a17076402682d903b20134aa8832b83c22ec216cd5511a3507ce5f6837e83df00a45fc81e10a150766014804d03e607649e792ab1932599c680859719f607bc5cc880519ae40acbcf8ce083df00a49e78d012cce33ec3a08789193216d4a688ceb2556027c0d385e703c233840f78cd71112226cbb580e71132164493582d883e700a402681f3065616143c8858907d216eca6892ab1932587c1b785970f663f94bba87232c3a232cc8f89b08b13158c02681f306561dc41be85850f221edc2dd82af005232642cb92ab141a02ac4b7961d2f4a46622c2c029009a16ec9e78e02865700a44028597193235020f9c029009a163c0f994190b0a0cac3c885630c6a0ab486289de8b0b00a42c28d3083e70cac2c484e703e50cae01485b90b0a4f3c1958bf88b1f00a4026858f0f2210241e395410f660ab436b8d40881300a4204826c8b1f163c2dd81ef83de1b5a2ddc0291a81162601485888b7300a42c794191a624f3c6f6458f8a16078c01481e1279e2fe22c4c589079a16340f081bd17d516360148d808b1300a40f18d168b0b00a468583131759142e0148d89279e345a273c02903c22ee4b648e4c83e700a45e483131a91078e014978a809b139c2c2804d03c607ccac3856b020a049c2854585809a07cc4ad84e70ad6049c6c244e7809a07cc0f184e70ad5160e1c796ae8ad717442f6933f143e4982285c3bb0e86178c6b044f180ba161a1d7c0291ad5087e0148d55250a32520f9c02903c61e4402682cb0ac607cc1f887b7043e1dc41be94cf06e6476210fc3f1043e4b9c157421f805220142cb83f10f220b2c93682af00520b2c1e89261051e041435f926525ce087a0f9c02903c61e4402682cb0ac609b4a0c875b24da07cc3b8837d127e5e948cb41f382b20db4402859703e64b0a0f1c1e31a0a0134278895b2b0e078c95795e3020a338c1d78cfd19b21d142f144f18052340c0f1c04d03c617b42b5893b009a078c28584f10b060f6c1d795870ac61dc42f68ccb1ade374c3b3824f057637942f2848d14420b2c3ad8df50a4e1d142df8f5f1ec2212a2c1d58725ce0b2c3ad85630ee235bc6fa87670e8a49322b5c1e309e201344ad87b50e7913c6026895b0596143c278450b83c601344ad82cb0a16363c287c5d10bda06a4af192a12c9a) (ReplayFast.packedGroup 6 0x13e2038c40b2bc64abc02080f9051e5034af4864300e2064424f4071809a0a3ca0695e90d42578cb22873b08161014950809f255e041412389e32fba147497a8303040201c2181c02912ca35c464f95d51a39091e0148246851f578c2058405255e045c02692a107aa010407c828f2c8e58fc0ad87bb135e1b14bc08587301201a439390cc851f00a420592a1255e0414b26804d042e0f5418181910f76076404396fd0ad65f74416828f2f010c0e01495e30816101402080f9034205843fa94cf10661474181440f9f520c4a205d2a1255e045caf1804d07aa177402080f908165034af496452a265a9c0a081150b0e103c2af81970e3e122a2afc40b0bba578ca0695e90c861d741ea92a1255e045c02080f92c8a544c0a08115009a161c4d7852f27be085c2af819103b2442c852913f038a0e1a205c04101f24abc08b95e325421eec2ba8197081611142c385470e4e122a2bac0290f764a849578117020a59340268217008203e462b80912c7e157c0c881d90ad620b44cf828f80520a3c0ec873b2dd2078c0f083f310b22e122b5c02917921054a44455fa5425934957811718ae0254af185dd0f1606a40d085750817122420584868a8757a4a0683d50bba013402080f9282a3b44b2295131e1e14960a089e30afe5f7497a450f8052322c661891b196d141625d951884c700a464f8d1d1b52098c6a745039e1e4aec70e44f99f2e13e490d846323d513e623398a889cf00a43ad8da6893f59143ae872d089a15fa24cc68308ee11f42bf8ed1286e1da43ae44158052326cc308d16870f00a473043039f2e46dc232919c851f00a4c2241d980520a3c68b835f187904be0148daa80e300a46b8835b1a39013602682a7009a276c932804101f24ff409785eb0ba24f8448385ff0f6201c428f414f829e31a43a18c24829f1d043a28c2880e3010407c815f002a004c08a844500fe315c06b8070825f01341c38029025e053c02689db008203e4a0c88a11a0e4abc95086bb10e2014c08b80ab00460764c04976083b300a49fe836d0ed661643768302825f053c02689db24ca010407c9419025e1a4421a81d9070f0ab40efc0290c69076645092af254221c408b80ab14ae260c6e1412f93b60f441b69541055a311462b812f0f65053e02689db008203e49fe814f022e077c014804d070e50643ad926d008203e408a82ad13b6499402080f927fa50640ec438780520134932804101f2228468392af2542045c52b81150a4a15fc029868f00c6602c06c900701de48a2181d80b0a1644840e290be83bf008c06b8baa83b300a4217852500a61a3c91591f71066115423192132f8640220a7ca0d07a249840dc8cbd1ae901c6a2c8070826317fc4f987b4809b01342e8804101f2104402681310ba2010407c85eb1a3d04c602080f9009a241c1e885d1141a49940de87eb27c217acac88a050d761e2c009804101f206a428f8495022a111403f87ed090e15a4409412f81564a82026c02907a206f4026875b24da010407c826d0f6e07842859647299e0dcc8eb404d808203e41368499191a4abc08b92a114ae0f440de8d072c8e58fcc0480690afd0106098804d00820aac1f3961f279e55443d940418262554402682870ac6053c0ec81df29a24aac1f78c990dae165c93993a1119604bc02082510dee0df43b887b712fe48e48ff901322c6147431c84530e4a0a6492b83272331077e01481d9029e04c4aa882cb03de5344b3386d703be07842c68d77193626e43a090df298d077e0148bc909ce2faa0ecc14f0262554402682a900521d8a0a7d3cf026301340a7813103b20c0c93281df2aee0414a0c8d47192234d40f9978c860701340a781d903be0aac09883031856351c195cd2b1a8a324433d84148607013415381d883eb350c5d78d331852343433d869483b30764026810302622ec40f0849e83b304c40a7838703b213e40f08d471a562ec464883852b0e23e20ecc38702620c0c098838719063444052804d029e0cac2b18a012bc64abc95087ab0a8e26bc5d18d15022e5f740ec95e90e26344c225877102f61a840fa432b8262053c24f84f90f6a1cf419544f98262053c0268a010655127e0988d1a870f04c40a7804d10e60cac68d4317975e2dfc5d396eb17490c0e68c8d111a265bac64142df8bda24a215cc191066d09be0d48fbf2fba5abc1d695331b3a4ae44c341d987d617440d483d52bc65034af486430eba27241298aaf1f7d04c60989419009a053c0ef9577020a256c0ec826f07761d0c3178d6117e20aec1a582df178109be37e8c0083bf506415587af194200bc1538bde83b355dc08294190556589c153836d0eb607643a1862f1be631ac36e8cb883b3381463e8df50606332a098c1d9026201340a781df057209bc3a1835b062e4b9c0ff8e29177e098c5c5431786b60c5c3848103070e0f648158cb91666371a1c3cc97070a355a18bcbbf20562fc2137c14f009a09bcaf181fd180109be18b8d6f04de37d218bca010a1d0ae60f081df809a04c415c8317179e1c240818c9d03be35e218bcd4d05760d2c18b80c71afd0ae60a781d91b1e1eac5c195e8826304c4026814f03b20fac15c9587070e127c97384f903c22f745c596eb17cd13e609385d109f1127e1c3814f03c21d0cac385d117e218bc7ac810511ea23dc99f92611062)) (q (ReplayFast.packedGroup 6 0x17a2132c3c707d203e40208169035203acbba85a50b2e4b0ca54803f1266024c1d69429080659bc198816314ae280c4ad8265081f1c8c9ec840e84cb03e4020822d04ca063c8dc42658a423e2c0738ff081d703e4020816302d2280c116895b1176146c07598fd14ae232c13243259f8a063c0c58f9884cb38c41b488930eb63ffc0c490f681d705a428d88bb01f201040b18a03045a256c1e3800f037e167413280eb064a22c449c40eb86d2224c3ad85611ffe41940759220864b4e9c449875b0072235a132c16902c6280c4ad852111be003c0b4851b117603e4020895b078e1c9c4ae98d50e4a1c7cb51873111261d6c1929871229e419492282650d45237e156816902c6280c4ad852091af3ffc0c791bc9103256c39393210f6600a495788bb2c9a148407b851d23f65ca43b8900f01c6431a2f1c95912663b844ad837d0ee224844ad84010e2e46fc0c7900080230fa4bba8011039d006605583e9003252a2276c3e9078e06a42769775039e03f400883ad0b3a52a2276c3e9078e165c2d28e79295102de05b824701560fa405884ed0f8201041168a572e9e165ca5485210b7a178c2008879854e036401491b08bc70fa4276818f054e0364014853f1fe516f66db85e309de16f21adc26d10f2220413688d706b616ea46bc26d068607ac13188c98082049449180f8917b0af446287849163025cb3748af88fe5a1a456c47d007a10ca13bceb507aa09dc95040298052602a450c0291335226e01497a4845b00a411640538052014a44cc0291a79224e014926c912300a4b88488f80525af2443c0291b9922060148a9a90ff00a4bb6487980525b7243ac02914f121c60148b9890b700a45ad485980522c8a42ac0291a1521460148d54909700a46a7484980523522420c0291ad120be0148dc0905b00a46af4827805237b240ac0291bdd1fd60148b528fe700a46fb47ef80522b5a3eec02917ad1f3e0148bb88f3700a45d6479380522fda3c7c0291aed1dd60148c8a8ecb00a4692476380522a323a8c0291a7d1ce60148a928e2f00a455e470b80522ae2384c02915751c060148c948dfb00a466146ed80522e12374c02919651b5e0148caa8dab00a464d46c78052330235fc029196d1ac60148a688d4b00a461346a38052303234ac02916e91a360148c328cef00a463a465180522c0a31ac029167918be0148b168c4700a463245f580522bc22f9c02918b117c60148c728bd300a46254511805214422f3c0291bbd178e0148ddc8bc300a45a345d78052356a2e2c029162116f60148dca8b7300a45ac4591805237aa2c7c0291acd16360148be08b1700a45fc4589805238022c2c0291b9d160e09687530ab515d62af91348ad708fc11c91308ad346348ac8231238d157e8db823522cd150e02e96b28a83033449945258eb61ce2287cadd03d62f3a281c1f12731139e2e88c9900e1128e2f58a10893f1e343c786248933126456f80a515d5126605080a31811105604c8552862b00a418a4405805213ec6cc43dd80522d740f58d8a860700a45fd81d516b90a3e2e886e884c700a45ae4201808203e4b1f85832c7506f627c88328263360c0f08115822a2ea43a08bae822b1d0c5f74071808203e40388131022a17ac2e885ff12761ed2098c071008203e42e8841100e204c402080f90ba206f2098c11500e2010407c85eb0ba204c20f1cf1703b31cec45e936b248106f628f93e0822b01c402080f90bd6013441582b680e3013402080f900e204540ec81bd040200a40f19647299e0dcc2734201ade23b44755847d1dd61b6c20241e3805254ec3ad926d0401076602080f9255e4a842b495e303220764a06854309323c2a0ecc56903b21c5475a8499093d07662b48f0b0a05045602080f9022a049c2a081a2822b010407c81152c8e056c1b981a0822b00a408a926d0eb606f4038804d03b25524b749161070e10541ee850f040a078a08ac0712bc60454131940d2c8a1034787426380e2098c75a87150f75098e03881152bc659143918f0e822b4abc08b95e300e2013495083d50bba010407c81bd281a57a4b229513028204542c39692837b01c439187ba80e3010407c80710606128c1318195032e0a3c2eb96f10a5206f4a178ed11db60e4432493bd086258ac4e0857e851f00a4038875b24da0a3c92742638946010407c8263024e5bc4a178ed10a4a43b2131c029051e128c181834300e2013402080f90eb649b480892550abe591cb1d83d701d203bc83d92370a0a47f423282631ae1157e92a901110661194b7482410ca11496c23819b293602b463044a3860601c402080f90a4a049c76884a30a8211c436d4541833605841b9452580520a3c1818071009a010407c875b24da14941b994d92c8e080610091608a4b00a4038926d0eb60a3c02080f90606013492a90110a4a58fc0ad870f03360acc09180e901de41ec91b851527411496014926d0eb60dcc80881610336553c62696e88a3b176c2c38023149e06fa205c02919365ed46c444058bae049c294942f1db63594622819d02be161a181c28f00e2010407c81d9060615042734303809a1dd40ec828f040244fa147c0710f6d08061c381e1082901c6026804101f217741ea92af2542578c205807103260804a0696452a26149412342018f764abc03881972bc6102c202812f0e4e) (q (ReplayFast.packedGroup 6 0x20cc8818c57038a024484345678d8e16e43dc80a12c82056481793c1007e615a145c2ab0b121c5c0dd856705161c3c3b8837d237d0a2e15382ab0376159c33d828b060517ce37681d50ca117c61c381d50ca20814317428b848e0f9c95793cf0516010409192a1022e02b407c8c5710661a3c286858f8a4646ba2b3c355075d14860f3824907730044131424983b6142a11bc5f500221a52108cafd299a0af40d48939172a0a5c02f8fa884071fdca6641bb8556097a0dcc2ab04be0aac15381b910524f64aa4954f29b2558c12383ff2d4606ec10882030d8e16e46a280a1049204342c897cf2faa221a101c8292ac60844a6c954f2a92080c11b86a9111e19443ba97cf0d7e0ee43a38f2d021a090c87e42379052558c1089549046e1bf43ba87a90baa565c35f42379052558c10894d92a9e55249ec86ab046e1d44443885b2f9e0284413810d0493409c81082431ed108de76287a90eca175441787450db908462f886a30d561aa42f98ec50ced06ee15582a703725364aa493d9105208dc2f882ab048e0a9c0dc93d910520ffcaa794d903760844aa482372ac6159c33b8ec5049217ca11bc521046d08464148f3929b2553caa480250d4621d411b819904220a4c19845678f225a8ca6c95491052080c2c782370ace17d22c7c82929b24f64290c2990fa906e615581b903bd0e260d582952e5a244a0dcc1b907860a9ca9382ab07ce62fc31885f10d8e16e43dc81e701420e243858521017e16f4462904106aa163a318d8bf0c62125c05f837f0493141c24b86ab014a0922318d5270c6216141c4c1ab004a22542ec8ec529ba134417585a3071118c6c5f83028bd31f740ea86348373396414182030371178e33d853e8acf02841358819103a233c47b88a70cee5aec2f341b98d420aac2c483c303720a9c189826306fe07b405084fb04d62084ad542db8fd21f9c40e883105b5152eaa0836d07221e1229fd2892ce1147636c83448a372be40508b0e89e73adc2d193da89db1824bd544e58b9a17f2235cd9101422d0a234cf1b08d21aac2a544699e9a37421cacaff0d522d021abcb8917021aa45ed435397fa2f621a0cb0516be2cfa144c14702922eea06dc2ab06a62b3406d8299054e0a241f3835706820194673877086834c3c1ca8ea511b60d021cac1ab035a5dfc234839503520e8cbf54469835206ac5bd8a6d18262bdc71a8c3886af5a2c2d385ad035e06acb3b857a864b1584be442898532036c1d181af03560f9c1448325252e0cda192c401112e5a3a164c1db16f50a2606d837701b60a641538289035606b4bbf81af24d206a40d584e505920d5c70a42c9831e060c7494289835e06ac93483770591036e0d5832501b60dbc144829905561a3c2348acd106601a402e894529c21a2a144c0db0b4e167cb4a40db864a06ac2358ebf05560a9c06d868f106659a4a9396850512382c02e890e851306a457b81ab03aa2d9414480a11c9511ae566805d00ce00242d3859f054e0d042fe8469835206ac207c5f503aa1a52192c1ad035e0aac752802300ca0c941a9c401112e091a1a0ce0b29ce0e72192c1ad035e260c0d042c99c1655241ce41bd874a009417f4169a55e636c1e385dd0f5a1e942aa816925a200449508179081a1c7c24581bc82d30f1c2ee87ad25a21acc3d2878b03520db495092af1dea530405bc3f5075900464ad8169078e0fa400885ef039e33c40df859d03724ff4234822d0ace5d3c39f846b2c8e0ebc1c18815173616ec05b974b062601d4153893f06a6138a148c2ad048d09962c2837f250a0e0a0ddc401064905a6008895b08d211ac075c58506fe07b4b758382816f06a449c809705e102c601c803731f901ae7bc80ed1fe1006617981ba802300641f4826501f201040758c412d5207242cb94a901ee004414883c72d621474035895b03da138c06480b11136426a058c95b01d60df407c804101d60064620801105220fa413296a90b2e52a4961853f03921dc44408a22803303e4020895b0162006438b40b181d6256c1d7401981f20524a5383e904ca073c2cb92c32746019c85080eb12b6226c18980751f3d004607580f900820fa41e380111d6202c448281ce802303e4020926504ca03ac15681691882256c1e3801901ee004405b890480330064c7e416982d209961538265052303ac07c804107d20f1c75888ab294e27ac0e742658522529cbba8597295203e402080eb18820f1c1f482650bc6100a148c0cd05910996155895b04bf100412340eb84ca0aac13282ad12b603e402080eb04ca529c1f481cf0b2e4b0c04880d500ce230c14890a10b4a0f1c0d4825f07420d04c6a831d0e2e0c4c03a8f1486831004207425f875a0d0450b825e84cb099493282b101d6529c1f481cf0b2e4b0c04884f3007e0b26489829509d9099607594a707d2073c2cb92c3012213cc01f83c72d5e05a4489825309d905a64ad83e9039e0f1ca5385972d5e4b0cc1880b681d703e402083c702d25d2c1e383e901f201040b481a901d65dd42d28597258652a401f893301260eb4a1484032cde0cc40b18a571406256c20782650c624bc415282c903d909960b181691406256c07c804101d60f1cbba85972586295c2d294a9007e24cc049966f03520cc41f483ad2852100c207852104ca221c10b8eb514b2590c4d0868f09f2) (ReplayFast.packedGroup 6 0x24fc3b8837d13f907a6425884110b20eec2e481e891371fa41814871862621c4156858890e31fa41b782a710e2226c37b88a101b20c0c9fe893f02ae1dc41be94a700ba269a451c0c903d921c6438889b8fd20a9c3f18302805b0af41f2802c90e30a9c11387e9054e0dbc18183af11360c4c9fe83550ee20df48b84829875e138c3f7c92d06251fa64ed804d00824aac07c80ab18c2277a3e7c3c92eed1e8e1e18f648f3703648b6479787de073c45185a130d51e3e2e8933f24c25c7402e81d08daf1ec438946938f2e3512292c1610ed20b149f385248b8b216410d85c4885707c438b43b9948208b2052c0a50e2e0e0c2c4878f04020ab42c483830f1e0804349804d07b908061898693077217741ea80712d5e08043d682ab09d642ea1dcc693017e0ee421588808dab1b5c36a442b8f5a0f2415580530f4610acbad93fd127e1f4c1be903d206a086c203c40710a910ae2f988910be238dc3cd87ef10b210ac317479b849e07541de87cf0f361f761339573102d1a4e9e786930f5a587c1f483028f1f16241c187398e72636c4404739b1b61a4a36bc1eb161113ae27588710192163231ac78f03d618d2349d3cf07b9158642d81d50b1502960528a40881b026c1d643b99b2220a436b43498bde1a4a052c58911e20e0c0ed8589077205f415683c90556636c0f3834900221ce431785c5161202fc31a80a5046e24fc3f443498dda1fbc3cd87cf0fba21c412780a5076e57a4a0692af05760d24350873b020a57821dcc17d055a079c15583b90fde50344c092af2eca004c70d8561044e08dc2068fa891e31eb41c148ef9976295a151c3a1054523a61f6966f039e058c64048e59f7628bc7c048e191a25bf246fc7412c0923261b588c88f27379c9c34765b0f61d943c98fe691af2da40868ac2828f051c0a48bb491632b645aa8ce51ad9229e79f8bf491331d145a74895aada04ea447c60d3211221e27b93f88f2f1d0c3a28df084b7127c12d41e98e8607a43cb46ad8d5a221c6088c5c910f1aa43538c088d5b374460786ad18f1220603883dc85b70edc16d81b490df1e3c0f087dc905f4aac0384829814a028431a446b84c211aa413c1890306433a0bfcf9d02fe3e9a410c4a1008e594240ad4670bfd061e88791a7030e3f9a3f9c0790fe51fd604980228fe701dc35847e98f46086c102902c8fcf216c0f387088e7321640f387388d971b2c4e147e58dee09423dcc6891f621a3a3d4c7a91f12425c119908a8f531ea47c082351efd1ea61208fda847708ec8be8233228d08ee120823b22511e4e22d8ff88ecb119c7934763a36a472c2338fd88ca319446e8473fa38a08d48b646378c6e3632398d1bb030a4462345c59929c50d961b28c2c860f0c1c15e837887b70f6c345470b88ba5be2372d0d7036640ea36ed29d0f691b4e8b782350ad11b361c7970e8ccb173c366463d8c7a27bc33289368d8f3d5c63846b3a81201b4b21468b8b821b4a328cced0dca36f231ec9ef0c7a118c22a8fe88c7b3f8422e91de8c6f40fc671463186d6597a2ecd5c9085e1bcc76245b98b36525a2c8cd7527c1163e30498988acf14a4298813c8a4311d422644f186fa4762264c5e108721fd2192c6e51ab90c8e4cb8d86852f180c19185fc851710047e8426f8ae232a42d94223a8220eb20dcc45d08c646aca0491a283330a9c66582a70556088c0cc83ff07ce0a5c33d81b92a8e55dc2e894190082045c3ad828b03ba471c77385eb27c21a3c5088e97281e09ba14bc2a7055633220dcc22307ce06e46658743192106e633d82970cf646dc34794bd300247440dc97ad239906e60dc86fb0a2646ca14bd63b2b0e106c65f91d530024722111c35f1921066615382ab07ce57dc0cc867b0446323c583835f23961a3c6e280bf209232b2145c7430e823222111c1990cf6088c648835f13a9088e27b9319248506666638d450e860d7c8eb875b0a660662108d7231532502a0dcc35703aa2c1c3538afe83332c140ea8b8681b71f3c0ea885880a7138c02982ab03bd014e271852106260a2c02980db055606e40dd824707fe1e2c1af82030b75036e029828b0556091c3c583ff037606e4153835f0ec6227415e80db2d1e3e1c14b8941064a39fa029c28b0556091c1ff81bb03720a9c2b380530e2d036e155889d0421014e15582470f160ffc0dd81b9054e0f9c10184f101b6066411185912c820a644898fa90102014c202858e844706e40dd878b0556091c1ff8203054e1a3c1118081034205642f88fab01d240ba111c2ab048e1a3c1f381bb07fe1e2c0cc82230b6e09643c583e7035e0eb4a5e898712260c0a111c2991cea582c14982230c7a5d7c0114199835a39c4ad88fc281b70aac12381b903761e2c1ff820309e20a9c2dc94170556091c34782a7017e17643c583ff03760f9c06d8199017206bc12c84910c623a5c23e84c91cea39aa318c1a1066252f41524199807e00dc0d140db837206ec3c582ab048e0ffc10182a707ce0a5406d809127823c241d68983007e06640a683028b731644b20829912f24f022c8c67b0be244da278c1bb03720aac1538011255e010408b80f902c23bb443787e5070e19ec88484f1038a427a278d2a1053226bc2788fa88acf1e2c363870b040622646a2856700224abca0c804102464a8408b8793020a16443f9863702c2)))) (q (q (ReplayFast.packedGroup 6 0x14a272d38927c101be338806f0bd64b6a235c46b195d1016643840489931cfc89d44c78ee2078a25bd23d222e481c8598cd5248105ce02f9729270a05ca24ed2d10bfe5964a5f448b834638c41164439814e15e495d98b88523066c148432381b218dc191924a86cb44640c18ffc86b319e405343498f720b1a193cefb1fd90b1e27c848b014d074e053868f09f106e62e78276836316a42988ee3004504be01292fd2a1612bc98041038872029a067d0e103123f5a059c7411bf102263ad8413029e4382007c2ab001e022405385150dee02943c887710f6e0df483e80ed2471003e04480a70a2a02cc36286c9055604bc00785ed0f6e0df43b89239274a040c07780e720264014865400f8166131c04480a70a2a4e04059812f096e131c36483ef001e04bc15580b3098a022405385150dee0fbc0d89643107e074a007d273039e3a54067800f121104be05984b7098e022405381ab0bde04bc3418443037104be360812f10b902ce15580b3058e0c9c2f6834907de073c15480ce86930c9c04480a70a2a4fd2193c0b3058e1bdc1bc81d281670c9c1638089014e02cc2228c470b0e0d2444f939a869317bc49d8a3a864f02cc2f783ef30d90b1e38780b30112029c28a86f7050e4b643b882c70bda3bdc052837d08e211bc3c8924705561edc809919924ae18a419342c781664b640818089014e14540d894b705520b1c01b8882858f0fbc05c93c12d7106c600a800902ae0d62059c1b10112029c28a83ef01660d2424e8365099217b42e6936109e64f543b881cf019a244c797800f058e0aa405c42c787de073c07f8089014e14540d588a924c21d6c1cb82c71d2a130c24784850d061a14312436587de0044153836489931bdc0e9c0a50f22074a24ec34903620224053851507de0de400882a906cb033c4524349816606c404480a70a2a040c16f877106fa1ce41a482ab0f6e0dcc91c82a90f2e03bc07393c1032a3e42059c089014e145421280b31dee284415583dc86930aac0e9c35b06c906c604480a70a2a06c40b28425090506e604480a7036214547868164836300dc0b2412f893e60fa067cc411d6202e2044c453055606c4045836306f2074c0978453011206e406792fb055606c41bc836301161bdc3b183490f6e1e4405243498bde1392097c2ab03620de41b18453011604bc0e9c5170e4e1fcc7ec41b9855606c41bc83630ee206e428b872709e106e615581b108a6022c04480cf08960d8c1bc812f825e1c8c7ec81b9236906c60d885cd0a2e4e020e5c9e703d60c8a097c12f093906c608180890556033c1f7963b0e721bdc05284530896072c0d8412f8e1604bc8d241cb86fa1dc43db9219087213240f581d28113114c37b83ef06924d84052879105560d6c1be87710f6e0d9486580e303960224809436586fa3faa1b1c36506ce0d8c1aa8a9086cb0d94531407b80f6029a244c4890eca029a242c4850c7a029a151d8b9014d09de3c882a304ee029437b860504a200449cd460585460bde28581db0e2d09de151878b057a09dc528860507ca25740d492a100a61eb413f94b884ef0af415183cf0f1609dc1438afd05ee5edc539805314750bde0d5878b04ee4a0c1e7966f05460da451d85dd255e0944c488fbe84ef0fb40d582bd05461e2c34b836914764abc17b82768d2f0a8c34b964d27351a5e3c583cf2cde0fb4151869724e6072c2cb8933012606fc9cd4697b0ce27fa151c3cf0f161e1434b836b07da59bcb208159012e619c15180d48d2f1de402987910d2d1de63c880a50fca0a1c3bc8791014a1bdc9e7887106fa1dc41bf82630142228c3cd80d9005223449e090788f37036401490c68f0b4f3c1814779a79e0c0c3c893fd2c8e1a5e3f280a4882f105c053462f81321a5a2fad2c300e105a60b487ce88330724a6c8053050e0ac42fa8b090c5e081420c8727080245241af80ed210e4014817441983922c24029828703da55041b683910f0a014c14380d7217507b62fa862f040a536414396a10b8a44ca097c46708ba46a2053c12f1ae6029c550841903d9175ec0c98228b7b1e441e495410149029e41993fd014d106620c8011106510666b9812fa5820fc409784e70831138e92792430ef24942053c0a71542138c0f6c1e71669029e2de8833025e004448083e9166a36c40f682ad0f62227c65185332c3e365c6d180a71a4107b609795871aa236bc62887710d1e07b41aa867b2392100492b45bd89c64ab459a44e39b4a0104550883303e200446b9441983e22a82202cd9116290ebe6c88b390142329a148ce2b04590a362d185fe84870e2414a966f1d6108aea8598d083db36943b38d5083d319dc1af875083930c4c3f4887105220f1444d93fd03d2090c1b682a7100a590402982ad018660c44688589005216dc00981c9043208ac146860924ee0854466938f0d4259d40f641c9ac822344c1885b7002605640d085a1067a0ebc9c7841903910ebe4478214839302042cb81c9033a04fc2ab8421260650042de8e9a84870a9c1d7889b127e090c1a384e30522086c20082ad00521e6a0f4c1e9048721c42dd41e991360a440f4836d054e590415680d900522344b7e85890a4610149e888791fe6090c91441e991360a449fe87e91082212c0f485d70cfe1eb427a877106fa1a3c291922c90830d1c02982870436) (q (ReplayFast.packedGroup 6 0x13fc3c046b98e7659440a74679832a003c05b836f031a12dc35c85eb0cf202dc00784b70b321004ab846b9895217ac34795a50eb61a4c63d863d247d12de0c680b7001e0654c7a836d0fa61b2405b800f0d8a1f4c0c6836f032e0654347948f070a1734c7a851b253207743e086b9079200bc301849d2c8a1bac25b46c986b218f43648c6e8d8b02dc20086c48d930b641ac863d12be30d2362c00f031a5662270c7af2b31063605b836f032e003c0ca87b10c06145c34186c50bfe1f4c2d0818d296a13843d886030a2e1d6c36446c5816e003c3d886030a2e0dbc2e785cb0eb61b14364c8af0f62138a362c195016e003c3d886830fa51b066ba95708d3b06bc0d689828d2f223ca1646858dba0ada341d5710d0316646ba95670f3119fe2f586030bfe11d4b8543d787ae2b0a2dac5cb2c9617aca6f84710b6918a62778bc48b6b1a2c2bd425f83aa097a205c1eb0815166e87381b3209d10be20581e1159d106659481e115a5101eaab904c871f0e3c31e81d507af0784573438f8c7a2db40f58ac283af0d640eb8af2831b00f40c6842e870f4834910845523dd06362e5818c83af0e1c0eb82d8870f18f41ac8c3e851b17ac34589510b2106ee2cd828c816f06ec05b82f583c2075459842d98c7a0d645bb42cfa446039c85c425f83d62f1a05bc0b70376143a0f6cb8f23b906ee273800e816f003c273800f032a524c2f681cf07ae0fbc05b96fd03760d0c2f682b503fe20ac72885b503d62d8c4b18b50837702dc0ca800f2926065c2f696fd14224df4ac381cf07de5a841cd838f056a0abc0ff87130a320dcca3182f52a2e07b40dd8c4283db2c3466e8cdb19be028c2778b3a83773534c478d791afe086c2779038816f065400785ed039e0fbc4689492801f003c1b6836b1101003e007862904d9003e1b781c929b207b405b825f001e0c4c0cb81bb00a65a8410d90d1059e40b406f81b308310b3e01b93c131d202fc8428515293d02de1b781c9032e06a41e398fd016252a402094bb0b32165c2ce80f9316202f472a82cf012602da0f6c36f0392003c1898197080206ec02982472d42086c37b85bd03da63f4008941929760e1c3ad88931196031484c41ed83920dfc200805303760dbc0e4819503da02841f193fd21421f4c1be907c801f18a442481c906de101ca6c825f06de21540e48701032a065c1a186f7014a1d0c16c88512976216406d80a127fa003c85087d306fa40d2314c1970cfa0fc61f8882f0c52010464c94d1142a16642cb81ef29d223ba33ec3f107b919e6ab38e5488a7114c340441f88a6107a20ec453083911062298440887f114c21f451188a61442053c67d014d119623280a680f301e405345018a02029a27ac4f5014d143628680a688c7118c053446188c2029a22fc45f014d117622e80a688b7116c053445988b2029a22bc457014d115622a80a6887b10f4053443b8876029a233c467014d18f633f80a68c6b0e8c3b94385870a481a235cd9108d500b61b4802c82ff209c0bf420386d6080a2fac2531f7d1756af585f48b0717542c1462987e201c215fc287057d18762b88a1c837b0e5c0de46058c7e22b20dcc1b9316d12ae2558822877f00244414269877e09a22f8c49f13b917be24f88128bd3523cc6b82c68bcf1a2cbdc45e18c7e3cf22e0ccf714590c9e19391ac8b274f9c2948e9085ff5c6c17f94cd316a05ea28dc7c1142a58840ee44f98a5238cc9f38155022113c659681d51795102e5e181d5164d0f8e2f8840e870b445c2b29240870711fc347435b83e218da1abc69d0b650a7624384890a261552111c2231e062d9a111c0c5018e306210bc5eb102904ce36c86ad0fa901de03b80a68197032c2748133157e052e3d886028267032c27d8ab28197085c185801114be3d2c116926514fa17441e39577035204cc3c58ca10f5e00bc1c58dad2bae3bd455f8ab301f205d4063814b019641fc541829d044504ce5608a6d045a499453e9547042e027cabb8105078e04cc54796a3107a0814354914906a7145c55f4133aaee04cc55a85c1045a499453e801114be085c2e8874106a62afc155898514a6222407c43538d521b8210bc22d24ca55dc1a98ab314fa13ec10b8ac10d5229b4ad58da1119e2a3c93581332f1a2ad210bca9507ca0d4c559822d09f6499453e87af2fd2085c6d68a8f1e9e45221a9cabf152a08b493283c70f622574b5180110556035c28b8a7d14da2a3c1029088862b0d5c1a9421f83de554405f836f0f620f0c15595412eb6087c18a835b070a0e0c38f861d194255346df4385870a0f8c5b3835517190f8e60d835503aa2c2a1c2c0d720310d6e5c881d5161d0c5628d8d9118fd087e0f787b1043e328438f8382843f07bc1e1836f0f62100c1cc975b2a820aacaa8831506b6396c10f43838c0607ba1adc7b107860dbcbad82ab01ad087e05f901f0b26126410d821e862b08a4c2f812d0b1d087e05f901721260d5424c41ef86fe161418a81ef043e09dc46484f100a602941f185e6862b087c18a850a83df087c18a8277059609b40f081ef10de1bb41ad8384862b09dc02081dd255658fc3878fee843f087c36a8277043e0c5431a840b2dd607ac2f0421f84ee0dfc10f85e900a64a142b0421f86de09dc9fe8053050e0e0c3f1893f043e1dc41be87ee89e752e402944f1a50a) (ReplayFast.packedGroup 6 0x42320f4c1e9062508061f48011055a0aac10041e9855a052c102837e82d3003c9cd85db29520ab49cd814b001e029408281690d6221d4102805307764b1404f977d10361d0cb084169a7360044124414b82964e6c0a5801105ed052e007814b29a216ea0a5c5bb05560c0c1b793fd117a0df43b8893f1051029600798db029605a43a894d1014905a6156800f31b6052c37e867700a60b2c10283b702d25df440d8831014a5064a5d81e91126572a052c2ab055a003cc6d814b0dee02941f2856104032014b20854b2d9623442cb93c10e4e5b620b4c09f01424b1442d414b8e121f9c00881db0b15003e007814b00a60ab4132400f8296003c37b87ad0b7a4e74116414b8f62180c16d82ad001e02fc6c88169029663d42f6944307d206ac15587252d52234404b82bf04023ddc10f8f6b045208d4b3e8f6c843f549c107821f05de3dba15fc16905560b6c156800f12020ef40f382bf04590ef65848aed15c226ac57a42bf92021ec41f4961f03fe1d6ca2182ab11a260c40ff87b107d2587c09f93fd0a321c94b7a87d309c5052ea2182ab029614644704169877a0f8c3d882ad05b6003c6c880bf040205a47be421f9ee2087c39285191eee08e422b82bf1ed9087e7b88f7509363de438c8f77090a08e4a7c8f6c82d30ab40b483e329b21614156821e8b0b0ab43d895390c161824a9d96990556022c28c86f482d305a415682db001e364405f83e30f6240da1f1c00f060505a60b483bd855a0b6c0078d910556035c111840f055a02fc3d8901e857f53e47b9416982d21ec415f87250c050afe16d81690f621c4c00782ad1b2202fc31e907284533dbc11f8f768437079c99742018f621c4c03c4169801e22dc11682ad03de0f8c007c0110556003c0b480530f6203ac53f81db172505a61e382db055a1bdc10d8229045a50640f781690d46188c35289e9014a19dc3d6954082d30f1c156821b045208b40f796a32832003c16d82ab04020f941b6816911261d6c37492850ea207a4af74201855a07bc16d86f7014a080444997870dd108a610d800f0022076c2c6421b801e161411681db00222f9a007c011001e086c11482c9045908a62c2831284370044155805316ce1ec40ed80eb0459003e00780530f6203ac11681db055600445cf40eb8ba21b12007c0110556035c1e382db055a0ef411682bf283203e42c281ef2d46003c1f2816901d5003e06484ef0dee02944d587010d7e1dd410d83470e8e003c039822f212a1c943d4400f801e5a8411496451f1d003e7c0800f212516163d885c2877b00440be81db00ea142c06480110556035c16d84ef055a551c04f817901e23e143ec910510322e2c4df8c0085b70b6c11683bd0022076c5ee43bd85b608b40f38b4285b7161416d82ad0f62170c1de8aeb09321b240ea8b6e8d93314c57582ad017e1b5c3d882ab03fe510cc7a890127fa05441f4899318aa23440ee961f31fe040c610810d20450ef616d87b10b861b5c15682ab00f21b24ac381ff288663d448093fd02a20fa44c9893f018623440ee961f31fe5bf410786d502062cdc6528d531b6636ec69181a5077a0f7c3a3838c8dab02fc7ca8f7311ca06cc10d87bc8d932f7416d87b10b8607545a145c38ba20afc2e142db8556014c3d882db161e00442e88b9103b6032c362c0410b8755c407c42db85b6079c11642db85560ab463f80a100a61ec460b81d51722561c0ff83e919a633a4b0f85c3199a0814086834705b51ae61e1836f2c6107ce0f9957c8b6b186cb4e44b78dca08c486e41f581b20a1c02d8655043a202c43584410ac64f0a0cac3c52a8102de00780b7031a065425b81f4870715fc23a859083eb003c05b8197031a0e0c0fa87d30b6a1004357c6032ada11ec2d094b4893b172c3d7849c8b6b1b5c1b781972aee0654c7a836d068616d43d7802f19423714a958dd1054e27844588b4d014607543828bf28b6b1d6c200860308fe138a1c1c00f016e063436b83830cf616d41b7819531ea1abc3e988650a2611d423f838503ba00bc6508e8f2c8a4bc415380d70c2e26f485f46af801e02dc0c68195096f100433f4383832e003c05b957715ee065400780b731ea07545bd41f5801e02dc0c686d706de35140fa867b185507d605b800f06de063436b8d45032e55dc58e818d016e0dbc0ca800f31ea1bdc2da84b7070607d443287d308ea144c1b68195122e1a7403f808106de065cabb85eb095219fc3cc8b7d07ee0ff42988e851d1a260c62d8093080a1ddc83541f58dee16d40c680b706de0654007836d068607d423a83850afe34ea0fad8f50c0616443d787c10eb607d43a0923e87071bdc1c188648b6b063403f80b7001e06540cb85b50fa613fc357838529aa0e0ca7246af8b9607743e0849d8792127430144ff88ea11c4a7244b783aa2ea20c6c0b706de065c0079577032a63d40c6868f096e12a433c84ff014e1abc35c8b1d0eb643cc91f81b3022a4184aaf80372df91ae600780b7031a1a3c25b867909fe029c254836f032e0654357875b2aee1ae45a88745247d1ae600780b7031a1a3c25b867909fe029c254836f032e065435798f50d7207545f846b9821a43ca357c5cb2ca214a435789ca89ff19e40ca800f016e12dc254836f032e55dc1b683430d720d6463e8af7185630e42e492952b7e23d408687c918d6))) (q (ReplayFast.packedGroup 6 0x496008804d024a09b2278c01110e607f415a44eb8bd614a4a5a847b0ec112b68fa84fd244d12ae28685011ba1121619481d50629119e85c877b216d049e18a81d503b60ca4093822c88735b142a4441999de2fc2207d1e51fda1164900440da826561212fc25f08310fce2fc89a287e342bc0e29114860f0c1c1bd43e39e32119c79943db87b62b1a1efd7df00da38aa1ecc4d7243d0ef6aa1819a876f180c39193ca876b550c15143b38f3a556a1d8c89916350e562f594331d8e1e620e9c2c70e46074a1c5c40d0b650e1e24587c5058d0d4e391848886a31a442b8857708710d3e1c3944503c508a61148dfa8683182c214849486530d0458486ab0729041e5a78107039f34cc0848b1a82db25c40b641c7838e173413585cb039e591c9bf83e507860da4c4e808b080617e4163800f0d1d0b7687a818b237109ae0e3816106d61a040d04257882e47ca120c36b057a0f0c46196e3034204a4a5041c7839e098c0ea81c683a3230ca22801e82d7165c2cc816a839f176c2e888c9045a076c0e3d6470a1505ae194857882c71e240b1884d0fe223ecafe81c682c71e2493597bf0f7d036e30d953304ad03262e693ea814312bc2a9401782d629f400b8a9f01b62b041da80a114be03241f687170bda08b40f581cf2c8e5d3c5238163156e26d42c38a8f2936041443081f30d421aa455a83530ba505ae00b8a9f02d608b206dc017153e028452f80c907da1c5c5309392819303241208a4681931c5c11680c9157e074400b8a9f152a0f640508a5f0bda0e2c93288a9158229f4547834f05b903260508a5f019207441f78017153e2a541ec87170bda08b40f581cf148e22ec93288a91582036c53e41d1952a005c54f8a8303a209ac55f850d06a2291c1d983b110ae234c559835924bd0ec600b897b153d0d4600b8509045909ae0508a5f045a1c5c28b824127ea291a120c01703d62a7a0e8c017153e0f6438b822d03a20d44120838b2725090638b822d0a26028452f85ed002e2a7c56083b507e6214c9358f590ec22ad20e8c22d002e074454f40c98482032438b80a114be17b400b8a9f045a173463386010a2e07460f582b324ca291a064c017153e08b40648a7d02d749949c940c98e2e09ac3d58ac1002e2a7c1d887170142297c2f6822d0b9a319ca49927303a22a0c1f6934f10a607ac9358a471eb22ba445580ad156a2acc0b59667019223fc3b88375214509ae00b82610142297c38b8c670565090638b80a114be17b400b8a9f24e60fb41a88a9481b7612454740a19e42005e00b8a5f0e2e032c06d40178e2e032c5238901158208b444f8abf2886005c55984fb076e14fcb3888f7103a1f6c06182a714fa0284078826b048229b21dbc71712022b04116889f157e1aa452d40178e2e08b444f8abf0196291c4808ac1078217241f485ed2e9e510c0d585cd1506005cb658ab31f7a5b9406a84fb0f8e49bc04b8a7d0d420f149c784d1004a1524a704017802e1c5c1f485ed2e9e63d4a2f9442802f1c5c2f681ab045a0fa444f8abf2d96173425189011582009c2d993010a1a032c52383c10b925d3ca218fbd2dca03544688097002e49bc53e86a1078a3764b81438d845a0dfe932937e86fb003c28c851506fa09b40f8822d00e2049609283f086fb146413685190cf9022609d808886bf040c7f34347972e488a190d0b921021594855431385a643ba181c3350cdd0bde85690ab08b642ca170d0a72156115c85942db816e00dcb7a42d18eb6078a166d3072f324eca15fc30f16490ab683082aba09a115c828426981ae4eca133c69103c50996c2881e2849f010407c424b85b218f41ac81d515e5089e27881e1044d087e04a821e848b010c25d937c83df01c4a6881ee8173096412980b8846f490422b91f0846b172c29495a50c5e16ca114c7671ad9089e0f58ad8843f12c424a42058972511a048c09126ee059406a42018bd64c020f4c0d701aa0194c7a41c386420bc20e0cdd11ba6368462f41b5911e43620b4c3670d1e18f403d8fd082970fd49a340dda236060c80040db83aa291a062d52729660a0c41b400f801e019c3d88d9e814b076c0654067855a014c033824f06fd019e15582ad001e052c16580c502d2019c10080db06da07a406b84eb1fb9019e06281e902d202940a582cb001e636c15682ab01ba070403380dbaf46536410787270a2a234403c84eb1f25019e156800f31b6014c052814b02d207a40da80c505560b2c06d96a1044e019cc61901514361c9c28a80791f6d036e2f987430776036c1ef838c8383014c0da83bb0f12176ca0c94a9258a041404f81c106be25dc17095df0e0107061658892836b0b2c44885db078e50640e0875b11263aca06ec0c503d2052c16582ad0556004449f80dd034a17144ec8e9d01d24f6471c40dd855a0dfc00880c503d202940a583bb0f12014c15581b50b8a21641ef82bb068e55ccc1e880f102e2094122977d01ba12b20dac05310fe0ab4007814b014a0eec029878903d2028413388172ae6207c3e6956f105a17240da881b102203140b482cd10860b4413486a1095601e431e824a818b07a40b480a502960eec3c48053001e0ab4351824f018a070c10082370d1a069405087dc818b02940b482ad0d2a014c06281e902960b2c00798db05561d0c20785db078e50640e0875b01ae) (q (ReplayFast.packedGroup 6 0x599c0da417982f22dea0f7d46d2e96236c6dc833d0d864f0c31a417983de05e428985b903e905e636c817883eb108475b82c70c760d220f7c75b022a3ffa0bcc315062e0d747e9401983be174400781a900220f1c02695472aee045c0cc82b1007e100400c8b7b1b8a1cac36c93a102f217d418a85a52a7e0c6495b93510c2106d649782bd0369070606c80d70fa21cc407b81731ff9066605e8117002205d402681dd03be032cabb9547007e02b41e38771033205e4ba588db0a26018c19080e7068d066606e87931f4102f60ef81172aee551c01f85d1001e02b41e3801103524f842f584a3265217fc9d080bd2fba0fe42008093033207bc2d983ad25d614bc77a82b10cde0a9495b92b526a2078a0ccc1791c45045e0ef95772a8e00fc2e8800f009a0f1c00881a904c603acaa89419049e4f8408b83f9080217ac99481590946315c9d0809304d609040b0838308fe11ec23a97ef0b5605843ad8ecf001e1b6420083f905624f64776864f04b656c44c3819902d61ab48c8925303ea485a0ccc00f05621b64200814f0d2606647d787770d560702135c24f007e0924742817183225fba0acc75b0bd610041fc800f07e600a42828e850126318401181a130b2018c74b8158815b01340568170848f01a497b40ad848e032c0758401015909263ad932903525ac436c851f01260922056c247019601cc12785d127c203ac12085f70f62551cabb803f04c65064aa8804d078e06a40d08c61015a024c36c875b007e4ca4039851f07f2092674285b3074a0094124857908e6110c236864f093d092634887ed093e1dbc39981fc848f01d400882c883df17acaa39577007e17440d485b303de159a120c24f06da503a0efc04d02e3003c0ef404d809a003c12395e92542588c026800f254209042ee878b078e06a44d796b1280e024c0b883e52bee54fc1584171809a003c12380eb255e4a8412098b10bba0f1cb588093280e5f7406587a50f1600440d48ef502e20eb41f383f50e62076c3e84241aaf201363d7801104921ebc13b8241009a1c5a120c7af09f902b696294bb115602b407b93a70046057c12741d78c8a3c4a0e9c359240d07262988798838f00a40b0837d0b2100c60b0802906fa1eac01886d72b0e16e406b82af038e09ec251837d0c3e1b5c12f81c903a6102c0eb81eb16d9075e74d81eb0c51074e1eb8adb07b62b2a0e4c6d706fa187c17a41c7805205840d0807f12460cf43b587690d6e3b8c2db81190586071c3668336838f00b43db85eb0a4a00a40b093ad038e011482d41c780520df4ac3980301ae4ecc073820682db4eac822402d82da071c0e487b5005205841f281a1124613cc03f8081005a2ac416182b1009a04fa0e4c36d0f69071e3d9816d8052058412382b506da19fc0d0416b877215ac2b44053881610ba014c16b00524c8c029402982d6009c029802902c2561c2f585f902da02dc76989232b4a1e6401c81c70b5214c40f283dd00e2175400785050a3e1a3c2c3985902b307240ac814f014e1a4a0e4d23f2abe04520b6c16b00a605b4029851702d605840d0836d00521a120b6c7270a3d05ae0b5852902da57fc08d840882d7014c0b081c903a603acab886c1033606840b5826b0ed6601497a41d389e2148a0e4c1610d06046c2154159a3de483422b923e80a7014c301842b00a6180c00782468237072427e405382c2014c08d81a106da05ac9f0842a823705841468159081202dc00780290b121a3c286820680a7058402980b71da5014e0b093e900a60cf41b68fc91aea16440cd81d300521edc3dd97811db9014e01381610ed615cc2b692f5002600249e882c700a606840cd836d023613042618e2d0855046e3e284310682154a029c3e31c4100a6014811b2c4e13cc029411b805217ac120811b00a6645c3b040538052009c0b080530eb5046e01484e70bd609040b085cf0f561e743cf85fd0a3e046c0eb850907e21044b22844d0f31142601e85d8882314c41f89703006e04fc16d41d7848205840cd8aa70e425244c02964525ea0a8a08dc02904821eac2f585cf0bfa147c2739587004e058408d852913961464ad287490e9e04443b589112ace4fa431286870012123c10a9301128a075c71280e31cdd0fc6014802702c2014e55384112e2900a60ac81610812019c029850b0b12148c143850d01ae00a406c83f0848309042788246848357fc120836b0a121d6a120d40f02c21a0a0e3c1c72ae205841b58ed3038e4f842bf8769144a145428f854b04821ed22a5c6cb037110460b085eb06d63b4c2bd85a90afe071c3418a2505f6217c3fb841106d60364b938521aea2230c1cd87b50d3e1d2a28cc5eb06d6058409695a51da618c228ac1c7082114262e7957089e74f8c2f5816106da63ac9f381a10cda14821eec7af09cd098eaa8804c82b30564008826303ce005c0e483dd09e513f600784f287bb003c0acca4102b2005c1ee966700e1056621584f10022098c0f380170392056446282b082b3004413181e7002e59041b6815900a60a1c3c144f180ce10ae1ee812508110ee6369913c86af0af41b483c330f21e8a136d4310545074698881d083fb0e2c1ab41ef83520f0c1f282bd0a9209fc04996b0824b04940f7801103fa0ada0f7c26d024a00440f7842a824b004493284f1024a0ee2136c01104d9) (ReplayFast.packedGroup 6 0x160233bd6990c61075e31880b7033a12f412883ab03ae09ac16c867d0cca12040ac434f8c6202dc0ce84bd04a20eac0eb82d904d61d6c33e834f001e3a3433b844d02b119f638a80ac869f12f413583ab0eb618c405b9717033a09440eb834f0cef1204332c57703c50d3e135875b02620d3a318c1a305b21c7416c84010b0918be02392fe8c530b642e484731de515ce2b98ee50941188e0148372889f1bcc0f142658cda099219fc33f04ca113a310d23d08ae482a0acc15923ca477422d91ea82b3056490084572435056622a8461240d019e0ac80668393072403341c7838e019a018c03100cd187e332806687bb0f74033426384c6019a1f9c3f300cd13ae2758066876f0edc0334395872a019a308c67f00cd13fe27f80668c1f1abc033449d893a019a301c68100cd03ae07580668c031a0c03345ffb1d6019a1c1c38300cd17f63608066818b031403345fb8f32019a2fcd4b500cd08061008066846b08d403344e189c2019a064c0c900cd07a60f480668bef275c033406f80de019a2f3c5e700cd0a7614e80668947128c03340cb8196019a0b9c17300cd0a3614680668beb20dc03345f3a966019a2f6cfc100cd06ee0dd80668bd7225c03345dd924e019a10bc21700cd176e41080668bb3187c03345d7912a019a2e9c78f00cd174648080668b23164403344a98952019a2e7c96700cd139627280668b9b1a2c03345b98b72019a2e5d56d00cd0a5e14b80668b9355c4033428f851e019a2e2c71300cd0b7e16f806689cf139c03345c3936e019a2deca0100cd16ee4e680668b5f24ec0334597922a019a2c6c94d00cd162e41580668b1321f403345858ff2019a2b9c9cb00cd15b650880668ad73adc03341ff83fe019a2b4ce2d00cd159e72280668acb4fac0334561941e019a2a5ce1900cd14ce53080668a6325b4033452592c2019a291cdc500cd146663380668a2f282c03345158e7a019a027c04f00cd128625080668837106c0334513aca2019a286d57700cd142ec7a8066805f00bc0334509b202019a282d8e300cd13f6a21806689e74d7403344f18a66019a269d55100cd12f69f08066885f589c033442b9942019a208d54700cd102eaff80668813566403343f1a796019a1f1d58700cd0f6ea49806687a34cfc03343b9a7ea019a1d5d3e300cd0ea69ed8066874b4e24033439fa7a6019a1c2d38100cd0d763b0806686934b5c03343418bd6019a19bc5cb00cd0c8e3d58066863b17b4033431b8f62019a18cc7af00cd0c5e28b8066862b144c03342d98c06019a164c5ff00cd0b0e2fe8066854717ec033428b8bf2019a13bc5f700cd09ce2e8806684d7173c03342518b9a019a11ec4bd00cd07d6304843283871dc419141b980ce0f2c0dc95911c3d06d607b81c3007e1fd20c4c1891ff5039603385a50b3a17fc2d783ab0b560fcc072801900ce1e2c2d2859d0bfe0eac2d785ab07e60df43da40e580ce16941d585af0b5616742ff83f306fa273401283a90f1a1e2c0da87b500fa11fc46a847309a606840d180f703ea22740b097f70482183c1a2813f1c463b7c01f80e5050a1ab20fac5a50b565ccc2bc8e231dbe03943638f4481cb08f44a5407d80ce1e2c2d2859d0bfe0eac2d785ab07e60df43da89cd03ea01f403984011d5a039203ec06703ea1e2c2d2859d0bfe0eac2d785ab07e60df43da84011c4611ec79b839f0f160e94c95990300fa094419b8161032206f444342518f165e643489767025a4efa0fac0670b4a0eac2d785ab0b3a17fc1f9837d08ea18840d0845103e90906bfb89c483df35145718c291842289c61141df87ae07ac62141b580ce16941d585af0b5616742ff83f3036a07bc23a847f03be06f401c85a5073e16ac6dc946d0af65d443b881f5b2063cda0efc0670b4a0eac2d785ab0b3a077c2ff41ef9c46019c2d783ab0b5616942ce85ff139a08b41f9837d031e188476f41df87e60df431041b580ce16bc1d585ab0b4a16742ff89cd045a0fcc1be802507521e2c0da81ef1d16175c09d9449050a1e2c0ef41ef8312388a0dac0670b5e0eac2d585a50b3a17fc4e6822d07e60df43c6878b08fe11ec0da8f372ece07bc0fa985b3256019c2d2859d28d217fa0fac0670b4a0eac2d785ab0b3a17fc4e6802507525c8414241ef8f161b640efcf3b0383079c19441b580ce08b42d2859d004a0ea41d5839f0f1616ac2eb813b2ffe00e4a24801b050a25b40ed8ac5062a393a09eca570279066603383d12b75061624382a282f34acc20f413d8fd6019a08dce0d1c26389a05eca8700cd02b6746937080cf10ac03380ad002e046c12840ad83b6142c12880112739029600c81df022e032c00780ad002202f4045868f014a0b647d1900b030a0a2a05ec01903be55dca188117019602b400881db001e1a3c16c8ff88033077c08b80cb0ba2003c05683c70022006415380bd027a17ac2ff80d90fa210043988e651ff904f602681dd017a077caa3801904e60a9c08b80cb2aee00fc00780ad078e00440d481c108020fd439585a505e209fc73c86e3027a05e418d817482f31cac2d2860300221f4406b80d92aee0f1c0d4836500c611fc23d98e31dea0c745bd8321070a19ec4f040bd83be045c052401983be045c06581db03be066402680bd022e032cabb9547007e003c05683c700220ac400c81ef02f2))))) (q (q (q (ReplayFast.packedGroup 6 0x200c431841d069a024c86183f90b0a00c4bcc42bf86820b0c13585b9032e17cc2e685d9020a02dc15f82e9001e020433a834101da0d3c40293df2c7e5e6404893b485d317642298dd109de2d240ea8be2857f1bdc33d8507061d05c60e2808d01a605c48f2808101ce03b48268091214d05c609881c5011a17342ec888502cb05c41c7413181a604c40b291ea838f02dc0ce89550fee5c9a0b2c1c5011a17341a08165286a071c2bc4165a86a0d040e2808d058609ac2e680d3020a02dc2bc857b2336450419a8c4f032245d48f083050462053a098c341038a0234161826b01a6173408280b7057e059423b8579121a15ec627819102c2071c1829733001e04c490641c78c8219f4007942c82cb02040b2800f038e58fc048906101da486a0e3c5b9032e17cc2ec80532436065c185416582ca12040408341058609ac2cf859d05b2041405b81c72e2e0674630857705d2078c32594f125e654e493d928085d316e406b82b104f63b8a0e3c165038e120422183410586167c16c819107060ba415a876f0d221cd4729953885d3059404085b9032e17cc2ec82df05d25364153834f24350ba61a082c304d6167c2ce82d902320be417482592809071e0408341058609ac2ce80b7124600b414b82a7041e0be43fb41658902110c0408341058609ac2cf859d032e176408280b702ca071c0b08923005a0e0c1f58769052e0c4c19683d708720bec3fb43d785b21d6c32783ff04b50c4e1f58e710cbe04fa0e3c19702ca120404085b90be602dc0e3857708a616e42f98341058609ac2e6839507ae46dc8a5918304620c4a229c34127fa0a5a1ebd227235e3a6c8bf9113061a30d461886a7186d0c4e187849b095a447c04890bd16d60c348c4430f9ba213ec62941c78b9a0e540cb80b7243646dc8a59183248248ec118830f0c0d059624080810b72065c2f98105016e003c1898031261a0d04161826b0bb215dcbcc819d02ca1602018c2d9016e0d04161826b0b3a17640b08923038e00c4b938453040d0c4e16c80b7001e1204221808106820b0c135859d0b72065c2f985d9020a0c4c0c8838307ae1da40189727083e193c229c25d04061d6a20fc6250dce21da018ca490062080c738813e87af02dc0078341058609ac2ec81052f32059430c4313816e5c5c1a7430b893648ea15fc1c5011a16e406981970be617342ec80b700521a040439629110a0e54b41803b033a0afc2bb943524760c2c255849b001e014a185d149235e45fc82b853c85ab0b5418942bf8b9a0d042bc943d240d071606980b700be6164031807f00c258fc01481c50d0a481a0e2c67505c2469c887917b0a42071411c8b6a811b02dc0468081006e00e4b8b82bf2086037c94c909c857f02dc0468039033a5c5c01b83d1010200a401d80d3020a0d0418594330aee50d41eb841f057e0ccc22993130a7b08c4572830f2481114e0d9906086670ccc0d984498efa419a199c23f15de105c57585af06b22bca15fc3d1057e08fc8bb8407066647c215fc3d123f2166c15f9178883f112411f90f921aa0c3c20f4449a1fe435c1878231083f2dac0ea8ae487af0f4481890d3262606cc8a5915104720cce1878ae486173a5c05b80392e2e00dc1e880810076034c90382ab043343a48a281b3047e0f5c0b8c00f04950236043847508fe05c490380d323ba02dc0698191234e05840ad8087020a43a4046917b0cae08e410c8ea9228a1df43bf920f24224834325885f29e24b4c269842b03bd0866019862b10061ff443188c1083e114c29e877d241a483c908885f2752482437c920a811b02dc8d38335011905c6043847f08ea02dc0ce81712a1e469c346920682e3021c23a9145010e05c423a80b70d2608648d3425d85f6531210cc475043245ec30884750392260c2fd85ab0afe02dc0ce80d30d3a04144aa972706660964346825d11d9086611f86270c2211d42bf837d01a6041410c86570bde0c2c8878449256e1a34378920b10be22fc90486f908a51a4e043847508fe481a12ed0c3298905c623a847f02e2481c308847506fa034c08280b70d2609748d385ef8bf614bc2bf92b5047e482c2908c350efe1be4906885f24111486504910e84bb184423a81c9130617ec29785ab0b5216642bf837d0682034c34e8105016e1dac2f7825d234e1a3442f944f0eba14841f580d88d2711d40e489830bf614bc2d5857f01a61a7408280b712aa5c9c1998259289e1a348d3417188ea4512082c341066e0eac2948ed91db617e40b8808681a70d0406983ab1db2537a069c68b016e469c302868b007a481c06990e9032217ec2e6847b0de61a32069c3410d161814903803d016e0414b7a856d01a61a363bf920c8d1700f40318e988d0f1f0c40382208d0b15fc330868386822df2340c00b0026021a33fd1eb233a1dfc8f7467d86820a5c33bc72305b1139631f84e488cf119c84e463184a206bc94f462f82d6126483243af8a5217e20ebc3af0e8a10120cbc2d9097a09ac128867d097a0eac0eb862f05b2176416381970322164442f86310c325a640b246318b9a0d040eb81910af6164433684bd04a209ac00786d9054e00b434895530edd186625e82510bb21606103834f80a613bc48141658322065c1a0803902ca073430c9831027d075e0eb8643069e18c405b84bd04a209ac1d586772c5e) (ReplayFast.packedGroup 6 0x11361d7812d066e14a42ab84f7016200a41a0844d25ea1034163801302be38cc18b8917277e1974a0940b186fa0eac25184930162068c0d084ad0aee12dc16380473196078a25bc37d0ced12b62448483008e1392058c37d0b9a0b640408031086e17ec0b08723016112ae21b80308927128c1be83ab016e12ac2c884ad07c6124c34882c71bb610d2256c37d0bb2126a255c37d0bb2056c24dc00f0261124e1be800f0cf9118e38e8568863f003c1818489058e093c18f8461a0ce03b40748ff4863f242c05d831f1bae4b6a22ec1031205116e39182a288ab09ac25e445386320b62220c44109de141c6f144419ba213ec6de44398bb2093a20ec52b0e5a17b2207ce571f5904260848ac887a303dc022802285ab0b54c2940438086011c1e841cf83b6079c5218a6f159d041e0e782cb0216041a206ce211e6611947784121866e0484739401987620a9ca9682d91d2e006451541c9b0024c641b781c88033003c347801907ad0fce43383d78fa207541d9c5df16c10ec615380d6874b5404959820a869f003c181434d856e262415a433585321462199c0cf03163e6a196c5e109150c2612884af081907d60fa8308833300dc9be8199119508de11b920e851b0a3482a4145947e0514590432986f61b3c1bc4313a44a400c22e9210861f0cdc1289518816702cc1d8414184d605020a4c341066e14a40a4430ba006490c23291f282930fcc16441458292051456a4303849e072c1f1813085f302ec22542f589ce04c215fc71d0d1e0bd415f82f901160b1a17cc71d0a3d0bd638e82bf0a3e05640cb85e8857f37a417a82bf0802147c17c42fba002490422f920e85f337a415f9877066e0fc42e683b2857f1c6c38a82be85eb55646f4848a844f0d6411342098412469a174d14b05d208dc90a42e9916612dc36342bf89120b1c12e9876851b414422d906084d313d43e081032401099e0ac816d06820d7433b803484bf094426684cb0e2a168c151416d881e05b47ef84551fcd09761d584a70bd1095e28a83ed0a661ed2110c1f127210796c498605008e068a0ebc24f0261072645c9850838b1a3c0c6c7230e4a0b620b6c40f08ba118c8ee4105806210dc1a082510ada00d42948edb0bfe158401381c681a7063423d8105038a02440b683410ada02dc15380910322143405f83e7001e019c9fe8589006210dc10b961f20d20cd4a6c80d282db06340b6800f00ce02046308259016e0a9c0c8850d068213ac1f3828727fa16242b6869d00fe00c42b183ff01ca0eb40e48303042261449b541c9839254e497982668393195405f81c92f32088406990428393078c18287a68123063423d8105038a05b405b82a707ce003c03393fd068216242b6808100fe00c421b838303922df44aa97990d222464a9c8117012218bc069877f2085071605b869d010200c421b81611246045c0e485fb027e16ac5ca418d801e019c0408031086e0d042e6857b02c202c20b6c00f006210dc23d810502da05840c6807d042d05b623d8105016e1a74040807f006210dc1a08611039217ec0ce828b130616a42d5825902da19bc2a4811703c905b605b819d08f60414040816d022e0c4a0b6c031086e07244c18259070611ec08280b7054e0f9c007806727fa0d042c4856d010201fc12b97990d220a94a9c8091022e05b4069c6d9158a12640698fae831b11ec082800f0322058419a807d068215b405b82a70a1a02fc23d8105001e16241f380672c3e1d6ca6c906903ae18ba03ec191006a02046308031086e019c9fe83410b1202dc03e85790a5e063495b875703c5063621b83410af214bca15850d0b1215b42b1818d050e0a9c12c80bf013a02fc0f187572a22192c0e28659236e0886989805b088221b4406953506aa08820e2d1c520da455c8c582310931063672d80d7260d01f60188437006a020403380b1051631849fe83410b1202dc34e807f0ae25e64181807d04d2096495e815587ce0a2c15292f707fe03942d9407d8ae202046308067016e1a741a0807d01be16cc0b68493043d02c61a082c30b9a12041d286910af1019e0188437068211fc2e6857b0af20584b994035806207140c693fd006a06440aa84370d1e4a6416d82e102ca037c8304035806a063401483410b1200c421b85fb051a147c5be868f27fa071403384ed31d25c0a033c2a701ae396c1704035806a06341a08589006210dc2fd85ad0b520a340e4860327fa134c2ea83c70162019a104d1b708ae46720aac15500be06442ec83d10b0e147a01ac03505b1063634784e7038a00a40188437031a1b7c104825f044e240c1ac8f311e6a47ac12b819121e614e429d968109ea10dc17084db09ba211c467870284af3b0c2fd42098682056c060418d838a063401884e70d020824387963f30b20352104c43712064a641c7923d09be0b820e3c34118c215c431841c5807a10cc3798605005200c421b86910db6078a0b8c3ab081614a428f84af0b7504c617a850e81a70754194408d80a6095c12f40358b92094428f4031868202dc0698105038a02342ec81970b7217cc098867502e200c4340808708c258a4b41803b02b246b40ce90eb229215dc1994031857e19d424080810c560d04161826b0b3e16740cb82d9020a02dc98682070aee1d6c969819d05960464325825d2292071c01a8e9b0412)) (q (ReplayFast.packedGroup 6 0x3ea40a78165247d04a628f838681e3068c0d0815f023204a41e18161019604b407884a3038e113a096c1af06820614163856f0aee0a2c0f18ef5071504860d08161034603c40c2857703c63bd42b7815f01960d0419b840b1e0206bc09083f9081503c60d081610346155402381e30ae203c419b812d08161e9c1fc81a118c206bc065834102430ffc1c540f1808e1a4421a40cb8b3a039425e407385b2085ca9185fc80a7185c3b38229064a3362015c4d30596010c29b812d019601cc14880f107860dbc45c81bd0ebe1104307807f0d3a13fc24e81df29be38ec23f827702420ebc3a6875505ae260c17f8261054e0e0438680d930be1dc44fb867309fa0fa4312937d075a25a417586a100563d5c11488b30bc640ca015c05324c609b48719047234200ac89a426d84da08e463d4053a1fe41c48fc915b005700ac029426d8cf609b422442ff86de0f0c02189fb13ee0b7c15841df819603c41b7875f11720f0c096807305220cdc1c284bd03be27ecc5589f683bf032c078836f117201fc09685cd0bf2535419b855b0eaa077c25e838509fe1a7430780730522010c153838101b2617c3b889f70ce60fe407e85f081e3010c15b80cb025a01cc19b829105fe03c43b8863309a6010c09884f1070a1ed4beb8753140e1574213846d08f20b7c06c88450ce50a4614880b703390bfe19b80430b92364c3da40f1819604b4021855106d61ed430788b88197032c078812d05fe02dc04640cb81e2032cbeb85830972173217fc12d03460dbc17f80430f690c3e0e384f885ff0afc096833709a6010c2e484f1116a077417f836f016e0ef417c42ff81e204b404642bf80861a3a078c12d0bf217340788e97057d0be611389030206481a15fc12d075e03c4a4785f90b4202dc0ce805f05ae134c02196f5293a1a0401d82bf07861e8c17f877103d208dc14c82e984521b1c05382e8857f04b42ae875300860cdc2fc85a10f6a0b22078c337025a17e42d082c90b9a0ebc0cd87210769032e021851f00860cdc20482bf2fae04b41f885cd06de61fc2fc803d117101ce18a85e68083032c5a5804103aa2f9a020c0411baa032c5a581e715660cdc1f185d109fa0fa420d83851aba379406184e90ece0be4697812d06de068c0398e9703b229d447b87db01e206cc87c42f986961d0cb0240cb80823754a0c801105f2032a020c30f1aba0c4c5f381db03aa2acc0208b4a86270f8c008801703ce2d2a187c767061e2f9c00885d11696379446f835518c50c3e0ea80a516950bc600782f0828f051c6ac42f983b62f9a17bc1e703b62b42178c043002e07c46bf42d7942a16240ee42cf9cb642b2150ce5b08cd0a3628f826986fa010c18b822d00ee09a2042c5d3007250c404283da84d30df4021808b04d109b657b80a318bd09a6393900281cb0e5c072425da86601a44c3423b8c3e3bf494e41ff81b20a8428c41e585e204ea0cfd0670dfe41420bcc85d083d014e31c81790415010e0cf805307c607fc021877106fa17140f280ed0e464c320f2c0530086003c181837d063a16bc2e281ff03ca08ec1f18771208e1c8c224907084770f8c3b884e711ba0c0c16741e580a6010c1f1877106fa0c742d785c5001e1c8c0f241ff80a6171402183e30ee20df418e835d0b5e02dc391831e83cb139c1818a23143211820efc337025a30ea0cfc043049e126a029c0530e4a010c029819f2b0a0c5c253948f001e0c0c92091f108ca40020cfc04303be067c021824f001e240c081838f240d067e1f180430ee20d3c0cf8053062e08dc0ff82d6833f010c0cf83e3001e1dc418182fa833f010c0cf81df801e28520cfc043049e01e40cf810324220c6c0ef419f98c601e603c818d8c7a3fe20a4ce5b260d038611d840e80a7038437b82d900a619e41a940538086635ca47804305b2014c163846304ba242a070c00f008603842f4826d01c306340cf814900a60384a00832c81c303842444149833e063402981e50292038601e96fd05ee0384146414983ca00f40a441e580a6067c24483130e2a15a20cfc0432622502434581e504a20e141348fa92a1653840969543033d09a612781de83cb010c253418d8086093c16c85cd064606340f28269033a17e402f826d291a0cfa136c2d90e460562134c2d92c5250c4031805d04d20f6c48141e582da0b1c0d0806d256106360469491008e081c0a4c5b905b2014c0f294ab0e2a4c52046c1a3007a5bd2029c043049e014c0a4818d02b20c3ca0a83850a365ec416c831b1206040c90087110119099e77b82c28293014c058c6770911023626b890280a7010c12780533186112a029c043049e0be4128838526220b6418d98d7291e09ecc3881de80870d042d7808d0162014c0d482730872175413185c300864ca40a4405381620234133842d06764c9c014869109c6078c18d80531c7e0dca029c0b100520234133842d0d220234058826706764c9c271831b2a321f1416b819b02b609b402985011b224152136c72709c5099e205872707550236226826701620234393830a811b099c39380b104ce0c5c13680eb0c02056c007808c889b1c94133c0b1089a099c0b69503016200a4a1e859084cf02c4226943504cd113616384ab02b109b619b85290aae02c4014834104da39042c9426d81620d04136858b089909b61d7826d0bfd) (q (ReplayFast.packedGroup 6 0x4b6412780190802068c0d080f700da114401f8251062a0e1416383bf02f6108400f813e807f00b420081a100da4b6c309861508a2068c07b83ff07f20c6496c8019007e0b1c0728277051601540bd81ab09fa2a142d9853500562364a9998ac80ab006400f84f703c500fe021840103421104228801908da4c3200cc0190b3216841648401034200b40d18e8101ee0ffc127858900861a3c01f856d00ce14d4056802b132201541f1815d00e60a9c9c782a080ab00642cc85a1059210040d1802d034203dc021803f0a6a00ac09585890d1e15b405694bd00ce3a041ff83f9049e16b42d59533075a015415382df00e501561588c8104fe024201fc60d2f8d006602a806700320db40d182bf00862274016824f07ca3f0c01f8315017a0efc09f403f80320db402a8067008610bc0d0802d049e05740d182bf00d6072403e947b1cfa22744c883ff07ca3f0c1f180ad08820d1424282a707620a1401f813f066e0904167407d87fe4c6c9fb8293054e18fc24180e5062a0cc405f866a80d7019c00c836d057e00b4127842f07c60f9402181952a82148c1c880bf0db20ce4a1080cc80330154016824f057e00642b68315017a148c18e8483077e10041ff863f034606849fb80f702f604fc0d0806508a6019c0218eef03920a841538987189100660338043057e00b4127806b05b211e4049807d00321ae4519842b03921414066883b26b6032c09f9708819b12143ea40cb805a093c41d935b027e5f8a03ec02d049e024c02185d10a1613f41f48157015a5084b0f80cb054e0b7caa4804b032601f492381fb0d59032e15888d1078a600c9c74093817e02ec1538019274613f2035c02d049e100403581a303421494c0c80bb02f501ae20081a30342010c18c80ad039200b41ff83f9049e019c33a8093054e01ac072828b04ee01cc0d181ab09fa03342d981fd149a125430d95328127010ca5e802d049e0ac404881ab063a13f40ab96a9012e4e3c67f8990812350fc1f94067805a010c34b4055822e198c016806700aa068203ec9a10d8d01ae3e08461045240cc23489e70a7e03bc0354073808612141a24067857e11cc01686b3057e11bc021847308a607242b385b905b2198c72f85f306de00b41488045b00a4b6a016c043005a1a3c01684a9008a0cdc01583ab0a5211cc23c8241047a1cb42504045805a010c06593fd008a0dbc033980308020fec1fa85eb0c5201cc00c807d0f4e5c141584067805a01141b7800b00ce5524200807d894603ac16c8629017e11e47834067805a01149fe84010031011601680450cc2010c25484a3015a019c0e493fd00fa0d14052848480fb00b40228661008612a403381c927fa0a9c1d882a0808b010c254802d00ce07240d0816127fa1a243068045054e0ec43b782a0808b01f4016804300ce06840b084a9094601141a0809104e6134c20883c701d60fe41244091805a010c344860d00ce06840b084a9094602b40e493fd090a1dbc1a2407d805a010c344864100ce06840b082110952128c05681c903464ff43af8123007e20ec03e84851f66053c24c907480fb0a9c06c83f2808b010c01680670342058425181a3088217342568663008a15dc0cb84a927fa52f40e483450d5a0a9c1d88223038e42ba022c689072a19047514035817e1b64356849920c500b6254804501a2010c01a804500fa03ac1e3826304e6010c08296b10822024c2868191016e311426981a901960d0401683f90af900b62548043005901f602284a9008601f4014802d805a0584048407d808a12a403e80d1806210dc1a08337005614a4a3b85ff03223b2a03ec045016e00c421b8043020a12a49fe80d311ba02fc13d82a7045e0b342e089e10832088c3a080d10cf605ac03e97990afd034e02280db010201fc05b8031086e12a49fe80d3054e035c0d8823d2f3204a69d980df2769034e022804301a60ac206dc045008600d2022c04506de12a49fe8401014a102c06d811503aa02ca06dc4a9008a0dbc200840b0eb60b6405280db0252402407480e320de09148604129a7fa0114052836f01b653841b684010b9216641ca84a908161d6c7da85eb05b20fd41fd81290196010c125846d0bf6085c0a181930f4e0eb412690fb0266235c5f84133834e07545758aed15c62b945798af5018e0eec15d83e10d4e058a06dc1b702be066c02284a9030a0db4094836f0ae6562ca1980cb27fa010c052840107f60fd42f585fd2c0e19b41d6943b02660a9c13a827104fe036c3278fb50faa18949f68867038f194463d8a550d4e3412099c0bf2a9e3ed409941b7808a06141b6836f02be15cc25493fd022a075405280b282bf01140c2836f0952064c2bb83af0eb610042714129808a0944090c4010b9103c62bf81850d222662022c0cb0682068c0d0815f008a00ac1e181190242094425186310b9215bc0788185073208aa090c12100860114015812903460a740c29517316603c4c724121808601140d085770ade134c0b081a309524ff41a081e305fa3b1c7d48121025b2b0c5bc8b7116ee289c5b7412183aa2bda022c0450342068c07b80cb09520d043ad8121082210e41318123265206dc30e81e282431d6c07b813f008e19940c24045824206840af81a301ee032c25493fd0682280c251804502560c3a022c75b027e011c022818527d2) (ReplayFast.packedGroup 6 0x67201ac27701ca0064022869d07f20ffc18a828b00aa019c0fe85b3006a11fc040802d049e02dc00d809500fa04fc176812880fb09dc0728019008a1a741fc83ff062a0a2c02a806703fa0e8401a84fd08fe00b405b819d13ee152419782d080cf006434e80b7005a010c03389830a6a01f49ab406781f603fc0ce405587fe0fe400c80450d3a039402180670a5a01544c183ad00fb095412c82b080cf00ac01a828b04ee0064022847508f61a7403f802d03ba03942d985f90aae064446c8887012a026a02ac3a1005600d427e83ff0032011423f83150d3a00b4072824f016e16a429681011306027405f82a704f6019c2a7805511da078a033c4fd003202dc0ce832f0291015602180d90a9e019c0b5857507ae1dfc91e4035851609dc1ff83f90032011423f831501021a7403f80e5005a093c05b804300d60eb402a80d72d024d6c153829902aa1b6439b8535005622342428faf0069015601683e30a16054449080990b66040439b802b0a69011600c802d03ba039412780b70086071404b8251291e0114306860900aa06ac18e83e30a1613f41f48151019202ecb91819100d60ffc1d6814d005614d47448631095e12c4490823700760ba202ac043038a025c022802d0032523c127929900fa033401681c50c92223c02a407d80864adc0168019291e071412780b7054e63a4048803d0852542c32494df011a5284c028987299101160168019038a523c12780b7008a01f41f19299013e0a9c11298e90122537cb6997850cce261a04fc043019a00f4219802b09ee4ecc06c809e819b0364170809f87ae27841ac923c80fb01140168019038a523c0ee807d01a24a64048809f0ee2033205cc3e701720a92068c019016e010c28584fd03fe02ec0c886730532617a03ec019005a071405b808d29221dc402ac019016e078a022c02d00320714a4781dd008a01f402a80cd007a23aca43819e819b0064016948f049e08dc15689e7006e075479f831d07d20b7cb724055803202dc0e2807d008a00b404b948f04a207741f283e31f864a640668091096212fcbe9981f0672007c02a833d28f618943ac83a304ee064434f8e5d0d35033601e88eb095e52840cf947b00be3ca203ec097003202ec94c802d291e071412780b700864f0c3b8876d27f20f94066809109625f4c03e82a507ae188433f40cd858a00f421994a105721072022c097003200b40ee80cd008a4a64065c3e30ee101160e28097013e006401681dd019a0114a4780b70086024401e84af294201f49e1804305620f9c152407d805a0e6c1c983a708061db439985ba808b00b400c948f038a02dc1e2807d01963a9c0488625007a12bc25c8733008a0a1436683a70b76100a066c019038a02dc06680df260d033600c81c5005a523c072804300ba59cc035929907c6142c0a8831d07d203241ff83ad01a208a411b803d086600ac066811081a300640e2802d291e010408181d2819b14acbfc40cb80320a9cb9e80bb87d2106a04dc19f01be0c8204bc0430a3d024617080df055901f60168043054e4a1a039c3592481019e11193b2808f4c344438206807f12148314019803200fc0238401061600b40238043007e100416c851f0fa60db41b78019097253842158067292213dc0cd98c5264a0bec00e86c680cf011c200802d0fa600642714047807e00b412780190086068c0d080f72a8612240c2851f095e12eca48804704a20114033813f078608acc7282771d11019e00c802d007e0684aa1848901ca06140d18067063a0fa403e4067803200b401f81a12a8606140d1854d0086122428f80e501ee01cc13b8067022101ce01f8019005a093c0b2924280cf00fc00c802d0342550c0c281a329220574263404584a2542c01589f0807f00b41278019007e12240c280e5062a011420083f907fe09dc1458ead0346068402380f700ce04fc03e8d3900e501f602381ab09fa10542984073803200fc0c280450802068c016824f034203dc0238489062a0ffc13b828b1d5a019c09f854d07f20c640728043098e16dc0d7855303fa512404a809b0f4e0d14142848480cf00b40159517086a0c041ab860b1d122a1424a84fd002605ea022c019007e122418a8185008a00ac1b7961f2a2e3ab4c594045803200b402283e30ba213c43ad877109c501160dd8019007e122418a8185005a093c022836d032a550475681a3034202fc9bc8393008e054c2db809d01ae0a647d484992769011601687710bd6006401f8489062a03940c2802d049e010c02281a303360fec1fa8fc709c6632c033842b0e925fe41d686990f41019e0c2848909c619240a183f507f617ac07284f7304a4c941d6824d09120c5469b81330259011600c829d09c500fe016824f0032010c01f82d90a4611b4033836f06da01f42858291012201cca998ef50c2a14140224091805a1f4a039c3f507f617ac16c80e5075a01ac03992db0176601428280912aaa024c9b487d507e60a9c09340938c3660a2048c42b0d3221ea039c3f505b203942f5861300e6141427b87a1085501f61fa83fb06da0dbc16c80e50bd600b400c819300da114496d86152ff20eb403584fd02f603fc2fc8073ac8a138a035c097052a07a2033c03f005a4b6400c81a3034203dc036845125b601540bd85d109e2099202ac3e506720e44aa0403f805a)))) (q (q (ReplayFast.packedGroup 6 0x8c04f82b6813b0024024801b062a0274b7f8094813f3ea402a86cd056a4dfc4d696ed06e10276024801b04a213b44c7801b00124dfc18e80958f6a177203cc66308de4dc41cf401b8092002418a801b08de097a00dc049001201bc2118079088619c400d407984a2189424789ec8037010c004800f00de1a2c00e8fa906f60de44a28421084601242a58757084a0c54128801b2dfe519403c866d088e251c9bf83ed12660ca200dc009001e010c037868b003a3ea41bc837b057a01544a28421084601242a58757084a12cc42e866d088e025400d853509820c7478e832916560e6c06b809c812b010c7d4837b00aa25140118947012a130418e937e812b0de407f80fb1f920c1a037c00900920d2418a85b88093029c021809f0012029c021806f012a012400e8315055e0b1c2108423096a131437381792cfe1ca43368671088e0c8c7d480550eae0de41bd83eb065206d4183986f079a5dec15240a780de012415b406f803201bc04fc06311c501be04a801d0012148c2b6806f08023ea204ac00908de198c18a8251012a189492e86b50d11025623783150c760252024c04900120c5414080959dee15b202ac11b0c8e3a7c1198ecc80931a2c00e800908de094418a80b5015e108c25a804925b261c2024c3412f7a111424f87ca8063094431286bd31e100a600c83f0803b002400e831504a2198c23786410c4a123c92e82830be900760048437003a018c238803b107200c496d8609002a084a00ec009062a0b1c211842529ba583c2b4401584fa09ec1cf4009812a61cc00480150032005c00781688013025400a802900da0064c3980090302005c30495051c55002600a809530e600a4004806d080200642058049041e0bcc00e4049a4ca005cbef817e80530944090844a803b05fc00b4015803a012404a8029002a0d04c398251058e029c13482b704fa09ec13c84d12e06124418581bf00aa15dc03683d125ea156471881a30c120e343da81e31dfe20d202ac1a10cb64dfa00ad3e930e60094128844b2b0a51fc0c09543002a0024304833d014e583ca6e8213042a0974b818e491d5e0684642813080530254c398049003a00a42258181001218242f48215042609a413e827b03721ed41854029812a61cc024809f0052139c1b982f311ce0154532409f812a0dec171837930e60094024801d081a0b1c053826907d651aa04ac049012a10dc04f80310115027e024809e814f0b1c13482b4812b523c04f4049a9fe635c1a0825108b61a3a00ed4090d164fa4024866928fe51bc04a8009014e02e44a280c308664adc9f487110039030e1a084290a8a14a424f84c281731934a8594dd0a89029ea37800928fe0d0434593e9014e1424097839d2a1a3b0428940a7897664b4134946f00da51fc1a0868b27d209444a28fa90612029c04b964f07963f241b940498d164fa40249870814f0adc04bc4010591012604b84af004a1424326804929c2084c75386250cda029c1a082011c66507a053c4b904d21a2c1288a2f2a86146c05c801909fa074400b807b1ff23e840538288817328bc25d969104d24fa415a834d07de00ac9bf4097812e02e432680bba9ba15a205cc68b013f4fa4c38409b84a212f204bc68b27d238f4c3840958c8a25d203fc1e7016501f6241816c80f3094424f92db0c4a0054247973480cf064401a40558032010c02a8a152a860be202ac043020a01e201ac019006a0bd2023c0190261011636887b4806b0c7432d803480830c7432d40358032010c15a402d8046124428f4019805a006401a82d90f820fe4229824f0086010418e83e30a1613f40ff838508360d740c8825103321104022923521e241740d983b3054e11aa022c9e7206641541e080a3036607cc6e34041805a00d4229824f0086010415380450186039c06f806700aa0a9c01a82d907fe114c00c80b7005a010c9868207008e4f0c31a93f90056163a02ac0430d1e52f402a40678db202fc242905880ab0064040847d006a16e4016824f0ada17d477b8e750171011602082a7006a0b641ff83f908a616e400c80b7008601142208251058616942d3805500ce1a3c23e97ad1ded019e98381e300ba01ac94c9377075a0d2499d84231011015601a8043003201142208251058616942dc8041054e031407682d907fe114c01680b70ee2223c101942d277e4eccbd893b4808b0104153803505b20ffc1fc8453005a006405b8043215a01740358acd25324ddc02280550ee2223c4e49539285a1db424084ed0ad20d5c0234055808600b400c80b7006a114c02082a705b242b402e9377008a4d6c41d92990f8216e41a3819105fe53648a4930d300211f416a85f50eee1472022d48d25ba4c32020ce5b008600b412783d701ae036485a4035805a006412780b7008600d418c842f08560f242e881bb00aa5a64708840307360f9c06c80d7013a58c4b5085f709c222bc03f804500820f5c03380c72169019e2e883190792100c1f383d72c6217dc06b80d900ce2e84264406784462b0c5b780a3203901060208a131689011608c8e46806b00b41278045062a00d403383c508d602fc8344067806a0064022847f003202dcbad80432c620a9caa0802d01ae1dc40a4405587225d6201ac045062a006434e80e5016e0fe41ff82770516015403381fd074200d44c18e7901fa) (q (ReplayFast.packedGroup 6 0x39403a807900da000c2d9802d0946008c009826f1c65008e07b92eb0046026427e402d8a520cdc1a085b301ee09a403d8e33005901ee13483410d220d440508430800701b403a8079075609a401581ab1b6a562403d868f000501ee251937b1c5d01b603a8079075609a41a0840b0a520cdc1d785130eaa01ec0d781ad0b62008c719806d286e184c3308205000615ac04b848a80f703941e183370b6612bc24583f705ce07f203cc3ab04d200ac3f0813503560ebc213817080eb0eac072852906820f0c19b836907ca0af403a8dc90f2a04d42454075835e0e2a02dc52b0a9a1db4330818480b30f0c27e806b2cdd015623c9326808f011c00380191bce03e40f38144808f00640ba87712235005600a810880535fcc4d9400f801e00a418e8125008616bc110822c808b0cdc2948f1080672344c18823503e900a600780288063086c003402980864e5a00ec1f1002d006e2e6823c800f006400b40039e663c1422f8e208003061400182090002019c0454003816e022a000c159003628541348343000243cc90391eb087a10ec003914b00061fec37881590036061413482b5050e0074be982990121007690380312a6a460a003d1eb00660614b4b803b23060ad415b9125010e07e4143827b05c2017c156808f222e03d41868686800b14b42fc400385a6534c1054001808a006c0c2815904d200a402391dd00aa45140fb862d05a608fc3fd87ff10021bc43eb87df000e443c02f801d22f6195c00082ab2e3a093c3be8227019608da000c03304d206cc000810f082e000c002821d0ca602a200ec04700aa0614be982ad0116093c00e8218800f1bc48ee8033030a01648bd97d3055a0ad414c82e1011e001a02ac343030a00ec4794047803628540c281030116093c22b8343030a5bd416d803b080e450c11f8aec808b061401bc17d011500a6872845721d1006e0c2801901150056085810d14610026004801b0052011c004c015001209a4058401b84a200dc18a838500360c6c291401b8036015401b801500120c5403e8425008a02f429180171dde016c03e863f0d12184cb05942d013e03741b28319067a061c1938e090452014c37d84d5054e051c3778fa480b7005c0ba889d274e015e04f8e3080ab128c01bc045006e0d04347831b09e500de00a801b0012005c03d804705e20d7c01b40478d1e011600d8017002a0024244831500f60632014c01b00520de41bd831504a2011400d81ab03524dfa022c2b5056e094c1f582bd28d639b42d287b5054500a600a8009017a0c5401482b5056e0114023842300ae0e7402a4057856a0fac15b86890cc24c3c11d83b680ab3ea402a928329c1011e00a8009062a01f2022c315002a002414d82251d4e1894211807c805300a40048015062a3bba014c01b06c600540048029008a3f2a014c01b06c60054014804580ea005a014c2b7056a0c5424b8fcd1faa135432c8029087e21a444585110df63f4c0228fd88053016c02b8fb905323e0a00ac2510036012401497f3002a4bb425e817307b500a600d8029002a003c1bf82ae806f2854c6d81dc8053006c00a800925da012406c802924ca0ac2014c01707ae0f6417b4015802a006c02482510709005600d8eb90036022c0248029008e005401b825f099a17d415b86d10b46025201bc25109b2099a00ac01b008e00540458049001e0a9c1f385b9069217cc01b979d0c760c44383946d078e57dc4c3825b063213b2014c009002a006c024808b0902390ca36842300525a6405d401580365fcc04580490012027c03c8015056e1c8c19187110902390c1bc837b0842108ca93946d11b60fac3ab82a530de5e0c28b9396802b006c0248251070a006c75c80150092026a00ac01b2fe626cc024809f0012005414f949528c20ca200ac049013e285415482610116125c753808d008e00541bc837b21120fac16583a5069a213c0f6408d8092027c04584811c86108ca368625069a19cc1f5877080f3006c16c8049862a022a023c47d0115006e004801b008e0c54024848100fa0054a9d4049808e0c5400d80491c7a15a2024d6b50035011e00d804729c200aca8540478012006c021868f030a00ec05b80672de9006e00d8251070a10e4023401b8092006a037d00108b2483a024c043062a1a3a00dc0090036012424484bb0309012600d8019008609440828067049e0b6c18a806e805315d404680288037010c004801b020a093c03c8048811b08fc11c912a80f3006418a825100df0e14098403180620822024c0090036019c05b808d0122082494c801d006300a411f82392252115c8934029a29608c48c1401b8036006417a401b8036007600c8043066a0ad200dc489062a061425c801900863ea407082b704c6593c1e583d3003a006c1f18372803b006424483151f52188c0ee401b80321172004c25100120c5400e8049003601e400c8385006219a433882b70052133c3668247069900a6004831500f2006c00c82b70da200a2018c0790032002403784230092006c18a8031056d01e6004806f08461084345804900360c5403c8031056e10442b6834125b60f7c00b4079801201bc3458049003601e400e83150ce23ea404e809f88020b6204ec00900de012400d80790d1600743388447084a19b4334809d013e1b4415b409f862a0944b7f94650b9e) (ReplayFast.packedGroup 6 0x342400580d5054e006c04d801d095a0394200806b2186008606880230022043c1a2401d80460c640688005263e198c230808f0802043c694401b8946121c16385770ade0a2c072810b05ca0bb40f14013804600440028077038a004c7fc4009801205f40828015814a008a004c023014a0022009c3590c7a079c0464009817a008c1e1817d2fbe0024009975b12ba4baa009c17d2fbe008c1b492eb035613f41f4804f00d60792004c013000b008c002800902fa5fcc00a801d0052006c0108039014a04da010c037002a001471d80ba8037006c01788c300c261f200ac17d2fe6008c00280370012008401d8015118e006cba18382802b008400a403b804200ec002802300120054017c8c70035005600c80230a1a00245f88005005e05f400a403b8032008c010850d00122fc4002802f02fa00ec00ac115002a43da01dc17d2fe600240118021000a231cba183c3006e011c01d8dfd060a0b043b784430bf6166404b40478d2200240be97f32e8600dc010808300c61a0c059801900122fc40118005005e14340be843501ea02a43c3402182fa5fcc0118039014a04e2002c02302fa001402380212fe600740248db9007204e4a36804d11865e62024c17d008e0074002802100460124969864b0f465e62010c047000a008c0be801d0041011e0028047110e01260768022808f008c00287710e5a00240be944b0052230a010d645008d0016004817d009200a400280230012012400d802101da1d6a002c0230012012400d8337000a008402e81a9009a14342088093017603942a7821f01990176004821a800b00dc004817d136653d402e8004809300dc024856108ea02ea024c049006e0e0c004817d2e6d012601b8023016201243ad802102ce008c1b483c302fa029441c80672999012601b8023009a10ac22a864308ea15fc11e81670e5e019c3ae96990f45011e3ad951307920c640a0401b808e0064453400982fa008c27e88db007a142c6dc801b0596174400892ed001201b405e855d01b20a9c04a810f05b900260be802309fa4bb446d801b06c20b2c2e8801104a201bc024805f054e03bc00480950111006e011850b09fa17440be801b0116236c251804928ba4bb406182a701de0024615406f82fa02b4045401b803601f4037405980b2039405d407d80460fa4070850b02fa00746dc88390f465172037c02309fa1744008817d1a8e4bb408882a701f101a601185d10eb60044068806e8037008c27e801111ba17440be88db00d2034400d875b00df03ac202807f20e9006e01184fd002223740be808b0a1636e446d83e901c220e401e80690f463ac4976807d00de11dc23f809b003501f601185d10022043a037c1e70046174406884fd002206ac5a8906321ea45343c38f3b0932062c0358335014e157a034c00b004613f415381e880bb11ec05d405381262a12011c22100ba014c03b8503004605f40428069015e0a342c64069acce0f542cb89bb06ea3f3a029c503004605f411096670a2a044c05789bb06ea047c2de8771018a46fc02991ba80bb140c02e8515044101760f880af0a06079c0738b3080470064011805d044100961e58025041a040a02ec0b9044201bc2a3850300fa0f3c2cb92a12c9a0244147811d027a01742de81a90f1609ac1dc80ab142a01a445d976101ae3aec0848a2a80d31dc402e83db018203740348053134902ae1dc828f023a04f40558a4519e20a3422285431df21a0a048c2210a0616f4063407d82fa01f49bf806f03521e2c135817d25424abc0489839316203ec35d8495019901f611085bd00fa0244c1883da80df08840f8806f01cf16f493280c680df00645e7402d81ce1bca00cc1d503c2076c016801700322cc2016c0710059011603791f0807f1e2c057401d803a0112019c01d0065003e007803e80a7003c0294097803a025a08bc00f2b3502a600780a88227003c12b4111801e07ba087c00f038104360078228821700740fe4109801e0d6a083c00f0385041600e85d6820700744744101801e0eca07fc00f003a0a5a07ec00f0c6d03e6007832a81eb003c74640ef801e2792076c01d0b1103ae007877681cf007498e40e1803a5d3a06fc01d1d29036e0078ed481b3003caaa40d7803a4a92060c00f003a0302069c00f1b19034600786d8819b00742d940cb801e0ac2064c00f16c1031e00782b2818b003c06c405f803a0b2202ec01d00ba017c0e6408181020b7c04340b5803a02d2061c01d09fa0f0c035966f0ada009a05ec01d0b9502ee00e835c8173003c3da8514816b28bcaa181cc806b056c01a40b3803a15b2058c16f022502be00787b4815b00741d44031801e00c2044c17d011102a60e7822c814f0f0c0a540a1866e307a024c0491c2d027e00780ac813b003c0ff409b801e5cca04cc00f0d5901f603e8f50812b02dca34409180fa60da033c0672f05023e0079318811b003c579404380860412043c00f0569013e072804e80fb0f74075407189a60064038407b87de090a03cc3ef071101d600e83370126153caae406d8596006409d875b00da041c0f380b321ed01b60f38b510e8e042c165875b003204ec87b40318db20704814401d803a029418e8031003b0c741a081d7003a00b60ed8016803b0c7400e8bce804707c45e74013a23a060c8014003866e00ac1a085290756))) (q (ReplayFast.packedGroup 5 0x35e42e381a503961dc42938f43020e165425280408027001c00280090ee20c0c9284009800e0f8c007400380e2001a000c00f0022004c0048315004e000400383e30006005cb1f815b01e61c3c47381c5006603c200bc00f0012001c0008315016a003c00283e30ee201c40e582bf05f5000e002800f000e0f8c038800100120c5400181cb0ee202d40224003801e00d400340018006005c002800f0002002418a807107c6010c0e58771002b0afc03940018006003c0088009062a009c00b83e3016e010c08680b50ee20afc00081d9249a12bc01e802c8027003c0028251015e1592008c1ab001f0064002800700e2143a005c005007e013a004c00501fd001e0018016800b001c001c0190016008c004850d000a05f471580ed0006004c75e8011158a034400740118032000c0088005001238c40058e2b02fa05d42cc83950b3e008c20083f50a1a0ddc74181e700a22b0a001c003002709440084003804603b4004850d000601b400983c3078a02fc03440138006008c0768005001238c400584010026036c08b80f5013e1dbc271401380460fa407084fd035600140048e31001605f400982a706ee3a0c9c74013800a0024718800b00221664715802307d203840be801301ca06ac27e806b075a50a41ca80ed0a1a000c03680bf00d20bbc065807900960154c3884990132062401840138046001400480568007008c27e81ab01da00140048e2b1c620cdc05d805f01ca0ff400180130bda014c0664013866e008c1f4800b02fa16a429480de8007039419b802307d203840d5800b000a05f40018eb101be3104abf89d08017002c19b80118012001401180971c61002e008802300160f9407096470a1613f42e881ab02fa004c1e28015080250a4027806b0759005600d834306ce0052009c02300161744008875b00120014009801b003a063c199401d80460024286807e80371d6c01180090a1a001403f80ce802b1d6c01180090a1a00142098089029e063c7cd401380460f9407096470a1613f40d5817d08020feca14804f284e032a008c0230016591c28584fd0ba206ac004817d07860da43d182bd037a152403d80250b6a5a92004c0090017005410d40098046002418c800502fa06ac00884fd0a160194009801b02764f5c05d80ad0016039403a80d50bb60284153801d0802008200ec45100b5006e011850b01ee13f4032801102fa006c0bb801d00b2234499e401d8046142c0be80f709fa019400d8177057a0da41e1800906321504153807b066a04d42c7878d0eda007a00dc0230786004c28584fd00ca14941f480110356002418c800502fa591c00184a3267a) (q (ReplayFast.packedGroup 3 0x3a000c001000a000c0f580d28007000c0644001800a001c00780090002000c0e58013015e1dc450a80150102003404e80110082002c0a18b510a4e3d0c7a08b43169616fc24685e5152d004600080030202403c07180e9003500360048003000a1dc40e580170029002e00780070012002c008802b07de0b7c28c800d0256109c14a855d0f3e547a00ac015000d005e00480050002000c50a81eb1af2028c0e580130ee235fc24685e5002e361400c80c51a5a03f400dd0c720f223449be4019800e00240078005005602bc16f800d0256109c2ae879d2a3a491c41a86ab1939005e0018001000a00240078a1503d6) (ReplayFast.packedGroup 0 0xa021c00080070e1e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36564 : (runProg 6 (evenMask 217) (s36564,get4 s36564 0) p36564).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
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
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [12] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [12] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6695 := (m.poolC false [54, 58] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6703 := (m.poolC false [57, 58] [60] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h44 h60 h63 h64 h72 h80 h84 h88 h103 h108 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36564 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3493,(R (R Z6867 u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4646 u63 63) u103 103) u127 127),(R (R Z7769 u44 44) u108 108),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u88 Z1650 88),(R (R Z5312 u63 63) u127 127),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2485 u80 80),(R (R Z5865 u63 63) u127 127),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z182,Z3680,(R (R Z7061 u44 44) u108 108),Z182⟩,⟨(R u88 Z1137 88),Z4977,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R Z1865 u108 108),(R Z5423 u103 103),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2651,Z6184,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z452 65),Z4051,(R Z7292 u64 64),(R u65 Z452 65)⟩,⟨Z1355,Z5096,Z1355,Z1355⟩,⟨(R u8 Z2043 8),Z5579,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6568 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z568,Z4364,(R Z7611 u64 64),Z568⟩,⟨(R u29 Z1471 29),Z5213,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2240 u108 108),Z5733,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R u60 Z3074 60) u64 64),Z6735,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3534,Z6906,(R u65 Z32 65)⟩,⟨Z962,(R (R Z4707 u63 63) u127 127),(R (R Z7800 u44 44) u108 108),Z962⟩,⟨Z1749,(R Z5343 u84 84),Z1749,Z1749⟩,⟨(R u113 Z2518 113),(R (R Z6002 u44 44) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3733,Z7125,(R u8 Z261 8)⟩,⟨(R u88 Z1184 88),(R (R Z5020 u63 63) u127 127),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1943,Z5469,Z1943,Z1943⟩,⟨Z2734,Z6351,Z2734,Z2734⟩⟩,⟨⟨Z495,Z4146,Z7384,Z495⟩,⟨Z1392,Z5132,Z1392,Z1392⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z5616 u63 63) u127 127),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2883,Z6612,Z2883,Z2883⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4462,Z7695,(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1493 93),Z5235,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2318 109),Z5770,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3202,(R (R Z6772 u44 44) u108 108),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3579,Z6984,(R u65 Z67 65)⟩,⟨Z1005,Z4916,(R (R Z7821 u44 44) u108 108),Z1005⟩,⟨Z1789,(R Z5371 u84 84),Z1789,Z1789⟩,⟨(R u113 Z2552 113),Z6064,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3794,Z7160,(R Z299 u72 72)⟩,⟨(R u93 Z1287 93),(R (R Z5056 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1967,Z5499,Z1967,Z1967⟩,⟨Z2772,Z6416,Z2772,Z2772⟩⟩,⟨⟨Z511,Z4210,Z7522,Z511⟩,⟨Z1412,Z5163,Z1412,Z1412⟩,⟨(R Z2158 u44 44),(R (R Z5646 u63 63) u127 127),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u60 Z2958 60),(R (R Z6645 u44 44) u108 108),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z722,Z4539,(R (R (R Z7717 u44 44) u64 64) u108 108),Z722⟩,⟨(R u29 Z1510 29),Z5258,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2335 45),Z5797,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3318,Z6812,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,(R (R Z7016 u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z1095,(R Z4939 u84 84),Z1095,Z1095⟩,⟨Z1830,(R (R Z5391 u84 84) u103 103),Z1830,Z1830⟩,⟨(R u113 Z2603 113),Z6128,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3860,Z7245,(R u8 Z357 8)⟩,⟨Z1333,(R Z5074 u84 84),Z1333,Z1333⟩,⟨Z1999,Z5537,Z1999,Z1999⟩,⟨Z2791,Z6510,Z2791,Z2791⟩⟩,⟨⟨Z548,(R Z4254 u84 84),(R Z7565 u64 64),Z548⟩,⟨(R u60 Z1429 60),(R (R Z5189 u63 63) u127 127),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R Z2188 u108 108),(R (R Z5692 u63 63) u127 127),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z2998 u124 124),Z6703,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z4592 u103 103),Z7738,(R u16 (R u8 Z785 8) 16)⟩,⟨(R u29 Z1565 29),(R Z5287 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2383 45),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3427,Z6842,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3503,Z6871,(R u65 Z19 65)⟩,⟨Z907,Z4660,(R (R Z7777 u44 44) u108 108),Z907⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5318 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2506 113),Z5964,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3688,(R (R Z7088 u44 44) u108 108),(R Z191 u84 84)⟩,⟨Z1167,Z4982,Z1167,Z1167⟩,⟨(R Z1869 u108 108),Z5436,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2676 u84 84) u124 124),Z6204,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z472,Z4086,Z7347,Z472⟩,⟨Z1359,(R (R Z5101 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2047,Z5592,Z2047,Z2047⟩,⟨Z2868,Z6578,Z2868,Z2868⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4418 u63 63) u127 127),Z7618,(R u16 Z576 16)⟩,⟨(R u29 Z1480 29),Z5220,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u45 Z2299 45),Z5745,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6742,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3542,Z6912,(R u1 Z39 1)⟩,⟨(R Z984 u84 84),(R (R Z4719 u63 63) u127 127),Z7804,(R Z984 u84 84)⟩,⟨Z1755,(R Z5350 u84 84),Z1755,Z1755⟩,⟨(R u49 Z2523 49),Z6016,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z272,Z3739,Z7137,Z272⟩,⟨(R u88 Z1231 88),Z5027,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1948,Z5475,Z1948,Z1948⟩,⟨Z2749,(R (R Z6374 u44 44) u108 108),Z2749,Z2749⟩⟩,⟨⟨Z499,(R Z4159 u103 103),Z7492,Z499⟩,⟨Z1396,Z5141,Z1396,Z1396⟩,⟨(R u109 Z2110 109),Z5623,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2887,Z6620,Z2887,Z2887⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4467 u63 63) u127 127),Z7699,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1497 93),Z5240,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2322 109),Z5781,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3209,Z6793,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3594,(R Z6991 u64 64),(R u65 Z71 65)⟩,⟨(R Z1014 u24 24),(R Z4921 u84 84),(R (R (R Z7826 u44 44) u64 64) u108 108),(R Z1014 u24 24)⟩,⟨(R Z1812 u103 103),(R Z5375 u84 84),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2556 113),(R (R Z6076 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3817,(R Z7171 u64 64),(R u8 Z310 8)⟩,⟨Z1304,Z5060,Z1304,Z1304⟩,⟨Z1971,(R (R Z5505 u63 63) u127 127),Z1971,Z1971⟩,⟨Z2776,(R (R Z6424 u44 44) u108 108),Z2776,Z2776⟩⟩,⟨⟨Z522,Z4219,(R (R Z7539 u44 44) u108 108),Z522⟩,⟨Z1416,(R Z5168 u103 103),Z1416,Z1416⟩,⟨(R Z2162 u44 44),Z5658,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2978,Z6656,Z2978,Z2978⟩⟩,⟨⟨Z768,(R (R Z4551 u63 63) u127 127),Z7721,Z768⟩,⟨(R u93 Z1530 93),Z5263,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2339 45),(R (R Z5806 u63 63) u127 127),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3333,Z6829,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3645,(R (R (R Z7021 u44 44) u64 64) u108 108),(R u65 Z127 65)⟩,⟨(R Z1117 u24 24),(R Z4947 u84 84),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1839 u44 44),(R Z5401 u84 84),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2613 113),Z6140,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3864,(R (R Z7258 u44 44) u108 108),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1341,(R Z5078 u84 84),Z1341,Z1341⟩,⟨Z2030,Z5552,Z2030,Z2030⟩,⟨Z2820,(R Z6532 u64 64),Z2820,Z2820⟩⟩,⟨⟨Z555,(R Z4288 u84 84),Z7582,Z555⟩,⟨Z1440,(R Z5195 u84 84),Z1440,Z1440⟩,⟨(R Z2211 u44 44),Z5700,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3041,Z6714,Z3041,Z3041⟩⟩,⟨⟨(R u16 Z790 16),Z4607,(R Z7747 u64 64),(R u16 Z790 16)⟩,⟨(R u93 Z1582 93),Z5292,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2397 45),(R (R Z5842 u63 63) u127 127),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3455,Z6850,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3510,(R Z6882 u64 64),(R u65 Z23 65)⟩,⟨(R Z931 u84 84),(R (R Z4670 u63 63) u127 127),(R (R (R Z7781 u44 44) u64 64) u108 108),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5325 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2510 113),Z5978,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3710,(R Z7094 u64 64),(R u65 Z221 65)⟩,⟨(R Z1173 u24 24),Z4991,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z1906 109),(R (R Z5442 u63 63) u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z6232 u64 64),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z481,Z4115,(R (R Z7370 u44 44) u108 108),Z481⟩,⟨Z1380,Z5110,Z1380,Z1380⟩,⟨Z2051,Z5599,Z2051,Z2051⟩,⟨(R u88 Z2875 88),Z6592,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z593,Z4426,Z7624,Z593⟩,⟨(R u93 Z1485 93),Z5226,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2306 45),(R Z5753 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3158,Z6746,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3566,(R (R Z6952 u44 44) u108 108),(R u1 Z43 1)⟩,⟨Z991,Z4904,Z7809,Z991⟩,⟨Z1761,(R Z5354 u84 84),Z1761,Z1761⟩,⟨(R u49 Z2528 49),Z6032,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z290,Z3760,Z7150,Z290⟩,⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),(R Z5032 u103 103),(R u88 (R (R Z1250 u72 72) u84 84) 88),(R u88 (R (R Z1250 u72 72) u84 84) 88)⟩,⟨Z1954,(R Z5482 u103 103),Z1954,Z1954⟩,⟨Z2759,Z6384,Z2759,Z2759⟩⟩,⟨⟨Z503,Z4184,Z7498,Z503⟩,⟨Z1403,(R (R Z5147 u63 63) u127 127),Z1403,Z1403⟩,⟨(R u109 Z2122 109),Z5633,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2928 113),(R (R Z6629 u44 44) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z671,(R (R Z4511 u63 63) u127 127),Z7708,Z671⟩,⟨(R u29 Z1502 29),(R (R Z5246 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2326 109),(R (R Z5788 u63 63) u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3310,Z6800,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,(R (R Z7002 u44 44) u108 108),(R u1 Z91 1)⟩,⟨(R u29 Z1057 29),Z4926,(R (R (R Z7832 u44 44) u64 64) u108 108),(R u29 Z1057 29)⟩,⟨(R Z1817 u103 103),(R (R (R Z5381 u63 63) u84 84) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2575,Z6088,Z2575,Z2575⟩⟩,⟨⟨(R Z347 u72 72),Z3828,Z7202,(R Z347 u72 72)⟩,⟨Z1317,(R Z5065 u103 103),Z1317,Z1317⟩,⟨Z1975,(R (R Z5520 u63 63) u127 127),Z1975,Z1975⟩,⟨Z2780,Z6434,Z2780,Z2780⟩⟩,⟨⟨Z539,Z4228,(R (R Z7550 u44 44) u108 108),Z539⟩,⟨(R u60 Z1420 60),(R (R Z5177 u63 63) u127 127),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2179,(R (R Z5671 u63 63) u127 127),Z2179,Z2179⟩,⟨Z2990,(R Z6672 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R Z774 u80 80),(R Z4560 u103 103),Z7727,(R Z774 u80 80)⟩,⟨(R u93 Z1534 93),Z5272,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2359 109),(R (R Z5813 u63 63) u127 127),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3341,Z6833,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z139,Z3653,Z7025,Z139⟩,⟨(R u88 Z1122 88),Z4953,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1848,(R (R (R Z5407 u63 63) u84 84) u127 127),Z1848,Z1848⟩,⟨(R u113 Z2617 113),Z6148,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z3874,Z7270,(R (R u8 Z376 8) u24 24)⟩,⟨Z1345,(R Z5083 u84 84),Z1345,Z1345⟩,⟨Z2035,(R Z5560 u103 103),Z2035,Z2035⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z6542 u44 44) u108 108),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z559,Z4326,Z7586,Z559⟩,⟨(R Z1460 u84 84),(R (R Z5200 u84 84) u103 103),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2231,Z5712,Z2231,Z2231⟩,⟨(R (R Z3048 u124 124) u127 127),Z6721,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R (R Z4619 u63 63) u127 127),(R (R Z7752 u44 44) u108 108),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1606,(R (R Z5297 u63 63) u127 127),Z1606,Z1606⟩,⟨(R (R Z2433 u103 103) u127 127),Z5848,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3462,Z6858,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3528,Z6890,(R u65 Z27 65)⟩,⟨Z936,(R (R Z4691 u63 63) u127 127),(R Z7796 u64 64),Z936⟩,⟨Z1733,(R (R Z5332 u84 84) u103 103),Z1733,Z1733⟩,⟨(R u113 Z2514 113),Z5992,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3718,Z7104,(R u65 Z233 65)⟩,⟨(R u88 Z1180 88),(R Z5004 u103 103),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1930,Z5454,Z1930,Z1930⟩,⟨(R u113 Z2714 113),(R (R Z6266 u44 44) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z488,Z4122,(R (R Z7379 u44 44) u108 108),Z488⟩,⟨Z1388,Z5123,Z1388,Z1388⟩,⟨Z2073,Z5606,Z2073,Z2073⟩,⟨(R u88 Z2879 88),(R (R Z6602 u44 44) u108 108),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R Z612 u80 80),Z4442,(R Z7632 u64 64),(R Z612 u80 80)⟩,⟨(R u93 Z1489 93),Z5230,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2314 109),(R Z5763 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3182 u64 64),Z6759,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3572,Z6963,(R u65 Z63 65)⟩,⟨Z998,Z4909,(R Z7817 u64 64),Z998⟩,⟨Z1770,(R (R (R Z5362 u63 63) u84 84) u127 127),Z1770,Z1770⟩,⟨(R u49 Z2532 49),Z6049,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3765,(R (R Z7156 u44 44) u108 108),(R Z294 u72 72)⟩,⟨Z1254,Z5047,Z1254,Z1254⟩,⟨Z1962,(R (R Z5493 u63 63) u127 127),Z1962,Z1962⟩,⟨Z2768,Z6406,Z2768,Z2768⟩⟩,⟨⟨Z507,Z4194,Z7517,Z507⟩,⟨Z1408,Z5158,Z1408,Z1408⟩,⟨Z2145,Z5639,Z2145,Z2145⟩,⟨Z2942,(R (R Z6634 u44 44) u108 108),Z2942,Z2942⟩⟩,⟨⟨(R Z718 u80 80),(R Z4522 u103 103),(R (R Z7713 u44 44) u108 108),(R Z718 u80 80)⟩,⟨(R u29 Z1506 29),Z5253,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2331 45),(R Z5792 u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3314 u127 127),Z6807,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3619,Z7011,(R u1 Z102 1)⟩,⟨(R u93 Z1082 93),Z4932,(R Z7847 u64 64),(R u93 Z1082 93)⟩,⟨Z1822,(R Z5385 u84 84),Z1822,Z1822⟩,⟨(R u49 Z2587 49),Z6114,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3832,Z7240,(R (R Z351 u72 72) u103 103)⟩,⟨Z1327,Z5069,Z1327,Z1327⟩,⟨Z1987,(R (R Z5531 u63 63) u127 127),Z1987,Z1987⟩,⟨Z2784,Z6496,Z2784,Z2784⟩⟩,⟨⟨Z544,Z4248,Z7554,Z544⟩,⟨Z1425,Z5183,Z1425,Z1425⟩,⟨(R Z2184 u108 108),(R Z5681 u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z2994 u124 124),Z6694,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 Z781 16),Z4584,(R Z7732 u64 64),(R u16 Z781 16)⟩,⟨(R u29 Z1554 29),Z5281,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2363 109),(R Z5824 u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3393,(R Z6838 u64 64),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3672,Z7032,(R u8 Z160 8)⟩,⟨(R u88 Z1132 88),Z4961,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1856,(R Z5413 u84 84),Z1856,Z1856⟩,⟨(R u60 Z2645 60),Z6156,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u65 Z440 65),Z3878,(R (R Z7276 u44 44) u108 108),(R u65 Z440 65)⟩,⟨Z1350,Z5088,Z1350,Z1350⟩,⟨(R u8 Z2039 8),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2841,Z6552,Z2841,Z2841⟩⟩,⟨⟨Z563,(R Z4340 u103 103),Z7591,Z563⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5206 u84 84),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R Z2236 u108 108),(R (R Z5724 u63 63) u127 127),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u60 Z3054 60),Z6726,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4635 u103 103),Z7757,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u88 Z1641 88),Z5305,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2475,(R (R Z5856 u63 63) u127 127),Z2475,Z2475⟩,⟨Z3467,(R (R Z6863 u44 44) u108 108),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3495,(R (R (R Z6868 u44 44) u64 64) u108 108),(R u1 Z9 1)⟩,⟨Z883,(R (R (R Z4647 u63 63) u103 103) u127 127),Z7770,Z883⟩,⟨(R Z1655 u80 80),(R Z5314 u84 84),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z5868 u63 63) u127 127),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3682,(R Z7067 u64 64),(R (R Z188 u72 72) u84 84)⟩,⟨Z1140,(R (R Z4978 u63 63) u127 127),Z1140,Z1140⟩,⟨(R Z1866 u108 108),Z5432,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2660,Z6192,Z2660,Z2660⟩⟩,⟨⟨Z455,Z4054,Z7309,Z455⟩,⟨Z1356,Z5097,Z1356,Z1356⟩,⟨Z2044,(R (R Z5580 u63 63) u127 127),Z2044,Z2044⟩,⟨(R (R Z2865 u24 24) u64 64),Z6572,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4366 u63 63) u127 127),(R (R Z7612 u44 44) u108 108),(R u16 Z570 16)⟩,⟨(R u29 Z1473 29),Z5216,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2241,Z5736,Z2241,Z2241⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z6737,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3536,Z6908,(R u65 Z34 65)⟩,⟨Z979,(R (R Z4708 u63 63) u127 127),(R (R Z7801 u44 44) u108 108),Z979⟩,⟨Z1750,(R (R Z5344 u84 84) u103 103),Z1750,Z1750⟩,⟨(R u113 Z2519 113),(R (R Z6004 u44 44) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3735,Z7126,(R u8 Z262 8)⟩,⟨Z1186,(R Z5021 u103 103),Z1186,Z1186⟩,⟨Z1945,(R (R Z5472 u63 63) u127 127),Z1945,Z1945⟩,⟨Z2743,Z6352,Z2743,Z2743⟩⟩,⟨⟨Z496,Z4148,(R Z7397 u64 64),Z496⟩,⟨Z1393,Z5133,Z1393,Z1393⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5617 u103 103),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u88 Z2884 88),Z6613,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4463,(R Z7696 u64 64),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1494 93),Z5236,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2319 109),(R (R Z5773 u63 63) u127 127),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3206,Z6773,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3589,(R (R Z6985 u44 44) u108 108),(R u65 Z68 65)⟩,⟨Z1009,Z4917,(R (R (R Z7822 u44 44) u64 64) u108 108),Z1009⟩,⟨Z1799,(R (R (R Z5372 u63 63) u84 84) u127 127),Z1799,Z1799⟩,⟨(R u113 Z2553 113),Z6068,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z300,Z3799,Z7164,Z300⟩,⟨(R u93 Z1292 93),(R Z5057 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1968,Z5501,Z1968,Z1968⟩,⟨Z2773,Z6418,Z2773,Z2773⟩⟩,⟨⟨Z512,Z4211,(R (R Z7524 u44 44) u108 108),Z512⟩,⟨Z1413,(R (R Z5164 u63 63) u127 127),Z1413,Z1413⟩,⟨(R Z2159 u44 44),Z5648,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u60 Z2959 60),(R (R Z6647 u44 44) u108 108),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z724,Z4540,Z7718,Z724⟩,⟨(R u93 Z1527 93),Z5259,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2336 45),Z5798,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3319,Z6813,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3639,(R (R Z7017 u44 44) u108 108),(R u65 Z118 65)⟩,⟨Z1102,(R Z4940 u84 84),Z1102,Z1102⟩,⟨Z1831,(R (R (R (R Z5396 u63 63) u84 84) u103 103) u127 127),Z1831,Z1831⟩,⟨(R u113 Z2604 113),Z6131,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3861,Z7246,(R u16 (R u8 Z358 8) 16)⟩,⟨Z1335,(R Z5075 u84 84),Z1335,Z1335⟩,⟨Z2000,(R (R Z5541 u63 63) u127 127),Z2000,Z2000⟩,⟨Z2794,Z6512,Z2794,Z2794⟩⟩,⟨⟨Z550,(R Z4276 u84 84),(R Z7566 u64 64),Z550⟩,⟨(R u60 Z1431 60),(R (R Z5192 u63 63) u127 127),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2189,Z5693,Z2189,Z2189⟩,⟨Z2999,Z6704,Z2999,Z2999⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4593,(R Z7740 u64 64),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u29 Z1567 29),(R Z5288 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2384 45),(R (R (R Z5834 u63 63) u103 103) u127 127),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3451,(R Z6847 u64 64),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,(R Z6873 u64 64),(R u65 Z20 65)⟩,⟨Z908,Z4666,(R (R Z7778 u44 44) u108 108),Z908⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5321 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2507 113),Z5974,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3691,Z7089,(R (R Z192 u72 72) u84 84)⟩,⟨(R Z1169 u24 24),(R Z4983 u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1870 u108 108),Z5438,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2677 u84 84),(R (R Z6208 u44 44) u108 108),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z475,Z4087,(R Z7352 u64 64),Z475⟩,⟨Z1360,Z5103,Z1360,Z1360⟩,⟨(R u8 Z2048 8),Z5593,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u88 Z2870 88),Z6580,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4419 u63 63) u127 127),Z7619,(R u16 Z577 16)⟩,⟨(R u29 Z1481 29),(R (R Z5221 u63 63) u127 127),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2301 45),(R (R Z5746 u63 63) u127 127),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6743,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3543,(R (R Z6925 u44 44) u108 108),(R u1 Z40 1)⟩,⟨(R Z985 u84 84),(R (R Z4730 u63 63) u127 127),Z7805,(R Z985 u84 84)⟩,⟨Z1756,(R (R (R Z5351 u63 63) u84 84) u127 127),Z1756,Z1756⟩,⟨(R u49 Z2525 49),Z6020,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z281,Z3756,(R (R Z7138 u44 44) u108 108),Z281⟩,⟨(R u88 Z1236 88),(R (R Z5028 u63 63) u127 127),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1949,Z5476,Z1949,Z1949⟩,⟨Z2750,(R (R Z6376 u44 44) u108 108),Z2750,Z2750⟩⟩,⟨⟨Z500,Z4167,(R (R Z7494 u44 44) u108 108),Z500⟩,⟨Z1400,Z5143,Z1400,Z1400⟩,⟨(R u109 Z2115 109),(R (R Z5624 u63 63) u127 127),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u49 Z2895 49),Z6624,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4500,(R Z7704 u64 64),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1498 93),Z5241,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2323 109),(R (R Z5782 u63 63) u127 127),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3304,Z6795,Z3304,Z3304⟩⟩⟩,⟨⟨⟨Z87,Z3595,Z6993,Z87⟩,⟨(R Z1015 u24 24),Z4922,(R (R Z7828 u44 44) u108 108),(R Z1015 u24 24)⟩,⟨(R Z1813 u103 103),(R Z5377 u84 84),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2557 113),Z6078,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z320,Z3823,(R Z7172 u64 64),Z320⟩,⟨Z1307,Z5062,Z1307,Z1307⟩,⟨Z1972,(R (R Z5508 u63 63) u127 127),Z1972,Z1972⟩,⟨Z2777,Z6426,Z2777,Z2777⟩⟩,⟨⟨Z531,Z4220,(R (R Z7546 u44 44) u108 108),Z531⟩,⟨(R u60 Z1417 60),(R (R (R Z5171 u63 63) u103 103) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2170,Z5661,Z2170,Z2170⟩,⟨Z2979,Z6660,Z2979,Z2979⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4552 u63 63) u127 127),(R Z7722 u64 64),(R Z771 u80 80)⟩,⟨(R u93 Z1531 93),Z5264,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2356 109),Z5807,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3335,Z6830,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3649,Z7022,(R u65 Z128 65)⟩,⟨(R Z1118 u24 24),(R Z4948 u84 84),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1840 u44 44),(R (R (R Z5402 u63 63) u84 84) u127 127),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2614 113),(R (R Z6142 u44 44) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3866,(R (R Z7265 u44 44) u108 108),(R u8 Z366 8)⟩,⟨Z1342,(R Z5079 u84 84),Z1342,Z1342⟩,⟨Z2032,Z5554,Z2032,Z2032⟩,⟨(R (R Z2834 u103 103) u127 127),Z6534,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z556,(R Z4300 u84 84),Z7583,Z556⟩,⟨Z1442,(R Z5196 u84 84),Z1442,Z1442⟩,⟨(R Z2212 u44 44),(R (R Z5701 u63 63) u127 127),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3045,Z6717,Z3045,Z3045⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4608,(R (R Z7748 u44 44) u108 108),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u93 Z1590 93),Z5293,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2409 109),Z5843,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3456,(R Z6855 u64 64),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3512,(R Z6883 u64 64),(R u65 Z24 65)⟩,⟨(R Z932 u84 84),(R (R Z4671 u63 63) u127 127),Z7784,(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5326 u63 63) u84 84) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2511 113),Z5980,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3713,Z7096,(R u65 Z226 65)⟩,⟨(R u88 Z1175 88),Z4997,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u109 Z1917 109),Z5445,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2682 49),Z6250,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z482,(R (R Z4118 u63 63) u127 127),Z7371,Z482⟩,⟨Z1381,(R (R Z5114 u63 63) u127 127),Z1381,Z1381⟩,⟨Z2067,(R Z5600 u103 103),Z2067,Z2067⟩,⟨(R u88 Z2876 88),Z6596,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z594,Z4427,(R Z7626 u64 64),Z594⟩,⟨(R u93 Z1486 93),(R Z5227 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2310 45),Z5756,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3179 u64 64),(R Z6747 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3568,Z6956,(R u1 Z44 1)⟩,⟨Z992,(R Z4905 u84 84),(R Z7811 u64 64),Z992⟩,⟨Z1762,(R Z5358 u84 84),Z1762,Z1762⟩,⟨(R u49 Z2529 49),Z6036,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z291,Z3761,(R (R Z7152 u44 44) u108 108),Z291⟩,⟨(R u88 (R Z1251 u72 72) 88),(R (R (R Z5035 u63 63) u103 103) u127 127),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z1956,(R Z5483 u103 103),Z1956,Z1956⟩,⟨Z2762,Z6389,Z2762,Z2762⟩⟩,⟨⟨Z504,(R (R Z4186 u63 63) u127 127),(R Z7500 u64 64),Z504⟩,⟨Z1404,Z5152,Z1404,Z1404⟩,⟨(R u109 Z2128 109),Z5636,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2933 113),(R (R Z6630 u44 44) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4512 u63 63) u127 127),Z7709,(R u16 Z682 16)⟩,⟨(R u29 Z1503 29),Z5247,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2328 109),(R Z5789 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3311 u124 124) u127 127),Z6801,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3615,Z7004,(R u1 Z92 1)⟩,⟨(R u93 Z1070 93),(R Z4929 u103 103),Z7834,(R u93 Z1070 93)⟩,⟨Z1818,(R (R Z5382 u84 84) u103 103),Z1818,Z1818⟩,⟨(R u49 Z2576 49),Z6092,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3829,(R (R Z7208 u44 44) u108 108),(R (R Z348 u72 72) u103 103)⟩,⟨Z1321,Z5066,Z1321,Z1321⟩,⟨Z1976,Z5523,Z1976,Z1976⟩,⟨Z2781,Z6440,Z2781,Z2781⟩⟩,⟨⟨Z541,Z4240,(R (R (R Z7551 u44 44) u64 64) u108 108),Z541⟩,⟨Z1421,Z5178,Z1421,Z1421⟩,⟨Z2180,(R Z5672 u103 103),Z2180,Z2180⟩,⟨Z2991,Z6680,Z2991,Z2991⟩⟩,⟨⟨Z776,Z4564,Z7728,Z776⟩,⟨(R u93 Z1535 93),(R (R Z5276 u63 63) u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2360 109),(R (R Z5816 u63 63) u127 127),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3352,Z6834,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z141,Z3654,(R Z7026 u64 64),Z141⟩,⟨(R u88 Z1124 88),Z4955,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1850,(R Z5408 u84 84),Z1850,Z1850⟩,⟨Z2626,Z6152,Z2626,Z2626⟩⟩,⟨⟨Z406,Z3875,(R (R Z7272 u44 44) u108 108),Z406⟩,⟨Z1347,(R Z5084 u84 84),Z1347,Z1347⟩,⟨Z2036,(R Z5561 u103 103),Z2036,Z2036⟩,⟨(R (R Z2838 u103 103) u127 127),(R (R Z6544 u44 44) u108 108),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z560,Z4327,(R Z7587 u64 64),Z560⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5202 u84 84),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2232,(R (R Z5716 u63 63) u127 127),Z2232,Z2232⟩,⟨(R Z3049 u124 124),Z6722,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R (R Z4620 u63 63) u127 127),(R (R (R Z7753 u44 44) u64 64) u108 108),(R u16 (R u8 Z795 8) 16)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5299,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2435,(R (R Z5849 u63 63) u127 127),Z2435,Z2435⟩,⟨Z3463,Z6859,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3530,Z6896,(R u65 Z28 65)⟩,⟨Z941,(R (R Z4692 u63 63) u127 127),(R (R Z7797 u44 44) u108 108),Z941⟩,⟨Z1734,(R (R (R Z5339 u63 63) u84 84) u127 127),Z1734,Z1734⟩,⟨(R u113 Z2515 113),Z5994,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3719,(R Z7106 u64 64),(R u65 Z239 65)⟩,⟨(R u88 Z1181 88),Z5007,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1936,Z5459,Z1936,Z1936⟩,⟨(R u113 Z2719 113),(R (R Z6268 u44 44) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z489,Z4124,(R (R Z7381 u44 44) u108 108),Z489⟩,⟨Z1389,Z5125,Z1389,Z1389⟩,⟨(R Z2077 u103 103),(R (R Z5607 u63 63) u127 127),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2880,(R (R Z6604 u44 44) u108 108),Z2880,Z2880⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4444,Z7688,(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1490 93),Z5231,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2315 109),(R Z5764 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3183,Z6761,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3574,Z6965,(R u65 Z64 65)⟩,⟨Z999,Z4910,(R (R Z7818 u44 44) u108 108),Z999⟩,⟨Z1773,(R Z5366 u84 84),Z1773,Z1773⟩,⟨(R u113 Z2549 113),Z6052,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3767,(R (R (R Z7157 u44 44) u64 64) u108 108),(R Z295 u72 72)⟩,⟨(R u29 Z1255 29),Z5049,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1963,Z5494,Z1963,Z1963⟩,⟨Z2769,Z6408,Z2769,Z2769⟩⟩,⟨⟨Z508,Z4195,Z7518,Z508⟩,⟨Z1409,Z5159,Z1409,Z1409⟩,⟨Z2154,(R (R Z5642 u63 63) u127 127),Z2154,Z2154⟩,⟨Z2946,(R (R Z6636 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R Z719 u80 80),Z4526,(R (R Z7714 u44 44) u108 108),(R Z719 u80 80)⟩,⟨(R u29 Z1507 29),Z5254,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2332 45),(R Z5794 u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3315 u124 124) u127 127),Z6809,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3620,Z7013,(R u1 Z104 1)⟩,⟨(R u93 Z1083 93),Z4933,(R Z7852 u64 64),(R u93 Z1083 93)⟩,⟨Z1824,(R Z5386 u84 84),Z1824,Z1824⟩,⟨(R u49 Z2590 49),Z6118,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3854,(R (R Z7241 u44 44) u108 108),(R Z352 u103 103)⟩,⟨Z1328,Z5071,Z1328,Z1328⟩,⟨Z1990,Z5533,Z1990,Z1990⟩,⟨Z2785,Z6500,Z2785,Z2785⟩⟩,⟨⟨Z545,(R (R Z4250 u63 63) u127 127),Z7555,Z545⟩,⟨(R u60 Z1426 60),Z5185,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2185 u108 108),(R Z5682 u103 103),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z2995 u124 124),Z6695,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R (R Z4587 u63 63) u127 127),Z7733,(R u16 (R u8 Z782 8) 16)⟩,⟨(R u29 Z1555 29),Z5283,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2364 109),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3395,Z6839,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z161,Z3674,(R Z7035 u64 64),Z161⟩,⟨(R u88 Z1133 88),Z4962,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1857,(R (R (R Z5414 u63 63) u84 84) u127 127),Z1857,Z1857⟩,⟨(R u60 Z2646 60),(R Z6167 u64 64),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u65 Z441 65),Z3879,(R (R (R Z7277 u44 44) u64 64) u108 108),(R u65 Z441 65)⟩,⟨Z1352,Z5089,Z1352,Z1352⟩,⟨(R u8 Z2040 8),Z5567,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2843,Z6556,Z2843,Z2843⟩⟩,⟨⟨Z564,Z4351,(R (R Z7598 u44 44) u108 108),Z564⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R (R Z5207 u63 63) u84 84) u127 127),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R Z2237 u108 108),(R Z5727 u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u60 Z3056 60),Z6727,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4636 u103 103),(R Z7758 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u88 Z1643 88),(R (R Z5306 u63 63) u127 127),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R Z2482 u108 108),(R (R Z5859 u63 63) u127 127),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3488,(R (R Z6864 u44 44) u108 108),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3498,Z6869,(R u1 Z12 1)⟩,⟨Z894,(R (R (R Z4648 u63 63) u103 103) u127 127),(R Z7775 u64 64),Z894⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5316 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z5871 u63 63) u127 127),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R Z189 u72 72),Z3684,Z7082,(R Z189 u72 72)⟩,⟨Z1146,Z4979,Z1146,Z1146⟩,⟨Z1867,Z5433,Z1867,Z1867⟩,⟨Z2666,Z6196,Z2666,Z2666⟩⟩,⟨⟨Z459,Z4070,(R (R Z7313 u44 44) u108 108),Z459⟩,⟨Z1357,Z5098,Z1357,Z1357⟩,⟨(R u8 Z2045 8),(R (R Z5586 u63 63) u127 127),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z6574 u44 44) u108 108),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4367 u63 63) u127 127),(R (R Z7616 u44 44) u108 108),(R u16 Z571 16)⟩,⟨(R u29 Z1474 29),Z5217,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2297 45),(R (R Z5737 u63 63) u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z6740,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3538,Z6909,(R u1 Z37 1)⟩,⟨Z980,Z4716,(R (R (R Z7802 u44 44) u64 64) u108 108),Z980⟩,⟨Z1751,(R Z5345 u84 84),Z1751,Z1751⟩,⟨(R u113 Z2521 113),Z6006,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3737,(R Z7127 u64 64),(R u8 Z263 8)⟩,⟨Z1200,Z5022,Z1200,Z1200⟩,⟨Z1946,(R Z5473 u103 103),Z1946,Z1946⟩,⟨Z2747,Z6358,Z2747,Z2747⟩⟩,⟨⟨Z497,Z4152,Z7490,Z497⟩,⟨Z1394,(R (R Z5137 u63 63) u127 127),Z1394,Z1394⟩,⟨(R Z2082 u72 72),Z5620,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u88 Z2885 88),Z6615,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4464,Z7697,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1495 93),Z5238,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2320 109),(R (R Z5778 u63 63) u127 127),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3207,Z6774,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3591,Z6986,(R u65 Z69 65)⟩,⟨(R Z1010 u24 24),Z4919,(R (R Z7824 u44 44) u108 108),(R Z1010 u24 24)⟩,⟨Z1800,(R Z5373 u84 84),Z1800,Z1800⟩,⟨(R u113 Z2554 113),Z6072,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3813,Z7167,(R u8 Z308 8)⟩,⟨(R u93 Z1293 93),Z5058,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1969,(R (R Z5502 u63 63) u127 127),Z1969,Z1969⟩,⟨Z2774,Z6420,Z2774,Z2774⟩⟩,⟨⟨Z518,Z4212,(R (R Z7532 u44 44) u108 108),Z518⟩,⟨Z1414,(R Z5166 u103 103),Z1414,Z1414⟩,⟨(R Z2160 u44 44),(R (R Z5649 u63 63) u127 127),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u60 Z2962 60),(R (R Z6648 u44 44) u108 108),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u16 Z729 16),Z4547,Z7719,(R u16 Z729 16)⟩,⟨(R u93 Z1528 93),(R Z5260 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2337 45),Z5800,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3320,Z6815,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3642,(R (R Z7019 u44 44) u108 108),(R u65 Z125 65)⟩,⟨Z1114,(R Z4941 u84 84),Z1114,Z1114⟩,⟨Z1834,(R Z5398 u84 84),Z1834,Z1834⟩,⟨(R u113 Z2605 113),Z6132,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3862,(R (R Z7250 u44 44) u108 108),(R u8 Z360 8)⟩,⟨Z1336,(R Z5076 u84 84),Z1336,Z1336⟩,⟨Z2001,Z5546,Z2001,Z2001⟩,⟨Z2797,Z6516,Z2797,Z2797⟩⟩,⟨⟨Z551,(R Z4280 u84 84),Z7580,Z551⟩,⟨(R u60 Z1432 60),(R Z5193 u84 84),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2209,(R (R Z5697 u63 63) u127 127),Z2209,Z2209⟩,⟨(R u60 Z3002 60),(R Z6708 u64 64),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u16 Z787 16),Z4595,(R (R Z7741 u44 44) u108 108),(R u16 Z787 16)⟩,⟨(R u93 Z1580 93),(R Z5290 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2393 45),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3452,Z6848,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3506,(R Z6877 u64 64),(R u65 Z21 65)⟩,⟨Z926,Z4667,(R (R Z7779 u44 44) u108 108),Z926⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5322 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2508 113),Z5976,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3707,Z7092,(R (R Z193 u72 72) u84 84)⟩,⟨(R Z1171 u24 24),Z4986,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u45 Z1873 45),Z5439,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6216,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z478,Z4108,(R (R Z7355 u44 44) u108 108),Z478⟩,⟨Z1368,Z5104,Z1368,Z1368⟩,⟨(R u8 Z2049 8),Z5596,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2871,Z6584,Z2871,Z2871⟩⟩,⟨⟨Z579,(R (R Z4420 u63 63) u127 127),Z7620,Z579⟩,⟨(R u29 Z1483 29),Z5223,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2303 45),(R (R Z5749 u63 63) u127 127),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6744,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3563,Z6946,(R u1 Z41 1)⟩,⟨(R Z986 u84 84),(R (R Z4731 u63 63) u127 127),Z7806,(R Z986 u84 84)⟩,⟨Z1759,(R Z5352 u84 84),Z1759,Z1759⟩,⟨(R u49 Z2526 49),(R Z6028 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z282,Z3758,(R (R Z7145 u44 44) u108 108),Z282⟩,⟨(R u88 Z1242 88),(R Z5029 u103 103),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1950,Z5479,Z1950,Z1950⟩,⟨Z2754,Z6378,Z2754,Z2754⟩⟩,⟨⟨Z501,Z4176,Z7495,Z501⟩,⟨Z1401,Z5144,Z1401,Z1401⟩,⟨(R u109 Z2116 109),(R Z5626 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2921 113),(R Z6625 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4507,(R (R Z7705 u44 44) u108 108),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1499 93),Z5242,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2324 109),Z5784,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3305,Z6797,Z3305,Z3305⟩⟩⟩,⟨⟨⟨Z88,Z3596,(R (R Z6994 u44 44) u108 108),Z88⟩,⟨Z1042,Z4923,(R (R Z7830 u44 44) u108 108),Z1042⟩,⟨(R Z1814 u103 103),(R Z5378 u84 84),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2558 113),Z6080,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z340,Z3826,(R (R Z7181 u44 44) u108 108),Z340⟩,⟨Z1309,Z5063,Z1309,Z1309⟩,⟨Z1973,Z5512,Z1973,Z1973⟩,⟨Z2778,Z6428,Z2778,Z2778⟩⟩,⟨⟨Z532,(R Z4223 u103 103),(R (R Z7547 u44 44) u108 108),Z532⟩,⟨Z1418,Z5174,Z1418,Z1418⟩,⟨Z2171,(R (R Z5662 u63 63) u127 127),Z2171,Z2171⟩,⟨Z2982,Z6664,Z2982,Z2982⟩⟩,⟨⟨(R Z772 u80 80),Z4556,Z7724,(R Z772 u80 80)⟩,⟨(R u93 Z1532 93),Z5266,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2357 109),Z5809,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3337,Z6831,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3651,Z7023,(R u65 Z129 65)⟩,⟨(R Z1119 u24 24),(R (R (R Z4951 u63 63) u84 84) u127 127),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1845,(R Z5403 u84 84),Z1845,Z1845⟩,⟨(R u113 Z2615 113),(R (R Z6144 u44 44) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3868,Z7266,(R u16 (R u8 Z368 8) 16)⟩,⟨Z1343,(R (R Z5080 u84 84) u103 103),Z1343,Z1343⟩,⟨Z2033,(R (R Z5558 u63 63) u127 127),Z2033,Z2033⟩,⟨(R Z2835 u127 127),Z6536,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z557,(R (R (R Z4310 u63 63) u84 84) u127 127),Z7584,Z557⟩,⟨Z1445,(R Z5197 u84 84),Z1445,Z1445⟩,⟨Z2229,(R (R Z5704 u63 63) u127 127),Z2229,Z2229⟩,⟨(R (R Z3046 u124 124) u127 127),Z6718,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4615,(R (R Z7749 u44 44) u108 108),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u93 Z1591 93),Z5294,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2412 109),Z5845,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3458,(R (R Z6856 u44 44) u108 108),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3515,Z6887,(R u65 Z25 65)⟩,⟨(R Z933 u84 84),Z4687,Z7785,(R Z933 u84 84)⟩,⟨Z1712,(R Z5330 u84 84),Z1712,Z1712⟩,⟨(R u113 Z2512 113),Z5986,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3715,Z7099,(R u65 Z227 65)⟩,⟨(R u88 Z1177 88),(R (R Z5001 u63 63) u127 127),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R Z1920 u103 103),Z5449,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2708 113),Z6256,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z485,(R (R Z4119 u63 63) u127 127),Z7373,Z485⟩,⟨Z1382,Z5118,Z1382,Z1382⟩,⟨Z2068,Z5601,Z2068,Z2068⟩,⟨Z2877,(R Z6600 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z599,Z4435,Z7628,Z599⟩,⟨(R u93 Z1487 93),Z5228,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2312 45),Z5757,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3180 u64 64),Z6755,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3569,Z6957,(R u1 Z45 1)⟩,⟨Z993,Z4906,Z7813,Z993⟩,⟨Z1763,(R Z5359 u84 84),Z1763,Z1763⟩,⟨(R u49 Z2530 49),Z6038,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z292,Z3762,(R (R Z7154 u44 44) u108 108),Z292⟩,⟨(R u88 (R (R Z1252 u72 72) u84 84) 88),(R (R Z5041 u63 63) u127 127),(R u88 (R (R Z1252 u72 72) u84 84) 88),(R u88 (R (R Z1252 u72 72) u84 84) 88)⟩,⟨Z1957,Z5488,Z1957,Z1957⟩,⟨Z2763,Z6392,Z2763,Z2763⟩⟩,⟨⟨Z505,(R (R Z4187 u63 63) u127 127),(R (R Z7515 u44 44) u108 108),Z505⟩,⟨Z1406,(R (R Z5156 u63 63) u127 127),Z1406,Z1406⟩,⟨Z2133,(R (R Z5637 u63 63) u127 127),Z2133,Z2133⟩,⟨(R u113 Z2934 113),(R (R Z6631 u44 44) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z696,Z4518,(R Z7711 u64 64),Z696⟩,⟨(R u29 Z1504 29),(R Z5250 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2329,(R Z5790 u103 103),Z2329,Z2329⟩,⟨(R (R Z3312 u124 124) u127 127),Z6803,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3616,(R (R Z7009 u44 44) u108 108),(R u1 Z99 1)⟩,⟨(R u93 Z1076 93),Z4930,(R Z7841 u64 64),(R u93 Z1076 93)⟩,⟨Z1819,(R Z5383 u84 84),Z1819,Z1819⟩,⟨(R u49 Z2578 49),Z6096,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3830,(R (R Z7220 u44 44) u108 108),(R (R Z349 u72 72) u103 103)⟩,⟨Z1322,Z5067,Z1322,Z1322⟩,⟨Z1983,(R Z5524 u103 103),Z1983,Z1983⟩,⟨Z2782,Z6442,Z2782,Z2782⟩⟩,⟨⟨Z542,Z4246,Z7552,Z542⟩,⟨(R u60 Z1422 60),Z5179,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2182,Z5675,Z2182,Z2182⟩,⟨Z2992,(R Z6688 u64 64),Z2992,Z2992⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4576,Z7730,(R u16 (R u8 Z779 8) 16)⟩,⟨(R u93 Z1536 93),Z5279,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2361 109),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3357,Z6835,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3656,Z7028,(R u8 Z158 8)⟩,⟨(R u88 Z1125 88),Z4956,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1851,(R Z5410 u84 84),Z1851,Z1851⟩,⟨Z2628,Z6154,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z408 1),Z3876,(R (R Z7273 u44 44) u108 108),(R u1 Z408 1)⟩,⟨Z1348,(R Z5086 u84 84),Z1348,Z1348⟩,⟨(R u8 Z2037 8),(R Z5562 u103 103),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6546,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z561,Z4332,Z7588,Z561⟩,⟨(R Z1462 u124 124),(R Z5203 u84 84),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2233,(R Z5717 u103 103),Z2233,Z2233⟩,⟨(R (R Z3050 u124 124) u127 127),Z6723,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R Z4623 u103 103),Z7754,(R u16 (R u8 Z797 8) 16)⟩,⟨(R u88 Z1637 88),(R (R Z5302 u63 63) u127 127),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z5852 u63 63) u127 127),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3464,Z6861,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3531,Z6897,(R u65 Z29 65)⟩,⟨Z959,Z4703,(R (R Z7798 u44 44) u108 108),Z959⟩,⟨Z1735,(R Z5340 u84 84),Z1735,Z1735⟩,⟨(R u113 Z2516 113),Z5996,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z244,Z3721,(R (R Z7121 u44 44) u108 108),Z244⟩,⟨(R u88 Z1182 88),Z5010,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1937,(R (R Z5463 u63 63) u127 127),Z1937,Z1937⟩,⟨(R u113 Z2726 113),Z6349,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z491,(R Z4126 u84 84),(R (R (R Z7382 u44 44) u64 64) u108 108),Z491⟩,⟨Z1390,(R (R Z5126 u63 63) u127 127),Z1390,Z1390⟩,⟨(R (R Z2078 u72 72) u103 103),Z5612,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u88 Z2881 88),Z6606,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4451,(R (R Z7690 u44 44) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1491 93),Z5233,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2316 109),(R (R (R Z5767 u63 63) u103 103) u127 127),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3195,(R Z6763 u64 64),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,Z6969,(R u65 Z65 65)⟩,⟨Z1003,Z4912,(R (R Z7819 u44 44) u108 108),Z1003⟩,⟨Z1774,(R Z5368 u84 84),Z1774,Z1774⟩,⟨(R u113 Z2550 113),Z6058,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3773,Z7158,(R Z296 u72 72)⟩,⟨(R u93 Z1281 93),(R (R Z5050 u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1964,Z5495,Z1964,Z1964⟩,⟨Z2770,Z6412,Z2770,Z2770⟩⟩,⟨⟨Z509,Z4202,Z7519,Z509⟩,⟨Z1410,Z5160,Z1410,Z1410⟩,⟨Z2156,Z5643,Z2156,Z2156⟩,⟨(R u60 Z2947 60),(R (R Z6640 u44 44) u108 108),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z720 u80 80),Z4527,(R (R Z7715 u44 44) u108 108),(R Z720 u80 80)⟩,⟨(R u29 Z1508 29),Z5256,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2333 45),(R (R (R Z5795 u63 63) u103 103) u127 127),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3316 u124 124),Z6810,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3632,Z7014,(R u65 Z115 65)⟩,⟨(R u93 Z1088 93),Z4935,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1825,(R Z5388 u84 84),Z1825,Z1825⟩,⟨(R u49 Z2591 49),Z6120,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3858,Z7242,(R u8 Z354 8)⟩,⟨Z1329,(R (R Z5072 u63 63) u127 127),Z1329,Z1329⟩,⟨Z1995,(R Z5534 u103 103),Z1995,Z1995⟩,⟨Z2786,Z6504,Z2786,Z2786⟩⟩,⟨⟨Z546,(R (R Z4251 u63 63) u127 127),(R Z7556 u64 64),Z546⟩,⟨Z1427,(R (R Z5186 u63 63) u127 127),Z1427,Z1427⟩,⟨(R Z2186 u108 108),(R (R (R Z5686 u63 63) u103 103) u127 127),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z2996 u124 124),(R Z6700 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4588 u63 63) u127 127),(R (R Z7734 u44 44) u108 108),(R u16 Z783 16)⟩,⟨(R u29 Z1556 29),(R (R Z5284 u63 63) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2365 109),(R Z5828 u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3412,Z6840,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z165,Z3675,(R Z7036 u64 64),Z165⟩,⟨(R u88 Z1134 88),(R (R Z4965 u63 63) u127 127),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1860,(R (R (R Z5417 u63 63) u84 84) u127 127),Z1860,Z1860⟩,⟨Z2647,(R Z6168 u64 64),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z446 65),Z3881,Z7280,(R u65 Z446 65)⟩,⟨Z1353,Z5090,Z1353,Z1353⟩,⟨Z2041,(R (R Z5571 u63 63) u127 127),Z2041,Z2041⟩,⟨Z2846,Z6560,Z2846,Z2846⟩⟩,⟨⟨Z565,Z4356,Z7599,Z565⟩,⟨(R u29 Z1468 29),Z5208,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2238 u108 108),(R Z5730 u103 103),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u60 Z3061 60),(R Z6730 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4643 u103 103),(R Z7767 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1645,Z5308,Z1645,Z1645⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z5862 u63 63) u127 127),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3489,(R (R Z6865 u44 44) u108 108),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3500,Z6870,(R u1 Z18 1)⟩,⟨Z906,Z4655,(R (R Z7776 u44 44) u108 108),Z906⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5317 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2505 49),Z5956,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3686,Z7084,(R (R Z190 u72 72) u84 84)⟩,⟨Z1148,Z4980,Z1148,Z1148⟩,⟨(R Z1868 u108 108),Z5434,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2675 u124 124),Z6200,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z471,Z4078,(R (R Z7346 u44 44) u108 108),Z471⟩,⟨Z1358,Z5100,Z1358,Z1358⟩,⟨(R u8 Z2046 8),Z5587,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2867,(R (R Z6576 u44 44) u108 108),Z2867,Z2867⟩⟩,⟨⟨Z573,(R (R Z4368 u63 63) u127 127),(R (R (R Z7617 u44 44) u64 64) u108 108),Z573⟩,⟨(R u29 Z1477 29),Z5218,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2298 45),(R (R Z5742 u63 63) u127 127),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R Z6741 u44 44) u108 108),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3540,Z6911,(R u1 Z38 1)⟩,⟨(R Z983 u84 84),(R (R Z4718 u63 63) u127 127),Z7803,(R Z983 u84 84)⟩,⟨Z1753,(R Z5347 u84 84),Z1753,Z1753⟩,⟨Z2522,Z6008,Z2522,Z2522⟩⟩,⟨⟨Z267,Z3738,(R (R Z7130 u44 44) u108 108),Z267⟩,⟨(R u88 Z1229 88),Z5025,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1947,Z5474,Z1947,Z1947⟩,⟨Z2748,Z6360,Z2748,Z2748⟩⟩,⟨⟨Z498,Z4155,Z7491,Z498⟩,⟨Z1395,Z5139,Z1395,Z1395⟩,⟨(R u45 Z2084 45),Z5621,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u88 Z2886 88),Z6616,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4466 u63 63) u127 127),(R (R Z7698 u44 44) u108 108),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1496 93),(R Z5239 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2321 109),Z5779,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3208,(R Z6778 u64 64),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3593,Z6990,(R u65 Z70 65)⟩,⟨(R Z1011 u24 24),(R (R Z4920 u63 63) u127 127),(R (R Z7825 u44 44) u108 108),(R Z1011 u24 24)⟩,⟨Z1801,(R (R Z5374 u84 84) u103 103),Z1801,Z1801⟩,⟨(R u113 Z2555 113),(R (R Z6074 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3816,Z7168,(R u8 Z309 8)⟩,⟨(R u93 Z1299 93),Z5059,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1970,Z5504,Z1970,Z1970⟩,⟨Z2775,(R (R Z6422 u44 44) u108 108),Z2775,Z2775⟩⟩,⟨⟨Z519,Z4218,Z7533,Z519⟩,⟨Z1415,(R Z5167 u103 103),Z1415,Z1415⟩,⟨Z2161,(R (R Z5652 u63 63) u127 127),Z2161,Z2161⟩,⟨Z2965,(R (R (R Z6652 u44 44) u64 64) u108 108),Z2965,Z2965⟩⟩,⟨⟨Z750,(R (R Z4550 u63 63) u127 127),Z7720,Z750⟩,⟨(R u93 Z1529 93),Z5261,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2338 45),(R (R Z5801 u63 63) u127 127),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3331,(R Z6817 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3644,(R (R Z7020 u44 44) u108 108),(R u65 Z126 65)⟩,⟨(R Z1116 u24 24),(R Z4943 u84 84),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1837,(R Z5399 u84 84),Z1837,Z1837⟩,⟨(R u113 Z2612 113),Z6136,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3863,Z7251,(R u16 (R u8 Z362 8) 16)⟩,⟨Z1337,(R Z5077 u84 84),Z1337,Z1337⟩,⟨Z2002,(R (R Z5550 u63 63) u127 127),Z2002,Z2002⟩,⟨Z2817,Z6524,Z2817,Z2817⟩⟩,⟨⟨Z554,(R (R Z4284 u84 84) u103 103),(R (R Z7581 u44 44) u108 108),Z554⟩,⟨(R u60 Z1433 60),(R Z5194 u84 84),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R Z2210 u44 44),Z5698,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u60 Z3009 60),(R Z6712 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4603,Z7742,(R u16 (R u8 Z788 8) 16)⟩,⟨(R u93 Z1581 93),(R (R (R Z5291 u63 63) u103 103) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2395 45),Z5839,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3454,(R (R Z6849 u44 44) u108 108),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3508,Z6879,(R u65 Z22 65)⟩,⟨(R Z930 u84 84),Z4668,(R (R Z7780 u44 44) u108 108),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5323 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2509 113),Z5977,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3708,Z7093,(R u1 Z195 1)⟩,⟨(R Z1172 u24 24),(R (R Z4990 u63 63) u127 127),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z1905 109),Z5441,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2679 u84 84) u124 124),Z6224,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z480,Z4114,(R (R Z7363 u44 44) u108 108),Z480⟩,⟨Z1369,Z5106,Z1369,Z1369⟩,⟨(R u8 Z2050 8),(R (R Z5597 u63 63) u127 127),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u88 Z2873 88),Z6588,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u16 Z582 16),Z4422,(R Z7622 u64 64),(R u16 Z582 16)⟩,⟨(R u93 Z1484 93),Z5224,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2305 45),(R (R Z5752 u63 63) u127 127),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6745,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3564,Z6948,(R u1 Z42 1)⟩,⟨Z988,(R (R Z4732 u63 63) u127 127),(R Z7807 u64 64),Z988⟩,⟨Z1760,(R Z5353 u84 84),Z1760,Z1760⟩,⟨(R u49 Z2527 49),Z6030,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z283,Z3759,Z7148,Z283⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),(R Z5030 u103 103),(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨Z1951,(R (R Z5480 u63 63) u127 127),Z1951,Z1951⟩,⟨Z2757,Z6380,Z2757,Z2757⟩⟩,⟨⟨Z502,Z4183,Z7496,Z502⟩,⟨Z1402,Z5146,Z1402,Z1402⟩,⟨(R u109 Z2121 109),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2927 113),(R Z6628 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4510 u63 63) u127 127),Z7706,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1501 29),Z5245,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2325 109),(R (R Z5785 u63 63) u127 127),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3306,(R (R Z6799 u44 44) u108 108),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3613,Z6995,(R u1 Z89 1)⟩,⟨(R u29 Z1044 29),Z4924,(R (R (R Z7831 u44 44) u64 64) u108 108),(R u29 Z1044 29)⟩,⟨Z1815,(R Z5380 u84 84),Z1815,Z1815⟩,⟨Z2574,Z6084,Z2574,Z2574⟩⟩,⟨⟨Z343,Z3827,(R Z7187 u64 64),Z343⟩,⟨Z1310,Z5064,Z1310,Z1310⟩,⟨Z1974,Z5516,Z1974,Z1974⟩,⟨Z2779,Z6432,Z2779,Z2779⟩⟩,⟨⟨Z536,Z4227,(R (R Z7549 u44 44) u108 108),Z536⟩,⟨Z1419,Z5176,Z1419,Z1419⟩,⟨Z2172,Z5667,Z2172,Z2172⟩,⟨Z2989,Z6668,Z2989,Z2989⟩⟩,⟨⟨(R Z773 u80 80),(R Z4559 u103 103),(R Z7726 u64 64),(R Z773 u80 80)⟩,⟨(R u93 Z1533 93),(R (R Z5267 u63 63) u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2358 109),(R (R Z5810 u63 63) u127 127),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3339,(R (R Z6832 u44 44) u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3652,Z7024,(R u65 Z130 65)⟩,⟨(R Z1121 u24 24),Z4952,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1847,(R Z5404 u84 84),Z1847,Z1847⟩,⟨(R u113 Z2616 113),Z6146,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3873,Z7269,(R u16 (R u8 Z371 8) 16)⟩,⟨Z1344,(R Z5081 u84 84),Z1344,Z1344⟩,⟨(R u8 Z2034 8),(R Z5559 u103 103),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R Z2836 u103 103),Z6540,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z558,(R (R (R Z4312 u63 63) u84 84) u127 127),Z7585,Z558⟩,⟨Z1451,(R Z5199 u84 84),Z1451,Z1451⟩,⟨Z2230,(R (R Z5707 u63 63) u127 127),Z2230,Z2230⟩,⟨(R (R Z3047 u124 124) u127 127),Z6720,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z793 16),Z4616,(R (R Z7751 u44 44) u108 108),(R u16 Z793 16)⟩,⟨(R u93 Z1593 93),Z5296,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2421 109),(R (R Z5846 u63 63) u127 127),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3460,Z6857,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3527,Z6888,(R u65 Z26 65)⟩,⟨Z934,(R (R Z4690 u63 63) u127 127),Z7788,Z934⟩,⟨Z1723,(R Z5331 u84 84),Z1723,Z1723⟩,⟨(R u113 Z2513 113),Z5990,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3716,Z7101,(R u65 Z232 65)⟩,⟨(R u88 Z1179 88),Z5003,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1924,(R (R Z5453 u63 63) u127 127),Z1924,Z1924⟩,⟨(R u113 Z2713 113),Z6264,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z486,(R (R Z4120 u63 63) u127 127),(R (R Z7377 u44 44) u108 108),Z486⟩,⟨Z1383,Z5122,Z1383,Z1383⟩,⟨Z2070,Z5603,Z2070,Z2070⟩,⟨Z2878,(R (R Z6601 u44 44) u108 108),Z2878,Z2878⟩⟩,⟨⟨Z605,(R Z4439 u103 103),Z7630,Z605⟩,⟨(R u93 Z1488 93),Z5229,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2313 109),(R (R Z5760 u63 63) u127 127),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3181 u64 64),(R (R Z6757 u44 44) u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3570,(R Z6958 u64 64),(R u65 Z62 65)⟩,⟨Z997,Z4907,(R Z7816 u64 64),Z997⟩,⟨Z1765,(R Z5361 u84 84),Z1765,Z1765⟩,⟨(R u49 Z2531 49),Z6047,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z293,Z3763,(R (R Z7155 u44 44) u108 108),Z293⟩,⟨(R u88 (R (R Z1253 u72 72) u84 84) 88),(R (R Z5046 u63 63) u127 127),(R u88 (R (R Z1253 u72 72) u84 84) 88),(R u88 (R (R Z1253 u72 72) u84 84) 88)⟩,⟨Z1960,Z5489,Z1960,Z1960⟩,⟨Z2764,(R Z6400 u64 64),Z2764,Z2764⟩⟩,⟨⟨Z506,(R (R Z4188 u63 63) u127 127),Z7516,Z506⟩,⟨Z1407,(R Z5157 u103 103),Z1407,Z1407⟩,⟨Z2136,Z5638,Z2136,Z2136⟩,⟨(R u113 Z2939 113),(R (R Z6632 u44 44) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z715,Z4519,(R (R Z7712 u44 44) u108 108),Z715⟩,⟨(R u29 Z1505 29),Z5252,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2330 45),(R Z5791 u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z6805 u64 64),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3617,Z7010,(R u1 Z101 1)⟩,⟨(R u93 Z1077 93),Z4931,(R Z7842 u64 64),(R u93 Z1077 93)⟩,⟨Z1821,(R Z5384 u84 84),Z1821,Z1821⟩,⟨(R u49 Z2579 49),(R Z6100 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3831,Z7221,(R (R Z350 u72 72) u103 103)⟩,⟨Z1323,Z5068,Z1323,Z1323⟩,⟨Z1984,Z5527,Z1984,Z1984⟩,⟨Z2783,(R Z6448 u64 64),Z2783,Z2783⟩⟩,⟨⟨Z543,Z4247,Z7553,Z543⟩,⟨(R u60 Z1423 60),(R (R Z5182 u63 63) u127 127),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R Z2183 u108 108),(R (R Z5679 u63 63) u127 127),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z2993 u124 124),Z6692,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 Z780 16),Z4583,(R Z7731 u64 64),(R u16 Z780 16)⟩,⟨Z1553,Z5280,Z1553,Z1553⟩,⟨(R u109 Z2362 109),(R Z5823 u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3375,Z6836,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3671,(R Z7030 u64 64),(R u8 Z159 8)⟩,⟨Z1131,Z4959,Z1131,Z1131⟩,⟨Z1854,(R (R (R Z5411 u63 63) u84 84) u127 127),Z1854,Z1854⟩,⟨(R u60 Z2633 60),Z6155,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u65 Z434 65),Z3877,(R (R Z7275 u44 44) u108 108),(R u65 Z434 65)⟩,⟨Z1349,(R (R (R Z5087 u63 63) u84 84) u127 127),Z1349,Z1349⟩,⟨Z2038,(R Z5564 u103 103),Z2038,Z2038⟩,⟨Z2840,Z6548,Z2840,Z2840⟩⟩,⟨⟨Z562,Z4336,(R (R Z7590 u44 44) u108 108),Z562⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5204 u84 84),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2235,Z5720,Z2235,Z2235⟩,⟨(R Z3051 u127 127),Z6725,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4631 u103 103),Z7756,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1639,Z5303,Z1639,Z1639⟩,⟨Z2469,Z5853,Z2469,Z2469⟩,⟨Z3465,(R Z6862 u64 64),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3533,(R Z6900 u64 64),(R u65 Z30 65)⟩,⟨Z960,(R (R Z4706 u63 63) u127 127),(R (R Z7799 u44 44) u108 108),Z960⟩,⟨Z1736,(R Z5342 u84 84),Z1736,Z1736⟩,⟨(R u113 Z2517 113),Z6000,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z247,Z3722,Z7122,Z247⟩,⟨(R u88 Z1183 88),(R (R Z5011 u63 63) u127 127),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1940,Z5468,Z1940,Z1940⟩,⟨Z2731,Z6350,Z2731,Z2731⟩⟩,⟨⟨Z492,Z4143,Z7383,Z492⟩,⟨Z1391,Z5129,Z1391,Z1391⟩,⟨(R (R Z2079 u72 72) u103 103),Z5613,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u88 Z2882 88),Z6608,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R Z615 u108 108),Z4456,Z7691,(R Z615 u108 108)⟩,⟨(R u93 Z1492 93),(R (R Z5234 u63 63) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2317 109),Z5769,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3197,Z6766,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3577,(R Z6970 u64 64),(R u65 Z66 65)⟩,⟨Z1004,Z4915,(R (R Z7820 u44 44) u108 108),Z1004⟩,⟨Z1788,(R Z5369 u84 84),Z1788,Z1788⟩,⟨(R u113 Z2551 113),Z6060,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3793,Z7159,(R Z297 u72 72)⟩,⟨(R u93 Z1286 93),(R (R Z5053 u63 63) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1966,(R (R Z5498 u63 63) u127 127),Z1966,Z1966⟩,⟨Z2771,Z6414,Z2771,Z2771⟩⟩,⟨⟨Z510,Z4203,(R Z7521 u64 64),Z510⟩,⟨Z1411,Z5161,Z1411,Z1411⟩,⟨(R Z2157 u44 44),Z5645,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u60 Z2949 60),(R (R Z6644 u44 44) u108 108),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R Z721 u80 80),Z4535,(R (R Z7716 u44 44) u108 108),(R Z721 u80 80)⟩,⟨(R u29 Z1509 29),(R (R Z5257 u63 63) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2334 45),Z5796,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3317,(R (R Z6811 u44 44) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3633,(R Z7015 u64 64),(R u65 Z116 65)⟩,⟨Z1091,(R (R Z4936 u63 63) u127 127),Z1091,Z1091⟩,⟨Z1828,(R (R (R Z5389 u63 63) u84 84) u127 127),Z1828,Z1828⟩,⟨(R u113 Z2602 113),Z6126,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3859,Z7243,(R u16 (R u8 Z355 8) 16)⟩,⟨Z1330,(R Z5073 u84 84),Z1330,Z1330⟩,⟨Z1996,Z5535,Z1996,Z1996⟩,⟨Z2787,(R (R Z6508 u44 44) u108 108),Z2787,Z2787⟩⟩,⟨⟨Z547,(R (R Z4252 u63 63) u127 127),(R Z7560 u64 64),Z547⟩,⟨(R u60 Z1428 60),Z5188,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2187,Z5688,Z2187,Z2187⟩,⟨Z2997,Z6701,Z2997,Z2997⟩⟩,⟨⟨(R u16 Z784 16),(R Z4591 u103 103),Z7735,(R u16 Z784 16)⟩,⟨(R u29 Z1564 29),(R Z5286 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2382,(R Z5830 u103 103),Z2382,Z2382⟩,⟨Z3417,(R (R Z6841 u44 44) u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z176,Z3677,Z7060,Z176⟩,⟨(R u88 Z1135 88),(R Z4971 u103 103),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1863,Z5422,Z1863,Z1863⟩,⟨(R u60 Z2648 60),Z6180,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4050,Z7281,(R u65 Z447 65)⟩,⟨Z1354,Z5093,Z1354,Z1354⟩,⟨Z2042,(R (R Z5576 u63 63) u127 127),Z2042,Z2042⟩,⟨Z2852,Z6564,Z2852,Z2852⟩⟩,⟨⟨(R u16 Z566 16),Z4363,Z7606,(R u16 Z566 16)⟩,⟨(R u29 Z1470 29),Z5209,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2239 u108 108),(R (R (R Z5731 u63 63) u103 103) u127 127),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u60 Z3067 60),Z6734,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4644 u103 103),(R Z7768 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u88 Z1647 88),(R (R Z5309 u63 63) u127 127),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R (R Z2484 u80 80) u108 108),Z5864,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3491,(R (R Z6866 u44 44) u108 108),Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36564 ok36564)
