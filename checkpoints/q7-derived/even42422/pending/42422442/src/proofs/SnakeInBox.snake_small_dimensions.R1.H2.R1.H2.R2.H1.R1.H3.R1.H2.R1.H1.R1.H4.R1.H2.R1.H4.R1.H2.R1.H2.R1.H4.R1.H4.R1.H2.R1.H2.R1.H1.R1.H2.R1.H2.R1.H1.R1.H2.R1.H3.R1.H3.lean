import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s32977 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 134154378182736) (lf 57349)) (node (lf 29140078338053) (lf 954868679756505152) (lf 29140078338053) (lf 29140078338053)) (node (lf 8389107765) (lf 100067101294636) (lf 8389107765) (lf 8389107765)) (node (lf 1007711) (lf 6493884492663606050824) (lf 1007711) (lf 1007711))) (node (node (lf 7305658333200028598407) (lf 3522875) (lf 7674674293757002055728) (lf 7305658333200028598407)) (node (lf 15771984011) (lf 774702701744472088) (lf 15771984011) (lf 15771984011)) (node (lf 125908377247941) (lf 105565196386356) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 1153035862943596552) (lf 1925349) (lf 1925349))) (node (node (lf 5435924489) (lf 3375485) (lf 1153049061244076102) (lf 5435924489)) (node (lf 4362477615) (lf 1134992876326076444) (lf 4362477615) (lf 4362477615)) (node (lf 15772246155) (lf 112163608428616) (lf 15772246155) (lf 15772246155)) (node (lf 1071986469458493610) (lf 8560027918612425900046) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 100615582834823) (lf 112155286855710) (lf 100615582834823) (lf 100615582834823)) (node (lf 93696104730989123407855638) (lf 11677319198) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16309199059) (lf 1071941932995690510) (lf 16309199059) (lf 16309199059)) (node (lf 7986667575) (lf 6493992586751244533782) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1204363) (lf 3326231) (lf 6494001601647080685604) (lf 1204363)) (node (lf 10846928735012479320070) (lf 1135017065582231619) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4362592311) (lf 1008900880974069804) (lf 4362592311) (lf 4362592311)) (node (lf 6510321741) (lf 82472499068936) (lf 6510321741) (lf 6510321741))) (node (node (lf 9597722763) (lf 3342663) (lf 9076689893756261417008) (lf 9597722763)) (node (lf 90673421238059478307602444) (lf 94568200896536) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 127008023044231) (lf 1135006070466002996) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047258181) (lf 108861046964236) (lf 7047258181) (lf 7047258181))) (node (node (lf 14161436819) (lf 864780748853870616) (lf 14161436819) (lf 14161436819)) (node (lf 12282388627) (lf 98966515908636) (lf 12282388627) (lf 12282388627)) (node (lf 130305886871749) (lf 7896161338824648720460) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127393965) (lf 7674728318260832927758) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 31337759285257) (lf 783720904101576748) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558581) (lf 1135007169977434142) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704470204565) (lf 12349038648) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852597305) (lf 114360215797796) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 4630814725) (lf 3227941) (lf 1153018272636338212) (lf 4630814725)) (node (lf 15637733541) (lf 1597518) (lf 15637733541) (lf 15637733541)) (node (lf 1441187619047702576) (lf 8264961095818015064110) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16980353229) (lf 8707601867903835865096) (lf 16980353229) (lf 16980353229))) (node (node (lf 95118293049477) (lf 3490139) (lf 8707755016679445807160) (lf 95118293049477)) (node (lf 8707709976289488486540) (lf 7822284261949826400280) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729259986953) (lf 918834384776822838) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369543845) (lf 1153022669072302092) (lf 15369543845) (lf 15369543845))) (node (node (lf 99516071190675) (lf 107212852936732) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973740197) (lf 109961632350236) (lf 101716973740197) (lf 101716973740197)) (node (lf 8707854109071898083468) (lf 117661971955796) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 111830139851395719213236274) (lf 107762072190996) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 253979) (lf 1008901984982138926) (lf 253979) (lf 253979)) (node (lf 12416639129) (lf 963882476215304222) (lf 12416639129) (lf 12416639129)) (node (lf 118211661586583) (lf 792723704772952100) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153060609204256956) (lf 101166881374256) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 1543626759) (lf 3408175) (lf 9076843009546522525732) (lf 1543626759)) (node (lf 15637880969) (lf 1135024766928781398) (lf 15637880969) (lf 15637880969)) (node (lf 614467) (lf 8265096203806836424750) (lf 614467) (lf 614467)) (node (lf 141302345474257) (lf 7305793433487435923464) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 5301985295) (lf 3178861) (lf 9002902928456405270596) (lf 5301985295)) (node (lf 105015240155303) (lf 116558433779736) (lf 105015240155303) (lf 105015240155303)) (node (lf 128106595147913) (lf 918839882334961728) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 91268994875406) (lf 16040911015) (lf 16040911015))) (node (node (lf 7822122132367603810436) (lf 954852741669879836) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002857885867424759956) (lf 117658213859356) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510223439) (lf 828747552983023628) (lf 6510223439) (lf 6510223439)) (node (lf 139104664576213) (lf 9002893894868871446548) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 8117414155484147122316) (lf 12080930868) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548459) (lf 1135030259721961502) (lf 1548459) (lf 1548459)) (node (lf 5839069209) (lf 1107982275759226928) (lf 5839069209) (lf 5839069209)) (node (lf 17249050817) (lf 135252279214136) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 548871) (lf 3260681) (lf 130857453863016) (lf 548871)) (node (lf 10773348927598900822020) (lf 12886237248) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953559221) (lf 8265006130714777223212) (lf 12953559221) (lf 12953559221)) (node (lf 1810643) (lf 78074452492296) (lf 1810643) (lf 1810643))) (node (node (lf 9740205143286557491204) (lf 3440961) (lf 7305793455477668479024) (lf 9740205143286557491204)) (node (lf 26941055131661) (lf 900803493189894168) (lf 26941055131661) (lf 26941055131661)) (node (lf 8412634141899923931268) (lf 7822320306140008218676) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925351) (lf 78074720927756) (lf 1925351) (lf 1925351))) (node (node (lf 1225023082331226120) (lf 3473789) (lf 1153052360450097232) (lf 1225023082331226120)) (node (lf 106114751783085) (lf 8264916049926136627228) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535388872717) (lf 1135017065582280776) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792233005) (lf 1153011674090078222) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 963853893275631750) (lf 116559171977246) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 135802505339063) (lf 900818886352863262) (lf 135802505339063) (lf 135802505339063)) (node (lf 8929188018558074372242) (lf 882790749048438804) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577781975) (lf 8560027923010472411158) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1597587) (lf 3440925) (lf 8560036937906308562980) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 954875284275494988) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4228309023) (lf 116559775957036) (lf 4228309023) (lf 4228309023)) (node (lf 8389369941) (lf 96766150443016) (lf 8389369941) (lf 8389369941))) (node (node (lf 13624270987) (lf 3490125) (lf 8781587024572645507120) (lf 13624270987)) (node (lf 130303739125925) (lf 95667712540696) (lf 130303739125925) (lf 130303739125925)) (node (lf 8486466154191170060422) (lf 117659824472116) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564549) (lf 134149814779916) (lf 7852564549) (lf 7852564549))) (node (node (lf 29139004497941) (lf 918817891968114712) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 100066027552796) (lf 1482805) (lf 1482805)) (node (lf 130306155323589) (lf 117661435084876) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135037413930401964) (lf 8707800029585975410702) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10330428896601853558792) (lf 900814488306475052) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543159) (lf 954868679756480542) (lf 4362543159) (lf 4362543159)) (node (lf 1098995421161226388) (lf 13288824902) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1007731) (lf 135250937036836) (lf 1007731) (lf 1007731)))) (node (node (node (lf 10000375941) (lf 3162407) (lf 8781478931584518651940) (lf 10000375941)) (node (lf 12416508041) (lf 963886881576763476) (lf 12416508041) (lf 12416508041)) (node (lf 141300197744817) (lf 8265006131814288850990) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510338127) (lf 7231916385199915925512) (lf 6510338127) (lf 6510338127))) (node (node (lf 774704907278172292) (lf 3408225) (lf 1153035866164822072) (lf 774704907278172292)) (node (lf 26941189316623) (lf 7822320290746845429784) (lf 26941189316623) (lf 26941189316623)) (node (lf 7047028805) (lf 12214452278) (lf 7047028805) (lf 7047028805)) (node (lf 7047274535) (lf 7674737324360576057356) (lf 7047274535) (lf 7047274535))) (node (node (lf 117110136283283) (lf 878300893853155356) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702322573461) (lf 7896125283639350624284) (lf 134702322573461) (lf 134702322573461)) (node (lf 61028197556295) (lf 123159664394326) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880275) (lf 129752305074196) (lf 16577880275) (lf 16577880275))) (node (node (lf 1269899) (lf 819754092724666420) (lf 1269899) (lf 1269899)) (node (lf 12953526425) (lf 116553870327838) (lf 12953526425) (lf 12953526425)) (node (lf 1108007568553951430) (lf 1071946881670430756) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17249001711) (lf 127555160834096) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 4764917767) (lf 3375413) (lf 7305703377987562766374) (lf 4764917767)) (node (lf 1044936279761125512) (lf 15033983072) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1663171) (lf 123156980039726) (lf 1663171) (lf 1663171)) (node (lf 1153045214564942032) (lf 9002893888271801679880) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 9597698182) (lf 3162479) (lf 8781587035567761784900) (lf 9597698182)) (node (lf 96218744414351) (lf 9298167903037351002136) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107132035209) (lf 954868679756595264) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 108861181181966) (lf 1908841) (lf 1908841))) (node (node (lf 7822230220957885309060) (lf 10940022812) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1499191) (lf 810742494416699422) (lf 1499191) (lf 1499191)) (node (lf 123709085556937) (lf 698139315632504846) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104664461493) (lf 1153055654958497812) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10551960982613777399822) (lf 900827140072210486) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564827) (lf 7084360466799689891884) (lf 1564827) (lf 1564827)) (node (lf 6510256153) (lf 1098979474550980664) (lf 6510256153) (lf 6510256153)) (node (lf 3162371) (lf 127556503011396) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138821) (lf 3408145) (lf 134156257230956) (lf 1138821)) (node (lf 15369347237) (lf 1135012667535679552) (lf 15369347237) (lf 15369347237)) (node (lf 12685058221) (lf 8265042159511796252716) (lf 12685058221) (lf 12685058221)) (node (lf 1827019) (lf 7674485120582419595272) (lf 1827019) (lf 1827019))) (node (node (lf 10268778629) (lf 3547567) (lf 8781532981377116962864) (lf 10268778629)) (node (lf 26941055082509) (lf 1008889885857398808) (lf 26941055082509) (lf 26941055082509)) (node (lf 47834058006599) (lf 9298059832039456702516) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990891) (lf 81373255860236) (lf 1990891) (lf 1990891))) (node (node (lf 3422724115) (lf 98966985793588) (lf 1153056760107286632) (lf 3422724115)) (node (lf 1466419) (lf 8264925057125391384604) (lf 1466419) (lf 1466419)) (node (lf 100344237589254090412032012) (lf 117661166649416) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429788191944845393964) (lf 7674638246268285353998) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 963870385950048390) (lf 117660831105054) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135801968320663) (lf 1008905279020367902) (lf 135801968320663) (lf 135801968320663)) (node (lf 5704818709) (lf 891797948437413910) (lf 5704818709) (lf 5704818709)) (node (lf 1112522164304265398) (lf 1153018271696814102) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1409359877) (lf 3359007) (lf 1153012775078117412) (lf 1409359877)) (node (lf 12282290311) (lf 1135019267223158860) (lf 12282290311) (lf 12282290311)) (node (lf 1581247) (lf 123156845821996) (lf 1581247) (lf 1581247)) (node (lf 8389369885) (lf 114358336749576) (lf 8389369885) (lf 8389369885))) (node (node (lf 3020005381) (lf 3457359) (lf 9076843016143592292400) (lf 3020005381)) (node (lf 130304007577741) (lf 8264952076524132401176) (lf 130304007577741) (lf 130304007577741)) (node (lf 4899528773) (lf 7379562420672666271798) (lf 4899528773) (lf 4899528773)) (node (lf 16443580645) (lf 9002749775282748817420) (lf 16443580645) (lf 16443580645))) (node (node (lf 46732801187861) (lf 1008895936929988632) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538930286629) (lf 7822284264148849655836) (lf 33538930286629) (lf 33538930286629)) (node (lf 121509793800333) (lf 14227767374) (lf 121509793800333) (lf 121509793800333)) (node (lf 1648378493627318318) (lf 1153049057485979662) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 101715094446217) (lf 963864884029186092) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825639449) (lf 918844280247222302) (lf 3825639449) (lf 3825639449)) (node (lf 7986667591) (lf 15838961772) (lf 7986667591) (lf 7986667591)) (node (lf 14020088513050138345532) (lf 107763280150566) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 13221666949) (lf 3309863) (lf 8560172045895129923620) (lf 13221666949)) (node (lf 11879620745) (lf 14227767363) (lf 11879620745) (lf 11879620745)) (node (lf 869299194305118384) (lf 109962840309806) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6375989279) (lf 8707655911099364409352) (lf 6375989279) (lf 6375989279))) (node (node (lf 7527046286980775231620) (lf 3162467) (lf 1153051259327840312) (lf 7527046286980775231620)) (node (lf 34637770711055) (lf 8265060162915189489688) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436416009) (lf 123157516910646) (lf 5436416009) (lf 5436416009)) (node (lf 7986798631) (lf 9003074034455920082956) (lf 7986798631) (lf 7986798631))) (node (node (lf 99516071190661) (lf 864776894858919964) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973625493) (lf 954848888547295260) (lf 101716973625493) (lf 101716973625493)) (node (lf 100948774286038799349235726) (lf 85221681618958) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2007157) (lf 6493992585651732906004) (lf 2007157) (lf 2007157))) (node (node (lf 10478164998020038606868) (lf 918833290969448500) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 499755) (lf 138546787237918) (lf 499755) (lf 499755)) (node (lf 1108007568553853078) (lf 891803996086911014) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17248936127) (lf 17181311024) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 11208302727) (lf 3408183) (lf 7674737338654227218470) (lf 11208302727)) (node (lf 3154485291) (lf 16913031292) (lf 3154485291) (lf 3154485291)) (node (lf 55531042086981) (lf 7379517383576880857140) (lf 55531042086981) (lf 55531042086981)) (node (lf 876645) (lf 8707754990291166740488) (lf 876645) (lf 876645))) (node (node (lf 95667109314694) (lf 3482023) (lf 1153049061109858372) (lf 95667109314694)) (node (lf 8781505959783715651750) (lf 819740897712521244) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1044945627757707400) (lf 8265096213702441074752) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 128108541542600) (lf 134149948997646) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 47830836387863) (lf 94568939094046) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339772698647) (lf 1008900880973791262) (lf 31339772698647) (lf 31339772698647)) (node (lf 123159329734856) (lf 9530466318) (lf 123159329734856) (lf 123159329734856)) (node (lf 1135041812513980596) (lf 101165136543766) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 319523) (lf 1008906383028650038) (lf 319523) (lf 319523)) (node (lf 855787295240175770) (lf 7822230229749414133804) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6510157849) (lf 1071964473856475204) (lf 6510157849) (lf 6510157849)) (node (lf 3260675) (lf 17181474884) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1138823) (lf 3277077) (lf 17181818990) (lf 1138823)) (node (lf 125906229502117) (lf 13423108168) (lf 125906229502117) (lf 125906229502117)) (node (lf 16980091053) (lf 7896125292435443646508) (lf 16980091053) (lf 16980091053)) (node (lf 1663131) (lf 7231790284410349322248) (lf 1663131) (lf 1663131))) (node (node (lf 900803497552822404) (lf 3342661) (lf 7674737344151785357360) (lf 900803497552822404)) (node (lf 59926403915789) (lf 7379472332187444281368) (lf 59926403915789) (lf 59926403915789)) (node (lf 98531217785703672605851654) (lf 9298077846437966217268) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990819) (lf 91268860657676) (lf 1990819) (lf 1990819))) (node (node (lf 12013707411) (lf 774708756306296856) (lf 12013707411) (lf 12013707411)) (node (lf 92487031301390908245950482) (lf 7527082315773431414812) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100344827939109294114897932) (lf 954875276826361932) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307900154029) (lf 1153018271159943182) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1677910037) (lf 1335326) (lf 1677910037) (lf 1677910037)) (node (lf 9076626847213796245654) (lf 100060793061406) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470319301) (lf 11811553307) (lf 134704470319301) (lf 134704470319301)) (node (lf 974953) (lf 96768029491236) (lf 974953) (lf 974953)))) (node (node (node (lf 2483134469) (lf 3490079) (lf 8560081973902582349860) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 117653516173379) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1581121) (lf 8264952088618760306734) (lf 1581121) (lf 1581121)) (node (lf 15101304989) (lf 134149546344456) (lf 15101304989) (lf 15101304989))) (node (node (lf 42334217805837) (lf 3424599) (lf 7305793459875714990136) (lf 42334217805837)) (node (lf 130304812884109) (lf 100065759117336) (lf 130304812884109) (lf 130304812884109)) (node (lf 57729796874311) (lf 105565330604086) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676933) (lf 9002803818478277361676) (lf 15906676933) (lf 15906676933))) (node (node (lf 83418980840614172431630340) (lf 1134996726496591896) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64324987297813) (lf 7527172387765978988572) (lf 64324987297813) (lf 64324987297813)) (node (lf 8117504253868195217548) (lf 15033172046) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911023) (lf 90169885884436) (lf 16040911023) (lf 16040911023))) (node (node (lf 101165338640520) (lf 1135001675037114412) (lf 101165338640520) (lf 101165338640520)) (node (lf 12416639157) (lf 13422362654) (lf 12416639157) (lf 12416639157)) (node (lf 52232641372183) (lf 16510050422) (lf 52232641372183) (lf 52232641372183)) (node (lf 141304224653533) (lf 129753513033766) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1006706695) (lf 3440941) (lf 1153029267752779812) (lf 1006706695)) (node (lf 15637717129) (lf 1135023667417153620) (lf 15637717129) (lf 15637717129)) (node (lf 1153027620231119024) (lf 963865983540903982) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1843297) (lf 1153018270757289992) (lf 1843297) (lf 1843297))) (node (node (lf 5301723147) (lf 3178857) (lf 7674737355146901635140) (lf 5301723147)) (node (lf 91277957943850287122137102) (lf 1008889885857792024) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128106595147973) (lf 7822320312737077985344) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 82472901722126) (lf 15638257863) (lf 15638257863))) (node (node (lf 117108525670533) (lf 918820090991370268) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702859460757) (lf 8265096193911231774748) (lf 134702859460757) (lf 134702859460757)) (node (lf 1712209) (lf 698139315498287116) (lf 1712209) (lf 1712209)) (node (lf 8389566517) (lf 1153018271562596372) (lf 8389566517) (lf 8389566517))) (node (node (lf 846763051944411276) (lf 954862082686738484) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 417835) (lf 1135023662652096542) (lf 417835) (lf 417835)) (node (lf 6510272585) (lf 882802294390292528) (lf 6510272585) (lf 6510272585)) (node (lf 140753998954686) (lf 127555697705016) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 13355835527) (lf 3359035) (lf 9076734924254977064998) (lf 13355835527)) (node (lf 11611234443) (lf 7379400274593406222360) (lf 11611234443) (lf 11611234443)) (node (lf 117111747322053) (lf 7527136372163099492404) (lf 117111747322053) (lf 117111747322053)) (node (lf 843843) (lf 8707800026287440527368) (lf 843843) (lf 843843))) (node (node (lf 3288457225) (lf 3342711) (lf 8781587036667273412678) (lf 3288457225)) (node (lf 8781505959233624260750) (lf 85767141703708) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5302231115) (lf 117660629778496) (lf 5302231115) (lf 5302231115)) (node (lf 15906726091) (lf 6493992582353198022670) (lf 15906726091) (lf 15906726091))) (node (node (lf 84023517438318590189256710) (lf 100066497314846) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638307581975) (lf 864786790262095902) (lf 34638307581975) (lf 34638307581975)) (node (lf 7718232147) (lf 828747553117241358) (lf 7718232147) (lf 7718232147)) (node (lf 1135041811574325428) (lf 130851950936086) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1368227) (lf 1135014320695902262) (lf 1368227) (lf 1368227)) (node (lf 4362575901) (lf 9297969755648862617644) (lf 4362575901) (lf 4362575901)) (node (lf 761931) (lf 1044949473161969744) (lf 761931) (lf 761931)) (node (lf 3416479) (lf 134153707094086) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 135253889826896) (lf 155653)) (node (lf 10773132750418740527108) (lf 963875879145463872) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4094009373) (lf 9297978762848117375020) (lf 4094009373) (lf 4094009373)) (node (lf 680011) (lf 6789032397843495747592) (lf 680011) (lf 680011))) (node (node (lf 1122313) (lf 3350935) (lf 8560118009296671146032) (lf 1122313)) (node (lf 8633859947400709554314) (lf 783709901133430808) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 117111747289221) (lf 9298023803242437673012) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 8781713103371979554824) (lf 1990885) (lf 1990885))) (node (node (lf 5436219405) (lf 3391869) (lf 9003074066341757288518) (lf 5436219405)) (node (lf 4362477613) (lf 7527046286976412385308) (lf 4362477613) (lf 4362477613)) (node (lf 1053954476615417994) (lf 954873077803106376) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1941613) (lf 8781388847497343172622) (lf 1941613) (lf 1941613))) (node (node (lf 118207768879239) (lf 112163272884254) (lf 118207768879239) (lf 118207768879239)) (node (lf 93696104703966975552176150) (lf 1135002771930857502) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14295916691) (lf 140747891392526) (lf 14295916691) (lf 14295916691)) (node (lf 13798700558169410289718) (lf 6789140491931134230550) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1335435) (lf 3424537) (lf 6789149506826970382372) (lf 1335435)) (node (lf 10847144912193109418018) (lf 112155421147203) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 4362592303) (lf 11543363628) (lf 4362592303) (lf 4362592303)) (node (lf 8389402717) (lf 8707538817509052563464) (lf 8389402717) (lf 8389402717))) (node (node (lf 11476770955) (lf 3375437) (lf 1153030368069730352) (lf 11476770955)) (node (lf 97318390292621) (lf 6641611576436974796824) (lf 97318390292621) (lf 97318390292621)) (node (lf 1035945575462789314) (lf 8265096207105371308084) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047258149) (lf 114358605185036) (lf 7047258149) (lf 7047258149))) (node (node (lf 7748434236364146507923) (lf 864774695835664408) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16308953267) (lf 9297969746852769595420) (lf 16308953267) (lf 16308953267)) (node (lf 112713566560397) (lf 8265096220299510841420) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413930598604) (lf 9002893891570336563214) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1677893641) (lf 810742501865848876) (lf 1677893641) (lf 1677893641)) (node (lf 31339772813337) (lf 900825483422728222) (lf 31339772813337) (lf 31339772813337)) (node (lf 1098999269653364932) (lf 13153894427) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 958521) (lf 127554355527716) (lf 958521) (lf 958521)))) (node (node (node (lf 9463472261) (lf 3260709) (lf 7305739405685070168100) (lf 9463472261)) (node (lf 12416589991) (lf 138549404860494) (lf 12416589991) (lf 12416589991)) (node (lf 1441187619047669808) (lf 100067235512366) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 14832738461) (lf 6494001586253917896712) (lf 14832738461) (lf 14832738461))) (node (node (lf 112710479093893) (lf 3539291) (lf 8707800052675719594040) (lf 112710479093893)) (node (lf 8707709974640019669132) (lf 8265006119719660945432) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436416069) (lf 8265060179407863906358) (lf 5436416069) (lf 5436416069)) (node (lf 9003074085041038983332) (lf 7305793435686459179020) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 117108257235091) (lf 774708756574732316) (lf 117108257235091) (lf 117108257235091)) (node (lf 101716973740181) (lf 9298059818845317169180) (lf 101716973740181) (lf 101716973740181)) (node (lf 61028331806791) (lf 123159530176596) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577896691) (lf 108861583835156) (lf 16577896691) (lf 16577896691))) (node (node (lf 221203) (lf 11678277678) (lf 221203) (lf 221203)) (node (lf 12953526453) (lf 1008918473160097822) (lf 12953526453) (lf 12953526453)) (node (lf 135804116164759) (lf 882795697320525860) (lf 135804116164759) (lf 135804116164759)) (node (lf 1153060609204125884) (lf 107763951239216) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 2617368583) (lf 3457327) (lf 1153051257985663012) (lf 2617368583)) (node (lf 828759099600830600) (lf 15033172003) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 680003) (lf 116559910174766) (lf 680003) (lf 680003)) (node (lf 1153045214564942032) (lf 7674728314962298044424) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 43433863536651) (lf 3195245) (lf 1153030369411907652) (lf 43433863536651)) (node (lf 97318524477583) (lf 8265105198911463276568) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107132035269) (lf 8265060184905422045248) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781959) (lf 96766553096206) (lf 16577781959) (lf 16577781959))) (node (node (lf 7822230220957885309074) (lf 954870333855924252) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002839869819446395028) (lf 123155772080156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5436448841) (lf 882790748511567884) (lf 5436448841) (lf 5436448841)) (node (lf 139104664576181) (lf 7674737328758622568468) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10551816850382935736334) (lf 12080144436) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548443) (lf 16912449566) (lf 1548443) (lf 1548443)) (node (lf 712729) (lf 140749299908635) (lf 712729) (lf 712729)) (node (lf 17248821441) (lf 17181376568) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 548883) (lf 3293449) (lf 134155988795496) (lf 548883)) (node (lf 88255274414894044026257412) (lf 12885450816) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559213) (lf 105564659515436) (lf 12953559213) (lf 12953559213)) (node (lf 1810635) (lf 6051171642093026263048) (lf 1810635) (lf 1810635))) (node (node (lf 10268778631) (lf 3473729) (lf 7674728336952530599984) (lf 10268778631)) (node (lf 24741897609229) (lf 918817891967811608) (lf 24741897609229) (lf 24741897609229)) (node (lf 8412670170696942895236) (lf 7896107282434980642868) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990887) (lf 6493893502061884063756) (lf 1990887) (lf 1990887))) (node (node (lf 1225023082331209736) (lf 3506557) (lf 1153055658985029712) (lf 1225023082331209736)) (node (lf 12953460911) (lf 94568469331996) (lf 12953460911) (lf 12953460911)) (node (lf 59928820162573) (lf 8265096218100487585864) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429788191944845590604) (lf 7674593210272011567118) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 963870386017198226) (lf 116553870237726) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 101717107859607) (lf 918833285130780702) (lf 101717107859607) (lf 101717107859607)) (node (lf 1744981) (lf 936833944576983060) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 8781388851895389683734) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 7158066364012550996100) (lf 3473693) (lf 8781397866791225835556) (lf 7158066364012550996100)) (node (lf 12282355879) (lf 13691543628) (lf 12282355879) (lf 12282355879)) (node (lf 4228243487) (lf 9298113870836938735660) (lf 4228243487) (lf 4228243487)) (node (lf 6241820701) (lf 101164197019656) (lf 6241820701) (lf 6241820701))) (node (node (lf 7453250302387237781643) (lf 3539277) (lf 9002947953457562779696) (lf 7453250302387237781643)) (node (lf 130303739125901) (lf 6715425574329711493144) (lf 130303739125901) (lf 130303739125901)) (node (lf 1035945575395639430) (lf 123157382692916) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564517) (lf 135249326424076) (lf 7852564517) (lf 7852564517))) (node (node (lf 46731190542357) (lf 954852741401444376) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339638579237) (lf 7379562406379015110684) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912724033677) (lf 123158993305676) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298226494919463764140) (lf 8781587005880947834894) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 84122774184073) (lf 94563235029036) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825655833) (lf 1008911876090232862) (lf 3825655833) (lf 3825655833)) (node (lf 9003002017000365523092) (lf 13288562758) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2072701) (lf 17181212708) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11074117765) (lf 3211559) (lf 9076626836764408348708) (lf 11074117765)) (node (lf 15637880999) (lf 1008922875703066708) (lf 15637880999) (lf 15637880999)) (node (lf 106115557171377) (lf 105564793733166) (lf 106115557171377) (lf 106115557171377)) (node (lf 6510338079) (lf 7305703361494888349704) (lf 6510338079) (lf 6510338079))) (node (node (lf 918820095354028164) (lf 3490145) (lf 9003056044246666379320) (lf 918820095354028164)) (node (lf 61026184060967) (lf 8265042148516679974936) (lf 61026184060967) (lf 61026184060967)) (node (lf 4899512329) (lf 8265096208204882935862) (lf 4899512329) (lf 4899512329)) (node (lf 7449927751) (lf 8707754992490189996044) (lf 7449927751) (lf 7449927751))) (node (node (lf 86321931657349) (lf 819744752848519196) (lf 86321931657349) (lf 86321931657349)) (node (lf 103916265447589) (lf 8265060165114212745244) (lf 103916265447589) (lf 103916265447589)) (node (lf 61029271330887) (lf 9298167937122211463254) (lf 61029271330887) (lf 61029271330887)) (node (lf 16577880243) (lf 134150351650836) (lf 16577880243) (lf 16577880243))) (node (node (lf 1286173) (lf 864790095440904244) (lf 1286173) (lf 1286173)) (node (lf 864792845495992472) (lf 117653516173342) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 999917328870719638) (lf 1098968479434702884) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17249001695) (lf 129754184122416) (lf 17249001695) (lf 17249001695)))) (node (node (node (lf 4765048839) (lf 3391797) (lf 7674638259462424887334) (lf 4765048839)) (node (lf 1044936280432230536) (lf 1135030262339436640) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1728707) (lf 9298167915131978907694) (lf 1728707) (lf 1728707)) (node (lf 140752589668560) (lf 1153029265873731592) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 95667109314694) (lf 3244399) (lf 9002947964452679057476) (lf 95667109314694)) (node (lf 131403384971431) (lf 138548666662936) (lf 131403384971431) (lf 131403384971431)) (node (lf 1044949476249747652) (lf 1008911876090347584) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1621353597059760200) (lf 114358739402766) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1237015) (lf 10469531676) (lf 1237015) (lf 1237015)) (node (lf 31339772796967) (lf 900814488306286622) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027423944) (lf 698140415144149006) (lf 14027423944) (lf 14027423944)) (node (lf 139104664330421) (lf 90170020102166) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 86441664369572064459407374) (lf 918834384642531382) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1466539) (lf 7379508371979579588652) (lf 1466539) (lf 1466539)) (node (lf 696393) (lf 891820488761327684) (lf 696393) (lf 696393)) (node (lf 3187075) (lf 129755526299716) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 3457297) (lf 135255768875116) (lf 1204357)) (node (lf 12148056197) (lf 1135014321366990912) (lf 12148056197) (lf 12148056197)) (node (lf 12685058205) (lf 109962706092076) (lf 12685058205) (lf 12685058205)) (node (lf 1826971) (lf 8707502788712033533960) (lf 1826971) (lf 1826971))) (node (node (lf 110511187370117) (lf 3178821) (lf 9002893910262034235440) (lf 110511187370117)) (node (lf 59926672416805) (lf 10200793112) (lf 59926672416805) (lf 59926672416805)) (node (lf 56630687948871) (lf 7822338320538517733428) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925315) (lf 8707529812508821061644) (lf 1925315) (lf 1925315))) (node (node (lf 3422740499) (lf 734172511369134104) (lf 1153055660864077932) (lf 3422740499)) (node (lf 3691421747) (lf 95667980976156) (lf 3691421747) (lf 3691421747)) (node (lf 100344827885064449117683724) (lf 9298122893429356281928) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13429788191944442740780) (lf 8560081961807954444302) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 1253401) (lf 123151745048606) (lf 1253401) (lf 1253401)) (node (lf 7010591510958326464662) (lf 12080021534) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7852433429) (lf 1071941933532561430) (lf 7852433429) (lf 7852433429)) (node (lf 7986913385) (lf 7674674279463350894614) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 2483101701) (lf 3408159) (lf 6789194542823244169252) (lf 2483101701)) (node (lf 15503646887) (lf 1135019264605519939) (lf 15503646887) (lf 15503646887)) (node (lf 12819292335) (lf 9298167914032467279916) (lf 12819292335) (lf 12819292335)) (node (lf 15101305045) (lf 127552476479496) (lf 15101305045) (lf 15101305045))) (node (node (lf 3020136461) (lf 3539279) (lf 9003074054247129382960) (lf 3020136461)) (node (lf 103915460010125) (lf 98966247473176) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729259987013) (lf 7527136373262611120182) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 7231916387398939181068) (lf 15638241477) (lf 15638241477))) (node (node (lf 83417800140907063963435012) (lf 1008913529116033048) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339638464533) (lf 8265006121918684200988) (lf 31339638464533) (lf 31339638464533)) (node (lf 130305886822541) (lf 1135023662652096590) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503516619794991923246) (lf 9003074035555431710734) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 84122707067016) (lf 1008900885470511148) (lf 84122707067016) (lf 84122707067016)) (node (lf 4362543129) (lf 109956397858846) (lf 4362543129) (lf 4362543129)) (node (lf 5839052823) (lf 16375513115) (lf 5839052823) (lf 5839052823)) (node (lf 114852565098911132447113276) (lf 108862791794726) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13221798021) (lf 3326247) (lf 8707745998485074772004) (lf 13221798021)) (node (lf 15637815461) (lf 14228676692) (lf 15637815461) (lf 15637815461)) (node (lf 9445602264933595545776) (lf 7896125293534955274286) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101321431) (lf 8781442887394336833544) (lf 15101321431) (lf 15101321431))) (node (node (lf 918828892453707908) (lf 3195235) (lf 9076897063737167347768) (lf 918828892453707908)) (node (lf 61026049777679) (lf 112160387203096) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729796874249) (lf 9298167919530025418806) (lf 57729796874249) (lf 57729796874249)) (node (lf 6912794663) (lf 81373390077966) (lf 6912794663) (lf 6912794663))) (node (node (lf 117108257235077) (lf 900809546141335580) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702591025317) (lf 1008892084881047580) (lf 134702591025317) (lf 134702591025317)) (node (lf 100949364644900102929465358) (lf 96767426125872) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389566579) (lf 8560027921910960783380) (lf 8389566579) (lf 8389566579))) (node (node (lf 10478164998020038606860) (lf 918833285130903604) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1007677) (lf 963886874261880862) (lf 1007677) (lf 1007677)) (node (lf 9076798001593970114710) (lf 936839992360697894) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577847487) (lf 107764488110136) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 13355786375) (lf 3424567) (lf 8707800042780114944038) (lf 13355786375)) (node (lf 3020251147) (lf 702645106767003672) (lf 3020251147) (lf 3020251147)) (node (lf 97926681079912863791333380) (lf 8264961099116549947444) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 827459) (lf 8781541966586139164680) (lf 827459) (lf 827459))) (node (node (lf 1006739465) (lf 3539315) (lf 9003074065242245660740) (lf 1006739465)) (node (lf 8781442908838841073806) (lf 864776894657314844) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1044949476249747592) (lf 116561118134336) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449976939) (lf 135249460641806) (lf 7449976939) (lf 7449976939))) (node (node (lf 47832447000599) (lf 94562496643102) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424767508519) (lf 11543085086) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728595) (lf 738675560569667598) (lf 1728595) (lf 1728595)) (node (lf 1135041812513849524) (lf 108861718052886) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 352291) (lf 12215148598) (lf 352291) (lf 352291)) (node (lf 1548349) (lf 7896017206044386557996) (lf 1548349) (lf 1548349)) (node (lf 794649) (lf 936857584546742342) (lf 794649) (lf 794649)) (node (lf 3293443) (lf 114362497499206) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204359) (lf 3293461) (lf 135256305746036) (lf 1204359)) (node (lf 8412526040113556504708) (lf 13422362691) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16980091037) (lf 8265060173910305767468) (lf 16980091037) (lf 16980091037)) (node (lf 999920077649821850) (lf 7305577260705321746440) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 1138699) (lf 3162439) (lf 8707755012281399296048) (lf 1138699)) (node (lf 90671650296583557193433100) (lf 774702704026288152) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 98531217821732469624815622) (lf 954862082686828596) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8929278100447367282850) (lf 96766418878476) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 14161191059) (lf 810737553325326360) (lf 14161191059) (lf 14161191059)) (node (lf 12282405043) (lf 810733700068573212) (lf 12282405043) (lf 12282405043)) (node (lf 114912724082885) (lf 963882476215320652) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127590605) (lf 7231952417295469838350) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 31337759301641) (lf 548894) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653869361651826838) (lf 954863182198259742) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 117112149942421) (lf 11812429872) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986815033) (lf 101166076067876) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 4630618117) (lf 3522847) (lf 8781442902787499622436) (lf 4630618117)) (node (lf 11879637157) (lf 123158389325902) (lf 11879637157) (lf 11879637157)) (node (lf 11806208975238779568176) (lf 98967723868206) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 14832804045) (lf 135249057988616) (lf 14832804045) (lf 14832804045))) (node (node (lf 95118293049483) (lf 3359067) (lf 7674728341350577111096) (lf 95118293049483)) (node (lf 6936768500368374268044) (lf 7379562404179991855128) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535120453641) (lf 900819986267308086) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676901) (lf 7674674273965792755724) (lf 15906676901) (lf 15906676901))) (node (node (lf 83418980840616371454885892) (lf 1134990677303123992) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 93089501971846011145191444) (lf 900805692616146972) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8707800064226900869260) (lf 1135030259721961550) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407344877742) (lf 91269397528596) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 101165338624136) (lf 810743601377476654) (lf 101165338624136) (lf 101165338624136)) (node (lf 101717107974297) (lf 1135017065582231582) (lf 101717107974297) (lf 101717107974297)) (node (lf 65426780905495) (lf 16509788278) (lf 65426780905495) (lf 65426780905495)) (node (lf 141304224653501) (lf 134151559610406) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1543577607) (lf 3457325) (lf 8560181053094384680996) (lf 1543577607)) (node (lf 12416589961) (lf 14362632278) (lf 12416589961) (lf 12416589961)) (node (lf 1153027620096901296) (lf 1008901980485697582) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6510338129) (lf 7231952413996934955016) (lf 6510338129) (lf 6510338129))) (node (node (lf 5301723143) (lf 3211625) (lf 8560181070686570725444) (lf 5301723143)) (node (lf 97318524510375) (lf 10201186328) (lf 97318524510375) (lf 97318524510375)) (node (lf 110514274869385) (lf 8265042170506912530496) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 6051207674188580175886) (lf 15638257831) (lf 15638257831))) (node (node (lf 117110136348821) (lf 918841536836894748) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702322458773) (lf 116558702215196) (lf 134702322458773) (lf 134702322458773)) (node (lf 53331750412365) (lf 10403020812) (lf 53331750412365) (lf 53331750412365)) (node (lf 7852564533) (lf 9002839851673342902292) (lf 7852564533) (lf 7852564533))) (node (node (lf 990878240020267148) (lf 963869287243235380) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 94905178124558540946620442) (lf 1008923970718318622) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 794711) (lf 891809493645049904) (lf 794711) (lf 794711)) (node (lf 140753462083774) (lf 129754720993336) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 11208417415) (lf 3391803) (lf 1153035864956862502) (lf 11208417415)) (node (lf 15772000427) (lf 702645109988229144) (lf 15772000427) (lf 15772000427)) (node (lf 125907840344261) (lf 864790089736650804) (lf 125907840344261) (lf 125907840344261)) (node (lf 942147) (lf 8781587002582412951560) (lf 942147) (lf 942147))) (node (node (lf 5435940873) (lf 3449251) (lf 9002947965552190685254) (lf 5435940873)) (node (lf 1450033) (lf 954848888546902044) (lf 1450033) (lf 1450033)) (node (lf 5302214667) (lf 123158187999296) (lf 5302214667) (lf 5302214667)) (node (lf 15906726059) (lf 6789140487533087719438) (lf 15906726059) (lf 15906726059))) (node (node (lf 84023517546404981246148614) (lf 107214597963806) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424633159703) (lf 954858784151683102) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839151123) (lf 882790748645785614) (lf 5839151123) (lf 5839151123)) (node (lf 2023543) (lf 135249997512726) (lf 2023543) (lf 2023543))) (node (node (lf 1400995) (lf 900825483422752832) (lf 1400995) (lf 1400995)) (node (lf 8389140541) (lf 7379517379178834346028) (lf 8389140541) (lf 8389140541)) (node (lf 1007709) (lf 1071971070926241872) (lf 1007709) (lf 1007709)) (node (lf 3449251) (lf 135253218738246) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 548869) (lf 3178761) (lf 17181573200) (lf 548869)) (node (lf 10773348927599370608674) (lf 1008911880586788928) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8389107757) (lf 864785691690139692) (lf 8389107757) (lf 8389107757)) (node (lf 104576584825608356753915930) (lf 7674476113383164837896) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 1677795333) (lf 3375425) (lf 9076626843361478115376) (lf 1677795333)) (node (lf 1417261) (lf 810731499300306968) (lf 1417261) (lf 1417261)) (node (lf 8412670172896167502018) (lf 7527172400960118521908) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876163) (lf 9003074032256896827400) (lf 1876163) (lf 1876163))) (node (node (lf 5436219401) (lf 3416479) (lf 8781713142954398154832) (lf 5436219401)) (node (lf 1369129474381430828) (lf 7822194192156302082076) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1679437) (lf 963880277192065096) (lf 1679437) (lf 1679437)) (node (lf 59930564993069) (lf 9002749776382260445198) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 118209782161559) (lf 10939383838) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104730989123407757334) (lf 819754091852234782) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16309215443) (lf 738675560972320788) (lf 16309215443) (lf 16309215443)) (node (lf 16577880279) (lf 7231862349700968775702) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1597579) (lf 3375389) (lf 7231871364596804927524) (lf 1597579)) (node (lf 10847144907794593103878) (lf 954875282128011340) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4362592287) (lf 1135001672419491884) (lf 4362592287) (lf 4362592287)) (node (lf 6510321693) (lf 90169080578056) (lf 6510321693) (lf 6510321693))) (node (node (lf 13624254603) (lf 3391821) (lf 8560226095687728234544) (lf 13624254603)) (node (lf 130304007577771) (lf 783709903281045528) (lf 130304007577771) (lf 130304007577771)) (node (lf 963880284776317062) (lf 116560312827956) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315693637) (lf 127552744914956) (lf 7315693637) (lf 7315693637))) (node (node (lf 1220629) (lf 900803493190197272) (lf 1220629) (lf 1220629)) (node (lf 16308920467) (lf 7084369465202851627036) (lf 16308920467) (lf 16308920467)) (node (lf 130305886871693) (lf 116561923440716) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135037413930598572) (lf 7674737325460087685134) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 3825410069) (lf 819749701120606252) (lf 3825410069) (lf 3825410069)) (node (lf 3825655861) (lf 918839882200645662) (lf 3825655861) (lf 3825655861)) (node (lf 990909030104334484) (lf 13154607172) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 860217) (lf 129753378816036) (lf 860217) (lf 860217)))) (node (node (node (lf 10000343173) (lf 3309861) (lf 8560118002699601379364) (lf 10000343173)) (node (lf 11879637129) (lf 138546787237955) (lf 11879637129) (lf 11879637129)) (node (lf 1441187618913452080) (lf 864786791201767470) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16980353181) (lf 7674593206973476683784) (lf 16980353181) (lf 16980353181))) (node (node (lf 112711552835717) (lf 3318163) (lf 9002947957855609290808) (lf 112711552835717)) (node (lf 8707709976289488437388) (lf 105563317338136) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729796874309) (lf 112162400469046) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 7674728317161321299980) (lf 7449944167) (lf 7449944167))) (node (node (lf 99516339626131) (lf 783715955829489692) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702591025331) (lf 918820091125661724) (lf 134702591025331) (lf 134702591025331)) (node (lf 44535523106831) (lf 9298167936022699835476) (lf 44535523106831) (lf 44535523106831)) (node (lf 16443662547) (lf 114359142055956) (lf 16443662547) (lf 16443662547))) (node (node (lf 1286299) (lf 1135002774548742190) (lf 1286299) (lf 1286299)) (node (lf 106115288703129) (lf 13690830878) (lf 106115288703129) (lf 106115288703129)) (node (lf 135804653068487) (lf 891802896575283236) (lf 135804653068487) (lf 135804653068487)) (node (lf 1153060608667254972) (lf 108863462883376) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 4764852231) (lf 3244337) (lf 1153055656032239652) (lf 4764852231)) (node (lf 1044936280432230564) (lf 15033720928) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1614019) (lf 9298113871936450363438) (lf 1614019) (lf 1614019)) (node (lf 123709958095056) (lf 8560172030501967134728) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 43433863667727) (lf 3244397) (lf 8560226106682844512324) (lf 43433863667727)) (node (lf 131403519221927) (lf 117657945423896) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912455598217) (lf 112163071557696) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781927) (lf 101164599672846) (lf 16577781927) (lf 16577781927))) (node (node (lf 7822230218758660702340) (lf 963859940924637212) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857884217955877012) (lf 9298167905236374257692) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510223437) (lf 1098963530625744908) (lf 6510223437) (lf 6510223437)) (node (lf 134706483601589) (lf 9003074038853966594068) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10551960965571011592206) (lf 1135006073083625524) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564851) (lf 8264925065921484406828) (lf 1564851) (lf 1564851)) (node (lf 6510256201) (lf 140749300785200) (lf 6510256201) (lf 6510256201)) (node (lf 141304224555201) (lf 108864805060676) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326217) (lf 135255500439656) (lf 77978150488493595035746308)) (node (lf 12148121765) (lf 13087801408) (lf 12148121765) (lf 12148121765)) (node (lf 12953559197) (lf 9298023798844391161900) (lf 12953559197) (lf 12953559197)) (node (lf 1810587) (lf 6493893499862860808200) (lf 1810587) (lf 1810587))) (node (node (lf 110511187370119) (lf 3506497) (lf 8560172052492199690288) (lf 110511187370119)) (node (lf 59926403964965) (lf 83568118448152) (lf 59926403964965) (lf 59926403964965)) (node (lf 8412670172895966150788) (lf 8265042163909842763828) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892547) (lf 6789041407241773760524) (lf 1892547) (lf 1892547))) (node (node (lf 1204243) (lf 3539325) (lf 9076897090125446414440) (lf 1204243)) (node (lf 12953460909) (lf 783712102304301084) (lf 12953460909) (lf 12953460909)) (node (lf 59928551661581) (lf 116561655005256) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429788191944845590572) (lf 7231916388498450808846) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7896026202252887867526) (lf 116561319460894) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802102669463) (lf 98961281417246) (lf 135802102669463) (lf 135802102669463)) (node (lf 5704933397) (lf 10067337238) (lf 5704933397) (lf 5704933397)) (node (lf 16577650871) (lf 9076536757075279380502) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1089541) (lf 3490077) (lf 9002758795676143108132) (lf 1089541)) (node (lf 11745419399) (lf 13690830915) (lf 11745419399) (lf 11745419399)) (node (lf 12953575607) (lf 8265105209906579554348) (lf 12953575607) (lf 12953575607)) (node (lf 8389369933) (lf 107761266884616) (lf 8389369933) (lf 8389369933))) (node (node (lf 1155085) (lf 3359055) (lf 9076734929752535203888) (lf 1155085)) (node (lf 97318390243469) (lf 7084360455804573614104) (lf 97318390243469) (lf 97318390243469)) (node (lf 1646665) (lf 9298167918430513791028) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 17181016076) (lf 6778560549) (lf 6778560549))) (node (node (lf 46732801155093) (lf 954846689523949592) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638579221) (lf 7527136358968959959068) (lf 31339638579221) (lf 31339638579221)) (node (lf 130306155323533) (lf 9298167931624653324364) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135037413527748780) (lf 9002947934765865107470) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 101715094462613) (lf 954857684640227372) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953542169) (lf 12885426206) (lf 35737953542169) (lf 35737953542169)) (node (lf 1098999269653250196) (lf 15570526312) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 14020088513050675347516) (lf 96768163708966) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 13221601413) (lf 3227943) (lf 1153022670682914852) (lf 13221601413)) (node (lf 15637733513) (lf 1008922877850550356) (lf 15637733513) (lf 15637733513)) (node (lf 141300197728441) (lf 9298023799943902789678) (lf 141300197728441) (lf 141300197728441)) (node (lf 6376054863) (lf 7674638242969750470664) (lf 6376054863) (lf 6376054863))) (node (node (lf 918828891447050372) (lf 3514795) (lf 9076843020541638803512) (lf 918828891447050372)) (node (lf 61026184060943) (lf 109961363914776) (lf 61026184060943) (lf 61026184060943)) (node (lf 57729259970569) (lf 116560447045686) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 8560226075896518934540) (lf 7449927719) (lf 7449927719))) (node (node (lf 99516339658901) (lf 878301993364799516) (lf 99516339658901) (lf 99516339658901)) (node (lf 103916265447573) (lf 112160655638556) (lf 103916265447573) (lf 103916265447573)) (node (lf 61028197523471) (lf 138552827412566) (lf 61028197523471) (lf 61028197523471)) (node (lf 16309182643) (lf 135249863294996) (lf 16309182643) (lf 16309182643))) (node (node (lf 10478020865789331144716) (lf 864790088998453300) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 516157) (lf 123151745400862) (lf 516157) (lf 516157)) (node (lf 1108007568553951382) (lf 792724804284579878) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249001663) (lf 134152230699056) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 9597689991) (lf 3424565) (lf 7674674288259443916838) (lf 9597689991)) (node (lf 1044936280432214152) (lf 16912769148) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1613893) (lf 138550143057966) (lf 1613893) (lf 1613893)) (node (lf 140752589652176) (lf 7674737322161552801800) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 11678113930) (lf 3285391) (lf 9076734940747651481668) (lf 11678113930)) (node (lf 131403384938639) (lf 774704900767727644) (lf 131403384938639) (lf 131403384938639)) (node (lf 936859236700815496) (lf 12885540928) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15638257865) (lf 127552879132686) (lf 15638257865) (lf 15638257865))) (node (node (lf 30238247673875) (lf 13087506460) (lf 30238247673875) (lf 30238247673875)) (node (lf 31339772796951) (lf 918828887084204062) (lf 31339772796951) (lf 31339772796951)) (node (lf 15034097868) (lf 9529679886) (lf 15034097868) (lf 15034097868)) (node (lf 134705544077493) (lf 91269531746326) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1335331) (lf 100060793167926) (lf 1335331) (lf 1335331)) (node (lf 1466523) (lf 7527082324569524437036) (lf 1466523) (lf 1466523)) (node (lf 696345) (lf 936856485035114564) (lf 696345) (lf 696345)) (node (lf 3195139) (lf 134153572876356) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335429) (lf 3522835) (lf 17181802604) (lf 1335429)) (node (lf 15369412773) (lf 918844280247222339) (lf 15369412773) (lf 15369412773)) (node (lf 16980091061) (lf 9298059827641410191404) (lf 16980091061) (lf 16980091061)) (node (lf 1728715) (lf 9002650693891923230728) (lf 1728715) (lf 1728715))) (node (node (lf 13490004101) (lf 3195205) (lf 9076680886557006659632) (lf 13490004101)) (node (lf 59926672416781) (lf 6641602569237720039448) (lf 59926672416781) (lf 59926672416781)) (node (lf 47834057990151) (lf 8265060178308352278580) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925283) (lf 8707538819708075819020) (lf 1925283) (lf 1925283))) (node (node (lf 82814444134824463330082835) (lf 89620398456856) (lf 1153056760912593012) (lf 82814444134824463330082835)) (node (lf 3691405331) (lf 7084360458003596869660) (lf 3691405331) (lf 3691405331)) (node (lf 100344827939109294114947084) (lf 123158724870216) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639757) (lf 8707655914397899292686) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13745439023113) (lf 123151745310750) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925158) (lf 1135006070465789982) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327135043605) (lf 1107970730551590934) (lf 64327135043605) (lf 64327135043605)) (node (lf 974965) (lf 9076734915458884042774) (lf 974965) (lf 974965)))) (node (node (node (lf 4630585349) (lf 3440927) (lf 7231916400593078714404) (lf 4630585349)) (node (lf 100617059360903) (lf 116553870327875) (lf 100617059360903) (lf 100617059360903)) (node (lf 1564855) (lf 138550008840236) (lf 1564855) (lf 1564855)) (node (lf 15101305037) (lf 129751499767816) (lf 15101305037) (lf 15101305037))) (node (node (lf 5167620109) (lf 3195219) (lf 9003083061446384140336) (lf 5167620109)) (node (lf 130304812884133) (lf 7084369463003828371480) (lf 130304812884133) (lf 130304812884133)) (node (lf 40136939708425) (lf 7822284278442500816950) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 7305703363693911605260) (lf 15638241445) (lf 15638241445))) (node (node (lf 83418980732527781374738436) (lf 10939990040) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 64325255864357) (lf 105563585773596) (lf 64325255864357) (lf 64325255864357)) (node (lf 130306960629901) (lf 1008923970718318670) (lf 130306960629901) (lf 130306960629901)) (node (lf 1648378493358686254) (lf 1153056754067488782) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 101165338640532) (lf 1008913530458210348) (lf 101165338640532) (lf 101165338640532)) (node (lf 11511056563710617616408) (lf 954873077803057182) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 7986667543) (lf 16375832692) (lf 7986667543) (lf 7986667543)) (node (lf 141304224719085) (lf 114360350015526) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 7231862348606289805445) (lf 3375405) (lf 9002893903664964468772) (lf 7231862348606289805445)) (node (lf 12416491657) (lf 1135023665269669972) (lf 12416491657) (lf 12416491657)) (node (lf 1153027620231151800) (lf 8265060175009817395246) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1843423) (lf 9002803816279254106120) (lf 1843423) (lf 1843423))) (node (node (lf 1171471) (lf 3309923) (lf 1153055657374416952) (lf 1171471)) (node (lf 91276186993368266130636814) (lf 954846689524039704) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7047028745) (lf 138550679928886) (lf 7047028745) (lf 7047028745)) (node (lf 16040927463) (lf 6051198666989325418510) (lf 16040927463) (lf 16040927463))) (node (node (lf 117110136316053) (lf 900827138327379996) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702591025301) (lf 10469621788) (lf 134702591025301) (lf 134702591025301)) (node (lf 100949364644900102929432590) (lf 10402988040) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7852679221) (lf 9002749779680795328532) (lf 7852679221) (lf 7852679221))) (node (node (lf 103914386137229) (lf 918841538447507508) (lf 103914386137229) (lf 103914386137229)) (node (lf 516147) (lf 1008922871206674462) (lf 516147) (lf 516147)) (node (lf 712789) (lf 1071947981182058534) (lf 712789) (lf 712789)) (node (lf 140753999085790) (lf 108863999754296) (lf 140753999085790) (lf 140753999085790)))) (node (node (node (lf 10134610055) (lf 3506487) (lf 8781587019075087368230) (lf 10134610055)) (node (lf 7181017131) (lf 6346382606463792283672) (lf 7181017131) (lf 7181017131)) (node (lf 97926681115941660810297348) (lf 100067638165556) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 827427) (lf 9002902895471056437256) (lf 827427) (lf 827427))) (node (node (lf 3288457229) (lf 3252619) (lf 8560226107782356140102) (lf 3288457229)) (node (lf 8781505959783715651726) (lf 900805692213149724) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1044949476249731208) (lf 9298113881832055013440) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449960491) (lf 17181032462) (lf 7449960491) (lf 7449960491))) (node (node (lf 47832446984211) (lf 95668450738206) (lf 47832446984211) (lf 47832446984211)) (node (lf 65424767508503) (lf 1135001672419213342) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839167571) (lf 747682759824424974) (lf 5839167571) (lf 5839167571)) (node (lf 1103514964915290292) (lf 114359276273686) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 417827) (lf 1135007172595253302) (lf 417827) (lf 417827)) (node (lf 4362575925) (lf 8264952087519248678956) (lf 4362575925) (lf 4362575925)) (node (lf 598041) (lf 1044943975603830854) (lf 598041) (lf 598041)) (node (lf 3318163) (lf 127556637229126) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3211543) (lf 17181868148) (lf 1335431)) (node (lf 1368103) (lf 13423370312) (lf 1368103) (lf 1368103)) (node (lf 9298023808193998979228) (lf 112161729380396) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1810525) (lf 7674512142180183867400) (lf 1810525) (lf 1810525))) (node (node (lf 1006739467) (lf 3211591) (lf 8781541988576371720240) (lf 1006739467)) (node (lf 90673421184014633310388236) (lf 7822194189957278826520) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 127008023060679) (lf 1008905279020580916) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876069) (lf 101164465455116) (lf 1876069) (lf 1876069))) (node (node (lf 12013723795) (lf 810731500307120152) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 7822230220953321111580) (lf 12148170899) (lf 12148170899)) (node (lf 130306155323595) (lf 13690847308) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127590573) (lf 7674674275065304383502) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1677910025) (lf 138549404860446) (lf 1677910025) (lf 1677910025)) (node (lf 9076653868811560468630) (lf 1008906378532012062) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134705007206597) (lf 11812167728) (lf 134705007206597) (lf 134705007206597)) (node (lf 974905) (lf 107763145932836) (lf 974905) (lf 974905)))) (node (node (node (lf 2483200005) (lf 3178789) (lf 9002803831672416895012) (lf 2483200005)) (node (lf 12416508069) (lf 1335374) (lf 12416508069) (lf 12416508069)) (node (lf 11806208975238779568176) (lf 7379517380278345973806) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16980353237) (lf 17180983304) (lf 16980353237) (lf 16980353237))) (node (node (lf 112710479093899) (lf 3391835) (lf 8707746009480191049784) (lf 112710479093899)) (node (lf 8707709976289488486564) (lf 7527136356769936703512) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7047028807) (lf 8265042165009354391606) (lf 7047028807) (lf 7047028807)) (node (lf 16443547845) (lf 8707691942095406694412) (lf 16443547845) (lf 16443547845))) (node (node (lf 83418980840616371656237060) (lf 1135014318682636312) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 93091568025198314593337380) (lf 7822320292945868685340) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8707854109071898132620) (lf 16912449614) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1990771) (lf 96766955749396) (lf 1990771) (lf 1990771))) (node (node (lf 1269787) (lf 864786796906020910) (lf 1269787) (lf 1269787)) (node (lf 12953526455) (lf 112155421147166) (lf 12953526455) (lf 12953526455)) (node (lf 103367511432038389123694614) (lf 2097307) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104664527037) (lf 135251071254566) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 2617319431) (lf 3506477) (lf 8707755005684329529380) (lf 2617319431)) (node (lf 15637881009) (lf 14362001475) (lf 15637881009) (lf 15637881009)) (node (lf 565315) (lf 11677581358) (lf 565315) (lf 565315)) (node (lf 1585320401457348688) (lf 7305739390291907379208) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 3154370575) (lf 3309929) (lf 8707755023276515573828) (lf 3154370575)) (node (lf 97318524510351) (lf 7896161310237346398232) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107132035271) (lf 109964048269376) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577847527) (lf 7674521152677973508110) (lf 16577847527) (lf 16577847527))) (node (node (lf 117110136283269) (lf 89620667285532) (lf 117110136283269) (lf 117110136283269)) (node (lf 6936804533563976614036) (lf 9298113862040845713436) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5436465229) (lf 738675560435449868) (lf 5436465229) (lf 5436465229)) (node (lf 7852433461) (lf 7305793440084505690132) (lf 7852433461) (lf 7852433461))) (node (node (lf 990895282651873428) (lf 1008905283517022260) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564861) (lf 14362001438) (lf 1564861) (lf 1564861)) (node (lf 6510272537) (lf 936845489918836784) (lf 6510272537) (lf 6510272537)) (node (lf 135255903944894) (lf 130854232637496) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 13355901063) (lf 3473723) (lf 7231952435987167510576) (lf 13355901063)) (node (lf 11745452171) (lf 8264843990133075312664) (lf 11745452171) (lf 11745452171)) (node (lf 112713432342661) (lf 7822284277342989189172) (lf 112713432342661) (lf 112713432342661)) (node (lf 106994141370981130044981282) (lf 9002947931467330224136) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5436219407) (lf 3187075) (lf 9076734941847163109446) (lf 5436219407)) (node (lf 35737416622125) (lf 1008892084880654364) (lf 35737416622125) (lf 35737416622125)) (node (lf 15772262603) (lf 9298167925027583557696) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 7231862345302922264590) (lf 16040943819) (lf 16040943819))) (node (node (lf 100615582834835) (lf 105564055535646) (lf 100615582834835) (lf 100615582834835)) (node (lf 93694038668630720082395158) (lf 963865983540641822) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102158438002440724053245970) (lf 891797947900542990) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986896951) (lf 17181098006) (lf 7986896951) (lf 7986896951))) (node (node (lf 1466531) (lf 918839888039215168) (lf 1466531) (lf 1466531)) (node (lf 4094074925) (lf 7822239236948668891180) (lf 4094074925) (lf 4094074925)) (node (lf 761883) (lf 5239505895649074839560) (lf 761883) (lf 761883)) (node (lf 3482023) (lf 17181491270) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 286727) (lf 3211529) (lf 129757942218856) (lf 286727)) (node (lf 10773348923200854310916) (lf 1008913531800387648) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8389107741) (lf 7822284272944942678060) (lf 8389107741) (lf 8389107741)) (node (lf 1827037) (lf 9076428662987640897544) (lf 1827037) (lf 1827037))) (node (node (lf 4899151881) (lf 3408193) (lf 1153022671488221232) (lf 4899151881)) (node (lf 26941055131685) (lf 864774695634059288) (lf 26941055131685) (lf 26941055131685)) (node (lf 7822338331541218279556) (lf 900818886755680308) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876131) (lf 1153051256106614792) (lf 1876131) (lf 1876131))) (node (node (lf 1225023082331226124) (lf 3441021) (lf 9003074071839315427408) (lf 1225023082331226124)) (node (lf 11879702701) (lf 7895981168451274506268) (lf 11879702701) (lf 11879702701)) (node (lf 59928820162629) (lf 13422411848) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792429613) (lf 9076536752677232869390) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 819738705199775878) (lf 13086867486) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 135802102669491) (lf 864790088797028382) (lf 135802102669491) (lf 135802102669491)) (node (lf 14430134419) (lf 792718756500865044) (lf 14430134419) (lf 14430134419)) (node (lf 16577880247) (lf 7305649325995941199894) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1335443) (lf 3391773) (lf 7305658340891777351716) (lf 1335443)) (node (lf 10847144912192639614982) (lf 954875276826345539) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4228309039) (lf 8265096202707324796972) (lf 4228309039) (lf 4228309039)) (node (lf 6241820749) (lf 91268592222216) (lf 6241820749) (lf 6241820749))) (node (node (lf 11476787339) (lf 3457357) (lf 8707800048277673082928) (lf 11476787339)) (node (lf 95119232770189) (lf 8264925054926368129048) (lf 95119232770189) (lf 95119232770189)) (node (lf 1035937878814244998) (lf 9298113875234985246772) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315693605) (lf 129751768203276) (lf 7315693605) (lf 7315693605))) (node (node (lf 29139004465171) (lf 918823944382414872) (lf 29139004465171) (lf 29139004465171)) (node (lf 8929043885775664726162) (lf 8264961085922410414108) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510062301381) (lf 8265105227498765598796) (lf 121510062301381) (lf 121510062301381)) (node (lf 1067481769849749676) (lf 8560226076996030562318) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 3825410057) (lf 864785697394393132) (lf 3825410057) (lf 3825410057)) (node (lf 35737953558553) (lf 105558351282206) (lf 35737953558553) (lf 35737953558553)) (node (lf 1098999269653364884) (lf 13154345028) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1024123) (lf 134151425392676) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13221568645) (lf 3326245) (lf 8707691955289546227748) (lf 13221568645)) (node (lf 15637815463) (lf 963886874261880899) (lf 15637815463) (lf 15637815463)) (node (lf 141300197744825) (lf 7822284274044454305838) (lf 141300197744825) (lf 141300197744825)) (node (lf 1826911) (lf 8707610875103090622472) (lf 1826911) (lf 1826911))) (node (node (lf 112711552966797) (lf 3375457) (lf 9076734934150581715000) (lf 112711552966797)) (node (lf 1433647) (lf 900803493592891416) (lf 1433647) (lf 1433647)) (node (lf 44535120437257) (lf 1008906378532208694) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274567) (lf 8560172032700990390284) (lf 7047274567) (lf 7047274567))) (node (node (lf 117108525670547) (lf 810737553593761820) (lf 117108525670547) (lf 117108525670547)) (node (lf 99517816152213) (lf 7822338307344378200092) (lf 99517816152213) (lf 99517816152213)) (node (lf 61028331806735) (lf 138552693194836) (lf 61028331806735) (lf 61028331806735)) (node (lf 16443662515) (lf 127553281785876) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269907) (lf 819754099167117364) (lf 1269907) (lf 1269907)) (node (lf 12416622745) (lf 1135019264605519902) (lf 12416622745) (lf 12416622745)) (node (lf 135804116066455) (lf 1044925283906158628) (lf 135804116066455) (lf 135804116066455)) (node (lf 1139544861982818492) (lf 114361021104176) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 2617434119) (lf 3195187) (lf 7231916401692590342182) (lf 2617434119)) (node (lf 1044931881714614408) (lf 15033172035) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1630403) (lf 117659421818926) (lf 1630403) (lf 1630403)) (node (lf 140752589668572) (lf 8781532959386884407304) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 95667109314694) (lf 3342701) (lf 8707800059272789360708) (lf 95667109314694)) (node (lf 131403519221903) (lf 123155503644696) (lf 131403519221903) (lf 131403519221903)) (node (lf 128106595131529) (lf 9298077853035035983936) (lf 128106595131529) (lf 128106595131529)) (node (lf 15503777959) (lf 107761669537806) (lf 15503777959) (lf 15503777959))) (node (node (lf 7822230220957683957892) (lf 963877533110681628) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424645268) (lf 138548935098396) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510223433) (lf 140747891376140) (lf 6510223433) (lf 6510223433)) (node (lf 139104664461525) (lf 9076897043945958047764) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10551960982613777399830) (lf 1135006070465912884) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564843) (lf 95669054717996) (lf 1564843) (lf 1564843)) (node (lf 794709) (lf 936849887965347896) (lf 794709) (lf 794709)) (node (lf 141304157438144) (lf 114362363281476) (lf 141304157438144) (lf 141304157438144))))) (node (node (node (node (lf 1106053) (lf 3457291) (lf 17181769832) (lf 1106053)) (node (lf 11611185285) (lf 1135012670153392192) (lf 11611185285) (lf 11611185285)) (node (lf 16980123837) (lf 900814488709169196) (lf 16980123837) (lf 16980123837)) (node (lf 1827027) (lf 6789041405042750504968) (lf 1827027) (lf 1827027))) (node (node (lf 13490004103) (lf 3522881) (lf 8707746005082144538672) (lf 13490004103)) (node (lf 33538393350181) (lf 954846689523646488) (lf 33538393350181) (lf 33538393350181)) (node (lf 1630279) (lf 109963242962996) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 7674485122781442850828) (lf 1892515) (lf 1892515))) (node (node (lf 1543675923) (lf 3383707) (lf 1153055660595642472) (lf 1543675923)) (node (lf 105564995961004) (lf 7822203199355556839452) (lf 105564995961004) (lf 105564995961004)) (node (lf 100344827939109294114947140) (lf 9298113886230101524552) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429720636300764741676) (lf 7305703364793423233038) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 963870386017198214) (lf 117653516083230) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 135801968418967) (lf 954862082686615582) (lf 135801968418967) (lf 135801968418967)) (node (lf 7852433477) (lf 747682760361295894) (lf 7852433477) (lf 7852433477)) (node (lf 135805189939383) (lf 1153011674626949142) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 872488965) (lf 3522845) (lf 9076545771971115532324) (lf 872488965)) (node (lf 15503581351) (lf 13691805772) (lf 15503581351) (lf 15503581351)) (node (lf 12953575599) (lf 117659287601196) (lf 12953575599) (lf 12953575599)) (node (lf 6241755165) (lf 108860778528776) (lf 6241755165) (lf 6241755165))) (node (node (lf 5167489035) (lf 3408207) (lf 1153035865627951152) (lf 5167489035)) (node (lf 103915728511117) (lf 7379508360984463310872) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535120453701) (lf 138550545711156) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906709733) (lf 7305649320498383061004) (lf 15906709733) (lf 15906709733))) (node (node (lf 29139004465157) (lf 963853888912908312) (lf 29139004465157) (lf 29139004465157)) (node (lf 29140480991253) (lf 864776895597117468) (lf 29140480991253) (lf 29140480991253)) (node (lf 130306960629957) (lf 138552156323916) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 1153035863346249742) (lf 1957999) (lf 1957999))) (node (node (lf 101715094462601) (lf 963864889196724268) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362543157) (lf 1135012667535654942) (lf 4362543157) (lf 4362543157)) (node (lf 1761367) (lf 15570264168) (lf 1761367) (lf 1761367)) (node (lf 14020088513050675216444) (lf 101166210285606) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 11074183301) (lf 3260711) (lf 7305793448880598712356) (lf 11074183301)) (node (lf 12416589989) (lf 14228414548) (lf 12416589989) (lf 12416589989)) (node (lf 141300197695665) (lf 900815588220796974) (lf 141300197695665) (lf 141300197695665)) (node (lf 6376054815) (lf 8560081958509419560968) (lf 6376054815) (lf 6376054815))) (node (node (lf 918828892453707914) (lf 3539297) (lf 9003074058645175894072) (lf 918828892453707914)) (node (lf 25841409253391) (lf 9298059816646293913624) (lf 25841409253391) (lf 25841409253391)) (node (lf 7047094345) (lf 117659958689846) (lf 7047094345) (lf 7047094345)) (node (lf 7986798663) (lf 1153049057351761932) (lf 7986798663) (lf 7986798663))) (node (node (lf 117108525703317) (lf 864780749122306076) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702859493557) (lf 9298077833243826683932) (lf 134702859493557) (lf 134702859493557)) (node (lf 100949364644900102929465414) (lf 138553498501216) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1108019665060905138) (lf 17181081620) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 10478164980977407000588) (lf 900818892459933748) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 499763) (lf 639006) (lf 499763) (lf 499763)) (node (lf 1108003719927611542) (lf 882796796832153638) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17248936159) (lf 135251742343216) (lf 17248936159) (lf 17248936159)))) (node (node (node (lf 10134560903) (lf 3359031) (lf 7674728331454972461094) (lf 10134560903)) (node (lf 1400875) (lf 16912449603) (lf 1400875) (lf 1400875)) (node (lf 46734412161093) (lf 7084369478396991160372) (lf 46734412161093) (lf 46734412161093)) (node (lf 843877) (lf 8560181037701221892104) (lf 843877) (lf 843877))) (node (node (lf 11678113926) (lf 3342703) (lf 1153035866970128452) (lf 11678113926)) (node (lf 7010555477762724118670) (lf 810733698323562524) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8560226109437932765320) (lf 1135012667535769664) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241481) (lf 129751902421006) (lf 15638241481) (lf 15638241481))) (node (node (lf 30238650343447) (lf 1135014318951071772) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638441930791) (lf 954857684640038942) (lf 34638441930791) (lf 34638441930791)) (node (lf 15034097864) (lf 10403037198) (lf 15034097864) (lf 15034097864)) (node (lf 1135041812513980628) (lf 96767089967126) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 303139) (lf 954863182198366262) (lf 303139) (lf 303139)) (node (lf 1400987) (lf 810742496161595436) (lf 1400987) (lf 1400987)) (node (lf 794697) (lf 1044942876092203076) (lf 794697) (lf 794697)) (node (lf 3219847) (lf 135253084520516) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 3195157) (lf 135255903092846) (lf 1597573)) (node (lf 99517413499013) (lf 954873077803057219) (lf 99517413499013) (lf 99517413499013)) (node (lf 12684992669) (lf 918828887218683948) (lf 12684992669) (lf 12684992669)) (node (lf 1728667) (lf 81372987424776) (lf 1728667) (lf 1728667))) (node (node (lf 13490135177) (lf 3293509) (lf 1153029268558086192) (lf 13490135177)) (node (lf 59927477723173) (lf 7084324427007554584600) (lf 59927477723173) (lf 59927477723173)) (node (lf 98530627489893313900199942) (lf 112162266251316) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990851) (lf 90169349013516) (lf 1990851) (lf 1990851))) (node (node (lf 10134659219) (lf 83567380250648) (lf 10134659219) (lf 10134659219)) (node (lf 7717969971) (lf 7379508363183486566428) (lf 7717969971) (lf 7717969971)) (node (lf 100344827939107644646129676) (lf 138551887888456) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127639725) (lf 9002803819577788989454) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 31337759301653) (lf 123158389325854) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653869361651925142) (lf 918834384642424862) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726246480931749908) (lf 11007123492) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986913337) (lf 91270471270436) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 1409392645) (lf 3473695) (lf 7305703376888051138596) (lf 1409392645)) (node (lf 127005875364007) (lf 116561319460942) (lf 127005875364007) (lf 127005875364007)) (node (lf 1564847) (lf 7822230230848925761582) (lf 1564847) (lf 1564847)) (node (lf 16980386013) (lf 130851011411976) (lf 16980386013) (lf 16980386013))) (node (node (lf 5167751181) (lf 3424597) (lf 1153055656837546032) (lf 5167751181)) (node (lf 130303739076749) (lf 8264961083723387158552) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436416071) (lf 8265006136212335362102) (lf 5436416071) (lf 5436416071)) (node (lf 16443613413) (lf 7674638245168773726220) (lf 16443613413) (lf 16443613413))) (node (node (lf 83418980840616371656237074) (lf 13087473688) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 64325255864341) (lf 9298023790048298139676) (lf 64325255864341) (lf 64325255864341)) (node (lf 8707854109071898132676) (lf 14362001486) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943791) (lf 82473304375316) (lf 16040943791) (lf 16040943791))) (node (node (lf 828746454143238280) (lf 11544059948) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288719541) (lf 1008916274136809502) (lf 106115288719541) (lf 106115288719541)) (node (lf 47834326425623) (lf 16509747227) (lf 47834326425623) (lf 47834326425623)) (node (lf 141304224719069) (lf 127554489745446) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1105927) (lf 3391789) (lf 9076680879959936892964) (lf 1105927)) (node (lf 15637880997) (lf 1135023662652096579) (lf 15637880997) (lf 15637880997)) (node (lf 1153027620231151792) (lf 112161863598126) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1827031) (lf 9076590792574226530312) (lf 1827031) (lf 1827031))) (node (node (lf 3154239499) (lf 3342691) (lf 1153056756886061112) (lf 3154239499)) (node (lf 91277957943850287122169870) (lf 963853888912998424) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912455614661) (lf 900825483825446976) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577798375) (lf 7674512145478718750734) (lf 16577798375) (lf 16577798375))) (node (node (lf 99516339626117) (lf 918823944650850332) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702859460773) (lf 1134992876326469660) (lf 134702859460773) (lf 134702859460773)) (node (lf 100949364644899552838074382) (lf 140747891343368) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389566549) (lf 9002758786880050085908) (lf 8389566549) (lf 8389566549))) (node (node (lf 121506572181645) (lf 954862087988478004) (lf 121506572181645) (lf 121506572181645)) (node (lf 516139) (lf 14227767326) (lf 516139) (lf 516139)) (node (lf 5839167513) (lf 828759098861748272) (lf 5839167513) (lf 5839167513)) (node (lf 140753999085758) (lf 114361557975096) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 11208351879) (lf 3277113) (lf 9002947947960004640806) (lf 11208351879)) (node (lf 11745468587) (lf 7084252369413516525592) (lf 11745468587) (lf 11745468587)) (node (lf 97926681115943859833552900) (lf 7379562419573154644020) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876647) (lf 8560226073697495678984) (lf 876647) (lf 876647))) (node (node (lf 5435940877) (lf 3277175) (lf 8707800060372300988486) (lf 5435940877)) (node (lf 8781505959783715618958) (lf 918820090991067164) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1663051) (lf 8265105220901695832128) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 6125057700878335901710) (lf 16040960235) (lf 16040960235))) (node (node (lf 47832447049751) (lf 98966985670686) (lf 47832447049751) (lf 47832447049751)) (node (lf 30239992635415) (lf 819750793317302302) (lf 30239992635415) (lf 30239992635415)) (node (lf 5704933395) (lf 792718756098211854) (lf 5704933395) (lf 5704933395)) (node (lf 9298262528114529304756) (lf 127553416003606) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1351843) (lf 1135007169977540662) (lf 1351843) (lf 1351843)) (node (lf 4362575917) (lf 98967589650476) (lf 4362575917) (lf 4362575917)) (node (lf 778333) (lf 1071965573368102982) (lf 778333) (lf 778333)) (node (lf 3350935) (lf 129755660517446) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3277079) (lf 17181884534) (lf 1597575)) (node (lf 56628540137479) (lf 1135017068199903304) (lf 56628540137479) (lf 56628540137479)) (node (lf 1564735) (lf 954857684640317484) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 9002677715489687502856) (lf 6510321749) (lf 6510321749))) (node (node (lf 80396297311661228071944203) (lf 3293511) (lf 9002902917461288992816) (lf 80396297311661228071944203)) (node (lf 90673421238059478307651596) (lf 8264916047727113371672) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 118210990497927) (lf 12080234548) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315726437) (lf 107761535320076) (lf 7315726437) (lf 7315726437))) (node (node (lf 14161207443) (lf 819738699561877528) (lf 14161207443) (lf 14161207443)) (node (lf 16308936883) (lf 8264952078723155656732) (lf 16308936883) (lf 16308936883)) (node (lf 114912724082829) (lf 1135019264605536332) (lf 114912724082829) (lf 114912724082829)) (node (lf 130307497500845) (lf 1153022669206519822) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3825410071) (lf 138551552344094) (lf 3825410071) (lf 3825410071)) (node (lf 1515577) (lf 12214255646) (lf 1515577) (lf 1515577)) (node (lf 121510330671253) (lf 12349300792) (lf 121510330671253) (lf 121510330671253)) (node (lf 958569) (lf 108862657576996) (lf 958569) (lf 958569)))) (node (node (node (lf 4630683653) (lf 3195173) (lf 9076590807967389319204) (lf 4630683653)) (node (lf 11208532105) (lf 639043) (lf 11208532105) (lf 11208532105)) (node (lf 1441187619047702584) (lf 819750794927980590) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 14832803997) (lf 7305649318299359805448) (lf 14832803997) (lf 14832803997))) (node (node (lf 112711552835723) (lf 3473755) (lf 7674737348549831868472) (lf 112711552835723)) (node (lf 8707655931444491223180) (lf 864774696573861912) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 4899528713) (lf 109963377180726) (lf 4899528713) (lf 4899528713)) (node (lf 16443547813) (lf 9002839847275296391180) (lf 16443547813) (lf 16443547813))) (node (node (lf 86321931657363) (lf 89620666892316) (lf 86321931657363) (lf 86321931657363)) (node (lf 93091568025198314593337364) (lf 8265042150715703230492) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8707854107422429315212) (lf 8265105231896812109908) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986913395) (lf 101165002326036) (lf 7986913395) (lf 7986913395))) (node (node (lf 237595) (lf 95668451000366) (lf 237595) (lf 237595)) (node (lf 106115288719513) (lf 954875276826345502) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804116164807) (lf 2097275) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153060609204256988) (lf 17181229094) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 4764803079) (lf 3359023) (lf 9076689887159191650340) (lf 4764803079)) (node (lf 15637815433) (lf 1135024762163740739) (lf 15637815433) (lf 15637815433)) (node (lf 581699) (lf 1135002771931119662) (lf 581699) (lf 581699)) (node (lf 141302345490641) (lf 7674674271766769500168) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 5301854223) (lf 3342697) (lf 8781541999571487998020) (lf 5301854223)) (node (lf 131403519221931) (lf 8265096191712208519192) (lf 131403519221931) (lf 131403519221931)) (node (lf 114912455614601) (lf 9298059838636526469184) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911047) (lf 90169483231246) (lf 16040911047) (lf 16040911047))) (node (node (lf 6641530511650192507012) (lf 85767142006812) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857885867424759972) (lf 8265105201110486532124) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5436465225) (lf 792710508485935116) (lf 5436465225) (lf 5436465225)) (node (lf 68727329169461) (lf 7674728321559367811092) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 990895282651873420) (lf 1008913530995081268) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548467) (lf 15033171998) (lf 1548467) (lf 1548467)) (node (lf 712777) (lf 1071953478740197424) (lf 712777) (lf 712777)) (node (lf 17249050849) (lf 134152767569976) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13356032135) (lf 3506491) (lf 7305739412282139934768) (lf 13356032135)) (node (lf 15772016811) (lf 85772107743256) (lf 15772016811) (lf 15772016811)) (node (lf 117111478853765) (lf 8265006135112823734324) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892581) (lf 9076734907762302648328) (lf 1892581) (lf 1892581))) (node (node (lf 3288440841) (lf 3219847) (lf 1153035867104346182) (lf 3288440841)) (node (lf 3288719405) (lf 10469228572) (lf 3288719405) (lf 3288719405)) (node (lf 13758980235) (lf 138551351017536) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 7305649321597894688782) (lf 16040943787) (lf 16040943787))) (node (node (lf 118207768879251) (lf 112161125400606) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104730989123407855654) (lf 1008901980485435422) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430150867) (lf 936833944174329870) (lf 14430150867) (lf 14430150867)) (node (lf 7986798647) (lf 6125057705276382412822) (lf 7986798647) (lf 7986798647))) (node (node (lf 1351717) (lf 918839882200670272) (lf 1351717) (lf 1351717)) (node (lf 4094074909) (lf 8264961094718503436332) (lf 4094074909) (lf 4094074909)) (node (lf 778315) (lf 76974940848136) (lf 778315) (lf 778315)) (node (lf 3514795) (lf 127557308317776) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p32977 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47ce21191f2a40b1d9c3b0869aa407101438487b0a403197422088cb119a22328ffc4310caa1f8c3ec86dd081e18dc3e286f702d1146632a91fe8a27144c2fc8518a3ff1f8c8fec4310fb547ae0df859303a1116e32087c482d31f0c3e287430d6e1a6a0b1c163002605a222cc45b07ba11628bbc051090d1fb600687ef0fd942c637e8502a10b029428f80cc895701f42555083861245da411c8fb104512ae23385c70dc612aa7e2d0830f3a42c27dbc7a50f3242127d6c4370fb93dbe359848481df016c02e805f00b2015c07f80ef1dd23dcc7e28fb305c6091c7fa8f6f0dca3fec3cd82431fa93dbe1238ff503f2090c11c8fd507221e6c7fd4f6d8d46081a077c0ff00b6017402c80571f5a3b647b68f6f05c603ba7d6c0ff0202017402c80571f5a3f1c7758fb505c6091c8d382431ffe0e447eb879b20053eb607f805d00b2015c7d68fb7048647f4077824723d63bb28fec24305c647f48f5c7a51dc93eb62338fad0dce47aa8fec2e3048e3bb240dc4350fad1fd63fa881a8b3b16642ce861aa3f71b8c3a1838d0f2147e619183f0a3ef18ec29e51f586360e528f9c3fb088147c6142830ea3df045c0c6487791da21da7dbc05723b23edc23391f109561b8c8f751f180ae47647db85c723df1e647de51ed89ae47428f5d1d909563f242e387991f9d47a623281f700a600aa8f3c57f0c35479626c91d6a3c71ae4297848c902f23fc40b48e991b223f44744d819b02186a8f0d1dd11b5477e36080530911225e4628896a3bb23fc41f51db8e861e428ecc4dd23af1b648e851d582320fc2423c04f06b605923fbc7f7108d02ae0e480aa85b70b8416d83f0a3a702a407444a588ce12928e8c467094d471623391c4a39f46446bb51cd841e00aa400c83b0cba200446751b78c9619446104831a36e20c28e5c55123931ff441b51c784721b8437287dca38b1b9c25351c383f208e28e0c11d030d46fe08b8186a37b15a433251258c7244928ddc277060e0bd28dcc41703b946de48788c6a36b05640a3802aa367050c0a9802aa36309dc17a41dd8c7e07728d7c63b0b4946b637191ab88ce12aa8d4c4670dce12aa8d3c1f90dce08e28d2cd2b0fc633928cdc1c52335468e69587df1a5d22b648788ac903323b440c48e591ea23928d0c7430edd467e6a787211861467647f88949163209c46447fd8ffa22c242bc90510ad22e689b88c88ff71fec45c518f838a463a8cdc40d03bd001e18584528003002400380010d5a11cc1049199912e2314422519788164562893c643224d465643688fb1051463e322918ea327225447f88daa3230724074518f8836077a8c6c75908021eba8bac30b22e9462e13b82f0a3131b5c378518784ee1c7c10882bca30b1ac43b8868b0de1460e3cf87a31fb146067ef87a5201545fe15d83f103fe0c4419e517d8ffe242a8bdc0ad0e0645628bcd13722dd45de2058450a2df0ffc8b75175879211428b9c3c5225545c60fd81fd07e1456613b82c0a28f212447e88929adb0c0c60948d189fe186a416c4190e421f1a3fcc8d10ad218d43ef87e31ada451c66e87f922b220b28a5c7a7229545be3d386310eb21eba8afc421229d45661d783f91a2e32fc3d386310eb210848af486ba2ae10fa416c569105a21ac6474c158ffa204c083482d87f206fc68b8cbf182618c421083a9060602cc416843c9533221c413c905104d240e8ab843c8ff333748a387f9168121ae2088277060e0834401852d0579200e106841105751fe6893880310d61fe4209844502b617b4686486b87f60fdc60a480395322b34893916f088a104c3fccd17197e304c64787a708420ea418983030eb2456421e8885110e200c3fc887910d6240c19e87af051a17f41ed516fa24e04940a68d17197e304c647842107520c4c1818759087a0cfc8b6c88722d72414435516988d211ac30d516786260cfa8b2c34122b9451e66e8d071a2e0fec5dc81c1084a194406f81e91062200c442843f08820ebc1818c8f1826451c8b04a9996860fcc1fb8a98a28f1e743d287a31b7236b48a38db4a2c704943a885a6a2c30c6c8ae4b4387f60fe45a1515f887e455c3d7515d84ee10441f8515b837e18c40e851598f4e0ebc3ac843d0f5a455e89b8886a2ab104c0a68444a2a7104410682c2a2a3077c0ed841302c930f62118421187935b666e8d0718a2345c180842301c20fec2208885100620c46b6514f86260e026b6cd0701da2ee46b6865103d145361e081b8a29718c43d7514982aa06ea8a3c78b228b1ac437851438d7a122a8a0c83d227f23f442448d18ad2234420f8d071772070406f865103d220c440188850fbe10dc68b8c5107f60c0422048d18fc63372076c0ed003203ba447c801111d1fae3f588d10cf944f60458beb830206e254cd1271532100460a486391e2218a54cd127088a2a640a68bea90bf243c42f513b822e00aa89cc57f0b4d44de4828902a26b01b40745133910a44c648788309073233441c512f815a0b02896c3c322571024228512988220af2893c1c5018e449620b81dea247108c1fc81bf05fa1104059882d911a074c3ffc7ff105944860df80b303a620460838827120a204288fc6490cb907760e2814f03b911160e281dc888711141e68442a23b06fc31283f903a1446e0e0864b084a079a88cc0970375445e38083ef0c35) (ReplayFast.packedGroup 6 0x1b7c8e853298dee1c8a298c6b90a6145862199160a64f233443f524386520592429c88310a511ce01d80b708e51cc60f886c70596490411286710e6149060f882cb248523e692086ea904323e44105325a56a1baa396c6430e594c8e3da8770a6431a7c37552ab88ba1a8495552ed953210ea8d4c45f25d9167e03f91a88b37167c2cd531f83e20b4c112447588ba11d2113c1f1044d4bae0f886c925d54c7635086eaa58310541f8439183e24bfc16992c0847301ec0fc839104714b3e35b92cea63719c437553198062068c04452b383e24aca98bc6c925894c5635093138d8a1baa424c8fd10924a6a96fc7430d7a4b7a988c7b50e45237e46f880ca61f225404452e58b8a4b92986c6d9095a4742985c46700fa171c25453098c76169a47ac6d9094f119c03984a691c723fc47148eb91ea23aa983c2950d4a14349745305804203c243cc6550cd1207e487887907b5202640f88ed10114b5e36c92d6a58b07c496248ef818e0582398c853110623bc398530386d2062a97bc5b325ed4c0635792daa5ff1b2c2a68498a5fb1a4439d52f788be1b4c97b92fb86e24b1a2d6c4670db2138425345a98b5218242d6525380d6494a97cc40b0575122e232848aa5ef4ae424d52f58c7e076a979c6810e754bc630a86110b914bbe1f082eea5db16cc24d46758cea19bc975c371044d14c6232804d0a61494e36792b903e2494a974c6f30e1d4b9e346868f00554a9e22f837b254e4b1c95cd2b9113d14c629984888a4714c4291861aa5af1acc96b52e58b7e186a971c6570fb54b863a383f091f3220c47c48d391fe234c33e52df8b420d543ba52dd83e20174929c6d124a54b6e37b8726a5b310dc1f852d789b21bc296ac45d006a11d2969c6f70e7547be0d691eea5a34ac439152cf8e861ed43b752cd904e20ca922c27f07e122569228894a59700d490c52c983e21b441bd8226a58f07c43698226a58b0b2411252c3858e03c2960c89f25720892367c45f0d9e16c424d42af91b21baa151c2af05460fc295fd19d11394af61aa8164a5771e4436e8518a573231442852b7856214cc06652b5a4562362959c2cb04494ac6348876ea4331174354858f08e9174623384db2431173e2e7860f0ba1471603f91c4a55f15fc2e652ad8e861af434d52ab8b2211d28a1c46522854aa61bd929aa54f1b3c2dd849aa54b0224405c8c510150e6e371807309510e661cc83e507354a8e021925aa42b07bc90a529b83e24a6a950c013001e061a94fc00f03114a760f88225248e022294dc6c900ce089a251c46709454a6603c84a686cf084c0ae836386ce0f7c1b152978c664a563298664a527053c31f85a6a52315a43bc528f89c64a3635986f0a5170fec1fa83f717f14a2621a87d8831f069c0d18f3e8317063c00d818aa50f40747d583391e9d4a1670b8e3906723892941c11702bd1de631986648ee71de434187728e5b008405e91508e531cb43408728a5031e9c31680b724061c2414f890910b723c442d527f8eb21d7467a527d84e20b5a93dc6c1043549e61c8838d04c9166e2cd861aa4ef028406452758e861dc2939c7430d7a1dc21c4c389070e0fc2938c6550cc949be2198392a4db1a64015526b822e06225a5c0b71695237e44188de840f07bc01c8299040d49a608b8164a4cf0284073525b81420332919c3db246624020a3c14724b508e63728238a4cb1f8c335526388ca18cc31a848ca4c30c34205925f8862115a336c30d08ad19ae33686070cd522061ed8891110121ce47d8872a4bb119435e848d0c7e1684222525b8c7e11120efc1c503bd496605080caa4af07240e280ca9f8b02840744fb79f6e3f1292ac1fb04f200aa3a2d12d0e89494e1b98226a4a3007434d524f8da6126622f8498a1a71e7c3d290d2a49b117c035849aa4970c6c1f8524983f21b8434d5247a27e2012703c103020a381a41fc83f248b23fc403486591ea2192921c6eb044a490689f88d89137226c47e8804a47f03b4040523d80360084074523b84ee0bba45bc90711f622da90cc047091514d634d87490c350a9635b87b50e460a9429787250a6a1f3c33245358a661ed43f3843108161f2490c83ef061a114415d82570a6948e62b08d36a46f0ecc1d58cb8a46b0f6c4429233921e21e2918c1ef2332082a917c3f9087d48b622e8472a45723f444d522983de081a3f7c8950fde489e46d86ea8f5b1e9c3d6522580de0262911c26504da08b404c522185de1cea90ec7a708021eb290dc6d50de10a9635b87b50e461c9489387cf0fa20a940e383e30c1a185c30c86650a721f9c15880c508a244b43bc85a50e8b0f240af45359b721e646d642a58fa21f3c35b87b50e4a1c8c15282b10a4a14d415582b90cca186c1f887e70e8a11441a28770854b1f443e786b70f6a1c8c392921b0d161d1c90e86350c761f9c3bc840b07e20a94896521f88ba1a842628472a43b1f443e786650fce102c39d827707e1486e3da86b70ede1dc431d84110cca14e43f386150b4a0d541a48451054a0fc290cc7b50d6e148429787cf0c361d142cc876ea42f1d1430d521586661a8c01e8208a427484c08180f51dd5484e74480fd1d4548463b587c2a41f045c0b040d389f2188428840cf819e0044069520d8c7611e429c520b8cae1e343ec5209838210a40b781e6a40f070421580e503d1)) (q (ReplayFast.packedGroup 6 0x23347838eff1f421e7c2d984eb1e0a3c2496f87c91daa46040cc8ad68e6712b426d8efd0f321a847838f0911fa1f2478147319f423e3406b8265021a1cc476d8f8d095a3e843cc879b01fa2242398c08f095a136c398902126ae40943cc902f20621f2481586c5059a1cd4474931c8e631b243cc879f0e624bec89f88d9263a1bac82b905520b21a7434f86e323b61d0c82983b926451cc63649035207e40f498e86e323b623641b48848821b035c1328f8d095a04343998ef71df23bfc3cc8f071e121f243988f028e673e847c680d704ca04342568f8b0e663b6e07e90208e67025c2568fa10f321ccc0c5489180c640dc82083910f9240ea3cdc06320be471c81f473386d249e482f85452571043604784ad09b61ccc0868edb0f321e7c78391fb1e091cce7bf87990f3e40bc8fd902c821b1b2403187990f3e043435086eb11b623648ce913f11224bec1138f5123de3e02086cf8520ae47ec82a40d79f1a023c2568fa104b6035c0868f01205241143cd873320b51e6e2a29350821b096c08680d71f1a1e6c12d87a52045227e99284988f37018412d84ad0f4a1e6c82188cd0722412c82487c920991e6e0478733a35a418206bc25b01ae461a086c7a51df5035e12d8f8d095a3e8406b8f891efe3e0c364810d1f0e151495c8733267e1f247c7410d84b6023c8d6879a81af3e340478097095a3e849ad9047113e416c814905108be1514032933903e24a0495c889d11420da4429818d044a043408b8f53007e035c3f6489f9f42227c81390250a8a0194363904f0931227e940889ea09f48ac9aa489f80c63e8444f9303044d227e428913f113e236499c931d209d411e9ad933d1f1a3e8c12d808f012e02542568fa10f4a410c81185450d8e4ce495c922b06d223640c68021256e4c84823535b84b612ac83053598c6a14da9abc54723561b7c815535591b24c7294ec03b25394c6e3548474a48305cc24d4f8b9f0e151492048eb86d24ae2399cf891efe3e2c03182d3044a213489f88eb11b24c6c399535387ba0e72940c6c90da6416a8f5c40d08893e3676f934323d64a047c652419efe018c7c392411f013e367d08f6b1f1a3e7a8c3d1871df54d461b892b8a677164499d534f902e20728f5d34323d63e829a6c64303b54d2e95f849aa693169430a8538a68f18443324f8d8a8a16cc682479b9f123e0c3cd8f8ca68b16848a1534380e61292830d06120961e64822534189fe02aa99fc37106e63e32940d28100864cf67d08edf01ee3a5a8c9d19326394cde442843ea50301bc940933701314cee98e86a1007e236c8ce8474a66f06bc7cd51ef86d247ba998d13103cd4c5e3638498a5f7018c98b52f78d92089295cd24f255b4ae49635281a5023e82953c6af0de14a068ff806f094a3b7c8f58f9f0a8a097c1269280a53b142490f52819dbe3e7c7cb8f9900ca490636982c922a3454492752038d721222830c79d20c147fe3d28fa2a3d712dc7cf50618f4a41828e3d3390da60b248a8518d8fc611628c3c7a51e01460e31c81daa30315142a18f02a2bf18d433451519142214c112400d90320032254c6e70951448636c84a89edb18948f5473180d61cc2487c05d253924160e2915091ff100c89048fd8d924902239c45d08e50e46365839091f701ac97b48f7880a4a02152c6f7054923ce0fc91c691e3460c8c048ed88ca4cda46bc05d258919d6033867491ab119495648cd80d64a9a465c06b25f523160f78f6c91871e9c90148c1a3fe1462069c55b01a507460df81d083c707040f141e9838207a23d9c7a70f6508160f78204841707bc105420383de080a104c1ef0411074e0df81d2839b06fc0e641cf837e073a23bc45d08ed22fe1d0915e83d707040f541e78382079a0f2c1c103c908a60f88228844307c4110449b88be126a112c1f10449088e0f88222917b0c1c8c348bb8f4e46323d7c7a70f5d125e22f84968f631e9c3d8489189924cc208ac891022920ee448883a905f22444174867919a219a454c8cd1195220e46688a8901b220c40647f3918a1fca44fc8c5113d027e478809e914f23c4453481391e2204a436c8fb10d9205648288148fe324143f848a5920a229243dc90f10f521be487886e916b23b447b457d91fe15f218cc8ff06311fa647e87e88e8323cc3a0467d91ae19f243fc8d50cf91816461860490fb22fc302487b91761812433c8c10c09205645e86048afb22d42be43db90fe0f6a407c87d07b51fc643d83da8633219c18c4115902a045204fc80f013d00363f8800c8fd31fa400647f38fe6003299cc6d300d6151424c52f5838a4bd297fc06525fd4b1e03592c68737119c1cd529988ce4a6293dc1f724f5081e3538206a49f01ac92750b188d242c2903c651240d45de2329176a10710bc84151e388ca478a7b7c4651edd44960e291248247071c091428383f60a0a281c4690a0507660e281d883b707140ed41e1838a078210dc1f70435121e2328486891b119424644a988ce12a2193c1fd064d16262358588a297101c8a5448988ca1222242c46509094c2e371930aa41710d490551a780fe469a8efc46523bd20b6320882ca66f14ac24452bd8afe1722162c11725790afe15f83e105894cd626d91d0a64f18141ed932711814aae26492aaa6671b8c8e85331807e4aaa997c15f00420322996c0732657) (ReplayFast.packedGroup 6 0x50b2a17c6bf0435506e322941a85ef195c3ec42f385ee0f9c17952f5829e4bd29fdc41327f550b6138829ea85708ac1cc54018f1a5002638c3af075231c2a14c7a32125509e32a86390ccd1fe63fc8666a84b053c2d25423830606e2a10c4370fb5507e89b9384a83b18e48aa541b829a506620d8444a82f106c8c7852d08b5505617a824305f1504e3ac875d1a1d504621887e32805503e31188baa81b103c21887e108ad502e13882ff11ed048e09f8587024545d62179174a813103c3f284faa80f103c3e254058c724ffe3f193fea80710241e28454a80306141cb53ff8caa199a9fec4310fc211529fdc14d03b14e8609293a0a7c71f949f1411b82361d242c453f98e964d8a9fbc40908a94fd6397851890f31f8c43c53f38c664de29f8c3e107ba0f7c11582f10f920e529f7c313074a0cf29f6c6bf0d761f1a9f5c30b08ad4fa6384862d0f654f9e20d87c4918718b446153dd8836077242cc3f727ba221c21e83d707aa0a7c19f886d10b14f7642b916b27b9145627c8514a7cb0f1c0dd53e38f864f7c3e253e18ca619a29efc6b70eea1a4439353dd853e0f6419f487f846a49ba3f9c7f310fd3b6e2168edaa7b724349c253d9861a4f5e1de8450a7ab0c4c1d293b2a7a710c422853bd8c6e106432a87df086a1f143ec87db0e2e4ef29e8c20d06b94f3e35c848aa79b219c485490392061eba9e5d1570f614f2631b93c8a78b18e49e253c98caa1f7c33353c782d606ca9e2d125088a012405d813f00554ece20093b283d710a432781770f0207ac1c093c390e620d29e0c6bd09114efe21b82eea77b1b740b453bb8fbe19aa9dcc1c907e14ede2c18122a76b44dc3d753b3867e21b448387aea7630f2404581b8a75f10c420587e108ae4eb68c7864505621f129d5c4070c621c0c3d853a9829a0d829d3c20d274a1ed415e53a5841a0d7a9bec40b06124df29d1c57f0b954e863a88360a73f01dc015539d8eae1d64644539b88164e229ccc62911754e5e37184a2a72b02b40ff82baa72704a40e853918d5e1c8c34486f0a71f15fc2d1538d88a24e2e1f382bca71310c43f18456a70f18a43ab87aea70b1d5c8a552fda5761b7497e538382b611129c0c70916cd4dfe2188454a6fb10bc22b537b885e0bd28f5c63923d54de63298666a6ef34949bac6330ccd4dce37184a69107220c48553718a06186a9b7c909114e14529b6c051240544ae21683b722554dae11582eea6d31ff42a853678c72466a935cc231a3a02e45aa489b8c72077a252c07d094913ee21683bf08a90de64098836851f017425f86d30112226c24d42878d5a412a0ebc1ab24d505d60248167038a075c30d409f83de117c403880523ba44fc9159229258e126424d828f050e0de41bb8175101e1fb427d809ea27701d489d53658da60892960c7750ede0c6c960536382320c9a781c0771e054d8603a930503214d7e17680f081df03bc044535d8d92017497b935d044d218643082d6a6bb0c4c213935b85ae218c40753578d461baa9aac6550fb14c3e03c932aa4334c3c90c52ab80624c6444a92aaa637165498d53458d164bf299fc0310996409299ec33304054a063609280a67320fc1044f538d5a3d4a992c747064d4c8e56d855b15cd4c4e0268486a6071a8c82552eb8d82014c24652df814a42c2961c887087d4ae601a8088a5671a443408774a53b1a8c989528180a6122a171c2e324cd49e626b88eca3f71a848fd489f8d8a150c44f52538d5a48b49148505050a496a921c6b309c623b2913c051268923b602688eca3f711d491686270aea47be28a91c7914e21f282ac6b320a946a636692b2a32701fc8f25061866a41828c3c07d23ad4606356922ca2a30b1c07650578db2415a830c6ab0411417e27e8700a0b716447c750598d9a089282bc4dd2531415626c8488a0a312e4375504f895e1cc23f7c7ef2459413603680a11e09412e01c82912451412601f83330411411e0338371044d411630385cca08710448ac503b82aa44e2818c17f024540be3739334a05b183c332502b80821ab48128333205322643fb8208a04f01ac36992b2a04b164423a50238d923dfa7c7c6ad2452466423a4f8d80720a4435186c91f133e244624f8b8d463e268ee92269f0f47741d282089f0b477410445ad80e616b27c1c14d0826190c2224f7f80821a8c37588db233a477491692290a0a0a149514f53808211d4104858b24853c26403880523ba44fc1049229044a089c1fe832f04e2109c3f888710701150602e93188a7714ec30585409e0f1b4c03582cb0a864542782c6d300d644fc96182249e070bb437091c29e03464c94e4eff8d8e236c46c919d2456487c2ae849880d301a48d44edb877e1142155c2ab0df71bec76d4efd90b6203a77dc31b06b9224613f869a81af035c12480d7049a224277cc5a109193bde34487229db7028c1414ed58be6176c57248eb8daa4b4a474c64323d52336283921e91233e8c3d28f9a909318dc3df479b80ce4baa39ac3550b45043643d882481af3e342568fa101ae138412f86ed04c2043476d8ef6821b3e840868efb1dfe1e8c3ce8f051e0e3c243a187c90f224604475410d9f4203f481b903324a622443cd40d79f42035c0868f0101fa40e2399c6330b491cc603191c6821b035c1328f8d012e12b408687311dee3be403387331dfe))) (q (q (ReplayFast.packedGroup 6 0x52820decdad293a020c6d881c5039206f423384ef1aa200b401a8033006252e4a67849901a2361415b8fa09aa313bc0de949d1aa235a46c48dcb1ad2119ca5c9465009a3bfa6c4d49d037a13bc6a88d6908ce3624a5c804d20b53626a4e81bd09de35446b48db1038e072482d91e91b0a3e846fd8ddd1ba61a8c6c4505ba3223bfe6ec8dd181f235ea6c2c6b924f135a66d894cf001e495a6a8c4ef037a52746d88d51001e01e46c78d849aa335a40de8d511b9736c41f783e92916528a6a8cd690d4213bca4e8d511b9a377402e8dc500924aac6c34dc59b1e36c26a8d19101f235d46a88d8980ba23f26b4c4ef037a119ca4e807f297201246cd80f928da35a403f80f928e235426b4c4672972012c024807f28ca354c6b48d859bba35fe07c8d7e9ad336c40e2852d019e0a14a37905b1ae5354e6c380f91ad1354630c86130c1a185c8c88d808a9704b410444ef89de003c082854981f6473a277c4ef293a35446d881c50392041406485492332152a6a8c1bd08ce52e4a4e80831b6207140e480d1056e099a277c1bd08ce52740418db1038a07240168035006600c4a5c84990d7214cc24680d1056e372c6c244999b86362435d82b704360d4413541bda93a020c6d884ef037a12640168035006600c46a885591aa635ae2998da49aa707140e480d1056e354c6e14d519b6207140e494cf01a20adc6e18d850d72372c24644999b6207140e48d51020a032c6c780c91ad60a1415b889909323e826b5c5052992533a6a9c4f30a6135466d8800f009235ac6a885051aa64674a648105299d35ae0258049001e0a146a991dd118a365a6a9cd53038e201c44e808901f2064c6d486c7093616bc8c881891ad206546b54d538392017c02e80591ba24d7c6be4d51838a033a0dec1bd1bb5152e282852d0a66377490f8dd88a9336c414282b7118a37020dec05f1b6207140e494cd1b6207140e481bd0196363c06485050a66377414282b71bb2487c6e0889909331fdc46241bd8d8e354c05681bd038a0134025947b1bb237042a480cf050a231441e88452456225c24c849b245a13e4326855d23f515260268dd90d8e36c42968ddd1dfe4c72277d49d010636c46a88ddb1bbe017c277802d0a9113be6ef81c50392032c6c78533296213bc68345498d8e354c0568db1037a0714026804b28f637646e0889f1bba14b40678285118a20f4422922b112e126424d854b0a9247ea6a8cdb10c32184c306861701f204146e28d511b0237ec6c7800f232135463638db1038a3544a679257019e00b4026804b050a370c3518f889aa31b1c02f80ad037a00d498a86a111b623648ce922b245a126424d85050a96152492b91fb001e3f146a84dc59b6207146fb8df30a5a363ca5e80cf005a012c6f582851b8a4c548f088c4a99f14b42998deca99b00b401a80331bb2370429994cb856e0342a52d4a50c260fa41f686170e9e1ed43ec54c98d4248b246bc6d311ad4bfe6b992ff1b91531e3c685d2a943132c6f74de180fa17226e5c5a10f3e372a6c8c1c5039236426cad19105f1364e0c281b49b230ac40644d8f8a5a495a2ddc61307de0fa417c86170b9635ac6c78d911b2636542d882d32941151e309816b0c2e174c1f483ef05de37746bb8ddb1b9a377c6f0854705a616ec62c54c58dba1ceaa61c8952631530624784f0a90b1684a4254bfa28248a2a5ec04d0a56495aa5dc3ef07c607140e480cb019e012c15e54b9838e07240fc807f005552de17380eca96b37746fd91a91ba552ce31884070f6152c66ee85431bb552be90394ada26610fa2a3c5470a8a37daa55c6310f6152a642d888aa94f0fa430987daa94b1f240b4400d801a04e2a51c6df25a552862a68c5891f712fc47d549f833a16cc147549da936366c6ad80f501fe35bc0368d54a937366c6ad80f529310a1e02086ad292e0a1aa4cd1911add37d6a4c84c91be952666f584bd1bdd37d62588df4a8f31ae402384e528f1525e8cc922c9f173e2c981549589b64c3aa49c1c703921194023802a81e30fbc1f480f0a923132c2688deca91f1b5c3ee40f185e203c26b1c02f006a358aa46c4bf099637aa6aec033005e3572a43c5d5290d50be027942ea91746441775489871609b2a43c05f093552161ad8166a9071bdc9244735838e0714306861702c21cd40af5481923202cc489547f8d7251e2a3ec6890e4d51ee35086a31bb2014c6e0526d838e072434b926ca8f314a4244547780be51d60d38088a8e706441b492c6a5cf071c0e492e6a8d751ac10354718d8a4ceaa37c059255551b68c88d68a8d7211440580eea8d312fc2688df2a8cf1b54947546583924d7aa31c05d2351237e46f931c81e30724078522187de0fa49105461884a10faa2fc4db09b2099aa2ec17103c9484631e8415242102e605c81d2a8b708ac1e0826aa8b31ae435b85a2a8af10841be843f28ab21cc44454538dfa186aa28c1fb03f20bbaa27c625272551368c780492831512e2bf85a4a85f0d6ca17544984fa0bd2a23c46508d214daa22c7630ed21a6aa21c68b0cfe1dd2a20c625287550fe2b0864911631894a1d88b10cb950f635e922709160a8606181e0853b0a841e8829ca877100c05981d2a87315bc29d543784620e62a1ac41b0f8550ce7d692df0c354f9e32293e6a8331914a0c5431829a0d8aa16c3f705fa) (ReplayFast.packedGroup 6 0x49e63649320a4db0174a3a5257897e51da01cc03928d5494626492aaa0a31b1c8284f01898a3c02396c0110e59373635e8dcca49310d4a0052218afe509290fc64f28b947ee20993a8a3d310649d651e187fe4e4a077c02f01dd477e20893a48a8313542a051cf807a4cf27c7c0411f1d409601f9024a323013495b41c380c64b1208ac1c3022915f6231857c8e831ea43a0431983ea0c626f7c3071bdd02e620180b89b1f101c6c742e380ee0b8a8c0c0412301451e0359364a0b7103c9fe504f89964b2a0ebc06f03ad412620293e89dff18fc9c14ef98f32434a6fdc40d03b935fe35d8d7e9af30d246bc4d6b8d7a35aa6fbc645286912a603f84a89be7014c93d4df1838a106c3e3871b0e2a186c2c2869a9bdf10dc39c822f231537b60f09227287102e631780b89bd718bc21f8a990171377e8ef8531057537760ef944d019908c6118806d04cd05660ac81e09bb7101c3188827226e07449d0914a9baf18a4095840703a1375620a81550ed60d826e9c22b24dd374632a92889b9f0fdc181843a9b9b1214321943c9b1318aca1d43798c5e3622084c4172789027618e8dc0806f07a41bc8108801b027401b800c9b93193c0b881e69b8f10cc9b54dc589f2189c3024dc387d60f7c10682bc9b830bc417a80a1273d36461fd93869b1f18c40e94d8b8e42116a6c4c0b503a5361e628830119b936061ec842108760dac16a4d7f80960adc10d452f8a4214bc30d4385806a1a8436383850112201c402919d2456521c23a43858d8e00d435085ed0bc64d2c23a4383870a0f541c14d7b8ca2472c0f24d7982324c926bbc05d25ed35d68ce91dd1ea535ae0288ef89ad3139c47a4d6580821ab423a418d80de045c0d5818c9ac71adc9684d5d9ab603cc6b7489f80d6227a6a9d19d2991354600791d091f323e411245bb805a36c40248d908a8f132499d40d78d42132447e402d81ae00b46aa44ef8792098a0decda5096236a206bc54729363f142a3949b1ad636c46b480d7095a495c29984ef0392071406482850a0a363c6a984990379151e04780d7a93a35ac6d881c50c26185c0e48d8f019235a429882851aa24b9c02b807300e201b403785cb01ae358c6fa86d50dae35742a385ba9ac707240e280c9050a495c2828db11ad213bc24c8d649aa336c46b581c9038a032492b871f0a6235a46a88d8f1aea35dc93680991ac6119ca5c8265078e1dc46da879f1b59358e92b8db10392071406482850a0a35a46fa84ef1ac6371c6f784998d5a12626bbcd6b24ae36c40e481c501921c641428d691b1e015c039807100da37d49108d5d09dd35d66d88d6b24ae07240e280c90e3e1bc26b9c6ad008235826b5c00f0086526a6b4c1c503920adc0644d659bd637b46e787311af5358e0e281c90196141406482851ac61a8424c91910379358e8c88d528933010424c44ef9b82376402084ee872301ac1c84d61a6360ce48144d5d9ac236c40e281c901920adc6ae4d618c32184c30686171baa37c46fd8df7209e36026aec1bd1aa6034441e913f235252d407e8d749aa737b407e8d7a837b3e8407e8d7281a301043569228805b36c401680d11aa606f4a4680f128d1356603c91909aa703442568db1037a1b6495340d1805a03446e2949c81a303446cd8d53020a37ca6a9cd53232235e46cd4d539b3601e46bc40d1805a06f40e381c51aa600bc01880d11aba356412b8d611ac6059c1ad8d649ac706f40688d53005e00c46ac8d631aba095c6b085a11acb1e8c6b240d19b6206f40168d531aee00cc6cd8d691b6200b46a98035038a072415b8d6b01a135de0198035038a07240788d631b8614b4a654d53805a36c4a4e8d8f1aa652746cd8d771af235f603b8fc49aef0fbc1f482f101da35e26a9d49d1b3636c40de86af0dee354c39187250a5a0adc6b48db10a5a1b5437b873b058e35dc1768d79820a35fa6bbcdb10a5a141402f81051ba6533c9b29147230135a60828fa09aa736c4a4e802d1aa307140e480cb0e4203222a4c01f24a113be6d881c50392032c0648505050a0adc6e086ad093348b48cc922881e3138ca3f402d801e526c02684991bb2132c24c802d1bb6003c0de8db109de15246ee402d801e526c02484991b0e012c6e0804d1bb200b400a80171b6206f4357805f1b96375c1258d691b9a377c07883911aed1266007949b0096013401681bd093236246a88d8b1b92092c6be805f1af2354c0d08dd10112372c402922b25fd354e007949b0092354a6bcc0f91af1372e6c281a1254a21126bec0f91af937260078fc52935362e007949b009a52326a8c1bd1b121b6c007949b002e36c435786f71aa249226c4cd89001e526c00a80171b6206f43578d69001e03c407c8d749b13003c0de8db1043a362407880f91add3626007949b002a005c3578d698dee1b5434d8d519ad21bdc00a801707c61834a524499801e526c0de8db1093213bc36c8049009a35446c481051b153626026949100ba4c644038805233a44fc8d4933f009636c43568dc9002a005c35783e30c1a1bdc34d94a51ad31c8c06287249aa304146f64499837a003c8ec8d51093206f4007949b009601240268105049635a26c2c6ad209135a66f68d8b1f4240ac6f34d51837a36c427781051ba513be36c86af09ba1bc224cc00f261a06f60de84d5037a52746d884ad0a62)) (q (ReplayFast.packedGroup 6 0x53c63a887aea9df1dbc1b054ed90be2092a75c14502ae00aaa74c0290311539ea1a8b52a9cb2e74663ccc70ca22e74a6981e8a9c744cc0f154dd87d60bc2a6dca990881535e8998440a99710941d994ad1b91521e21280df0ca24dae28784408fa72dc4a658c208a1f44cc0f442198c5a1c249b540afa9b632ac05787e704320fec86b850f0fb610d43e950d7884610945bf42198fce08643e9434788220fac1a382ba8fa7334416cc3a91fc5086616c86dd0fa61f9c18d878704310d5e1d98aa6843336f44d98c6923e6221c41391371b22350c10c830f186211ec84392b707662d8c7c18ae6843310446ed83f116c609ec0ad857904320d7216cc72f0fce36f44d983fb06ae524422088852262217ca4889b318d233445ef83a901ba078c86b837b05b10d5e18d8435072a1b841ab947101da0c3c78c52f398d22f7c6688d4901ba521a287c9b30882221489886470a1d26ce1808c6891df19fc97946c3809223ba24ac71f0d850d5e208831b086a0fc413d873a815f536c65584950fce02bc37794d70cfe10dc3eb94210cae1a0c3c8831b095a1afc35e822b1ba609a40eb8fe31e9e3eac8158ff0815f1f9ca10864714d202bca0083fb095a0d5c4d984370fae1b5ca108657058e0c6c3c3822b1ba64e0c17882f920323efc129825f00ea1b347d58e3d01d200cc010890f032606221abc7e7015e0d5ca6bcfe3203a1e848074357a842191c53484370fae50041fd83570f1626ca1abc4370fae1d0ca1086571b7a0b1c3c8938306d20c6c1f8835706b240647f1900f1f563d3c3629215045620f47df945da27e088a9c1c3eb07c20fbc44852f787d60f841af47f38d0e1a141f583e104fa0d841af804f028200aa24accab29b612543f387f325ee51743f3938329ae350c3ab901ca7074e0c573545d8d623f8c3d2900ea5ef1cdc39c80af0af21e1c66883a928b91fce3f380af280210dc1fd87d90c8e1fcc4d950299842037c5b847f386361fcc1ca49b5863e1d3a4d9d4d108822214898850e8fe70b947e846f5936626d434d46e5a3020104814457b99a20e9c573457994d2299434d4495815e11eea008d2b11ee30c2057c47b015e1f9c24a450f9a724bdc5ef4495886e50843098a690a1e1c6438f84948a1f508453484370c2609dc97f94dd092b37bca7040af88f61b943f380ae892710440ad863f03c20adc1b140af8e0610dc1fd87a72842184c323865722c24574a6883111a7234ac5ef80af09f2037c2ae81c103d220cc41b87f10ffa1bd42a940af8f4e299c5318d391a5633445ef8d4909f2037c316855d02ee07040f48d7b1066124c24a88a5226e205428a850f0f6615ec2bc803b015e1aa43f946e588f61b943f394dd8cfe1a0c21b94210fae184c32b91610f211b9623d87e72842184c21b916124f609dc1fd94210fae184432394d10e0229a4a7086e505f2110406a8885226207a45ef53fd863a00aa23dc7e729ba0a14a71821908f6141425693fca9c71cdc39c8307086e538c381802d14d25382a71d27b1fa1537618394dca9c310448ae9171063e1a6aa6fc62d0c52348aa6ec7370e7210dca6e87230d6e1abc47854dd84ee104482182bd297607dc10c915d063e29a434d54db9bca32aa965c63b08f24b2c2d1437785aa0ddc0f154d98c860782a6bc15527894e4e3c59392850713f427f8282a9ab10dc3c58787112152f622294bd03bd22468b8889107e1534e66380df1739534621284211739533e180830317c952462119490a99b221c89b8d90a997109497b54bd80920332a5cc1df088a012492d54b59532110aa58c30311ed529606f8eeaa9434abc67b5213a4263a6c7e380f71dc552462108c40a91b040474d51b1886e46c2a45c31f07e1521e0bb81e296b32d641bc8d22a8ff1a0c33f8790a54f4a9c1b2547b81da51c477a547581da51d29d4c411275151de03d88f2a8eb3b8ca38d47118b6037c5bf547181ba03845e6546f809a12326f2cde519f551b632190050a5a077aa35d141041151a60808e3ca87b15b48024de5873e0fec6f2870328d250042218887226e1ec43188629287951a638183fb073e45942218887226e1ec431686311a56449c5b1516587f60e7c17d830118d20ee421b8cd122ca1084056843f110e209c89b8d8f0f6218b4a34516584ee10440169165057551a669580c716c537963f3839f1bca5172a32d14104095176a008443110e44dc41383fb18624adc9c3943d96c63bfc6a1543581be19440f45401860630c26f2c39f24f6110c44291311bca0ee41e38c6915ce3344211931b17bd4ff67f884991f554fa60b5849f2745379621b8277060e37929e2c4790b514eb66de91609bcb10446f293a9857a0d061a083f0a4f7104417d830118d2083493d53a582b607829d0c7390d354e7e18091f2a7271e1c34d538387663f8a9b5c0b70a2b157428a52898e124a229b2c27b20bd4d7e210886aa697223c21f533da296049499dc7510b514c961049141044d4c8632781e8a63b105c06382c0a6370374986c16f03c54bfe39b905ea5ef037c0f448f787f6230c47b890d07ae223c2204eff88263bfa973c17725a3193c0f352cb8c2a14da962c41102b6031c0f052b78c6250ea361c47b0d854aae18d91dea54f0fac16152a583fe0a72944c0b7053d49ee13b82bc870b12cc1c2489f8972227a6b0c6ab1ac1) (q (ReplayFast.packedGroup 6 0x537c3d8554181820aeaa9dc16f070154a62fa8d911a154e9631f93a4aa3354a417d89b324f6353c5b1827710061c0c1fd9518aa6f10841d3843eaa5354a4a9ac7e71fa154a618394a8aa270b642bd87e71fc5541e5748c6b17c24c6c66954db888611041fc8a7d074e2c9aa54c7e728f550b61fd87aea75b1e343ee471387f20fdc58447118a2a34e2338c7130ce21c42661cb2707f2330a6cad51316c50f461e8843a9a9705541b14d3f8e723eb25afc56f1dd511ee39c873729c10b6616c814d283211ea51dc55d1a71265e221844107520fdc5ff481b81be180a23dc47b1a9d1fcea54942c8c0344c406e83770c0207a216cc47b05b234fc6a787f307764eb4a00831b082a10cc6de8fd122e20fc416f82dd04fe374c40d942120323bd4255878b0c0e3ff40b4854d14751fce16c83bb063611ec69f8d4f2492352ca0087f316122d7c57e83f7084a193c22088852262079c0b58dd28fe711ec16c83bb1a7e353c6a5831b07765004219822b1ba60e540c087cb0f921fcc1f78d948fe71e2c1fc831b07761054219917107e209fca6d8827110e1104212899729aa51143f954db87f2105461395292a0e0d826a5c31b04ee105418393a69a7f0b6469f8d4aa59b536c1bc4dd5a59a0de269fcb631a7e0eec18d8dd518d230c4a998d429a7f0eec18d92491baa10545b190d713660fe42208885110e44c4413820d06ba04940e8862b18c22f54a7f8d3eaa0f45a4a224d4b93660b641dd831b08f62d94635924907f2352a843d16902d10b661e3953705b23f8ca9b9086a54b084c1ae50878fce50042219087110d309e092815503a2073431580b3184d421e42b8827082a50046188b632a7a02cca94876b02aa4a9216cc2d92a0e421c93d8a692a6e37bc38b871d086e367ca705087aa6e2d8c20882d9210e541c6c5951387f23344695842125da0de2a83c47b05b254ec843c7e704ee10441838def10064e9c6e181fd063e1c8438b87b50e3a1a6ca8380250195410e05681d285b30b6423d830f20860f1c4d994912a6a421ca898b26a10f0fe4a6d9211210e0ea45ff8d89199554f66188d891a8554d6a898cd2a0870f1c82155298c8218f4a945043861e26cc82187e7136652441fc8441110e209c42b953518aa1904a9e5535a92226cc1fc8441110e209c44281bf0fce54fc1d48bff1b1250ec1388ccb0bf654d2a9fc30f1f8154f620a8be5016636240e68c61024a1dac952c7c706c61c0c9525535aa6a207aa9cc76b278954d61888dd485b30f1ca9a953905b22c9aa9cd535082226cca48847b07f254ec6c595391fc554ee16c8cd2aa730ea4a6d8cc2aa6f0ea46685535aa6e2d8aa97d49113660fe42208887104e2214208882d0e421daca9a826f07d60d7409281d10bf618ac6308ccb2a5e2f52a9bd49113660fe42208887104e1f9c106953707f226cc2208887104e0de423d91a2aa6f104441687210ed654dca9ac2c3015a54d40e9553787d60d7409281d12a6b18ac6a155338c56448a6a5c4231a961104442913129fe2f82a98c15106b954be06e8376aa5b10ec6e783f9161154a61fc8b5906f2362460d4b3f8c56074a23dc3c72a522cfc23d552b884a50d2a94cb3f28022f7ca8fc3fb084a110444288872262209ca1a951e827b09f41f841378306127c2e7409d87ca0fac04e4003827a000c09b47d396e246dc3e95527a86a3082a92c6090c2a14faa91c82706064daaa8ec29b299b07fc1b151fb83fa4ff2821cb2707523f0259fcb3f04ee10443d584372a16410c0e2814d22e253648fd82fb24f629a410688032862030435b8dc10e6e1c8a8fdd043029a2cfc21b81c522ba45841fd91fb29a2110444391372999410e59f827707f6410c17d927b16c6200c38195198c6202b4a8ac7b122fa363a821d043084a2f7a821c3fb0882221c59f91fb16c644dc41386311b1e1ec40568703208553361069518a3f70c1c59f4f1f84f60fc21bbc1c12262217c1bb881e982b0feca668440967f3c7c59f831b249210d44d983fb21ae110444288872262215c89b8c15038a104c0a691fb07e20d743a8826f03fe1ebc30e85f703c202b45ef829b03d203745f24c15910e209c60a9520967f3c7c59f847b9f0611ea59fcf1f061e1eac19480af292226cc1fd8441110e209c59f856f2a3e157c7e355138752421a78fcf1f28e226cc18d924921ae10441fd8441110a221c89891371bb654540a691fb2a2653c2a8ad5151621536606394d8a9f32bf406e8b109e3f26cca48947101da0fec3d587e729f23c7a9b5c887088130b6327936a982b22144439131104e30b2301cc15106d16f6a8e84910c0616f25dbcbb7179a12445ed4c2daa465454a7f92b71859548e5b892b715f954865f292b71621547e61092b716a554762af84910aa12cfe59f92b7182100de2af8036aa3703b4771551986c6370c3a887030f59545e89981e6aa2b2bf4a7f8b5ea52715fc94955138c3a17dc31681e103d2031c5e155118622207aa87c0af19f5543621581e8aa17071c18e915caa1318c420394fd03a1541e10b815106c554163c683968543230c441821882af055c150550384ca01c4136550181be33aaa7fc0dd08564c82a7ed17d229553ee42d882aa9f311041d4888522625392a7bc0ed1dc953d607694711dc9330e593837919853156588837918a953ce933800f24b5) (ReplayFast.packedGroup 6 0x7fc1b18155270a33c2661c3110636207c2138cb6984f2a7c04e840918d249ec98d82711986309c18d8271080649ec5ef92ab0856180466952aba5da2f7a613c0b3080602744128855184e5472661c0b3080602741af836103fe360c6134a9f813a4aac54f8b3305b2533c53eca7d076654fa54fd2ab013a330c3b5830f0406552467d89b31f820d5ca999512840702741878c0905b226cc1018a9eaa270ecc56f5503a2ae1102661d2ab2a92330c04e9471006e02cc3a8950322a62ba41d98cfcaa073a7477294fda4ce30460079276806f02741948c091866108c0578a9f1822021ca678b71236e00dc61054e1a2ae452aa48c5072301523e31d85369bdb04ac6f652aba0b64aaa9d3c4031b122d62955c75126364aac6a7531b813a30c2976c4050f4e10ac06e8271256e20941bb8cd0a557454c5b1527b85fe30c28a9d4fd256d360ea7d829a99871d4404e8cc28f6720bc3d94cc398d62c44a7e9520956f30cc0598b64954f2dc40598afc86cf181c2d241118202383a04ec11106ce0714661809d086e45741a19418813b1044661811106ce191455387c70e2e1c748ef8a69063a0f940fe8277060e5454208820d0576071455b809d0daa5382661c11106ce54a44d98cc32aa251d2661c11108220d9c553820d2862477c18d8cc3136615ecaa58fc099872a9c8ef83e506ce0444208954b1b052ade05d82b12a0600aa553c36702221b0c0888411041a2a9caaa87b50e2e0d9c0e291610ed21d8c9d38ab705b215ec7f14ab7940e28146f7869a954f04441b386c32a522a9c55b4ad1a3d23f42499c3b312652a9eaa1811106ce0714208843522e22a9c49983b329e92adea9495430af653d2553c31b082208cc21a8f1e95231b54a4747118aba041e07081068d870d54a0c436796c6044454887170e3a1c0c361882d154e0c1c01687110c7a0d9c21b8def22ba53841a1846b08ca16aa1b3c41104ee083418382bb23be0d9c1f2831f24b2032ca8c91ba8e2304445538a910e060c1c2088277041a0aec05695290d8620b4aa1954d1056229c695862f0e212a9ea9483f902221b0c416954313662a9c1cf83b908865244442888719a244c4413837918aa2b4498d8bc2954f0444a9489b307f21b0c4169543041a477c1b1831b024a52442208885110e44c4413955319852a465b186c3022220b420887c70c7a0834aaa95432a5249ec1fc954d104e221c2218441073e4aaca4846c396c6044454886c30e060c1c01691610f6a1c843b593a72a8633ec2bd8fe3068a457420f955a95232d8c08886c30e424e9c67d89b32aad1b0eaa1820d08225554aaf86c3073e0ee4a48927b088622148988a9114fa2c44aae8b269523104410681110ed6555436183b92abe52441cf927b088622148988887104e0fe4548954525da3182548c411041a550c088876b2aaa1b0c1dc955f29220e7c93d8443110a221c41383f9156e2a9c56f862b03a602b48a9826f0c022a42976cccb26362f52361d55f02221044106955525da550c93d86c32922536ca97888514fa2c4459391312ab91b0e3b5820d08220c6c21a835d0d86544c1198027002a0582a97c11108220834aaa92ed2a5e557a361c27b1e3e0b0c0e386c2846710d418d8769288a4e4c119555f82224e9caa18ac30ed617b4678555da6362bf2aadc3f92a9a556654c843ea5db54a4088876b2a8649ec976555782221dacaa183f92a9a209c44384430882108c1ab52ed98d22b9c5b1842307660fe4976954caaab09dc18382bcaaa70fe40e883790bee2b449048bc2aaa31044a0c83552a954e462149390aa8b18acaa24b3f87f22cfaaa6c3f92a9a18ac5ac554f8c8a50641aa87c6aa9b0fe45ac81d106f204ac568554b8c8a463c15887c6aa930b6467d55478c560fe4aa2c12b03a101c6036807105dd550e9d382d92a5155062b68fc6aa534e9c67d487f830221faa8cc2ef004a520a9d3c41102220c341e1845107860c3420883e507ce4e9c22c538ba716114aa8ac411042e5502a89c01700520582a6fc0b5039d4e4641291312721210e203837882230444421843119f54f6e203915aa72350d46754d2386360e4a421cd2310854cee20386312a29377e0568dde8f6724343d94d238786348a962c2cb202d3a2e7068e8b02023c42911ce0d1c0203dc72652038ede0d7a691c1111a46360a8b2c0430131360e208845119f5359e31f92c49aaf360c6ab80f31acd37b6203915b1bc720bc9ed4ddf8ffe363a691c30d1087044467d481987562b0a23dc30d2259044621c81111a9d08ce119839484070ecc7e0413b886e11ea088c11104ee54642088329015e04ec1cf820d060e0af4a6f8ddf0e06459499d413b85b20ca4057811104ee5464208820d060e0af440180c701824e449114111aa32104416c8329015e0834088831b0772477c1ae815b13660fec09d890d111e4e7c1ab844282771d443d787ad0c3a18b431487031a46031c6f6411185b215eca4889b307f610ec4439137041a0b6419480af0f4e54640e58411050a544c3f38ae71bc64104a94858b0c7e4b140ad93a51eb2030401e82031086206409d81110fe209bc99d92030579544e16c8329015e544c12d8ae72a861f9c71e5543810e3452a6fc41129b2031c1a882baa677104415e870307f6110c443913729be1eb40ad933aa9bf0aec15e80c70e06))))) (q (q (q (ReplayFast.packedGroup 6 0x2bc20a8037000210cc04e831b07da0e4209ec09d006e02bc20a8001063610cc1f691751ba6304416c818102fa281c50282dd0056356c09e43ed983634521c8c09d10be0d0a000c09d015e00048c78329006e0b1c9dc946b072250041f68aa705ba1094a968885226250d4289809d0fa5144e0598b5287db3a7474d824f0486097412d8e971d323a945658dfe868715b451d8ea285bb30240598b32800351ac0578415006e02740568001038a1914a0c9401086e0b741aa83430f8e0fc4381826f1b7a53444cb8885110e44c442b90190fa50b76289850507da00dc057946b00024ee41c88437013a5004a0c8eff0c8a0714056841506523f0416e87c71fbe1c0c29988831b7a3f4c25694d1132e1aa444288872262215c3e986e505390b7628284150f560b1c1a4942f0f6a0b6c1f88f9b1fb63ebc16e82df0d4e3b947ee80630de61b34112884b11c61c2a289c037015e51ac00093b9072210dca269419038a105404e80cd24b609f41f883431dca534c04e946b27720e4400080af283205146f28187006e10dc0e28415289a033413e83f106863dc492d8ee517be037c0b78ad887db02bca35800127720e443618fe2853f03ec71441a98ada28ec7eb416d97562b0c0b78cb6800302b4a3593b9015e105401b809d019e19041c8940116961f1c381871b0e2a14cc21b8c270002093c6de871329a2536c44288872262209c42b816d0fa62c4414f826f07e20d0c2d4416d87da16ec1b24001a8d602b404e80cf015e190420a8b4b0f8e14cc296870328024ee41c8850506523f347e38fc308ba36f438994d129b6221444388892262215c41194e50fa6144c14e829f095a07bc584804123023584000827315ce06a4449816d0fd136f6a358cfa984f10dc6de8c271b3e330ca45917124ee44ac34d822f05f12d2e04e946b28024ee4057876b272253445a594daa72351ac5d58b33272232daa35c3c32a254ee69dc9548a723027460480af0ed633c49c88d88a77302bc9d0c3c520b53aee75d8e5f01e63c72895c737274140661fb829e9afb003c0b045818b02186a17ac2f51afa0bc251dca3b1a55379600c800f019936f601280170191345661393b9019130461099530976f10543b5863d0f8d2b8e6088fc482bb120c0ae91ae8af718ec29f86150b55144e68a8d38872315eca8340af9a9e144c1dc8de5006e144c219831b065244ac1158dd3072a1e3425587e71f7e3ff41c88bab015e2eda1c8cdbd013a50047e8803728d6104c77f83f105be0b7480c8ef515c617d41c8546ba802547c67d512baa923796289803715bf0c2c8954acb9aee1a8c019946a9107220c2fa85ed1a15220e56f85eb1595206695080988a27144c6f283c30a273344a8985130fce3f8c2bdc57b1031144ea89832905b2543c5d58cdb013a0b64604950516663bfc7c193fb19e2338c05687090ac611bc28988831185541665b809d2a0a3022a89c409006e10dc1858450aa0f15ec65b5505a7224ada571cadf0baa2b8aa7dc16b03c9533e3848d2aa99b127427947ad851a1eb2a4bc6b50d620d8aa00d40119f544d617882f304fa44d2a28c57f274f11e48d74d158abe345298dc6b70e493a2e3e48e8aa55707ec0fc82f0a54b195c3ee522381d2514275bc06d1f893a2e17583949b0715fc31d84790b45357e344872499a710a4a1a4cc38092012c1b14c2787d609f40648c1b80924a925a5c887104e2c46a9e8b62961300cc32085050f8e3f34299852d0d563f0c7e384c7292e082255bc30f2a692a7e31d91e6806f027455b830f013a00dc54f947495d3003c0754ab7878600da42fc85f161202d460d46c38d8637da54fc3c30df529f69118e8b01e603ec75b47f38fe60d5a42fc0b31695055e321841302ad21562c3861a806f027401b885486af0fdc2204037806e1f841ab403786ae1f9c6a7931b013a31a493d8271080a00dc77f84310f4e2f7ca388d4310ba10ac0e091310c02207ca7f81e319a20c446a4816b2a092176480938686af0d5c04e88558df60c3ca3a480f86ba1afc1b046fba99e29f46244357806e104c9bf428385060fc216ac6fb07e1080e3849014806f02741018b0916220bfc16a905b006d080e01b8415153e02740df885f06ae29f41878203080602cc13888551b060c4455b87c70e060a7c42e885b0ffe50ec2fd8cc30846203a55bc2710166100c53e81bf0c3a190489180cf1abe330a101c85f040529f618082ff18110d5e42f809d18920b64a67830f06ae3f0242fc0370fc202746348037082a2a7c90887c10f861c0c3208c31080602cc17f8271274e53ec14f42d596660b6453e403796c62a7c04e803718662adc57494cf18d209c442a885f226210e416c842328e20b5410e8be12a0e078c21a9512806f18c45748c6922462ba4634843905b251c401b4ae999f6309c0df8a9f013a1024634927b299a30cc55b8ae9080609c46c1885506220c6c9558cd2a99b0274634927b08122a7c98d80b304e2533418d8d82aa2705ac691551180ea061a955c4270756368440f48558806209442a81cd25560a6a6c1c40306be0d840ff81251b05533613880b30806027493d81bf0f4e4adc412882b10b60a6c0ff8cd106be109ca8852ed8db6470a6c1cd8303994aae09294cc984f2a7c04e8c2719fa31246048405256e02cc17f8271105620bc42d890d0536) (ReplayFast.packedGroup 6 0x3740f181e929fe05ac32394a08d8716eca54466d875e33ea2ddc0d90b761f8493045bb81b219b42058001111216ec58f8b65164e2bf43ac8313074a10a43618b7e845f22f41174b7f880221a4480833d1ac248722ddc88908160c240008b7f195a2e446398b9d0b752dfe444843108160c245bf83a519a12dfe6a782770eb245bc48587ff1b1e02b4a4e8c9c911310c418488888cdb10c406c8b7f0fc2102c3364b7f81b246dc5bf4c9d880245fc160886d0e06241c90e4b7f96c62dfc6a74c418eba35125bfcb7f0f952e768988cd319392dfe20387a7037e102c1868b9d16fe31043ac916f062610a41d28901120e242c40f886d0ffe09bc77e4b9d880e1e9c0df843108161ecc6c780ad293a1d648b78901120e44c44368b9d084e0c4c1d2881f04de45fa5cecb9d0856331a90fc703057d0fb61ff812907da47828dbc43101b2102c9ec51958f1a4aba8bdc0c5057540a628988869f5f1d342c3832690c30ffc390882d05821d4405688609dfb363c9ca833c9d17106405680b522b21c84671416d96662b0c0b681291ee23a2c79f4b4b9dfa2d2c63f4efd875e0e9465b4e8ba5424a0a191c3230729374e189833c9b7b0c1c1158433231536b618983a128ad08be13b822f05da1a6c38c905e9b3b0c941f84d998042004c0654d958042032a6b0c70303fe55525acc3ff0e262d625ffc30117cb0fe496642dd86260e8416e4b0999a20e846ca4ae38e2645f49cc499783ee07e41324995936633ea4c9c4f90aba154a109c131042524c602180ca9113102c9eb439786420e5a09ec6310279036606c8c308d8744c4a7340d996c6222406c940119f653444cb888522620a6e3618cd081b7209c1bc8ce281b30004655829b111224c411594011ac22f941e08433080603642128441110a221c8988827161250ec13785f703d2079c06a816b05f21f24a1540d991120da4059840305360b1c4c9899517fe110c74e8faf110e209c5718bcd039a3b9406d80d9024e04bc3f6884b04412f960008cab0166100c6108443110e209c5f281cc9ac3222467d493196c624c405980cf0685309e25f86d3121d24c64448c27126202cc44482fb19f6534466887cb0742373c4438b091d5a3f8c571825b049e3bd471e8fab01f60a34802852d20293456256856e98b70e846684c27a8023f42498c0011956222405980011d5a24c47f18ae31dea0ebc6084c21875e0ec45614c11aa022eaa604c0df243d2ffe1d78baa92630f044988f4f17cb04a45734adf82520732444c8890fc22b7a5b8c62f0a292b7e444829b085e103c9f548618426073214dcc310002218414d8c4916fe30e42128c5b286a44c456f429b90c20a6a56fc885075e373a14dc6fb061e0a6ca7c951a87b310d49d6429b8df636746cc8271000202cc74d94fd1dc603745c88bab21ae2b7c4438dcf07b20a6a5a9c3bd08a521865a9886116c52d4e93d8c6890c30004655886118d119f63aa875b0cf9218644487e110c210ac5ef4861a8e209c4584886110661cbc5ef91fd0c8e07a23e9c7510fa521861388b0910c12d2e1d48c7296230ebc21d4b098166209c56f85fb28750a6e0598403037e50ec0e685fb06660cb477e829a87b30ff41ec4adf880606fc41388570fe20734197c32f053522264448d4e95b308ac6e382f307d63a2a444cb6311122dc456c8bff00022fd421491791066549a56cc88916e200045fa840715b210945534ad991122b64604830b04560ef42168b7100022fd48bc883315be46dc81481e502d650ac6e987c929b92b7e18583bd085a2dc422983df236e40a4a7d8dd295b322245f28b7100022fd48bc8833240e3082565c42910de44c41be81e3043a03541774aa7a2f2221c499c3af087d24c6024932e866f101c19b43d9904a20ac40f885b07b1222695b882f121a45bc3e543d987b20cac14d4235846a0bba42fd4351939208e318813d15cd1f4e0ff833c8f97000465547b78d6a0afa3d9c82f121a45ba09ec13d22dd0cde413913722b60cdc8a5471387fe18ac09881d08dcb108421f4513880e18c441391370a251b0e5ef8cd31a711aa621492e68c3319fc3b845bb880e18c441289010a27363c8bd87b088b7209c0e843ed905221b419d439182ee193c1c093c303cd0b7621d916d06790b663588770846710bc18484528427465419f413d92161ffc8f0409d8c62101c3d98d8e806f137c2e5401f80460054065400180020ee404e80af082a007c3228037000210cc18d81c507e209f492291712836374c1158adf072a04f4109835f042a08ca109c433063608ac1ca82d91ba504f6a0c8145289a506c32284151bee50bc09e8a0712663f8a09ec16900561b5c0378268803f00041dc8037000210cc18d80af082a04f46e9822b072a0e4400f82d906c20d7c10a821304a6483c31e82331b3e36d43d08dac84671f2c11942d9863610543b187690f6a1edc3e5878d0f161f241198617038e18640c491170a9108ce8b494d4803f00dc0008adf027a02740578415063610cc1f682d90c82116c3e18715003e367c6ad82dd12660ecc4988232803f02bc20a82d90c821f0c22d8715006e000418d8dd3027a10cc8b882332416007ca744391813a00dc0008adf280210cc18d822b072a04f4057841507da52747e08e9b05ba144c1af82150721144e18d84150ed20e4649994d485b3)) (q (ReplayFast.packedGroup 6 0x2efa3ebc5e715811e2e1b087430deb203ca7746478036003c0b342cf88560704167437d81722a641ab433b80f6172a16fc63d240a1f0a16ac407104e44dc6c794ab015a487a109c75d04250b3e898886f103e078c167837c85374fe41f840d9838a0b52057c001015e0b7c4ca843701b20714a00841704ee0fc41888bdf0dea0bec655878b0fb21f5c323872f19f60a6c69c8c5b07ea20cc41b80df22d61ff419d89931a551e2e4ca8437038a500420b827707e22f7c6a2923d1a72037c51d42df815e0bec16f46f5886a036405782fb0dea50045b280d88deb10345a940af815e3f4216fc0d9081a497a16ac645210d06a62148baa815f000406c80af1bee4f9c35b841b038a06a416a86f5086e1f5c37b82df0e720fc43a385788deb2d6406c42d5835203640578df727ce1adc381875108361d0c3ba91e9061e0b540ee839f086e106c0e283cb2832463c3c58387024a02b492288910dea281c42c89de85ab0364057841b035237dc9f386b70e861dd40ee8c20835303640578df727ce106c218845506160c3420d81c5077a50648c78d7905a902be05781a885cf10c469341a9835251ec21b830706161f5c1738ccb073e097457e8c11251631cc6084afd9e6a1e6479841a9815e46c4a3d830b01b206a41e58ca3203a31040ee83f315fa33ea8dbcd7722ff491c2a04ca3a2fe328a0d4c30704b60974127824306d20e347be8fbf1c7a3eac80781a9253600cc3518505109646748ee8209236e40743ac8d4ea36f1dcc939858b08ee3fc28d8c0af199751ec1858ccb1fc530860008c211fc532b63b98c412039328e3a187710cfe476a620cca3188232b2651c759194545fe3b9927322f718fc9104dcb806a372a41fc089107e48a28bcc63f03bd456e206937ea0870ef41e183268a932e742a4869aa02b01d40c44e8b9d16544251dd127147531fe31f85a498c303040a581d8823b0e3c08e4c219842318463f4efd9d3638a40798ee295d300445744ed38022003c0744e8b8042006c0734535a2d214d251dc56d14763baa2a4c549004a039a6eac02301d1362e1328263012e1bc26b0c6572841047608e8d449997332c67d4d458e960c9a1c8c4290721076e321814b03b5349e1e193f699ef105ca6c4acb82de2b2a671c16b24dd056631f841701820562651c7571945318621c8c6099970ebc6554cc787ea0cfa65bc88506ad0cee20b80c729b20aec09281ff0675076e06181da97eb0fd41fb8bf496cb449c5b24c5b98b632aa3d8c3fb0f612eae41a88731755327613883fd0fe12eae18983a32a752d668f4830e9667022c1344861906645ac19f46c3a83251340b245bb86160c3416a422f885a0ef422a41a98e5240540b6cd4f299e30c206dc4191b1503660b685bb01b21b0c0d487e701b600045ac8afc81b710640008b4b1bde0c1c13b8c7f1666281c5028bab1d1632dc18980db0e5e1cdc6088ceb03d6218467b8125026233c431e92052271036e214800118fe0ffc1898a05140e0c1c21b91b12316035410e81eb19ee195c7d6877b0f0a0dfc11780db10e106a60008dbd0f921f9c0d48b5919560ebc639cbdf18ab34e42128343a95a50d20d4c437060e36f441187370e5e09dc6e380d5045637bc5998a0717563a2c0d4839f072a0e6462a80751f8a0d0a0d4cceb140e000463f8861025204c45618cf10782481441681a890c319440008c7f07fe10640e68825226222b4a1a899307aa21846714c6198420ecc5584c55883220b445e87472255312618984210dca51541bf4b7f841e45ea361c0d90b761b0c6a784191b162d962b68a3b20092d661fa83f9163d2c266ea94349047008c00e92228d871b0c1fd800119562d8c57e8823075e0f047f14afda9a200046558bdf1a723344a1a83a122661b92361c7ab000231fc5998bab19d630441ff865122de1b0c480890b22621ffc66981e522b632dc0b58125078206d2553c41907e1217e1ff8aa682db16ec06c816d28f610643f346c399fa04f456146bba2f2221c1d784428cdb04c47a5416d96ca05b44d994748c030aec37b86bb0e45084e1ff821282db2d8c0008cab02da19b42dd82fb161233ea0b6c66d0b761b0c06c82fb00022d2c0b690d707f210f444291310c02217c5c8460181b216ec361866d02da0fe486b800116960bec21e8887104e2214898882d0ea21c843898afd19962f5463082dd0c0203740ff826f03d20b0c2fb904295fb51c42dd866d0d8603646c5816d07f2435c0008b4b05f610f4442913117be07a40f1864702d6299453492f3164e4aba0b6c001169620b43a88c4918fe2eac65b80dd07fe0c4c0f58cf702da2bf4678821384261c4a57ec65708562814503800118fe20b43a886410e42362c2bf8b2715fa4abc419818302fe45ac19f833d024a07fc2d2848324aa00ac05f82c2964f20b439087c90f124d94902416d98fe2d2c1e5816c8cdb000465585bb05f60ffc3368cfb21ae11041ff8885110e44c4413837918aa2d645e180dd29fe078c0f48d2702d6191c8ca466d8b7619b459383c129e92c9e17d80d90d86362c5bf8443110e209c3898d4301b21b0c6c58a6528e229a45934b9d804600740734b7f8b7603640008c49140e28145d58ac301ba04a4593816301da3b4a593c82d0e421d9c59380ed29ea3bcc12e87991dd92d962dd8cfa964f1f249b2939295fb) (q (ReplayFast.packedGroup 6 0x197c330861a930f261c23384b11ff9261e4ea846708ca12dc7f240298052119c2328983130e3f9425e8fe8930f00a425880291306119c2648ff4930712b434686850de1165618d841127a115ee8be80b88a730eec95840298a7200a45294539aa4228da014d4e70a7200a431889871452260c51b84651192209c89b859527b6363c8a594b3024a02b43a887030af6294a514ca371452232441391371b1e1434a594a29805218c44c3c65d0c9619244c349378be624da4c1c0290c62260c51b84651192165499e8a28946f00a44ea8539080e18c42328a410c9219744648827226e4f6c8a59387024a1d442d48a5293071974325898293ab2754a4784650cbe19846d2916893bf04949ed49d588ca3f9a29cc6930d1a1a1434b8578813b102422b4029943a02742ac846508ce13ac27681cb0f561a1401480170d2e025c13082590a7200044ef877102be2b8c2d48a4c8a7315640e587ab0d261a1401480170d2e0094a7381610ede0d8c29c8723019628dc5148ae313a914e631a8538946f54b451b49df8002277a51bc465146e142c7f54a3788ca3a7a517c5db1491027604e85e7146d02762ac809d1482156c517533d904e44dc99e93da946f158451b552d8a12141c99d4595904e44dc9ed85952295539e232846b0c66539c2d295298ea20494a8454e788ca11aca7354478caa45a229cc46908ca511c29c87032a4f02b499d55218b1e1644a84548f88ca3fc204ec46908ca11ac31d85a3291e14e43a88703015a027241fc6a7107d51f633f947c9ee7016c7b95241a27e48ac92082269ee700cc0cd80888b6b1a9c47191dd0e1a08143d583290ee10d9e2bf836727450a1e284828680771a9401d45b18b623dcc2da8ffa8b6316cc2d88f7aaa3f547c7a0858f1e95547e2c985911fd9541e3539506aa3b54747ff84bd1fe5547626784b71fe9546e3519050aa3319542b754db8c6e536aa87c6e311a921ae203886b296523e602e88f8a62f0b1c6bb406580ca151498b403b8076543aa8ac3690b5e06320d0c05f006206840444d7f86b635faa89c6a1099a4b52956d2ad2499544602582ad24b552160299484aa1f143491652b9899a4ae2a86d2810ad24baaa6dc40f29b5541e1499228a8070584a018166aa0b10340ec46e18daa1b8413348f98d9223e2a81c42507ea0c4c21d82cf11095406212864b240153f606f8561147553ee1d486e4a72f00d43528474a2171ab4885483f852620fa2e2c5c5272d53e60368098a49b1b4c92654f58d961faaa77c33521d553a614c8e34a9cf18cc2d154e58c2a182c2d154df98521c24692538b88125114229523195c22b9c2f28acca33318ec2d1510ba46211da864cfa122160cd48644d7d803635f2889c40b271543460209061233211da831d0d120c60cd488954dd881e1f02a6dc7e50f8553663199138a54f104410692a6a9ab0e8421e44a38db2128a82fc71520bd534e38d87670f8d53461fa8932a99f0ffc0e854ab8832552aa54c62f29bd52860aa9538a84b18fca12438580be0e1292bc03324ad1cb60e2872ca5ff09fc97f544f87fe513a1f7c3ef005a1c0c1f182c0a7c700cc7d0409f80d6027a784c03d1e1137c63228df0a55718dc9f152538082494a6e0d2ab1b8151d61fc94749b3b071c6ce548d8c4618944b7547b8806074aa3ad55903a540c60a09030a8e3258c3ab896ea2fb45f4461512f884a37226edcddb1b1e0fac897522f884a48baa37c0dd2a1951ae53e80f901ea03f47024dfd820a040c6fe52058032003c0644efd8c9620944139131119207a407e865c9d133bf49028e0901fe3a22937c04d0911487e299921e853f0a7c9378e09020a3baa140c2810e01515e30a860b0b4d515620a87c6a88b0f941ee835ea843008400980cca7d707dc9f554018c8a1f1a9d2c413274937ae2018deaa7fb53ac22253f787f2074a9f5c1fb05794f66311861f14b1330e661925aa7af1c0c01650318b0e40c2404c80902f14f0e2f78954a56306146914ddd8c8a463c0508ddc8e571adc958872aa7731acc24553ad882a553a9cac6230c3e33d29c8d13306ad2d1e31286210c3e2d1a5e9c5db0bce2f4a9bfc6210c3e28a279ac415288a1f1a714cf351c5147ee20991fb06c20d7c0fb94eaa65f07dc0fc8268a48b07dc9224aed816a2bb2979c64b10020792973c30306022682966c3c702aa446294dc31b24f710d41c95031863a40c293bc425088149be14f80f901fa38c2930c76d06bd2d3e31186250c422d3a44ac89524d9497e44391372859491e31186250c3e2d72922c1f904c5488e7cd82991fb5488635c8484a43f1ae4a37521d873e10fa191c4350f0e0c8a02ac15100a9481607c80f51bfd480e9019205243a3a8a1a5c5f3069548760798e30a40b03dc07d8dfea4073bac74481011c110a7e771829f1f8d47a605b80b315ed476e212850e8697176c2f38adc86830d2c1a051b188462d6279acf351d4603fc7184f35820604146ff4e299f8e52347144f3180ea01dc6914ccb81ba26f25e3c6230c422f1a651c413038a31ce8b893fd07e1316e8ab84429843192c43d4c118d1619fc3b74b5383ee07f45a94bab8be6179c5474b658bce2f625acc3fb2a0650b25a9c6990d0e480a57ecd9107f621aa51dc64b084a281e32e883103d11f5e2f987d6932b52b40f448598bde179c66c480f8bce) (ReplayFast.packedGroup 6 0x50149ce5393906211aa8adcab922b64e4a9e1c42f061644b28adc7e322b64f0c1e48ab8a78710342f98cd10c724d9c2228b9f13e6332406f8ef51f8a01dc8da806d00f23efc7be8e3d1ffa05c404392aca77b45a43ec539d8bce33429c9c5f319a1310e3c487850d3514561fd93cb08810cf619e862d224e331219ec3af0eb2105c1fd9157117604944838909121a33dc43688a7111e3314221843f05f60f54211833d188607fc13b82bd0576332438180ad0a294e0e1fc80b32a4651ea9b5c6550fc610c43ec533f824a209c9ed53358fbe1f8c66a8cb927320ebc486888f173e4a961fd94608fab195c3ea529f87660feca235163904e44dc9ed91630f5d49563ef84150f8547ee32a86370fb245a43ed51f180660174a5f8226a39b024c046802aa36b02840248016a3670c0ca5a943aa2d31b743e286f702d1258e0ca896286db1bdc36f869a8633400c77980fb1c75044e089836d063220740bd513b9202242c89887ff03d200369ed800d1b1d44ae06f84f90aba35ea88fc65325793e26026921f091a1af43e34017802e44ea7c3c01727f93cd600b91fa9e63005c79a4c73802e31ca651c01719450b7e00b82de9dfb005ca754b27802e2c9a6f8c017225504ee00b813a9123005c4484dc1802e4e0a6d2c017272535d600b8dc098ff005ca414109802e0422638c0171be1306e00b91b295b3005c8da4a69802e4ef2517c01724a9230600b88c082d3005c0b4469b802e1a6a015c01700552836263949093d3117ca7a499f8d920174019899f044e27a41d5808893d31a8c7c38806933f01743518033109621448ee880b04120ec404448098562496a02dc05b032a043c4048962932301cc99a498da9864cfa4bdc97b1c5e12c4716497b899612fc7f24967808e121a4b1c03300b602224adc117035601146ba494da6e6172a4a4c77324e616924a0ccaf17ee1c2464b493d806635dc46282c723e122fe8df83b925051a3636393568d0b1a9402082931f1116d6a09939d192111ae2b0911e88d310941fc862503a6209c77e936a88cf005c16082bd0142473211ac017086609dc18d91612a1607241f78c1b00563cc411a446588624a921b3c2930b690c8e009929e8053005c191912a804b05349e84017802e29a4a188a0d08ce119423580250bb6179c4c8898d133e195c8bd897b0b9625041d4863d1b4a45a40d68d9e804b005c534943108d228bc01288bf029e31fa012c01714d250c42348a2f0c9628343128029004a049488e8827119219742ac868c804b005c53480250d0a36941b348bf802e29a42ed896688d3005c534864b28622834233846b133e195c2e5816b223644c444288c7117e24f423494710ab219744ad948d2942258a234c469002e29a450689e92a764f0a49ec657002e29a4a188465127922fe00b8a69141a11ac23386570b9605ac88d9131118e20d443985c90ef650c44cf864b08ca252445f893da2f62b649ec893d0cb9252600b8a69141a11ac23386570b9605ac88d9131118e2214a18899f0c961094234862507f2197421f855928e231c245fca0d129222fc4a6537f824a44724adc01714d250c4232846b26fe50944ad553d86060d5aa9dc3f929f554e631e87e6aa6f0fd41d6843eaa6b19543ea5533886a1f6aa98c657274554b632b85c8a863005ca964a0d804a28328c5c3b723e9370e21783092315260e7de901705a63bca49bc40b22e91a5e3f091fc804b260c5348025126d1a16342869708ca370a517c5e7145d3fde7508f9f05323fda4b6c3c5286100964b68dfb13060094534496d92da0f2482d552f835e173a346d4710d1954b649b8a689db7103476d4007885e001a538c293093125b64b6802914e154862118440a713102c1849388949b29341249082a9cf04aca54547188ce1194a3854c786122932a47c40d08a124f600b893d14d151c604b84eca88f44bca01d13328c14d2e31283f92a014cf631183fb2a01258e312861f12c5267e32b846708d6267a91dc64923bf156c32e499f830a531a4a0c99f128116ae31d85aaa32f0edc22a499f8052267a4adc6250c42256a8bec43107e1455e1d7875907f622ec9d9890d07aa4d2a885c7e108b1440620593d2a1e30d542d250e3a2ae518263fc46508d631fa6fac41b03c129062048a4087230c4c1d287810721240e1fd89029b8716a43b88da588ca11ac31e85a495b30714322916894c3370c8ef4a5995320742520c31b076e0d82509c3fb2a6d27e618d83b7085a0e4a4b7c993115a209249ec56114810d9e50983670bce29621b3c46708ca17cc2ed893d14c245ec0aa8367030a25bc0b5899f13f20fe488d913329f529262189402943b0c248cb4017a792005a4c1d3ff0c6e005e00b8a708d1b2874234c4ad0d1a1a14378846513062b642338df508d2292268ac6570b952b6668a898294a7426c81b82991d692936217923a9493119452484b1097a43c2524c46708ca438c2649100946f0a4c0684a298d9a411a4eac43515b1261e25f84d50996436a4aac6570c351a4e25884bd1cc9184e020910a837b132473740258bce294a00bc7ab005206f400b896d0c72511a00bc6930d0a005c2328025038a36944aa86130ad2032c4ad87231ab614346d84613838a184c34286970ef251c43b78db4837b119c23281bd130e11a44c1c46713065472234c46908d6)))) (q (q (ReplayFast.packedGroup 6 0x7f41c983f102d607547a583331346272c4f28977084a0d5c5ac88850bee4cc2042c6870d320ee41008771032a008c1b480b1077a0f04042801d129e10cc07481f71f4e005401180c903f607140fe83f103aa3d2c01e82c703f23eec0668ef105de018c12e825b0442402c71c884b0d4646748ee89350a960e224a7c1f91f762e747788921061e3f32490d2e7059226f21c4c0f901f63f34800825d0a56402ca898fec84030054011836901620ee41de83c1010a03240e28200832b0054011836901620ee41de83c1010a03240e281950403106c490419587720f044a78751002a008c1b480b1077a021406480cd0c86255c0ca89e50eae275c2fa89cf08f2178c2d1857f13b506561dc83c1129e1d440e283bd03ee0da43ac875d141e2954181838912ca097421a917103aa08049428f391f4606543c98f6b071a3ea2100c50503f2080419c8e171e763d1c02e80870d92287c11384791096354c7a04965838a07dc7cc83391e7a0754490c43522e10e260e281fb03ee096c1308f991f920ce43c98f3d1f9e07541c440858d0e1a64490918f0ee23aa4042895793461d644dc40858d0e1a643b88ea9129e25944e589570606021474d825b1bfd25963ac8a0f06063a6c12e879f1d49253e48d8759127124860fc8e9903ee3a5c00a802702be3a4401e894312ae253c49083031d36097412d8ea51bfe1b2402e917f044d255e0fc8e9903ee3a5c4e583031d36097412d8ea51bfe1a8c364805d2649253e094894f06063a6c12d81a31bfd250e4d189190252250a49fc7591f4d1ef60e294908163255c4db80b3016202b421a896522e21ef44a2840d137a25d42128dcf110a44c4a1a89be8f7b02c44ab89b7016602dc17f8b9d127e0ef43de898581ba03844c2493f886a02b40fc801d004e07f41ca83931dca1e3407980dd031238ac49f94c312fd25965ce949d1b3e25766ae825b1aa9255e2198823136e02cc05880ad0d2a1a1c0fb895701e625748c787252446096c7cf4957886626dc34a8687003a008c4ab8965241603a46b789a70e49259605889b712ae02cc05686950d0e00740138725231e25946ea8ee50782062449f948102e23b624d3c7bb22e1255e00e81f7004603a476f82991ddd0eb68ed8442816302c44db428b92320ecc4d340b1873e07e40fe8369051628941ca839323fe07dc61380b1015a005400e83ad01324c2c7fb89570532389449a80871431255e1cf868f03f207dc7d28fb9258e212c8ee90612022451499743ad83f607f40fb8473075a0fc2493c7071f4a0a447e5470785320a547cc44739b2e0a646d843ad895a02cc05b80ad03f200740fb8023200e249c4b48413081a255c23c84ab1fee274414c8f971dbe3e7478283ad0e0e224c23943ad927227941d68a0e93a307e400e81f700463e947778fb91fd63c14449918092af005401386431209249e4ab8927082610344e883ad13f947fe145839f144a309c05986950d0e00743929007293245c27cfd4e91c49309e05980f3184e03d434a868703f607f41f890070e4a07dc7cf82991f32389412f91fea00f105420d840f128e52041d6894e9f3f38d47e5825f0f4a401a613c1c512bb24fc06f895c944b02b40fc8015003a07dc2168433173a0c3c1318997242613a404c47bd861e3b8a145c39f03f22894145929b016607f449f81f702d606144b2864f0f7a0d740aa85d512c1254e219830e8f7b02cc204894f084a0c0c9c881e685172894059828b012e254c3de81850bbe25923dec39f03f207f493d428b873e07e40fe927b016228940598947184e0ff449f869502d606144b2864f1f3e0a64145832b0f7a38e471a931b0f6a38f23dec93f01e60794419893f03821a543438dd51ae235bc7788eef0fe21c9420f87bd22e1375600e8dd49f3f00740fb802329ad309e0fb81f9073e09a40c9801d00460cd47cb8e2501e6040476f8fa101ce415c1638c271f3d289605693fb25ea463ca508a25297f27943ae8a54944b02b497a93fb073e02dc00e81f7004652fc51294c329af389407980e91dbd28964e8875f1449530e0fc81fd0c864d340ef81ab07ba0e4aa5fc335295b1d5c4eb54a1815a4fec3438699231e4bd43bb869503ee3e9c14c872520215246216840d22e151ae1f08700a3eb1e243ea503b8122083c1314e8f8ed640ea6fec22b23e929f653e946b1bfa384407f8e8ea19f1e743ca90cea91b158456d53238cb24c8c56954838ac22f3aa38c6931cc150c600c800f0195453e0bb83a50f0210a48a75413a95a079a9fec15529b14f4618d83bb06c14f2e31780b528e94c76390931ca66b1e9c31488149fb33f843cc8fd8a2b7109418094d728dd25be4b78378a0bf19342af84910aa909fe13f905e999f04948ab481ba86a158440d44938ed6124c5db48f78c421594a80433d973e0cf4600915b19720c0c1fb842527fa110219ec33d19a2449c662862122b632e4a7e8cc8867b456c65c93c919aa0fec19e8ccf173e1094a658ab9283a31d41d793fd28c10cf65cf93c919aa509c32a915b197207149e58ab9283a31d419e93351802333418188f722f615fc97a852319894f2e9e48cd52796504c9e88ccca827456c65c84252a6e4ff64429131286a33229ecd133240d4f4677f8c74a797456c65c8d91121a223c1fd83b328c22e7a9cec6b12341456e8ad8dfb199a) (ReplayFast.packedGroup 6 0x26844bc8a54869f259443b898512d21a1c00a80270d3226f44b4898510ee25944e3841f069e0d346dc9170938f0e7c1fc81fd03ee10fc4be88870ea2209c9ed812529b20e241a6836492cb0d3c43b898512d225944d0c4251339259649c839f0ca60fe421f8979110e2954413857f0b9a05ac4ce94130bee26840e889138ea2244a1a7c877130a25a41a7839f12720fe43c689f512ca26740b794130ca2290a1a7c877130a25a43438015004e1a641a789bd8ee2057ca6c8388869f0e7c1fc81fd03ee1e341a68965087e25f44438751104e277c1b2434d869a0d3ca6c89351bda293a4d0c3f912fa29b243bc98510ee25a41e3839f0d0e1a643b889a1134e0fe44de8a5512fa10944c449bd87f226f44f287130426209c1ea92c2937b0fe44be8ae3084a25da4d0c6530c664e3ca6c81ad2746208c3bc48779342261434386990ee226f4329868f002a009c4e3825f0376059c43b938f251e1de24e3c6870d321dc447849a58d1e1a1c0fc81f7134926be1d783a9138d25864138960934307e44c289db07ba4ac44b289690d1e1a1c0fb8a6d1342269617d8d8a934318c41fc8441144a2d624c2c98514da26844b449a387f220cc89882d5110a0bec22049a193420fe452d8999084a193ca09897d02d605dc4a789fd13e526861cf83a9075e332c4d0828508721a3c34381f903ee0c3c6c549a199961a3c34381f903ee362c17d8d23134226bc4d189a5084647cc94d888502d625c489892d09a47354c4f04ccb9996348c4db4d5388222862691c68f0d0e07e40fb83071b15332e3188c27270526164b48985076624d2613c425133126161fc893514b6511c4cc4389930a0e24a844b53877237f2512c751110e4cfc1b14a1983fa07dc1afc35f2a520d7222dc12508b5276e0fe81f713b50d6600a802708f24e9ca72835902bd283e89b94f093fb07e40fe81f70776348c1ee89db86ba05545a949d18c46273e1fd83af21c622ea4dfc6550ef126f60fb868f0d0e07e46c549bb93e60e9c49a47078e0e3a5c1498e9a932f188ca16497da9c210fa4bcc3f92ab2551a4b2c425084225e24b0d3db12270494a6c42cd85a60b34835485b8c462d621c4c389122624aa1c4c38910b6275a4abc0dd1e2d250e3228df49233246450449278c9651ba3a2c271246513be21884ef03f607f4207894289df1a1c34c84ef0e8a255c204840d089a25843b88927129e24d47b4896513c125861e4874492af07ec0fe894392c20fc2493c015004e06c40af4745936e11444938409081a1a644cb82d9002a07dc011894f01921d1414c829520791d1675882931d7113be493897d1376116420684090d0e0054013869903ee13bc3a287711286255c7e882931f55250e0fb90b720ca250c7b449bb92fa115a4a1c293128525f649381fb03fa25f41f8897d08a207dc0e28687002a009c34c8d971b360a4c89684ef0e8a255c3b889431e95269ea5f89858eb252b24bec44d248925960948968924f00b4493917089df07e40fb84ee924f103400a8023019210244b2897d132e1a640fb8ea71fb63e9449382d913460cd4808497d881a102400a802703ee0f243a28ea71e92249c4a149658d2a1a1c3924961802a007401181c50192526a4a9c1fb03fa102c9f593d707e1253e4f0875914d9246e390841927d5244e48d81311225216e094896087af2424486885b111e40641eb843c928f51844cc4921a24e105c39193ea92330c0c4db4877802a009c319863902cd208e347801d23d91ef621b8822871304ac096894685170a2c1c48f63098e3d721c4c4b509763d7a145ce1b1c3212bc70e42018ad2198a00fc0150046032406d801e832b189c27c91ee816315a433540858d2a1a1c0fc8015003a07f40fb8023016202140ca8751040210d41c9838906be3cd41b18415081203240d58e971d3a1c94753828b05263a6c12f87a11d490e261c489e08a97071420d91708713007401180e9010a07e40ca8201071210cc3a881fb05de097c478438983ee2e741c483b5930a25d406f89be87133b9419a8ede840302140fc81fd24f607dc0fc8085032a02c41b482011d2e3a6474e8dff0d560cd40198209107a211489f880b258e4b747508eab26160d5e256926c840302140ca8751002a007401180c91e6a27840fb81f904c6005401180c904020e243de835687131d640e2868f0d0e1a640fe81f708660c2c50783af1f36224419c81d51e7d08060e2841b0f7a08020cac43503290d5e0fc81f7061e098a0cac0b1002a008c0ca83570192356c0fd86990d0e0da404281fd03f20e541c983f125823a7474c81f71d2e0e247488333034a152c0c2911903760e6c75092c71096213c3d291dd10ee3a948e783b504be0c0c74d454b9236244c48c876b22a624e21c4c58b06b216849418e9f035601043568dff0996225496a435783f202140fe8395038a1a1c00a81fb003a07f40118ca307e2106c93a4195810a02c400a81fb003a07f40fb80231d5236d47ef8fa701921ef479a81951f9a0d5c1f881d51e960ccc4d1830313950d5e0fc8fbb08662e744908ef0832b005401180b11d5203243de8db5032a106c100c95322e1065617d8023002a021400e80b11d52032479a87bd1fbe06542198b9d1de208041d78ccb12f908064bb80dd137506560118015003a3cd43de81f71f4e3f7c6da81f903f6)) (q (ReplayFast.packedGroup 6 0x65480686c9055e46a497d90171de64c3c383c4d70b73041480142af8066212c89f91dd055e4c0ca8384ad1d5614c48094195813e4b5c7fd40eb8d9213346bb913f055d027e04f80eb032a38ec25d84b520063fbc92188d6832b03ac0ca84b11fdd06560758195096e400a0cac09f0d6603ac256806b28f2490c8098eab040e20f489f91a92436405a075c09f05f607fc0758e3b0e62400c27481951fde51e49219013057e1c1c6094195813e03ac71d848f032a16e41308fe081d7041480180eb11af03fc75541c391d6405a075c033013e490c7f786ad01d620f444980f92a0e48a48c08ef320260a1428289ae81d71b4c035913f044a070c16380ed1de5027e80680eb0da63e2c04f40eb897a403204fd00d097a3aac35186d300d636dc6dd88f51c7600cc157913f11ae35dc77982c7014203ac03a8f7b2482027c04442af8d460aba47ac6a30da60abc89f904d25f63bca398c6d30e623bcc47a900d0d4641447c588d9209a3aaa47ac7311de623d47558043209a20f444992531fde139c298901304c21a9ca8382931fc200f41028f4d066a489c80d48f59e0e405c1438fef09ce1b4c7c5900d0daa0a1c9468fee8b7326ec369806b12b6212c44e82272a2a49322dbc8f5032a01bc04c8261035626ec7f041959ff609847bd86ad1b6e36ec7f088cb26a20dc442592ad233a47742db85b91aca460451b904b0aba06524ddd02b1e9926e603982fb03fe08746b484db201a026435188fd04ca06bc0338f7a935f496c394944d019d269e12d89a58f4a3f824d0c1a3033a3d348da8f7a933b18b427c86049333029428f90b08a47071432b857f0a4645ea4c4c41b2801261601a84cb2431065e0878375032e05ea490c65713091fce1fa892085bb0fd416e42fd85fa1fca349c4bf0d2526160c2919492ff18cc9f04233881608ca4bbc42d231525d6319938e80cb12e403249718c82534a4b2c3f906f12586358927492bb0f9c6e04953867a2ca24a5c71926c9251e26f932c86ef109c1bb45bd8c9a16f24a2c3cf1b0124e620792aa92572c9c06d49218742312216ec42105b91fce21187f29237104c7c3491587ea36b2488c405251109fe32b8fad04fe310a43bc65718861f62411c6570e4f103c21886978fc24ef434b4579829e33da2a5c4252a79115e3f3920a85ab1f7c8fd4027936e009c20582fb05874fac381802d03f707ec0fe917c804f009c5048301138507b605a933a804f009c4db84571411009e4db82d50872152c0e582c30a96072c21c81fb03ee0bec5368631004e1c0ca59890b0ffe363c05682bb082207b48f08934804f07ec0e58439069a005401381f7057e44a4056815f03da363c417890d22961d443f392868a970bec34a8687003a24844b442d5936e10e40fb82fb0a960b0c4b483f914da0b5444389a5073e251a2a5c2fb071307ec0fb84170576031c9f586950d0e0074391410782ee3df2073c0672352405c9549008803b00742bc401f87420c4c663401d8712007c2a5801d060210dc4e1401d803e463c056854b01ce0fdc00f918f015a152c20f841b279228f42b0881b0e4e25c4893801d2a81039e20f8441110a222c8988813147a107c0839435086e25d200fc9690af20e2400f84691331007e2bc8389003e0b0c0fd81f7015a02d4059850f01ce25fa287c3f9084a192c9a5844101ee143a2bcc01f1411039e4b8841901cd0e269e4868f0d321a1c34a8578803f0e2400f4727a31e1a54343882315a251b4393401f803e115c18584ee88af10bc1848952803f10c43f0840f22e22e7400f845712ba1152083c561020d208e9f3801e8edf26bc221466d92d251044db460387fe0de21c4c4310a950d9632a87da8587005401182fb0586246448d80ca858707ec0fb82fb0586246420c82ba858707ec0fb840f057613ba073c721058500763e8844905f607e400e80230fce10dc3e6843501ce26641b28a05138227c44c180dd075200046b88ee113ba0deca81436587120d9450443898ac228f21b2d34b071225148c780ad06c90e269a5864b03f2260c06e8359075a3b840568373231e252a1b2c9c306b3249c06e8602869f03741d641ed93960d344ee89e512d20d3c2c5894f122207b4a848997120244c44bb84250c9617cc0f4911b00c2043c89d434f869a0d3c4ee85e713ad0d3e013801502ce0d344b4834f14d62b8c525434f934e1a1c34c87770cda29544e88988869b21dc4c28969069a0d3c1ac81f903fa0e2450c836503ee27cc1fc84210dca28944be4389937607e40fe8a1906cb0f741b24359869e21dc4c289690d0e0054013869913790d3e1a68877130a25a40fe81f7127226841d98359069e0d7409283f903f207f421f8885110e44c441381d10bee290c4ce9209240e504c4fa8ce313890d3e4b4898510ee0d3449c83b306b210441a789b886cb1e341ca435992721a1c00a80270d321dc40af89e529b204a44d38f5a869f0f8c43b8939076626144d0865312d237ac4bc8a3114aa18d42bf861b06b217d450f434d873e21dc4c289690d0e00540138699069a1dc40af94d90712259449c434d92d2261443b839f07f20d3449c8915084a518457e897d110e24ac3a88960869b26141a7877b0ca60d34319857f223e1de441190f1271d0d361cf8877130a25a43438015004e1a640fe81f702c21dbc1b2834d12cb) (q (ReplayFast.packedGroup 6 0xb1c075801100a214847d48351049e37cc7e7912725f6059c32393051de514861ab880b11ba1b2402984ad26ad0d5e02e8053095a020c00883571f5200cc04481930a4206747bd80fd0a83045c02884790a56149c482920e8a43400c06b831886af03ac1278fcf01fe3aac11d852b0b7108ee07e801081d7014c25680111fc208ec4cf8fcf1f5214841ab8eab055a50bc07545218022201489f879b0f423dec80d81171ad650bc893948486af00bc1ab423b91ae1504290807f0475150617d86e9010609aa299cf7b236a3bca290cfe10106014c374801109e614ac6b580ea899b1e942e840fd9ad603f211dc1f900a612b400884d72006133480b86c50a423f3c11d8fa926ae237440580fb1de6090c7f081a71ee603bc7bd91b51d5514863838052899b004426685a101f9133607e87a51fc2090c7e780530dce12b400880511b721af46b58505099a404c63f91e30a42485c32b91aa899b1a7c11e8fa90066541c149884123ba239446d870f0cee1baa029c011244e03f2008c0531f9e150c7f08533002240340298fcf0a863f842db84cd1c763d340188db71b761a8c3468fbd00ba15047848807100a05ac8ee913f03660824113832906d20f2c227901e8d1b014c7e785430ba3090c7f045b78d9213822a1c0110f4a4032299c24f1f5113861218fbc89a747147de44cd80a63f3c0088305934e4032029c01100a6134c2668fa881fb1e7c80d405389a63ea407e8ef30022403471d83050a663fec26a8fbd1c7640342a184e100a61b7c80b45438b7238ea299ce3b0b72004480684c1060a3ef402e8f4d09a63ea407e8ef300a6405c29990130a8649e2299c6c10022403429486f70e461e7c80f87b52035014e02e805311fa03fc34f8eab202614cc15b925a8a872374405931889c3135c94c42a5a03e0a9480d43058022403426983051f51134e07e8ef3002240347a6803d09a6174480984e111b6477498188c51d560a14026853324b5138671d900d0a8613847fd4543813e3ef480686e70b6e150c37382ed25a5174671d809f1f7a403401e81ff05f6541c42291dd1016236c2708ffb0dce16dc9ab89630d8a3dec80b94891e0516de256929889c3130434644d3813e3ef480684d323ba236c2db84e11ff516de03b902e89a74c0c46295071d560a148098533254503f6008900d09a63ea435180fd01f238ec26d84e51ff6400c03292b520a1150e94e901689c31b1c25e935681fb134c7d48011201a3d3401e80fd013e3ef407a8eab09c247147fd44e1813e3ef429890132a0e20f49158065200623b412486bd21a5134e07c8e3b0022133680684c584aa26921b3cfbd060b08f44d240fd81f238ea008c3051f9e004477980fd20060cce92180f51d5503f61828fcf002203f47794305860a097c71d43058022020c18c82af9de6490c0798eaa80233d34008807500da01e403b8f7b1c763fec7de8031293d00468f280111ff50a5e1298fce802300447d482591c7609047de8f4d034600c402e949f051e12fc7bd85af0112201489f9147258e0b1c1b4936080233d340088fbd048e3f3c157900324863aac07f8296855f3d340088fbd048e3f3c0828297849a38ea008c09f1f9e097c71d80111ff613648909057200609747f084d1052d004604f8fcf04be38ec01e81952006490c75581a3097e01740448039100a404c782801101e1070e04f8fcf04be38ec019807500f23deca4f8ffa832b027c7e780d7201a097c71d84d101ae403404f8fcf04be38ec12e8fe1034e00cc02e8089100e20148ee913f2456418480d81c31e9a489c26c8ffb1e0a451c92780a10329070e06b900d013e3f3c12e8fe104be38ec019805d034e0224402922b100e477419982090cde1a9c4879013058e4b5c7fd924f0a86070a14bc09f1f9e097c71d803300ba069c0448805245616bc92691e51ff5065616385431d56405c01c88eb2025035e0ca8eab052e38ec267806d013e3f3c02686c90d461bac46d88d923ba44fc8268ffb09b6026412d8fe1242a411c06b4297832a3aac04f8fcf0142464480986a301aa36dc6dd803309a649e447c88db11b20b1c8ee913f118a082414b828d26ba227c7fd807924cd065607381011c7503ae3d0901a81cf027c4d38fce81af3d340d58f7a813f035c7f780eb1c76027c7fd81951de6525480b80e7200635a48068047099e26e20cac0e701fa400a073c0eb1c76027c7fd80d71fde35a480686a3128e51e480b901305960a4c37980e71de64bec425884d11c6477443292e90e1a541c10283050c5a00f48ab40e781d638ec04f8ffb128e405c06b8fef28f2404c3798d69008e136c03982fb03fe087494c826501324d0c345867f036206bc2e884891ef615fc073930906ce212a06bc0d7032a400a06bc0d71de603ac71d809f1ff60abc80b930f095a1384143900d20463aaa157c0d71de603ac71d809f1ff61b3415782871d56010c7bf900d09c216da157c09f1ff603ac71d8073095a13148eb900c832b035c779804101d638ec04f8ffb20ae251c8069017032a23148ee88db09924c520cac28505260a448098eab0a5a4a8a06bc09f1ff603ac71d807300c603f48018947202e476406b900c81d703ac806809f1ff603e477990570b7103ae0ca8fef0d5a017404f8ffb0d92133434280eb11fa404c16394a3202d065602e809f1ff6) (ReplayFast.packedGroup 6 0x44a60802e8077005c806803b1f9e017c7de809f00a5017e01d8fcf005e005c80680111fde01943638ffb09be400c03490130a0e29c402f4069802e403401780650d8e3fec26f86c5202e005c806879f054901960088fef002e403403286a10dd601a48018f011d561fbc46d919d23ba1414017879f204a406c7a680e31f52025c0688285008650847a9406980223fbc00b900d0d42236c8ce84750b162364915802f09be3fec3cf902500d2406c7a68f7b0356256c08b88471f5101960088fef0082017e11f8fa8805f005c80689a501d63fec02f80f100223fbc00b900d0d4200bc71d809b233a040480986eb11b244fc01a94c90a0a544c2c591dd00ca3ea434280d104123f3c14287090652090c68b85711f7a24e449e406581d63fec0088fef002e40340178e3b01fa406c04d919d2a26162c1a9824f28860192080c0fd2036005c80680111fde00bc71d803501364674a6485052a26162c073901e81fb00bc71d80111fde026c8ce904e80cb4a6403240f1802e03c4806405f80be407a078c6c909a5017e0178e3b00223fbc00b900d006a026c8ce94c92006142475588cd20261414a8980fb1de6017c7d4951106a1017e8ee80111fde005c80686a104121d7480d87b500bd03ae00b900d00223fbc01783851c75039e3da8d628137026c7e7884b100e00bc71d80111fde005c80686a10f3e1e9480d8fe1203e16dc22780d7257226340c98f4d06aa090c1e58fbd06d2089a06bc05d09c1026e46d80111fde00bc71d8017201a4c5407c90171de64c3c1c28ffa80bf46748ee91811aca0344282858b050a1caa017c017201a00bc7de8249134900be00b900d005e014e2628fa88077005c182402f802e039c8064017802e38ec01780531f79005e00b8fe10076095c7d4403b805e3ef400b8fe1013e09747e74017805e3ef40088fef006a017c00b8851101649b200bc02f1f7a00447f78035112a00ec7d4802f1f7a01740088fef006a005c7fd80d71ef601f48ec904f2006406c071866f0d4a089404d901281c700447f7922d204a141c2848f4d202635fc75540d7802e3fec01d8fa9005e3ef402e80111fde00d41b890470cea0884366922d058e405c47590130a0e400c129905700cb01947e74017805e3ef40088fef006a005c450880d24d9005e0178fbd258e0dac1b49147058e232c7bd803b1f52493492785af002e404c47593611305005e02e80111fde00d40f886a5272e48b400b880724d9026e163802f1f7a094c47592c51f9d005e3268f7b03ee00447f7845d1b6e36ec23890251e9a03f402787ed0136038c00b8ef2807700bc7de805d00223fbc01a8db71b761ab402f8dcb1e9a035c4038805233a477489f922b23023594068820920c2189c195833101d6400c01d90571ff6451c963924d249e09c41b785750c9a13e4993403ba0361ac414280111fde46042828d65245644fc0178fbd0d5a07c422e8db71b763bcc07892db202600ec14687051d5637948ec8ffb0da6451c92687eb05a215d4440874081fb15dc08a8dc481e33ef480b898320b103ae0088fef230214140178fbd013e3f3c0808a0d1d56404c024880901f63bca06bc02f1f7a00447f7805f006a49b202fc01109963fba017c0111fde093471d84cb00be3d341208fa9049a38ec1258fe1048e3f3c0fc80ff1d5603ac40391dd01ae00ba075c0f91ee614ca06bc0111fde09047d482471f9e093471d80ff1d5600d4a8380d120260a1429689af00cb03e4779405f80223fbc1268e3b04963f841238fcf04823ea46c28845101603e4779805f1ff6415c017405f896a0682017d0031c76041411d4011805e38ec008900d00be09347de405f802240340178e3b00a7097c12c8fcf013e3ea2008c0eb1f5200bc71d805309ca400c256805f1ff61b1c00880f111b248ac03480651ef63bcc06b8fbd03f209148da8fcf1f163aaa078c0eb1f5200bc71d805309ca400c02f951b1ff503ae029802f1c7600443cf901b0b4235aca17835b224e025c0b1405f805e38ec6b484db00a64032017c0eb201a03c47bd802f1ff601f48f2402f802203ac806805f1f52095c7f080f11ef609047de8117034e07dc25f80fd1de601d48da8eab005e03bc14788050b5e44fca3940fd80be3ea4075900d01f20a5a078c0eb201a017c7d482571fc203c47fd88fb04823ef2078c01101d6403402f8fa904ae3f8426c92270f46406a02fc0eb201a017c7fd84d923263ef48c38f7b033a03c40e191d681e303ac80680f1055e400a078c01101d6403402f8ffb23263ef404f8fcf00ba1364913901b00661344044880723ba418412e8fe080bf03ac80684bf00be123c01980f11f7a03f47bd85b1033a0224403880523ba48ac03484970d96405c0ca8ef30a8a400c199823b848e3f3a0cac24705da3f3c4759507202503f60788fbd002203ac806808304963f8407e901b244e138c801831903f2091c8da8e071f9d03c600880eb201a12fc0198051293e1b4c7bd81952006490c0788eab20261a9c1038299007220f48f88193227e0da407991471de60b1c74541958066527c7bd80fb1de601d40ca40fd8d5600cc92b8335267103ae00880fd0476400c0758fbd099a0d460828fce8477014c25680110a5614a4755901304763ea401c8193033a15047bd423b86ce03ae029823b08f20d5c402913f1aee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x141a1b6c42506d9141e2f58a1a86db037c1b6417ba69e05ea277cda71b564b5c6d744e187d20f8c0fb44d9886e07da269c47f2895133612e825b09e90e76176839c898b0c6c1dd924886cb0d944cd431988f20c643a892cb29ca1c0ca93920c88eb230c38483899212229c28b4385883607da1b6c45f08c219448e581e886cb4f241b24367a38e14421b2c4c50ad228b426285690ab211d41b28367071218b43d381c108c611841b68605084a20ec6e49209286a0e12262c3650cd5125e0e0846308c2181441d81e688eb0d94335847514be0d941b3845f0ad228cc522912b02de482c4fb447586ca0d9c22f846102e2195423a8663148a156406f8d7a88eb18cc2eb8a5686cb0d94537447382b65362238c3b325490d961c4836488cf0ecc57e436586ce1f8c32a844b06ca1564238846701be28fa238c36d13fd0d961b2865507f6109423380df0766532c57e941302d605bc51a8a39232a27b2233c42507f607a489883b3266d0e1651c920b13d90dbe3ab8b58840318d4100436794de0e141b3865508950d9633581c10caa1f8c3328779140218e4233840706c90d9e1c4836706d728fc2ae8a2c86cf0704231846106da27fc511892906de0dac1b39335115d0db63d381c108ba118c230862d10f6228c28880ad14164d9c1b64385871229bc32a844b070a1122233c7a708c61184314887b10b9112e31a91bc88930fec3d381c108c6118443d8885120251843d1942c876b1e342e743898ca228fa1c2c62d14590dbe6fd836d86da18c4316895886db1e9c0e0846308c2181443e882f0ffa0dac511884312bd0dae22f846127ea153a1b3c7a70382118c22f8461144e28d4316865101be4da443e43658fc625421abc43503ed0d561a980e101ba2f3a1a9cc5d01be2e021a8c6e313210d363e482f886670a9c1a043318be62afa195c46108c6205218cc63b2a12452c092890b1bbe4d22182c3a907560e9455642e387f64d7ca1642df8c6e1f1a16ac06b09621b3c95f8d6482c301246ca816085a30c1c6e342c58f560ca43ac87731fbd0b0e211830124010abe3f390048553106c6ee40158862103c3208014854b00ac0af8165017645e214cc41703bd0a5e14b829914f204c45644299825204b459e4297962e2abc0958c88851f010c03692590112459200ac0150d2d09fe00a8726848f00544114241802a21da11fc01504fd08ee00a91b4846b00548e641fd802a0db20fdc015188507e600a916883ef005416a41c3802a08d20d3c01508cd00a600a802883430054a874195802a246a0b4c0151e61045600a85348213005416f4105802a3bf206cc01501b1040600a892a81fb00546f840f1802a3692077c015210d03ae00a8c7081c70054a4940d7802a306a04fc01515b1026e00a8a68811300540844085802a235203bc015118101a600a816880bf005434d402b802a00aa02ec0672591016697087c2803b163c7c74015803a016400a805d0712246202ec01500ba2e741da8ee280bb00543de40278c724a5200ec01500ba25a400e8069002a07dc3f38fd11f56009c02f8a6c80d3282400e834c80bf0a44149933a80bb13bc20582c280774f648f940238c4611aa00ac01d14da00541fd8407141201644b44015803a29b417d806914ca0054504834d0c72008c22281250076449c515862d22ae2784a0e8eff126a293c1d98c5b1b2100ee17d801d00d2299400a8a0900460c3c504805d0699008e1a68a6d0f4e1a54343869903ee104c20b89e1129e1dc43928085136e36cc7d3901113e60a343b784210075005600e8687002a1a64011805f08121034205894f0ee225a406489b701663aa202fc01d0d2a1a3c343869903f60fa403b83090a920ed402f4077838a1a54343801503ee008c39280c9136e11cc6ad406980d2282402c8069141201dc1868969002a008c06489b70166356c8b884491d5901de4b481bf00d2282400e8a6d0f4e1a5434381f9002a07dc011844b0812102c4f08725019202144db866d13e602cc41283131d4e3a5c74e8e99051a0dbc40f4069803a29b431182fb184e110444688a908d628f202ec1c500b9019621b836480bf35bc8b8405d8d1e1a1c34c81fd086e224202cc40d038a07ea029c3af120500ee1899234806b0844aaa402f8f2a004200bc7a90f05004600b900d00223fbc264803b006a004400b84f1005d00d60298fcf002e403401a85b7134900d60298fcf00223fbc01d8e3b006a005c8068059109621448ce880b2a261e942f68fe101ae022202cc017201a00ec71d80531f9e0164779807900ba017c75580ef034e3f841218fbd22a235da02fc0531f9e00ec71d8017201a0b8c93393171f7901760088fef002e237c8064059802e40340088fef007638ec3cf901b00ba544c2c588df007638ec00b900d00223fbc02c92511e9a03cc95c8eab0326069c0ce80491fc20b147bd405d807638ec00b900d00223fbc02c80531f9e226440687f72572069c7f0901f049e090c2278fa9127a3ef2029c0531f7a00ec71d80f91de601dc07f8fc51d55014e0088fef007638ec00b900d0d4236e402e809f11fa3ea480b81f700a63fec928879f1e9a406ca1786bf00be49e4809901f06da0ad415487d125c1017e01d8e3b00223fbc00b900d013e3ea40fb805d11b2237489f880b25f64ae407f8ef313423aaa029c03b002e) (ReplayFast.packedGroup 6 0x2b4a2b832b119219742ac8867121600148fb8017296604e65198113a3be291200bc09f0a0e1894325846108c606fc302882f03a60cac464865d10ce242c002850b1466005c4ff8139085227ac520811282730014519809f0a0e1894325846108c606fc302882f03a2219c485849702d6066449481b5078a044e8b789d2802f027c28386250c961122002c677002e15fc31e80050cae002ca2c80090f861d8408987d523ea03ba089c1f903fa1722004c6570011002e32b857f0c7a1efc3e2876700130f741f1824128a61f6a002c197084a19dc00b81130a0e192c04f8625037e118c23085f3000a20cc8988815110a10fc3d284ee800b141c325809f0c4a001432e86770cae109400b857f0c7a446c0b592af27461f243c680091266221c41381d1024a169c2d287b50342445c27e836a801315fc31e809f0a0e1894004953b110e209c0e881250b4e1dac4f140098c7a2724747891e800b109400b858b0cee16bc04f85070c4a002c0048005118e23244679131104e223c88d81d1126653ec0bd8138832f19dc00b863d048e282a089c507013e0fe41ff85f30fc218f44918e8f1399005e04f81130512005c1fc81968513044c2128196802f044c0cb86770a0e192c04f862508be005ca0984971b1a36ac2e381358f3a004200bc113032e141c325809f0c4a06fc22e846308be11840b5801705120e7c09a81b5037204940e8882510f6369c1a88daa8513141c325809f0c4a0a2200bc113032e141c325809f0c4a06fc231846100221e7421f8885110e21ec41381d10022044c0cb86770b5e141c325809f0c4a005c144c43f110a223489888a90cba07a407b9474832f141c3f08548802f002433c8375032e208400b411388be3ff422e8ff10a0e192c04f8625037e36fc19588c90cba118423186051076044c26d8289079a07a407d8e3c826b04d42834289813e141c312864b08c2118c0df8dbf0c0a20bc0e9811309b6141c325809f0c4a06fc6df832b119251a432e4113813e141c312864b08c2118c0df8dbf0c0a20bc447883b10ce19dc2d7867b00121a343438403017207442e8947b084a10fc88d9277034a0a241ed832d022517462d785070ba2179431345d193f6174450a468d8832036c24292210d7a1f02343c507135a17944d4467794ba176c283410d813e06fc2318461021919d61fc81770c9e504a339c42528e919be2c289b481df1f6ca5383dd01de186c37c87c48cb7108c5ff459782520ec48b34575814a00aa1b2c7e7015d027e1b2809f14cd155e8e485568a2f45b400f409f813e25aa23ac3f529f50e262958540813f027c2f38a508667106c33b8dcd0cea250a156c183231e030e05e80c30055082e3e481f881a71ac43578988813f034c04f820b27ba176c52f420b813e0ab48bd847f0416060c0bf802b0afe18fc0e286570c36029497a42ad813e17bc8bd92930d7a053c51089430cda49ba105d17b029e195c95793a306a206ca04fc5f31dfe18fc0e2893b123a50648c785ef0bb62494497857f0cae091c30d8923122e029433783f50c96109404f93e92825034e06985f3026a3bfc31187a708c6118448e88bb1202245c0e08c20826b17cc34340d38c46117423084750bce034c77f93fb015a04d448488a70aea144209ac5e701a63bfc0a68413055a4f444f793fb08ea14140c98623038a04d4975896d06c628041cf83fb0dca223451a88a9247504d6194845d001600143398f411fda04d43fa88450f2a1e8c7f888c300223f4c4d6820b0f9a0ccc7ce42ad8bce034c9fd80ad1dfe0534209832908ea14140c9845d0016001433987510b2e368c7a081350fea21141c48997209228044d6820b08623e7415691728713188c3d3845d08c61184480890910f6229c32d851081a70e243a884750c461eac22e84610ee646e40ee92f507e602b43d78909114e145c069870913550e2623a86230f4e118c23085db0712276445d8759121636cc4c5864b10cd0e268dc8dfb25ea4a4c0568a0313621c241c44597809a49722a1c8b70b2d11d623a85430c96179c4c545498bce28022a1c1930c461e9c23184610bce289c2a489d913161a3445d44759bf6282c0ee83f3029e188c3d3846308c211d40e0864b084a125c43d816b110a48740da4475a5ea02b48dc86230d1e150c23a468f8bb6263a346c1c127991a1e2f3892c8d0b18fc89c467780a2489c9e789888ceb487c4c4466f875e0ecc48e466d8a46053c4a146658c8a15fc3b5815b0b4d189e5138a471402174632b80148b730feca7d45b78c9215421c4c45d08c20e243d8447588ba11844b98475130116861df905a8aef25141c045758ab628d213fc63d04fd150620d86451f12250c0288d6b091a1ae44c4450794ce0d96283836486db1f8c2ac866a86cb0db450583650a4f18cc9ff436586ca285c29385df148d149e1b68a0b08ba0d9429385050a821f8c7f893f31ede121c807804709aa38f2293c7e30a4d04369ed86310219149e329836508ba3fc433393f30cd6149c2429177144e1af47a78593203915c631b87e50ccd13be22e845f09dd153e54886f08a933e0c77f892c8a8b4eec3ef94168a87148c97a436d8a8228fc1b6899a8a830d9450d45358c6a1fe43324533a26e209c9ed8913229514b632992ae81af035c01584830b4914863b5882c86db157c1b6450786ca)) (q (ReplayFast.packedGroup 6 0x1c3432c856d082e3e243c6878903f63514972806901a613ac3e6885905462a9c13b80ed0f621f061aa8f108e57060c0bf872a8ccb1dc43228657038a1f042bf86650c36449c8c786570cb215b438692df07b20c141e58fd68f831dc43228657038a04ec3df91270d9e1b0a3dfc717256626223cdc301155105162f38d2482771dc409d91270e1a1e6a09dd419028a51348c781c504ee10dc8ae8349131252ac38e813b1ae91e6e32c91270ada03b437ec3551dd502a637e80a90a051d9e905879b060b1d9c182474f9e3e140a182c3050e9d1a8e23587bd0cba159435147bd8c961ece2f38bc88f630c0438347af86022e023d4c69b0d3e192c32e88c72262249c2f38c468f4353143ed4767860a1d9a3cdd20b07963f8a3b8d1270e63196438687308edf317c06f8b828ecf0ecc1d78aaa8e9f2ad41d88c6e8e8349fc641875718f91cc63f3943c8e5703048c747198e3245ea393c60920891c96380805e8d0b512c93986848e334f0494947118cfe1b5c24684f08e1f1c7c38c805e8def1bdc015470d8ac2159468e47078bce318a382c48123311bde51793408dd3127402f46e78b0a1d3a367c0210b0e4dc2362c8cf111e534234ac1830d29030605d80c08d83179c67446ab8be6179c56a46a38bce346234fc5610aca338234dc5e717511a6630f8621177d1a5e0c193b08d2b05fc015468f82fe04fc0da468d8bce2f5a33ec02b046a508a14cc0bb0156182c14c45bb8eb20ebc86a4025882e00921edd373255d0d4633c81f926fa196433c813901b60d442b683da845f04e40fc86450cf2501c6fb919b28320714207822f1af2103ca0684310b7519e60fc87e10271142e07e82f487b70f6c0768f2e8a0f14742b641198c8a1f8421781c5081e09dc1198aa700b204640e29043154d0d461a88d4889270ecca5a954683f307e41b5d3c90271084e1ea8212869f037c1d6432f86020d3a195c0cf0a163ab2161c85707ea108c138832f19390306060802a83f307e46a4428990261c420fcc1f9051233e45b0836b027210643128d3708d6232441389651a521c8431293f7015a0c1c8ac4289a47207e467c8b6107f2189416141f9a47233e414481f9185e2f7469b83f7290d0a2609c8289002e33e45ee8d371a521884a7e428999f204e428383db17ba319c3258a3b22b60eb430f83f5073e35042498ca883fb1c7438b805e827335340fe832b051204e40fc82fb0cef0f248c641f98cf230ba09cc28906560bec9cd828903fa33e45ee84250cee2d8409c86311066268c89b820d03f119de31c941d082e449c8dc8445195219dc667450f86260e9410942898a1e0a2219bc3fb066e5182144ccf91a922f7431182888cf30c0c67c450798ce0c0467c432b9a9a141c195867d0cf119ee31a865f0c3519e633c867b1a5215ec617467b8a0e19ec9c4832a8d0f50c47e2467b8cf6141c195867d8c6a4ffa33dc6790a0e0cac0fe85190fc6504433d8ca90f66210a33dcc53178203747e894b71de919e61958507280a2d82283ccf907f62f7421285068cef18a43168d208c4f02b4953450f8872143a195c50f0c4e2f6c21283fb06561102313c50f17ba48e499e4605882e31822ecc3c9061a523a287c50f19f235242ec86050c4634dc2358b61287e232489b88bb27862fca302c1fd1bf6179c6a045d9881645d40fe45d188d620c466945778c46197445c88c28a93209c6ed450f9a92188c6338d3717ba4e4c49343db87b62df40708bca8a17142c05b80b5160d142e60c80b316910d7e3258801124d0b5e0a580c12a0907f60fe8d4c83c70d7c0f1877b106e44c4a9a8863110a1cbc16b435f884a0e9c0b781e3106e20d4898886310e622142bb41fd95ca07f41fd8d3717ba10941af45078882221489881399a6e50d45ee400d8272122a002c005001913be002867c892f00143f44469800a234a22ec0050fd50d7ea1a83b3280507f6572845d19f207f45b08469085e1f8c693835e88d307f43f18bdd07b6027a231c65101be25ba230c2ff04e2244222fc8111b1d11760fe940519f1112627185a2880706747be43db81ba037c62c43d18c624782161cd3718ce1924161437588da144216bc3d105ad0dae69b943f185d0d7e09e8ca886a31594694432d861a444a195c885226250d469a4289a9fa34da07ac4690a1e03d40818a3a83fb3b546a441f9917632a2029c75900a506a604b945a83431d7c31493d4832f10640fb417b8352482209cc0130b11044e1d98978821b1044106831b06bd027e0768ef4802f09dc183931c800b266c283864b013e18940df846308c2005c00287a7080e1814433882f1216452c7b68a50802f005c3d38005800a29ba00bc5070bb6001404f81bf08c2118c28386250c96219c485810d002e1d448a58a5f0afe0cac46485ef14424e9c09c410d813e06fc283864b0c4a11842318605105e0014092810d299e279c0aa85f31275005e04f85070c4a192c2308463037e181441d80050b52005c1e683f907fe101c24b8a1113ce05ac52089f724121aa449d8a5f078a15fc32b92af036e0d442e540178b52027c0df846108c6141c312864b10ce242c00280170e0652cc0898a3308f24c24510857f0bb2297a089c09f037e118423185070c4a192c433890b0e0652cc19588c9000a044a00bc09f0a0e1894325846108c606fc302882f03a6) (q (ReplayFast.packedGroup 6 0xa9c377826685471964893856d003e0f0c1e48773224e0a8c3ea90008677195c47991a706751f56186879f1ffe09843e1c0ed053d1d3e893801f08160d6c31f8159028e11140ef82a5017618fc2bf81c50816195c30d85211a8a1d3a1adc5f306b51b0e06e86c28f7b0fc407a8d450b991ec66ca81868f530d5477a418f831e385c0d28e2a8e6319fc77b47058c2e03d2374d5250b911b0e06f8c5e8d83071c8ea435b8cb248c214cc0dd01c22a3213cd1f90e1d03d67d783f080b709e414c405589aa1324731401f80aa007c07a921106b6016a07ac0f50d3f179c67945e581ca01fa02dc0550cb203d434f943c80ab016c02a801f0cb21f9c2f286e880b7015407a801f00b619643f385e50d3e2d1c3eb84c50d821b0c34d87b11192037c03f8827079a10a41bc8cb280ab19643f3801f0e0a01542b3c63d1d1d015632c87050fce03d400f8731105a1da407480550ace1ea202ad031026e03b402a47a981ea1964076847d16bd1cc607a805b168e1ea2382c6590fce007c382876b105a1ba2382c0f50fad1a662b08cec88fb11f434c8ba68acf159c66e447d81be03845bc409382aa514202ac0bf042e031423e809300a91ba62bf87e70ed62edc31e86570e2e1c742d185a703f64db42e4866f0dd11a8e0a493a681d31f2407445e98eda1c12290c57f0b9201f495740f581ea007c351852106b714142bf858b003e0ca414286590fce17a46c184791fe2184c9d3835b1f551a8e07a801f0d461cc43b58bb70e2e1c7432b81fb1f5a19bc07e46a38cb203b4386856d0df903d63e186a30c4a03d400f87d529061b0c46491370bca1ef23eac6a30c4a03d41fc801f0faa23244678827111e259488e8bbf025653ec54584c5172d1f5631280f5178a159436147c38d46189407a87af07f2007c3e185b708822dec210849316ee131454147c38d46189407a888d1152520c36147bd97ae1ece6c88be28ecf179c69847618db2173a351c05b0bf3179c5ad45e5905a1da43b187c08af3179c57d8927161d05a62b28b4c820319040b440e9929607ea00fc0e900b6007c3b0857919da0404312846b118e232489888270c06533ca27812528a22e9455e8cd3124232ca080c6490ac22bcc06f85e50ece15fc2fc8621165a195c08092af0b9205ac2478d7a8af31d8400f805b0d8219242b087b10c4a11ac46388c9226222b441387130af2037c66992f30d4632d23d8c6490ac22cc4579861f01be1d9e235807f25e6231c214816b0cae22b42aa8b248d4705ac3514761803e3202351c6570aa9007e02d801f0ac22d5431280f5179d16de1809520803f03a402d801f0c4a03d435185b70ec211ac46488cf104e223c4b2911d289e11d40929451151624845cb47618c4a03d41d785f3151a24845cc84212a764f2c4438767177916de31280f50f6611ac46488cf104e223c88e8713289e11d40928a8f0b6e2e6a351c62501ea0fe45c6846b1192233c413888f12ca4474a9d8b8b024a2e14a288b8f2a8a2a142dbc3c11b25007e2db876107ea0ebc3de87b1110a221c446913122d622a423586210be654ac3518af714e620b4a2889210ea2049400f8af08ec30fd43d883af15f2192c4e8915b28c22d5c586888d083222a432e8621168a20b44b887610f8303f411f47b187ea0ebc3b887b10f7b518457f47b1910a44c42f3952b15f51dc62f38b508b6f2c6c577842529fa037ca1a85f90c46188430f883716462c6458e87fd0afe16dc2478657020217222aac78d07b215542e74767904e4dfca28472b8f1a0e6237bcd832a5251422aac72f091e1552074c05b01d215842b38cd717660abc59d40e981d2016c39586f70c961d9c312865d118e232489888270ee247842f78cd71576334c4908cb08ee31bdc325805b01d21cac3b386250cba231c8988c7b01be334c9798c6f02d6195c8ca47678bde2caa2f2cb15166e1794597472b80b61bdc15784250bde2cec58b94352266534237bc5ef17711b3e2f78bb28d472c045778af90bcb503c45c802281d3016c07485610ace335c6818bb31676187c07a42af8c4a03d2074c05b055e03a442c457997522e1c3898af281d303a4312861f16b503a6074864b29fa109432e88cf111e03d4a688b1a81d319642b78bab0d9e17943908641105a1b0c464882727ee02b4a1c853d228613fc00780e90af1179635188c9104e25945df85e517611b3e57d85e515e91b0e23587bd0cb91a6606e8c448ccb1ad437845e989820abe32c856f055d13062b085671a0d12ce7f98fff096613047f380471c6115e6048920289b7071c42a44a1808e01440d942a38aca34942f48ad2817f1bdc05f802a841709dc96c413b884a5342077c6c30fce1d9a03fc64b140d016e32b84170b5e1dc432286650e5601fc957857f02b215e48bd814f12421e2410585cb0e32136c82a84d7128603bc24f81b7015a02ec3e6870d01d246ec8d3805b049e1f041aa8f2b1dae3c2c7088f27059646da02dc4ad09ae136ca2f8fa105f60d5476e8ed71e163844793805b06b246da03fc77102761efc332872b0c8a195c20b81c5231e02ec06386cf0a06030430d85850f86173c09b8073094201fc42c81fd00be262406986bf03720f041cf8327006a099c3d882a30886107c442888d226222a4351861f0c421a64a1a8d188f87071432b86450f7e02ec06385030d9e) (ReplayFast.packedGroup 6 0x1b9a161c76b1b0508fe413947b039a17ec161410182021c5438d87c103f61d8c33741018c82515497f81010ed21ce411f47f18c9e194469a404f883619149f6804e82a345ac3f8826f02a1218e1078166857b17546a1415188320af20a0c14102a200aa42ec64522aa4f749f393df1bed03be2bf80ee8ceb0ea46f541f5875219d20f9c1f303ea207a42cc6530ae10a6614c8aa501be2a0a10bc2170055215636d82f683ef10540fb48519a8a1f72426d0292549211e2039162907f0f8413e94bc90633b4ca7c420384062b9a411c0f10fb9080e9e48202904300443ca879920151f1e20c871d0d621f1a40ad0e5099639da408c4190e3a00d2406d1b71f7d202e4c3947086df393c265908c826329dc56081311559080e5738ad306de202c3948aeb0fc6080c550480b861a4e6a1b7c36f15d5041e0c5810686df0dbc5734005821e0012404c39f25490dbe562836f15a5201e0e2841704150dbe4038ab9086a2a4ca588aa10c5a0fec21289cf15660c6c404915d15521e6c32d915b16b20dbc53f864f0ea22b840ad94d915c920260e2874f14fe0bec5f248079526108431683fb075253ec57e82e3110a2b843a8875922622acc3548ae529b24f2c0ad8a7e900b0fdca6547d387c2114a15ec2bd0fa61f1a400c3b71df50cae269822f065517762ee83508ff30f341bc47eb89a63b5217ac73905e91cf613e87ea8e2f0fac1f08360846f08dc6e1432b8cf20d4419545498eba3282269c0b90a911256a1d8c1c81df18f4a2c800a817302e439e40e5814a255205cc5f30aca007c072864b0c42196432e88c9119e209c44784d30ff202e4a26918f038a106c32280cd284209f405289550afe03bc3f5849489a717cc2b2865909a61f84a1e44d38c421594325865d119244dc00f84d2892b2b14550871709291fe6310864b0cba232489b84d28feb0c0c1fb88f68173233c44788c9104e1fd405c854b14ed1fd653a82af152d1fbe1e180068fdb2dcc3848be28fd710cc9254793aa762e7a389cfa70f263e8a37fc5e71a8d113622683f08d03343c3898c908bcb191412340e58a92179407286810dfe02dc63685778c4215da37fc681003e2f9a340c0e50d02502c2f98aea8d03007c34045d38be6174a340c5f315410b3605b8aec859717cc5544147828e0b3478882cb1e15134e55088c315d512564a980b918010d1624a85c884ff18f42694147a15241d41648f2a81cb039432b87e108621f643c282470c1a47f436e827f081e051c96986810dfe53743ba83f1068a416a08cc119128519d62148674851f0a3c95147e98f4e26722d2c21b0b49165e1ff8596804b0f1c01242ad82fe0ab21a8c01f06a10b4613b82d08fab10cc5a943d787ee0f5a3dcc3f912f91ede2129412838710440e140d9883603623d4c423084a2e02072c0e50bcb17cc99140e58a9217cc55485e50e7a188451d80e515b51cf62f98a928bcb312c2f985e48e3f19243258ba68bcb2af455f8a870c4210ac2f245778aee230c38485ff26dd0c9620883248e2f0fdca7d4617825631f22e9c5e71539169662582ff181515262f98ad28a1733bc670940b18090a06280828084370c041818be6809f086c027804b128503d607a8954864b44dc192448d8db21722240c42d232d0d06023848c864b4eac2a442f781a61bc2114c1fb0b99019e1869100803f007c033937d045101669f3864500b107f631d84810b49016602c81fc845303b411442bb8b862552114c0670f51051ea6282f681d309dc5bf8277117a08b407e8d9d017d019e00f8147126e019a062c7b90e2e4dc2033c01f028e22240338657003e051c217830904ee03a40e48617038e366ca4e82f5018a1f2401580711aaa03e46b78d5900ea174a074c40b061210bc841827701d24ea41a0948b0e3e142c15d40e98816082c184842f0cae09dc07a88bd16fe03a423280fd064a08a43ea85cc8453531c11680be80cf007c0a38889003e102c0a383090e9e082c38686590ada0b1c2d790830f6e48f43ea8f750fd2004423282ed1f6a019c1bd86d10452213c45a87830e7a1cfc193834520011fa63c290428fab01d48e047b78612293414f47b19ae63f9a3a7c02d293a1c0ca5d47358eba2f621dac18507691bf635787b68dc3127436b85ce8c0f182430385ca87b3195c1ec4147803e102c186814727a515e62bf86650af20262332c047008a16922bcc06f00e64e8a24ac2390b9509ae8e2826a88f3127c040444789da13cc02686ef091909ae19d86d904d50cee135866504c50a9e07c8ee6854b099c37091c283a73bc47e680f91c7105664a485a6828f03b432c801f061a0f240a381590ade15fc2b693a7077a074c04784df237e34520e9c57f274e18ec23c8e890a3e031439a8954839f4a84a1887b082b3007c1e480ed0dfa17cca46414781da0a940ac8559028e007c1e183c9061a19642b681cf011e025427484df04aa02fc2c386570fc217243b9849501d1073e0e787e1248d073e7448bab015a192c1af865d118e232489888270af2074c0e783cd07fe079c0cc8aa2854b056432c856e82b303b40ac42a38f92173a0acc01f07922eac3558561294900ce7048edf1dde3b640ce8033107d051e00f87e1003e0c341e483bd0786111c3a781c50816195c151857f0c7e05640a3833b088a077c152808f0a42351478f83f103f6)))) (q (q (ReplayFast.packedGroup 6 0x55c016872883b34b34141402d861605542bf865702ae46bc381802d0a5d055e1e38155081209040ab81d91a960d84a2b8215063e03f439241d9861610dc3b6876501fa017c178937b0e0208b48e9415783b21d9438b410f807e02742b388a1242104062108ba0807f0bac5e9809d078e043c1af843905d604040ab803e83c344cc2a54157a062053420981570c86078405e80c3036f1a540db42eb82020d7c0878349087219643f38865013a0f1c21b814d082640c432b8d61028a1f6439b81570c8607ec0f08215292e02f406182eb16650d261a494fd058505161fb830311ee05121afd3c30d3d06de04581b68693188c30f8c2a821f0274a0d810180621a342fc8349013a043c21285e70bb635042628101199a19d4692410f86921a7c3f0810e86931184923809d0692176c1af8139085e12542494349813a141c2ed8139098a11849238771069211fa283c6ff287e454c3ab8d30892b08ac29c435f86be0abc2f38b048927124c214847f0585124e2f38bfc8903334c5aa446197c62dcc2308afe859b0b348f48b6c807f203c5b2869b296200fa23fc56101be01fa232c04d2781050618d887f02820fae0e4873c86bf179c603409d902a02721acc5dd013b02743f5434b8b061a8a1a4c42912a5090639c878908c902761948003013a10dc1a492110bb604e4971857f0e6e17a412043498652000c32c834911410cc691e9014813b0ca4001843706b202741a592e3296e1a2c77a409d8652000c1ac84371fa2027419843598652000c32c834b069304049e187e6868b195c2e685c912aa05ac24784f71af50656321872d03290cc63eb83030ba50bae175822d194506f640589870d2606f217fcaa115b650fc53f42838cb215bc260900483b30fac44a895c82f308b4047808082bb1bb4377805e821f10243f741058afe057205cc10503b1024ea46865c802b102424040038bb6000c00a8093274204e2049c015027219e4908834a802b018400a862102f2000c00a8061003e024c5b9940b17c5024e28293a101710056141810f00c20cc400a8093169e159c5a34093803e024a0b4c00503cd024e325946f06be20cc0b48827092900560308003021e0a0c19880610cae005400f83c50cb20d142bf863b02aa024c2d385e905fe46bc260856f0d1213f42ce86f11bce1e946fc4345a48e0d142f38d31287e30a21a2c86706bd0cc68aa8f830c3a1c341af42838506043a17fc57f0cae17a40fd871b08c90a0e001828300c10b2e17f927c8507134c32b82cb0862102400f865901da03746b78a9f05060cc42608b5e866351441a48d8285970b2c2698657002a1bfa165c62308560d5403f85610d55043e00182cb178a3e0c32b801506620d1408784c10d9e192434683590cb911868a9875717ad0d66464857f0c76211c57f434581261a32198c01f06622dd2165c00305961d342698a9317c62bfc6f68bd70dee17c45dc4331960250fc5e842cb9dfe1a32161c5e7183d07468d3834482f315941af41338bde3422087c6230c4a2c0201fc5e716dd00f6311861f1a8d000e03081d103f2007c2d2865900062adc2b3810f003e2eb45b98bd715fe187c891400380c207440fc801f0b4a0c3c32c8003007e04cc3f380dd1e322ba492d93a5007904ce0a6801f0b4a250c056870d06b100fe0a6841303f2196432181e1007e1f9c099917b28a214ac26090ae826707e4087c01f007900fe00f8567007b192ca379131110a1a7c2a580318bce30a2001c06103a205340fc801f0b4a0c3c32c800305861f9c5e38f5900624e9494994f30ea23c64070850b23622f42018cbc716ca1a6c8f9842316b2221c2c9885716de11845df400380c207440a68413039607e48188193003e169418786590c86055c0f080bd01861a5402b82c30fce3d647c8810f02f2207440b80030266162c01f8031007a425c72c9041011a4a02161c5670d1907460fc801f0b4a0c3c32c832b156e195c0e882c30596179c5ad82af19e50b0e6cd8659176e2a7c161850709823f1a165c1f9003e16945eb8a93175a124c57f41d183f2007c2d28659156e3bfc8c780ad0596074217ec3f722b50b2e00f842b0c9651bc40d9131066232dc2e941d18cb207e400f85a5156e463c056830f15262eb45b983b305fa3f0438193ac80c330ec40a82cb115e01843838dfb17ce1eac589857b0bde21dc62b809318a1018623f82ca800b018400281d088ff2e0423f8c4b055e2c4a23fc5db0bde179c0fc8c6318a2195c2bf80932062071431f93a5284a007c6f2861b08fe15d2457c8af0bb6319a457cc6d0596159c383474d88621f84693468b9756037c35546198d161862193c74d064d22862ed8678913f17bc5a048998c76209c89b93db1b1e452ca598125015a1d4438194570a79225610a92608e7717cc559471b8e361cea448c5db16c122261d48ab890fb2bf469848778bb604e2433c56116a921962ed81f8902b176c1a847ad86260ff444387ad22d6374a3e0c95d05e1035e31d80d68f5b1e9c4428887103e44dc3d6439782fa0e5a009c3df26a5003e009800f0321107620e83f080ab1f0402a88148f83130c26784d11cc91dde79b819d1c2d1da673b84bd1cd91d8e9a288ef0eed1c6e36f85c88e2b194469c439387ce0fac1e0839286430f64262892128864acc39d41438642050c9db466fa42e) (ReplayFast.packedGroup 6 0xeb204fc01f05fa027c23542fd803e018400188150c9600b401182fd1529000e00f805900063202070c0e117050bae1818b72848f0f849a04229860630a2049c3031541007e2f98093003e071420d824705fe449c01185db045e2a4c32b83af07ea192c17587b701be05ac2f38ad512e215fc54f84fd0451091e12382ff80b20d42157c81104f106061e0839701820604a1b4247803e449c123401f86560ebc1fa82ff003e008c1578a7305d6037c53d42af8046189415791b315010d4643284d3003e008a195c05905fe007c0118ac48203109408042c3884a0b0a17fc05910c9024e2f98092848f008c02c8ac4846f18ec4a4407f8862091c39c823680b3016403f8309281a142c02cc0590be614ba08cc02d193e2c84a1f8bf680b317cc03f843105fe024c3f0832b061209dc02c81188657024c17f80230bca3b52049c81500462bac54986230c96503c48588a901250bfe40a809f05fd09e66de822b0051091e13b8309081628741f78278813f2054011407f8be6176c1a88023065601fc3f080db048e027a03fc5f300fe142e00f887680ff008c285851708562bac311948d053201fa297c023005a2aca28bc0231551142e0118a92813f0a6404f45078ede038607080dd17a113fe36d8398898315b427a4495a26250d456d42f580de062202cc2f500b1120618188fe82471a54091802a884f003c21341318262185c094812d166111fe00784a088d7000c542442f8f921732175c64b084a0baa002c005110d0ffe640953b18e90bae1d789948107020c9e340d785d6035a0a0c3bb0281016620b805882670fd409941959dfe06521adc35b11050d6632587f0864f018461c42ed83260d62001c32900050486090832681d30bb407443618c7e1a1202cc1c500b108563718710806306b445f402388fe192c018842f004637ec1ff846b005a08545fb88bb121622a41b0865c842b08542178c3488d718943108b0287ff091c2ed813908fe17bc2358625006210bc016892109021bdc6c1945117f230946018751024a0ffc2494481981e17445fd4247804600c431d842f0bb6091c617447f885e2dca235c42f004600c46fd8b0a885f11ac21784810c961c34458446b892a10bc240803108d6192ca1f88b108fe34f224ac4810062008c31d8247287e176c69b4481892a1eac2178023006237ec0168b210bb6503c09c8901124244c42408952892b008c0188dfb16ce00c40118dfb0c7a091c4484493874a0c4c4308cd288ff156418c870c88d717bc235943f1a0d11ae01180311bf6227a217c023006237ec57f943f179d08d611a8beb005500f63e490cf202500c60188023085e10342f3802d042a2f5c652803d1a8e22ec4809131124e45d463144619a6622ec64d442f8bce2d6ca1f8d30850710c43f0828286bf049447440e581ca2e221a4c0df20bd085601183c920b6008a0a2c75d1a8d039657a8bbb15c62ed2011c145181608540e2835f0c7e008c32583490c4202dc2b2865d119222942ed842f03f1008e10a835f029e18fc0a28023038a2e9405b85650bb617bc2bb81f917462ebc2bf80e4885f15fc8bd846d0a2213dc4aa435f828a1a7a1a4c1450046339213fc70919fd0516217827f0c9618840a2835f084a1b120a2c62104fe05141a4442f84fe10940a28023005a2fb4a688885226250d460b435f8aca19721a4c02d29fa2fba13fc14516e503964a1827f01c905160a287f5028a219410a802d1726188418180b70aca0ebc2218887111a2294454865d0d1a17fc1ba917a83fb06148a6414590ca008c10a802d06922f143258425028a4a4c3a881fd0c460c0c5ac41fd99320ebc18181fd07590d264328023042a0714322835f028b0d24011814486bf053c2bf917b12860134072c0e501990d260118bc4868b145c09942c388462e0a0fec0df1a3d07668ad8c6282671084a6a40238046085432181c510ca195c099814f28a215fc54f84c119da07f427e8bad01be07ec1a2413380460764099939508d633b20ecc023042a2194336869e8267231c0118865026644c432c8ced175a334c22b8cb8826721940118215055a195c46388ad22621a6438f8bad19da037c66985551971008e1af842f0692008c10a835f058610bc21287ab03b2221489881328693109401688c7119e44c44478348885f0d7c5b94023986a008c61142c386be0b0c5b94349aa5610ba161c349110a44c4a9582c2869304ec0168348885f53445f7435f842a10bc212854b06062214898847f0266216c3a884608267053ca9584930266176c1af44938cda219223fc42f0a962214898952b0ecd1186949886488ab4e1c5ca442f842a00b4181842f1726179c1d785db088607e44439137281e2f642f7814f28a22eea217c2150bce176c0fc866d17ad109e08b816686c330742ad8c2283b353440ec43498bce2fc20a1c17d0285085610a8349181650fc6764349966a08561a482af04290d7ea2881f8842b00b45b98625287e08545c6434995fe2c2c5aa81e183c254aa175c1c905d50c7ea9291ae85d718ec30d84ff01ad0a0e1e484548483430c1499080842b0ebc8d941d9805a2fda0abc78d021f0f04a15409da732109c1898744807f1754679402d865200b40014005904e44c43d381c103d207cc002402d813a043c01f865902ae1f9c016887682af00fc0ec809c805b)) (q (ReplayFast.packedGroup 6 0x170427841818a564c4a0bcc2f723121d820a1c18507b2055c4758321131104563c681570b4a0c3c7db410180061bea062d421019a028c3de408d80062fd2044c0031ada336a00dc26310aa09b200bc017082e45d400d405b8cae10ba029c13f02fe06ca00dc01705ae00fc11785d90d2e0f9409180ed00b5006600189b2802f006413b8017007e08bc32986390112449c94a8417007e08bc0c1801b038a10dc06287bc8067060c24f81788033105c00b81dd00a61dcc31c8445024a00fc11786530cce4494044818300ae006c00c8605224e4a54062856b01da12b409b849f011a19f423c877b0f9a1f242e5839f043a092c11e82430e0a15cc27882ab08da042c01980b781c232bc3ab8ca4806703b401980b7194a18a42a18d9081c30fd43ae875918ca2f646998101295d02de05b80e10f5e3c5c85a854d213d038606f8ef0816f0fd405b87af068a2e6205bc0b70fe630fa019c0ed022a00cc3d780e11e2d00ce361865100660d3a08acc5f016e2f42085c7730e8211f477840c58f1a04dc2b54053807e08bc00b8089082e18e4302912703ba449494a86531f121efc00c803f045e07142b58503026e127c046821509e2034c08a4017843604640298017007e08bc0e2865727ba1efc08589890e3a0312085c1c5082e082c3a388110ee903160fd8fad01fa463c2c280bb0189014e10d800318d2000c04f8301231e02b4893810b1696110c029888b17860a245e6410ba31e00fc117878d086a060205bc30112ad014e001830101ba1c541d6403f807e02dc029841322e902de05b803f283a086a05bd41b007f042ca0280b70286449c01f8b9317ee152c176c88522620a3ea958c9e828700fc64040b7816e042c31c856b24e102de0a1810b007e0364394894104fe02dc97a8de51f8a32bc1478eef01be327a05bc10b007e02da150cb95051f2da45c682a1171502de06c877312821ca4808828f0baa1e8c5f880b719250a3e2ea8ca684ff320c63c8c7b05422fa20a1c10b0c72014c2d792710c72105c2229125038a1954105814302424fe430d89991f59050e0e28417041610dc32a8089003646e489282770c72050c8fc83870b1250ca0f5c3e11135050e04491250c0a02ec00d8234807f00fca02810a807f050c01f91b905da07ac1d78759051e0bac19e842104fe2dca0f5c2ed021619540a18bad067a0c4c1d2914f03d621c406f85df226e14d445d862d19c10bb608580d902860a3c5f1403f821603640a182ed007e014c0e583af0eb2175417f822912a630a4210827e851f0e4419e41438216014c0a182fd051e0ebc1e082c485ff1d641d78639038a105c893820b088a0c4409285d5198e4ecc434862d22623464a958bbe85fb042c0298143007d0a3e085805305fa050e0a7814303ba4bd4a1383df07c20a3a17ec10b01b20bb62ea8d46858710cc115810f07260d32147c43304560f0489e8395223206ec06187c9051e0be2085c0031956014c085840d22e90af60018c308507000c6a7427f880210f448185fd0f5902de1818709016e0f5c461410b8216000c15e421b8fce04620ecc00317bd042e001810b17c233f421283f5075e0d0c69d410b813e4f7400180af0baa2f52057c00307ea0ebc62a405380a602bc085941d1875042e0579405015e5074029810b03b20fec0a08b9283b302bca0e80531901042e0578053283a036465740af80a6020e00187ca8003000c0004061800632aa029c0af02164bd414180610c7249c48dc814f010619545c08439061e1ebc3d5832900a60d5413f40538846014c3168bc48217020c2ea8bd681070a0c212864f015e18e4030840103b2053c8dc92f524e2086c05685590882221444591311026079c041810a83b30a0c3278061080217540ec42bd8f560d92141c0af280a312c0579405175a02bca0280dd015e18e403087ab0652195401f814f23724bd493885a5061e09fc39494f31e2a302c3848ce484ff4a4429a852b01da16a4786918509923c4a057c00300c21eac05787e71bf60af20b6c00319a10186030816d18d901860b68be300c20fd40b68301058653fc8988885162105b6194816d01b2085e0018c6882db05b419480d98fbe03620b6c00300c22f7c1fa81418c9e456a030c06100061034a0282831a9d01860018061028233f432a844b0bbe337a0a0c0610006151467d40d9a31e4f746fb93e70d6e19140e286552776510c959877501b2485c4cc95348233000c0574061865201840a08119000637ec07694051a5a2f842b68c410ee615743618f2c82334ebc08c414199fe4f2404fc00319f50186030809f0652046400187291bf650140b68d2d17c231ac61987731882037405b8ed129e63cca08cc7e110b9027e03085a5061e027c08c8baf19ea31343948ce7181a4bd406e827f29e63c5208cc00327ba0464678409f80c20c3c2d283290b16027c3948ce7181a09fc3a087732165027e04f81198fbe217204fc00319d501860018ced275e501469d405985f6144a016c965192d000e00188150059007e20883bb07d6050418d8efb10fe085a001c01f000632bc311806100b1008e64c89651645000e00f8003102a0462001c003013e007c00b80230e75027e02c801f192e1884030cb9329fa327a02cc01f00b23202001c01f013e0bb45c9864b013e000c00f806100b220542d280dd0766) (q (ReplayFast.packedGroup 6 0x3d5c7b28e1f1eaa3d9c35286d123e1034e0019259009201341e0820301421bbc987856b190204a41458cdc81430284498402395be008a062c3071b7a0b441158277014250c46cc92591262069c10780c3a6521abc13340bd84ee18048ac40bb8c72455401740b782c61d043b98f6081471e2469f408d8aae0792040c6530895014e3579328804b005c01f83c7004a0534117831d27f6181405d81b70181012e0018b62800b2bf4212863107f248bc3db8005110900e6001953d186100be01c802f003600fc117804b0c7215fc97a86650a461c62025c03f045e006c31c802f011a194c333804b03b6014c34780810b5a097c126808b018604540159183113603b405381ab07ba0a8c17840818ee623c2029c1db0c7206c48c18445011602f41ef81228097006c01f822f0c72034c01cc097005f00fc117801b0072055c017808d0ca618e494a8017009614d4076843701021d04051805325161dcc478839f088622144439131226e02dc0628455171d03161768442816f1d643ae8bd92a5634ca040c08d003600fc11786530c7200bc02580ed086e14d401c81570ee64a5405b8053a0ae2a44947897a809f17ac5eb404b807e08bc00d80c50073006c017803f045e194c225863901da10dc0e280390096060c8e989550b0a170c3ee873702b900e600d802f002e3b4c01f822f0ca6112c92d9183011a18e494a804f0ee6071401c8183035a474c15d80cc8073006c01780171da600fc11786530896496c31c94b907e60f7c0469295009e1dcc07684ad01aa064c0dc839f0066014c01c8081084a51844428887226244dc051952b03d217dc2308c150a91028e114875d0eae32ba040c2a10eb21cd201cc72901fe093c71c8fa71d5200e480840538036460c092808d0ee6005c394827f0e8203648084033886e0f643c6839c805f00fc117801b0066076c0298115030606e41cf808d0ca6112c0ab87730c72199c29a9295002e00bc0fe824b04ba020496b85eb19e608a40e98795014603d484a84cb1cad028e0708ca4805f00fc117801b0066076c0298115030606e404686530896055c3b986390cce14d494a80170146090c1878081016e00bc07ac4370c7207143e492e505f242140f540eb8bd633ca05bce3909aa402a051c7730bd602dc11682671be633cc05182290f3e0dba05bc7730b4a3f343cf8fc881473f342f582288067006c01f822f0c724a542b5801b0c7200fc11792950ca600cc046804f0ee6012c0c280a3073e092c0d6844504ba0f741f082ef021602dc0e940a3807e08bc019804b030a006c3298639252a023426e80170cce06ec0a586950146226c1f080ab0a024bc437781fa81471ca40e281d5210a028c4aa80f50b0a1f44140815c8097006c31c803f045e4a5426e808d002e194c33387290b96173c30a85850f921f343c6804b113651ac0ae4033803600cc01f822f018b18e4069404b807e08bc32980170366052c0e281d5018900ce046801b007e08bc3298639252a00cc02787730096460c0d688f081b333fc19e81a129bd033606c80ea809f053c2bf917b06c2135c2e4404b807e08bc00b801b0c7202343298667006606143b9804b086e20fc02781bb282a1f24410404f8c7200fc1179295002e07140a581d5210a03d2025c1c5007e08bc00b801b0c724a543298033009606140c1830f04da06b422282a504ce0f7411c87dc809737cc02584f1210a17044aa4033803600fc11786530c72199c0298017036606e40a5804f11360f741f080cd00665054015805b0c2a02aa066c30f1d11013e01f822f003606cc0a586530c72199c0298017038a075406680a3009e45343de84370b4a0c3c10a40eb9df2432c3ce910c81b31d443ca8ef90f464332069c56b2529023606c801b807e08bc00d80eb01a6040409b929322f625842738d692a5e023209bc0031959040600d80eb0fce034e01f822f283206ac069809702f103ae08c87e701d6506409f801b01a6463c00b803f045e486c080898905ee462432b86d90db651f47d682ad247e030a080c01b01d64f74a2182f681d7506409f93dd002e463c20d8645007e08bc11e803f045e506409f944d27ba006c069918f0836191400b81c50cae04dc0ee81ad0dc2050c12e824b01d6031408087cd005d03ae4c4852501d504064c482a926020bcc0808fcc83bb00fc1179419027e51349ee918f0c8a07140dc867d055a02944aa856d0b82111a09bc657038a4acc3ba81fb242e04dc05280c30a05055e0a7929325ea45ec23281db03664d3405e86948037006c08c41158c86030c015824703bd03fe71c8fcd01fe3aa2046c63f029e15fc97a86650e321a3c0da81830185006e00d87e681130614395401b8006506400d81b127ba07741998125002e045466d8c8d1a160224046875d068a0f0465e41158ade015200dc0032832006c0d5813f289a005c8c7841b0c8a00fc11781c5011600ac05280a312aa055c13481151695055e21b81570e0909a62d2953e809f1f343c6829a80370774a0c813f002e00fc117804f0836071432b826900360c3c16d82e104560b94428423d9bee510c9598069026e030c42e42159f921e6400841dd807e08bca0c813f27ba463c32b81dd0362085424f80c30a82130210ac4f3071213c20eec03f045e506409f944d27ba463c33e80a5017a05d42a080970372) (ReplayFast.packedGroup 6 0x2f1469787b903ea1d449fe81f8829f33940a792cd1a01053e1d483f90dca221c08580a90a66177c694414d8caa0f9c13b827b0f424d52027c04f1771052e1fc84250f6e079c1cf883308b606ea0a1d2a516cd04c62bf858702c9043e3f1920a80330fec95287b70032221a084c63724a903d6212885e81e3193c0b440ef8a324bf49b540d9884a30b2069d4df185500e61858039042d030e3f0811881133a4c0d28ebc80c338d475380f31ddd011633f8d5e80730c2c03b8c6d06160c345f387e3280a0b9c589800b0eb2454a016c7ed1789006e5859381169900662fb93b4800700b400180c301e1000e1cf80d3013e000c000801b008a0fe401c865b00c208ac044801880730ebc06c4003813e000c000801b0089000e04f80d307f2000c3c68001003307e404f80d3073e03bc10d8119084a193c8ad8061055e00e444291312642079c06a816b0585000e04f80d3073e000c3ea80ef043608ac157810f084a02240b5803906b2545a001c001013e000c1fc80d300c2086c00c8441110a44c407780dd01da3b8c187882d26420c840fc40ef875e03d2069c0010261030e1d7800101a501861d78326808b0ebc061402d8766027a014c4e7008e122a011c5b31fe9002e5c98045005201840a18ca900464fcc65240098afe18dc32984e1001603bc30d86f9001207ec08495350dbe4af2011c061004632bc31b81431952194c0188b21008a32041fc84250c56482c63a83a90cc615640a58c3b0602037421d88ff110e2fdc41380db0059052e03081431952194c0118caf0c6e00c459080451902198c2ac862b086e327c0cb80df09022fda011c143195201140188b212416008a0a1c045190200c459080610caa052c419882712ca325c8af8031164220cc4138965192e20d43fd88370ffa018432a8569193e323c06f81430e5e54d4a99877b18ea05dc2de414b808a0a3c6404143906e1ff41a48c9e827f0374215943b29da0b2a001c00321ad04de00182028263000c5a541238006467a08ac0032349042e00191a28207000c5314101800632f207fc0031a9103d60018b9081e3000c56140e18006336a06cc0031929034e0018ab0818b000c57340c380062c7a05bc0031a7102a60018d2a8143000c6a1407180063232022c003195614643978077195e4dac3f1865500622c840228bf727364df417d8c3b01ba01c403ac6350ccd01c60018cab00ee32bc64b80b506da117a022cc9f000600c45908631287620ac4538825115a44c4655865501be334c10c8c75192e1e3431a8ca90cd2417c2b48c8e8063000c65593c9006100ce1d3816f084a0c0406e81e28063000c6559405190232bc1fd8031156600a41d994cb28c232a4442920b226231d46698c9e8063000c6559405000602ec65540298006320465587df195e00a41d982ed254900a60018c8119561f7c65783fb084a2acc0178b210c624e0c5fb8023003a30ec1808141182a32a44908ca48047000c6408425195631d41ff81f50752221c6548afd0a66329200ec3c1060e004c13c93f11179004e001828506d208ac1688dbd060e008c05e8031095a007402280710352080c00982bf04ca099c11893290d6e139426f8033071a48f400881890b5e547c38980291f1e4ab47d8403387be00cc2f1813880533fe47f28d731e85004e183803100e206a402282d11b7a00741158023017a0f7c1f782110052095403a80130f0e03f203ac0a9071a0cc42b6865300ea198433780fc80eb0b1c8078f4f101a38f2038cdbd04560c1c0118070808b36f4115830700460114038c6fd00a60afc12b8028808b0b446de8307004602f4115803100e2105c13b8803035248f40af401d806212b40118dbd060e08ac14282c706d2011403a826104aa0afc99486b70d72028400e8ea31f423f1c7da93030d924504111401d895a007474d8fc31f32142424c401d895a040c74f8ea9003a3a5a050cfa31f923ffc75282871fd101d602283c1045636f41838023017a102c13b880305a2030c10883df0e6e03f491e80f1002601d40c48457252e0282038c20f012a030a022c22b004636f418380450dfa00a2022c22b060e36f41328211005100c618380231b7a03840118dbd060e02f42b5804505a24c3c20b840b04ee200c1158071056a08c4a8e80b704ca0f043e487cf0fce004c3bc8031052e0312038c0231b7a0c1c11582bf0422036418380230ad6011413b84331c5201c404c40458ad60b446de8023060e02f420b82771006083c15f822b26521abc35c86b7261e099c0228091018a034c2598fa10f624002069c0030406034c0948c8f0ac6325a061c0c3057d038636a86fd0de103661e0802881a7034c59c855f1689034e2b1855d167502de80790051ffa12e405b40c59d223cf40818f44816f3eac8078ead1fa23e347df40a18ee61b9a011c0230866105c13b81c523f20c1c6de82d101fa3f1410880350d5e08c2026c4031c79008e001828505a236f4062840b08220ae41598307045602841338263009a0f04101839f07e602b405b80230c6251d4212813d1725008e14280231056209c4538887087e0f546978caf0c5e17b41f68d3d0bea13e42ae8f8f0a2102de5b38b21169a18b44e78afe809b2cd410d9259009201341e080a107c602a411580d306d2195439b80fd01e202dc3198580816f04c43a08773016e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a0205bc0b7017304ec00540b78002221444391310a6654ac68440af85f6070c65f40a18772043204fc09f221e1e6488a409f8f3e1e54888409d824a47ac14b4085821e04da03fc6110ccd00c62128439010a2d0403f80011b0e02ec3ef81371a2e0ecc31689cf15fa2d6494f80311a1a1d44239822e80ff10e408c80bb026e0ecc6288439065e01fc32781f8810b0fe42128b090cb6313a041c121083901fe9058033197d01ee0e5829727b63242038c07f071601c403d8249010501ee32b807b03a2047c0c3408381060e2c03d8243086e01c495081870042542c04280c91c5102160108413032a508405c408380e201fc32b808304860e2c218947700f647040c381c7053e3c0c174844d0fb5020e038838b079501c603f865704960e2c03d821d02d60e7c0d7808304860f241e380710b8e3eb4781829e80e3057c279865700e24a5494b93bb02ae18e407285c90ef602146588cd91656143c63b40859686109421f87b7110a194443783831975020e32b821d2386469c0e883c9078e53340af815700e303840388915020101fe2cf824b049213cc03f838b043a05ac1cf8d11197e1e041c18875107232fc68886a9177101fe125824902bd012e8a186bd010a167427e8488801310244004003828a002a000c07f02da000406281d902de10a40e0800301060e8c189811908621f8414187a70802002440f82cf04de085c01c8aca8013020c00080c5023201fc0b680030fc20a0c20087590012012c1d1831310d2240419f88bb03320692004c0010232000c04180c50fc204f414140038106027c03f816d0842000406280092a6d000600183c900060e7c03f816d013e1084000800b07ea10fc004c885226202dca9581d8800702bc001821b00720a0c3d382fb00fe05b400482bd080a09c40ec81c101ba00041bb809d104a4adc02540098006086c18680ae800702bc17d81190fc2027c03f816d0002002c0018421005e012c9e5800901fa0af4416875105ba0fd41a2812f01423f6c3d586710d4e239c3fb922881fb028403f816d02321f84000800b005e012c04f800308424f2c05782fb0886221c413888510de0fd418987ab020602cc09981cd04ea09cc09781271fb60a3416e875b0eaa1c2c470849708ba1dfc10f837e814301fc0b681190fc20004005802f0096143c050809f000610849e58009015e0bec221888710ae209c1fa87ab0e061ed43dd872102460c3c05984370266073414e826f024a0ce49e28ebf1bd214c41f881210b5502be057821b000200bc04f80030016012c0df807f02da10849e580090c8201fc0b68475110e0fd418987ab08423f046d08303057a048c0a840c3886e03f43e040af8862523c02581bf22160a0c31884070f4e01fc0b6917300160c4c8b78759120e242c486886d0ffe4fbc0ff81d9085250ec6c78881057a02b413792f8813b002c200807f02da37ec00b80a1013a0af203fc0010016076403f80af013d01fe0ec81c10002002c0d081190186031403f804b1db600fc00b82fb007219e415e80dd08560ff413887e124920f6414183110e5e1e9c9ad407f80fe030c062811903b2000400587e1050645bc5718901014244c449094ff01fd01fe08c80010016085c3f0828322de1d6448591530ffe0af43018d8f000a02b403f40c3818606220d2c62d0009068e0df83f5034506860d083bd013d06861cf800100160fd40ec842528c2221489881a0834702cc11f41a1a86a02da0c4c083085a0a0c1d8813d009610340ec83bd08a200e4163818883330d7c3f3418981ba53da0a2c759028904ce0df842102660e841899475110a17ec40f41798d9a4c7a0bbc3c306b905a61fc8a590b6d05961dc859482bf057c26884cf096e39ba0afc76909aa12fc87a41578c1240b20a7c4351045045631b87c6821f1ddc0d181991c4103ae0758cdc8217182c9a340f58e4e4a52054c09f0fbe33fa002c0a9000a002a054c00919ca04541734005801233940549405169a01dc69781150caa001409b83d1105221b407a8cc50b2e1d7c9bb40f5815200246728005026e043c2f18d28801300245a68005026e02a45e280f518ae10dc1c283b31a5e057c95240f5800a04dc1d98bc5065e194468e400981ea002400281370152042c9f985ed1a4903d60048005026e02a41d98ded1a4a14cc44392a51789002669480050bc604da002c005015203d4a08800a800b002469480a901ea002ca0e8ce5029e055c05480f5001650745a68193086a2f140fb84250c9e0014697414f815203d4005941d169a0fe41d48cc5086a2f140fb84251a5e18c49c18141183a004c62b4009815203d4005941d169a33941fc84c5198a002421083a91a4a2bf4697841509b22f1462b8301029d057e44291312a56347207ac32901ea02a467281770152057c194816902ca33142878d25022a4fca0bbd4051699057e0af80a882d302a407a8ce500160e94662816902bf34a42ea815f1a4905a608780a882cb02a407a8ce5281234bc1df800b058a02a40afc655022a4dd207ac0f50015055e00485d51a4903d65e280f5075e0fd4212814f8876221489894351a3903d6054843901762d341818301183a315c21b8197178a03d4697400999ca33145a6814f0016108442f810b0842217c69780a9178a0e440048d28829f331467283a908422d34054814f2422) (ReplayFast.packedGroup 6 0x39fa097ce75025e39f20f9d47f231107be0f78189020e39220f7ce4d0062422a079cf9903de03cc130824b03ea07ec0ff816d006242840f9906921121ac4368924328ce428c75a909d228a1a24101909b016e1a9c10386f323e220f43be845c83ff07d40cc8e431c96395c16a87951c92396472a86b32486519c8a28e011ca61a240ff8e51040714a498841ff8da601ac0f786a7040e1bcc41e913f13d21df411341fb83ea1b5c0fd8e4b02664a3c72441fb8dae05b4018928f211107d60fa8e4d02da42620fac1510312392a0f9d09f0f2a4282079c6d91f32098412580f31c864b5c724810700821ab472690571c1a1bc435786b11ca239543ca8e571cb207cc3e48e5283e707bc36681110de6212c42984ef1f0903ce125803101e64b5c83340f383e600c40c48f9903de4b5c84590571e1a07d40798eb283eb1b648a290930f2a425437886af211e415c6ec824b033200ec0bb81f503f604dc1ad8add0a3e16fc33d41fb9e1a0f1c3e4909105e61b3408882d30de6214c2778c3683eb171436c86f10d064514a7281f5026e0f241e0879125ca25d4a9c41f581fe128a0f9c03125ae425a0dbc10b0a6d06362b4800081030204000417383ea13a481c81f303ea025c0008569026e092481081f509be40dc03584e92072139481a86a10d8e06dc2a388d91ea244fc91592c703520da40b985af031a3e020fac1f5206e05a481c81fb04c240ca0fdc1f5206e05a481c8133206a1acc8c4879d207d07de3298a9e83eb129c36c86e320721e6481f41f38f4a40ca0f5c4a9073107760ee8fe883373f7471b819b1ef107a64199131064a2214404419d9c5606747b8401f8866007a0f3c40b09f5079632a800083b307647fa81331fd1078e0d381231fcd07760838ffe83b73fc40d3900e83b305a40d38fe483ab3ba40998ee683a71fe4a1a41d183a2054409990ea83a3438408390fa839b194c0ab894d01e901fe305807e837b05dc0fc402380463dda0dbc4ad0dd506a6256849a8063132c01841a7899200c20d1c563006106862af8030833317ac0184195898e00c20c4c4d1006105e62f0803082ef177c018416d897e00c20b4c4bd0061057e25d803082a312dc0184145896a00c2099c4b1006104be2578030824f13540184123899e00c2074c30701d1036e1e180da823310240bb411180c605e2014c6b30051042608480008147195c051410f83ee0002074c43701d104369a184a300a9041e2618030820b449c09b40fb9c663ffc07d8eec820719e40fc94070271035e2bf8521255e05fc06b41018c6a0afca86853c810f021c01840ff8a3e2a7a07ec6350001024e0498ac4813b3aec04e81111d1902160d9808480ab015427a803081ef18dc00040e5892200c205bca53016e3abc1498eca816f0a4414a905c813b03ec07b8e0280f713cc0af803080ef06f4018404b88de00c201dc5f50061007ea85801e806300c466e800100ee039404e803b1682012c1e88d168097012c01d8b41013a32444218c8527b6049405b807b01ca00049b580fd0afe08dca6c40fd8bc6322a025c00100ee03f4025803b1682027468b93db024a102400080ff197e0c6c1db878b26d503fe01d8b411a2e02dc07f8ac9158e334ca0f883281ff10a401d8b41013a345c9ed8125081200046eb816f07564dac3bd80ff241220d4439838106220f0c3c540ff8ca2340a07ec0fd00b2005207ec0010fc601dc65f804b016e4fcc08381388097000405b8a89013a00ec5a080f117760f445c493db024a375c5da8d8f015a101c1bc80b317622dac0b2936b0a321b743f186550c66012c3b287490b4d012e05b863325761c3ca6c81050af2287418f804b01da355a04ec09d01e301dc000409d80021f8c5dc80f101ca2094898809d181204e204ec09d104a44c46438d050d52005465f40f180024fcc07280f10bda343a078cd0d0076378c5a040e5816e2b3206dc30d041a4e2a04ec09d0002036c03b80b7159e178c689409d80021f8c19480e1016e00ec0b18001013a3d3a070d3f30001036e417890d007645bc5a040d9816a2dc205bc0b70652000402c852700ee1dcc2da901c816f0004a088c8e80b31f8c000403b80623374019d405000100c602c8c51006210e402c8d87007500c621c8001006202ec68b8acd070a1f7c21a8cbf00662ee2018c05918a2108c0188b4100b210e46c380b71a2e18c49cf938316b214540b4888718261d443818125104e189c6c740319682016421c80db03f203646c38031106653fc5dc40db80b2314418080010fbe482c65f83a900b230f45a083f90876221c018c03100021f7c06d8c13104e068c6c4800b24223432018cbb900b200c400240d980b23142062d3c9000100ee5dc803b1a0d02e622088850f4e06fc0f986310d76221c4139131253e03c406c4059977201640f08d06815f4eec00040599826000421b819700b22d045dc8d170872000405d8acd07664a9444291312a56341a02ccbb9000210dc0cb8439084a02bc0fc8059016f345c42f8c8e80b310941fc8411016e20cc89888850882016468b40b7884a4c8435480d505a232fa057c001086e065c05b80af110a221c06291310a6654ac05c40af884a0fe4a3084412a760e7c05740c5800222144439131226e54ac05c8d911a0502e621b81971a1102de05c8887104e44dc05b85b52296)) (q (ReplayFast.packedGroup 6 0x53bc85d40b9858e23bc882404b836e001c35986ef0002012c12691c5017243ba025c007000606dc377804a81cb41ac079825f1c89034602080d1048241848558293220d01967d0815f025e418485d90bf00c7051472f404b8d6a3e8435986b10cfe1a74877907b21920104104883d227e012c47782c7228e43fc25381e28097019488480ed02223cba01ac03b026d001e00386ef0d6619fc01a824d094e3ecc0998fb0806b00d471380311f6100d68e2803c800f1bbc00186b30d6219fc00380352532012c036825f213e04cc849404b8d6619fc94c804b04be1e8c02e404b8cfe4a642b586b50d66012c018816d0f4642e2025c67f2532141434e804b0f46396a025c1330b1e38fc8688e5c807b0854018816d1fc900d6377800700061acc358867f006a012c031825f094e00f2031c06300621e8c78d40638f46383a025cf171e46097c0188e14806b1bbc00186b30d6200d402587a31fda00c471c404b9c5600c47e940358d621abc377856f01ca012c0ea865f000e08742b5863500061ad4359867f04be129c179805d006a1f243e889d505de4bdc13e83050176024406486e902ee040a025c06303aa1bbc2b780070ad6141400186b50d661ac433f869d11de11f407c8111109647740cd804b04be05cc02e83af04120104a14404b8222212c16986cd043a07c400186b50d661abc35886ef0cfe1a7419d830f050a0454283806d00961d4c10c419b894e128c8e8918704d625d40dc830f0532449c6be818e81f3066c2539187037203e20cdc19b04be08e4036803b130a04cc73941d58dde15bc3f180e483374274099909081f3066c14c40e58dde15bc2b586352a32199a036c06d1cd204cc73a406d82da00c4870405da0fa04cc83f403d9e1a04cc7874007843a001c33f86ef00061ad417d8263094e1acc0ea86ef00061ad417d826300da1abc359856b0ade18d47e291d30a7d001e10e82c9007a017406a86ef00061ad417d856f0d5e1ac4072884901f223bc01a821b086e0bbc00392f7186a302c2dd800a81f3035417d821d05e60d52072c21d00061ad417d82630d62080c00882fb0f9a1f2489a835480bb035400186b505f61bbc2b786af0d620a4c181835305e6086c16f843705de4bdc005805d0f92083a02ec007127e33fa01ec2c901aa087400186b505f61abc358835305e610dc17792f7001600f4831404b809643cc09991028097012c86e90bd20a6451c19a9464809704cc2c7905d21820cd430940038dde1ac435786b504c2092c07c8243009603948c380030d3a00c47208e471c463a14020858f08ee224c89f811100ba3a0c80987c91d0d039612186ef0062090c07282610d6a1ac434e8e25047e38e2025c2430dde00c4121804b01f2415c07282610d6a1abc358869d1c16384c11f8e148487012c07c905701ca1acc15382610d6638b207cc2430d6603e47f242438d6603e41308e2d0dde05b207cc6ef0062039413086b50d5e1ac434e80f91c7e39d4738823f8082090a07cc6ef0265012e35a81b704c21acc0af8fa101ca092c35786b10dde1a7407c804b047e39e4121d5070b1e211444b84770007000c000423f806203e60f790e71cc641bca83883d227e518c874930f01f23c820f7c2431cc605b486c4195849e439a079d06f028a41c2072c25d0d6a1bbc0794035843600d2025c0311cf9000e282824b04ba09840db86b50d5e1bbc2b58fa100960a1437e80d1107a44fc001819503de03944778035082e1a1c10d41efa52a128a0cac6b303dd000e37781b704c2097402581150dfa14142b5867f0c7218cca1891d104d21bbc282856b0d621acc130867f04ba1bf4a1891d1025e1ad40db8fa1050a034441e913f04961abc07288ef006a104400140e581ca39b472290271cf503960a2819528c641c2025c6b50a0a15ac7d086b30d5e1ac433f8257047e1434282856b0096099c12380cf01ca0a4c134ce4d028a4262072c6390a0a15ac61180d312ea040c01f80e5026e021c7364267a53247446f28a7c84af429c73c824f253203e4794424fa1ee051473c42479c0a051476442439c6205147f941b78dde06dc0d1c1a3000906de35786b30ab2000431a81b6847f1f7c424423d8bda33ca0cac145032a43e2084c76b021104be09790fb1cfa051487541eb873607aa11cd0df02da399a11bc9bf000108c6938800084531f7c0004227800a34f43848c2282bf3e849f180411cc504be09790e102be39a2097c195025d087e1fc83f7161504a65ae81290257329c0958b22842f05a471741e383c643bc0c48e6a83c7041c0188e8083bb085c71941db83b619840f181dc824b476c91740c78d224d8c78f40b99d02051487f407580ea00049e480b880eb00043f1807481732a4c5758ac5084a0fec05c8a7f018e49dc24a8884818f071456283fb026e0bec049821f018e33dc20b8807086e09dc6f79159024a0d1c387800b23f21d6455c849315b502e656284250c62217c9c1800b1542104405c82fb043e21340508888817310941fd800124ee30544438ae1017214cc1b540758caa01d409b42238a36166a10fc79b1589086e1ee92ee84331bcc234417982f207e210bc1a71c59085671781331c59084676281a71d99083e1018010840f19dc00042038f2a1e747ef41ff80221e747ec41fb8a4e000201fc03f045d07d687690fd028a) (q (ReplayFast.packedGroup 6 0xf1c0d7824904b600bc68a808b0f920404a4d802b018a1f340419135014f029c2d283551dc506ce0239143005223c207ac19b0d2a170c07a41b192ce02de07e826e8007022c00180e3012e02440d3802912ce4f3c8a180fd0406060428d81b1020202da0d8c25b11e102de048808b0006025c07181a712ce4f3c245867f094e03f41018181250202dc0cc8c28834f077c070857f0ad6057628d824e823b00cc05d40038006025c08e937302ba025c25381ff10420f1ca21415d812e066c2bf827103560f6a08ec003012e0762001c09700061bc436c80d504c200443ce8fd48193098c07e856a814b032406780a504d9044608e81230221047608e8151020e436a08ec11d21c904d676087a51d9d047609990f4822305a40d390d882171b6402040fb847e221a07ac0fd0392234206cc0d9114622ac898882f03a5039e002855d19d9034621283f9161207b469e40cb8336010406a848c818f0fe493b40c38d6e468204ec57f04e101c602080d50ec1014e2ae8ced10fa34f2000c203031203dc07e800100e21cc40208053078e031a029c189040603dc07e807101f6077c000815d0e62010427681fd01ce1ca402981570216009c0cd81b90956030c7d684ed037212ac07681350139030e0bf819b056208ec0248175056e032c06894452892469a038c20303be00040ae818900aa06c40d580f5259e23c2000c0010312077c10180fd01cd00060388001036a080c07e81df022203dc07d80c309d604743d181d081f71cc404b80408187171c0664001840603f40ef8111012e09840004071836601c4061807b0b8e077c10191e31da600443cc80fa818701c40ef921f037609747144071837606cc038820301fa03dc02a86af0e621c8c37884cd0d22030c3e140c7840603dc0cd822d018e1ca20aec05123c5031e04b81ad01ea1f2410181df07b21e143e680c7094201242668e28818f18348f18055099a057406382b91c51076e0f2822a823b076c0a8811c83b742ec09990be8003076c00042718e6600020fbc1f7000109be9ff8000817702ec0004101820200020e6c1cd000109b69ac800080ff01fc000420184020002135c36b0001009e013800084d311cc00040f581ea0002133d3e10001099642c8000829b0534000415782ae0002085c10b0001098e9bc800081df03bc0004257a4ca00020cbc1970001093e33d8000849754d400042478ae20002121c3570001090626c8000847f14cc00042398a5a0002116c44b000108ae9ba8000844b25fc0004221a6d6000210ed4270001086e88f8000816302c4000421992ea000210ad1eb0001083ea6d8000841337440004205a83a0002101d295000107d6a08800083e321e400041e3a6ce000204dc09b0001077e94b800083ab4aec00041b7a52200020cfd2630001067628c80008337194c00041958c6600020c5c7e500010626335800082e7199c000415f8cc600020a3c6610001051632f8000825f18e4000411d820e42e2082cff302463fd2074c15102d23ffa060c2d90891005e00084170c72111400080e9038a105c10584370caa136400b822d060e08ac13b86c127f2030405e8fac81d300040e284170416195400b822b01d233dc9fc8fac802f000400b81050002005c08a803307960c140978417038a1954105819d0242062c08e8de1238104be1838001082e09dc31c81df1d6e4efa08ac001022a105c26c407789e201da08ad1270025044635c8340820707240e3802a81f30f0400180d509fe1bc2079c18902a2041c73040e5876a06148e2878d07820e6206ac0032311016e02d83d881a3362c00182648173000c2a7406588524c32031c0d5015a3a2200bd41d002d015e20483c308f60834a228d63000d012e74a819f1d79010600186f0800f0c349c64003836e001c35986ef0006471412681ee8007012c35a81b7000e3e8400186b30d5e1ac4377867f00ae430c873910720e60104830883d227e018c25392991cf23ca496e81110f92404a031c003036e001c357805721861ac488386b51f421acc873804120c220f489f90730dde065487b825f00d6451c07c91a90171015e0258007000606dc35a86b30d621bbc06880f311de1f24163805700c601940724063a10242ec85f825f00c50196081811504be01940fa883d06e61b44a2e41158f2e42b2081d0ab04be04ba02bc0f311de0b1c02587c90d6a06dc0038fa100061acc35886ef0cfe1a7425384a323a2461c0af85af00ae040c08a884b109e477445a8209028a43147c990c70da21cfc1bd8782822b088411286d1218e0dc47ca40f381a21ad40db80071f42000c35986b10dde19fc34e8115094e4a648c3815f01e6051c0b981111e3a3cac5148edc82e700c47224111822200c473d4147a0de43a40888f2081e7212c8ee820901e6212c8ee8209028a00c472f4145866a400208ac1b70d661bbc07c825f03dd03e684581332131034602586b5036e001c7d080030d661abc35886ef0cfe1a7417d829304c6129c068883d227e03e408a82c701da051a08ac2fb0526034441e913f022a41b48a390be822b0bec14980d11082239441e913f022a451c86c90fb21f20cd4088930725d23c940058ec90a0a29846614115a0de04cc83840f98cfe129c47787c9058e03e4081d06d20ee1e5c83c40f9a28e43f485f879721f50346068820501e7) (ReplayFast.packedGroup 6 0xc6200ec2290039028e0ca85a2813f028c194809f02021dcc00381630eba3d2a051cd47013f04f45ad875f025a0ca43b9800702c601647b44099a2622214419833703d2002a001c0030371025e26e810a81170fec0a0402b812a023c0154085820e032201fc3f9007d020e0fc807f800e01d203ec1e50c3501860cd8200804b018401281d880c3076404c806080f71d0c0ea407783f2083c09c4057a8c21094a71403f880e33fa014c4ed0051008e04b8023000e00fc0d14049818e2a6459f4023812e001c011803f80ba06f2011c049007e15ac0114049835e000a01fc007007e07e402e80491f8e13a42b5404980ba009a01fc09702ed008e85287a52101006e0d58002801b049c0a9819b01ad000e04b800d091e000c9a1400d8092001c00d8145028e15ac02e81f9007e01dc01185b103b21f2425094790a56146c05d80570c3606d43a483c704aa09241e0808b04b651fc09082bf001a08a43e693b7010644d4053802a80ef006c2b5805d000e01860fc80d50b61015e28d861b0446046a00dc1cd00ae035400d4057800e07342d881f880a303f408640498092000c131848f0c0d012604b8049078207ac024809701f20f040da81d9244e23c2024c00703f2022c04b81e502e6065407e8967009207cc1cd81d88093092c99585b0808f03f401cc1e502bd001e003825680374d0c0734007800e09bc07e80970ad5001e10380070072113c0238188800f00e400d80070372129403d8047816e15aa01cc05900fe006c01c807b031a01dc003803f008e0efc0f384fb037606e406783e100a205f411a80ab061603b2023c01b007201dc003822128fe09bc23f819e8073001c01f8039031202c426b80470092021411083c5000e46b40f2822b0c8d01261df83c5000e006c0d6807d095646ac0c8811f04e2510c04f40478072001c2cf81bb0372045c03e84ab032210b41ca83df09f500e6003844f037201f48d584ab0376045c0c5859f0322006c4bb86190199006e00d8220801f003c020401b840e01242d0804704ae03540c6830b061a00e43948007007e033c07681e500b2067413781f504561cbc3b1861d00350126003830b01dd011e12b86d7251d001e07a8007004b028c020400781ea0994003819501c6077c2bf84dd09c60304a9687430431001e1e480f5008e06e40bf8185030606ec0408265000e1ca4012805721060c340b392ed2075001e07a8047037205fc0dd808104ca0124012840b00ae218c003404980921824137404984ae03d402381b902fe06ec040819b00c2033c0249085040a05d2030c26501ea095c26e952d273a078c07a825709c6011c040826500b2067413784590e5e52dc30e80390037018400d802d027e03740698ef10b1e3b9a07ac0f504ca04a4001848f03360654071857f257a54c40d58158825303d404b802f01eb0f2407a41278336027424180d681eb06e407a80770b8e088207ac1b90376045c0fd805100b200cc5244085812e0212071d2cd01c6049c07a805d02ee19e207ac15527c9035e07a80d681230244719816d1fe9038e1e3819504c6038c8a49343201e05a47fe40e3832a0f1c071810d83ca05ca071c10d024e05540ca9149036a0964037836301c616640ae8230821b055404e82710c1e05dc08641278ad608da091c5ed17ad04460f2822c821b07e4123813881e70f9c3e940cb8afe032c07941078bee19ca082cb09161502fe05f8151020e3b0a074c2110246041c76340e781d20412068c19b0b964ccc2e640af8062129c0ec4027804e156405740538aba0012013c559000a009c002855d0ab2014c06881390bae34c40ca81f081a3014c002855d0ab2016411285ed1a61014e002855d1a7a014c5aa840706f220bc486882522622f3c2ac80e7225e04e40ef8d911a61014e002855d1a7a2f3c316803301ce0fec21280d102720ecc4e792a500a6002c4438a0f04d10346002855d179e00cc073929f1a79009e09b82570aba039c2ac802716aa04346648bcf01ce1574068865b044e004c62e410d8ab2009c2ae8b5512ca209c44385b91a79009e013803e820304ac194812d025103ce02a818d006103261fc87b6817f3b240998ec480d303dc03440bb82d236a2039c19b032a479a01ac0f70f8900060008041018a1cc2000c0bf000202ec2b5805500e600d205fc0bb0ad60442000c0bb0ad60444000810c817715ac11b922081330c8c912403183ba049c0188fe88123049c10b40358132024401a40719ede12144b384870cfe354403d406d833606542bc402981e607ba007c0710daa1b5c344867f01460314064825f04ba094c05f800f03f2086c014803c801f06e40dd8117017615ac2d7824b028a02e40a783e9288a003c0b382230f2a01b2064c0c50dae055ca9680c880534ee401480510375032601f86d50d1219fc118825d04be094c0f280b9029e06540dc81bb017e511421340bfa30a452460840a38dae0882038c6d700210176001848f033603f4116802f0afe1994a9880f50435011e2748256805f011c02c802e808f03240c4402f805e000c24780bf04c2093403880d501960104037817f02ae1b54048825f0ad6004402e80a3008d01763ce805c8147028c07640bf805e000c24781d8808f02fc17985a4805f0394001848f0336011c4b393cf01fa080c0b981810a36136c0d881b32a5e)))) (q (q (ReplayFast.packedGroup 6 0x1ebc0098b9e800f178c0fc4003975a0006000800d001e006400d800319e602ac02980230009000e00d80190006001c007800d003e178ca7386790102001200dc003000e000406f86510766049200cc03b0005003e02c800d800e072c0078019031a00343438005016a3ab200cc00101be00647758047004d00660238001000e072c02980050d0e02d4751400f8006021c000819301be38f44188ef4801b000406f8ef48007003c1148001001a54ac8988885000e04ec00583f9084a110417d80df0ca204941cf94fb0b6e07845848005106644dc00180191b22026444c8c28803330d463681c319a9000e0068007000201d421283f9161200140c68019000e000406f8651024a0e7c001816b2a5644c444283f929f61094584800501ca017466a86310295003e0038001001a10941fc8b0900a20012006c07f000e00040068053000a036400787030e5e006c011c007000213e4328802319e6028c0544023800e02d4317800109f219440e0801f06f252a41e985910b1a0d9a006c1110019007e003882f121a4e14054401b80362c241f98035007d006e20f809a801b01d403f800d003305dc041400d8002068406f865101ca32e466988370ffa00642b580fd033233cc2bf800d01a254c424780790aa213dc6b7807c8033077c075400f800e000406f865108c6264c1e688b3107650d2003c00f0002006403a8007166a0784585952b2262221409d800b0822006c4a98243098a007c04581388037003c000801900ea001c59a81e1161654ac89888850276002c2088651075216e41978b6704822c4a00cc00f0002037c328801b1626481c41b91310ffa221401d8019018a00145b38993273e1cbc0ce8b348033020400c401b886e003c000801b166a0784a9583b3161644c40cb88850285006e00c800f00b217b40708b5a803309ac0078001181244c4442801900b208a459a847116cd0066000817101be064c7be83311de9004608e8074801f003c08e80750bc608ba007c033023a071400080df0ca207042d78075001e162c039801b09ee014c0028011246e254c214920902de20dc41a9131107635ec3fe8873110a123c2a9803b04361b2c3bd817b07060e04005806b079e0c5c18a810903521b9444e8cff0afa1fa2008c00101be1e341ec823904361cbc0b5848f0119003e09782030066087400c878d0022047403a803b0bda1e540c68cf3001e06940114019823a01d401980010ca2254c9049131110a17b46798a130031006e04081c50035008e1d9925f254900661148d46801f03246a340018002003c0198b54801f33b42128023023a071400c800f0f56308c03a8031100a119c00281f91a6202040d380b0804700045aa401980022d54019811d00ea07140078ced084a0fec1d9929f08ce51840fc8d31110e229403984f70046005c08a815b1ace4e9400c809d004e02b431683748047047403a8ced084a003c2338d3107660feca30888522624a7c0fc857f0f560d54036805700ca05ac02d833c8033109457e8d19198209a40b787510031003e0628d3c8003008c69e80250002001c0078075184615ec00280a7007500960118001000e003c6988029004a3622014ca9b1bda3092012c82f121a34f420393871a61008e07880018396003c000811119da025c0024001801e072c000856b00524814295802322ca0092011c56b0a56009402e8022805300042b580fd0052043401e8177005e07e4085805d1d4205b46ff403d801e02cc6114029807600042b580290a36003c54d8093157e02cc0248d5b15aa05dc0fb8ad68053000401280010ad603f403a803d018205e2000c001001e072c02080450a764814052804300510116067926b017e042c0744041846203f40ca80708003003c0318231001e00042948067008a01040574067801e08a4086806381fa03dc394403d801e308c6768d3101660c0c024400f801e018c01e8137018a0ecc1fc84252796532c089843f1a3e346c07d8d18807b00f420c80f104520904042403d801e33b40e58059007a003c031813703960534042840b044202e436e92d300ce33240b78f7d039e0c341604067826e482c09c817100ce3df2042c0ed08fa3bd2033c209071a019a01ec0b90442102c1198309017a1d3c6cc803d041501b662e835529fe019409c920b1991018e031800719d9018e007842500c6003c002406397ca4f2c03182fb07520ebc3a78cc922c2002a031c65b18b9003e0888051001e00ba00dc0fd0462031c0fb81a70a3a0c7c012801b016100be07e8231007605dc0cc8679005e0094048852b0a3634c40fb8d591aba3552017c05d00da2b52007c051016e03540858011007605dc0cc879d0cf2086c2e78ce915aa05ac0c18185005e0fe4007808500c6015a02ac20d023100a601491d700a9032e280807c814718bc05a81bf0f4e210c412882b105e21ec453890d0ae614448a5846d0ea2028a064c41b048500de0f28036818f079407f40c183ca15e205cc1e523f9026e0f287da81172d9c0458b12812f109404b8c2316aa0c0c1be4097843e10940f08104807b1d2c82140319a7a52c46114025807a025c01840138136004a011c1e52686076405c84370b4a0c3c0118024805f00bc40c40bb85c621aca3a88870ea21c0c056882713be4a9a058c06d019502ae0f281b6811b194404640a7831a) (ReplayFast.packedGroup 4 0x40c015801f0196017a00fc49d0f1e061ca98401b82b6085200bc019000600341e18009001e00ec8d080c3273a1afc02c800100c2087419682cd019e04d2006c0030012003c00681950afe00ec04a801704e2016401d819304ce087494180368013000c0fd8008803303c4001401789ca49cc0c5803880270b3401680888013000c007807b085a0034204800913f20edc02c824508a50026001800f001a102403d842d0e86064c17a832300de0e3c0eb838d0042071c0048c730dea09440c580f2801b510c006400f8442000a006c7732566103c0c58068800f000457f8ded17c5000e0008bad018a000c002800d015600ea001c00117c6000c57f83b3296218b45b980070016005c3ac87af0f52240a003c00100062bfc5f1862d07660034007895305c61d441348006801f0004006800315fe056c5f194b102ca2dca006c0010245000e001800f001a0ecc00980191a8e30a431891b280330ecc3159547105e24346c891b31869004e00780030026002c09e85ed1a8d004e1d9800f0006004c0009547105e24343d94013807e351c31880a1199a108405d86e4801f00045d6800307660064005800f0025006600180130226107c087401380022f5a007c2130225003611e80038076000c1d980ab000a4f2c4b28421104e221c221800105d6)) (q (ReplayFast.packedGroup 3 0x2a004c00300e9001e03f8003800e00240c7800301e20854006809f0786002a004c00300b200240c9800f03b6058a007c03300050026001803303b6000c0c98d7d001200548df4009809a001e0008003032600ec004820f012a00340078007002e0f0c0098061043a036c0b0802d0e520b34907804a802f001c007800d007602540c9926902c604c409780370405004e02c8002800f00040068bd700060024003400f800200345eb80090bae01da006c1fb0005001e10a820f000d0026000800d0076002400787430006064c1e18019002e1db400d801f0042052418e834b126201543948012803f15fc0ca808f012a) (q (ReplayFast.packedGroup 2 0x245eb938512161ffc4b280048013001c000800d00160024002800f12ca07e44138921110e1e4a007c001004e2f3c00284f90c9a028a006c00117c5002e08880fd021a00040068009018a2f8c007800b0d76217c1758421003a2e7a007c0010012038c027400d8002002406287af03322f5c0718be30d76) (ReplayFast.packedGroup 0 0x8007175a000c008800115fe0314000800b001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32977 : (runProg 6 (evenMask 217) (s32977,get4 s32977 0) p32977).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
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
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [12] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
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
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h44 h56 h60 h64 h79 h80 h84 h103 h108 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s32977 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3339,(R (R Z7465 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z900,Z4527,Z900,Z900⟩,⟨(R u29 Z1507 29),(R (R Z5450 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2304 45),Z6719,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z139,Z3596,Z7635,Z139⟩,⟨(R u93 Z1088 93),(R Z4922 u79 79),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1755,(R (R Z5604 u56 56) u120 120),Z1755,Z1755⟩,⟨(R u113 Z2507 113),(R Z6862 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3873,(R Z7786 u64 64),(R u8 Z366 8)⟩,⟨(R u8 Z1209 8),(R Z5071 u79 79),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u109 Z1917 109),(R (R Z5757 u56 56) u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2731 u125 125),Z7089,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z546,(R Z4219 u79 79),Z546,Z546⟩,⟨Z1383,(R (R (R Z5231 u56 56) u79 79) u120 120),Z1383,Z1383⟩,⟨(R u109 Z2115 109),Z6154,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z3009 60),Z7308,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3430,Z7489,(R u65 Z28 65)⟩,⟨(R Z957 u20 20),Z4583,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 Z1554 29),(R Z5483 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2331 45),(R (R Z6764 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3651,Z7658,(R u65 Z221 65)⟩,⟨Z1121,(R (R Z4962 u56 56) u120 120),Z1121,Z1121⟩,⟨Z1811,(R Z5630 u103 103),Z1811,Z1811⟩,⟨(R u49 Z2525 49),(R (R Z6937 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z452 65),Z4078,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1292 93),(R (R Z5123 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1956,Z5796,Z1956,Z1956⟩,⟨Z2780,Z7129,Z2780,Z2780⟩⟩,⟨⟨Z579,Z4314,Z579,Z579⟩,⟨Z1414,(R Z5256 u79 79),Z1414,Z1414⟩,⟨Z2182,(R (R Z6307 u16 16) u80 80),Z2182,Z2182⟩,⟨(R u60 Z3067 60),(R (R Z7403 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3491,(R Z7511 u64 64),(R u1 Z45 1)⟩,⟨(R u84 Z1019 84),(R (R (R Z4636 u56 56) u103 103) u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5527,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2363 109),Z6801,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z290,Z3739,Z7700,Z290⟩,⟨Z1145,Z5005,Z1145,Z1145⟩,⟨Z1828,(R Z5672 u103 103),Z1828,Z1828⟩,⟨(R u113 Z2558 113),(R Z6991 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z488,(R Z4124 u79 79),Z488,Z488⟩,⟨Z1335,(R (R Z5153 u56 56) u120 120),Z1335,Z1335⟩,⟨Z1976,(R (R Z5839 u56 56) u120 120),Z1976,Z1976⟩,⟨Z2916,(R (R Z7192 u16 16) u80 80),Z2916,Z2916⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4402,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u84 Z1447 84),(R Z5279 u79 79),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2230,Z6354,Z2230,Z2230⟩,⟨(R Z3206 u125 125),(R (R Z7423 u16 16) u80 80),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3538,Z7555,(R u1 Z99 1)⟩,⟨(R u84 Z1035 84),Z4688,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5567,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2475,Z6839,Z2475,Z2475⟩⟩,⟨⟨(R u8 Z310 8),Z3810,Z7738,(R u8 Z310 8)⟩,⟨Z1179,(R (R Z5038 u56 56) u120 120),Z1179,Z1179⟩,⟨Z1854,(R Z5717 u103 103),Z1854,Z1854⟩,⟨(R u113 Z2614 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z507,Z4162,Z507,Z507⟩,⟨Z1356,(R (R Z5179 u56 56) u120 120),Z1356,Z1356⟩,⟨(R u8 Z2039 8),Z6058,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2978,Z7254,Z2978,Z2978⟩⟩,⟨⟨Z722,(R (R Z4454 u56 56) u120 120),Z722,Z722⟩,⟨(R u93 Z1486 93),(R Z5305 u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u44 Z2251 44),Z6486,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u127 Z3294 127),(R (R Z7442 u16 16) u80 80),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3355,(R (R Z7475 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R Z907 u20 20),(R (R Z4538 u56 56) u120 120),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1527 93),Z5459,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2314 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z165 u20 20),Z3616,Z7643,(R Z165 u20 20)⟩,⟨Z1098,(R Z4927 u79 79),Z1098,Z1098⟩,⟨Z1761,Z5610,Z1761,Z1761⟩,⟨(R u113 Z2511 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3877,(R Z7814 u64 64),(R (R u8 Z378 8) u16 16)⟩,⟨Z1229,Z5097,Z1229,Z1229⟩,⟨Z1937,(R Z5766 u103 103),Z1937,Z1937⟩,⟨Z2754,(R Z7094 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R Z560 u79 79),(R Z4226 u79 79),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1393,(R Z5237 u79 79),Z1393,Z1393⟩,⟨Z2133,Z6194,Z2133,Z2133⟩,⟨(R u127 Z3042 127),Z7314,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3454,Z7495,(R u65 Z32 65)⟩,⟨Z962,Z4596,Z962,Z962⟩,⟨(R u29 Z1565 29),(R (R Z5490 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2335 45),(R (R Z6781 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3677,Z7663,(R u65 Z233 65)⟩,⟨Z1128,(R (R Z4975 u56 56) u120 120),Z1128,Z1128⟩,⟨Z1815,(R (R Z5639 u56 56) u120 120),Z1815,Z1815⟩,⟨(R u49 Z2530 49),(R (R Z6943 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z471,Z4087,Z471,Z471⟩,⟨Z1307,(R (R Z5134 u56 56) u120 120),Z1307,Z1307⟩,⟨Z1962,(R (R Z5803 u56 56) u120 120),Z1962,Z1962⟩,⟨(R Z2784 u120 120),Z7147,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z586 u16 16),Z4331,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u60 Z1420 60),(R Z5261 u79 79),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R Z2186 u108 108),(R (R Z6314 u16 16) u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7409 u16 16) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3498,Z7518,(R u65 Z66 65)⟩,⟨(R u84 Z1023 84),Z4652,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1641,Z5537,Z1641,Z1641⟩,⟨(R u45 Z2384 45),Z6819,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R Z294 u72 72),Z3759,(R Z7711 u64 64),(R Z294 u72 72)⟩,⟨Z1154,Z5014,Z1154,Z1154⟩,⟨(R u44 Z1832 44),(R (R (R Z5683 u56 56) u103 103) u120 120),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u49 Z2579 49),Z7001,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z495,Z4140,Z495,Z495⟩,⟨Z1343,Z5159,Z1343,Z1343⟩,⟨Z1989,(R (R Z5853 u56 56) u120 120),Z1989,Z1989⟩,⟨(R u113 Z2933 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4423,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u84 Z1456 84),(R (R Z5285 u79 79) u103 103),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R Z2236 u108 108),Z6386,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3242 127),(R (R Z7428 u16 16) u80 80),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3563,Z7569,(R u1 Z103 1)⟩,⟨(R u84 Z1039 84),(R (R Z4696 u56 56) u120 120),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5577 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2485 u80 80),Z6845,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3818,Z7744,(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1186,Z5049,Z1186,Z1186⟩,⟨Z1863,(R Z5725 u103 103),Z1863,Z1863⟩,⟨Z2628,(R (R Z7073 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z511,(R (R Z4174 u56 56) u120 120),Z511,Z511⟩,⟨Z1360,(R Z5209 u79 79),Z1360,Z1360⟩,⟨Z2067,Z6102,Z2067,Z2067⟩,⟨Z2990,(R Z7291 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R Z748 u16 16),Z4476,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1491 93),Z5432,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u44 Z2255 44),Z6522,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3317,(R (R Z7447 u16 16) u80 80),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3393,(R (R Z7480 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u84 Z922 84),Z4547,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1531 93),Z5468,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2319 109),Z6740,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u84 Z181 84),Z3620,Z7648,(R u84 Z181 84)⟩,⟨Z1107,(R Z4932 u79 79),Z1107,Z1107⟩,⟨Z1770,Z5615,Z1770,Z1770⟩,⟨(R u113 Z2515 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3923,(R Z7842 u64 64),(R u1 Z414 1)⟩,⟨Z1254,Z5110,Z1254,Z1254⟩,⟨Z1946,(R (R Z5775 u56 56) u120 120),Z1946,Z1946⟩,⟨(R Z2758 u56 56),Z7110,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R Z564 u79 79),(R Z4232 u79 79),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1406,(R Z5242 u79 79),Z1406,Z1406⟩,⟨(R u44 Z2151 44),Z6258,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3049 u124 124),(R Z7342 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3460,(R Z7500 u64 64),(R u1 Z37 1)⟩,⟨(R u84 Z970 84),Z4614,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z5499 u56 56) u120 120),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2339 45),(R (R Z6785 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u8 Z259 8),Z3684,Z7676,(R u8 Z259 8)⟩,⟨Z1137,Z4986,Z1137,Z1137⟩,⟨(R u44 Z1820 44),Z5653,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2550 113),Z6956,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z478,Z4102,Z478,Z478⟩,⟨Z1318,Z5141,Z1318,Z1318⟩,⟨Z1968,(R (R (R Z5819 u56 56) u103 103) u120 120),Z1968,Z1968⟩,⟨(R (R Z2809 u56 56) u63 63),(R Z7162 u64 64),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨Z605,Z4347,Z605,Z605⟩,⟨(R u60 Z1429 60),(R Z5268 u79 79),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u44 Z2197 44),(R (R Z6330 u16 16) u80 80),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z3182 u64 64),(R (R Z7413 u16 16) u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3505,Z7525,(R u65 Z70 65)⟩,⟨(R u84 Z1027 84),(R (R Z4659 u56 56) u120 120),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1653 u80 80),(R (R Z5547 u56 56) u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u45 Z2397 45),Z6824,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z298,Z3765,(R Z7726 u64 64),Z298⟩,⟨Z1165,Z5024,Z1165,Z1165⟩,⟨(R u44 Z1836 44),(R (R Z5698 u56 56) u120 120),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u49 Z2590 49),Z7028,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z499,Z4147,Z499,Z499⟩,⟨Z1347,(R Z5165 u103 103),Z1347,Z1347⟩,⟨Z1999,Z5883,Z1999,Z1999⟩,⟨Z2946,Z7203,Z2946,Z2946⟩⟩,⟨⟨(R Z694 u16 16),Z4434,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1470 29),(R (R Z5290 u79 79) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2240 u108 108),Z6414,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3246 127),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3574,Z7597,(R u65 Z117 65)⟩,⟨(R u29 Z1044 29),(R (R Z4716 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1729,Z5588,Z1729,Z1729⟩,⟨(R u49 Z2491 49),Z6851,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3830,(R Z7758 u64 64),(R (R Z352 u79 79) u103 103)⟩,⟨Z1196,(R Z5061 u79 79),Z1196,Z1196⟩,⟨(R Z1868 u108 108),Z5733,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7079 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z519,(R Z4194 u79 79),Z519,Z519⟩,⟨Z1368,(R Z5217 u79 79),Z1368,Z1368⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z6111 u16 16) u80 80),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R Z2994 u124 124),(R (R Z7296 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4494,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5436,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u44 Z2260 44),Z6554,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3323,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3417,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z24 65)⟩,⟨Z927,(R (R Z4574 u56 56) u120 120),Z927,Z927⟩,⟨(R u93 Z1535 93),Z5475,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2326 109),Z6754,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3641,Z7652,(R Z189 u72 72)⟩,⟨Z1114,Z4956,Z1114,Z1114⟩,⟨Z1788,Z5623,Z1788,Z1788⟩,⟨(R u113 Z2519 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4062,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1278,Z5118,Z1278,Z1278⟩,⟨Z1950,(R Z5789 u103 103),Z1950,Z1950⟩,⟨Z2770,(R Z7117 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u44 Z569 44),(R (R (R Z4238 u56 56) u79 79) u120 120),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1410,(R (R Z5250 u79 79) u103 103),Z1410,Z1410⟩,⟨Z2170,(R (R Z6301 u16 16) u80 80),Z2170,Z2170⟩,⟨(R u60 (R u44 Z3060 44) 60),(R (R Z7399 u16 16) u80 80),(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3465,Z7506,(R u1 Z41 1)⟩,⟨Z988,(R Z4627 u103 103),Z988,Z988⟩,⟨Z1606,Z5516,Z1606,Z1606⟩,⟨(R u109 Z2359 109),(R (R Z6790 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z267,Z3719,Z7688,Z267⟩,⟨Z1141,(R (R Z4998 u56 56) u120 120),Z1141,Z1141⟩,⟨Z1824,(R (R Z5659 u56 56) u120 120),Z1824,Z1824⟩,⟨(R u113 Z2554 113),Z6979,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z483,Z4114,Z483,Z483⟩,⟨Z1327,Z5148,Z1327,Z1327⟩,⟨Z1972,(R (R (R Z5828 u56 56) u103 103) u120 120),Z1972,Z1972⟩,⟨(R u127 Z2831 127),(R (R Z7188 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4362,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u84 Z1441 84),(R (R (R Z5273 u56 56) u79 79) u120 120),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2207,(R (R Z6342 u16 16) u80 80),Z2207,Z2207⟩,⟨Z3198,(R (R Z7418 u16 16) u80 80),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3530,(R Z7530 u64 64),(R u1 Z89 1)⟩,⟨(R u84 Z1031 84),Z4668,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1657 u80 80),(R Z5560 u103 103),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2435,(R Z6828 u64 64),Z2435,Z2435⟩⟩,⟨⟨(R u8 Z304 8),Z3793,Z7733,(R u8 Z304 8)⟩,⟨Z1173,(R Z5031 u103 103),Z1173,Z1173⟩,⟨Z1847,Z5710,Z1847,Z1847⟩,⟨(R u113 Z2604 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z503,Z4155,Z503,Z503⟩,⟨Z1352,Z5173,Z1352,Z1352⟩,⟨Z2030,Z6034,Z2030,Z2030⟩,⟨(R u60 Z2959 60),(R Z7237 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z718 u80 80),Z4443,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1477 29),(R Z5296 u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u44 Z2247 44),Z6454,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u127 (R Z3260 u125 125) 127),(R (R Z7438 u16 16) u80 80),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3589,Z7610,(R u65 Z127 65)⟩,⟨(R u93 Z1076 93),Z4911,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1749,Z5599,Z1749,Z1749⟩,⟨(R u49 Z2497 49),Z6858,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u8 Z359 8),Z3857,Z7772,(R u8 Z359 8)⟩,⟨Z1200,(R (R Z5065 u79 79) u103 103),Z1200,Z1200⟩,⟨(R u45 Z1873 45),(R (R Z5739 u56 56) u120 120),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2713 113),Z7083,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z534,(R Z4206 u79 79),Z534,Z534⟩,⟨Z1377,(R Z5224 u79 79),Z1377,Z1377⟩,⟨(R u45 Z2095 45),Z6126,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z2998 u124 124),(R (R Z7303 u16 16) u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4508,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1503 29),Z5441,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2299 45),Z6606,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3331,(R (R Z7458 u16 16) u80 80),Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3341,(R (R Z7466 u16 16) u80 80),(R u1 Z5 1)⟩,⟨(R Z904 u20 20),Z4531,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1508 29),Z5452,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2306 45),Z6720,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z141,Z3613,Z7637,Z141⟩,⟨Z1091,(R Z4923 u79 79),Z1091,Z1091⟩,⟨Z1756,Z5606,Z1756,Z1756⟩,⟨(R u113 Z2508 113),Z6874,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u8 Z369 8),Z3874,Z7788,(R u8 Z369 8)⟩,⟨(R u8 Z1215 8),Z5093,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R Z1920 u103 103),(R Z5761 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2734,Z7091,Z2734,Z2734⟩⟩,⟨⟨Z547,(R Z4220 u79 79),Z547,Z547⟩,⟨Z1384,(R Z5233 u79 79),Z1384,Z1384⟩,⟨(R u109 Z2116 109),(R Z6166 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z3025 u63 63),Z7309,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3434,Z7490,(R u65 Z29 65)⟩,⟨(R Z958 u20 20),(R Z4591 u103 103),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u29 Z1555 29),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2332 45),Z6774,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3671,(R Z7659 u64 64),(R u65 Z226 65)⟩,⟨Z1124,Z4966,Z1124,Z1124⟩,⟨(R Z1812 u103 103),Z5633,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2526 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z455,Z4079,Z455,Z455⟩,⟨(R u93 Z1293 93),Z5125,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1957,Z5797,Z1957,Z1957⟩,⟨(R Z2781 u120 120),Z7134,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u44 Z580 44),Z4318,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1416,(R Z5258 u79 79),Z1416,Z1416⟩,⟨(R Z2183 u108 108),(R (R Z6309 u16 16) u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u60 (R u44 Z3068 44) 60),(R (R Z7405 u16 16) u80 80),(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3493,Z7513,(R u65 Z62 65)⟩,⟨(R u84 Z1020 84),(R Z4642 u103 103),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z5528 u56 56) u120 120),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u109 Z2364 109),Z6806,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z291,Z3741,Z7707,Z291⟩,⟨Z1146,Z5007,Z1146,Z1146⟩,⟨(R u44 Z1829 44),Z5675,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2574,Z6992,Z2574,Z2574⟩⟩,⟨⟨Z489,Z4130,Z489,Z489⟩,⟨Z1336,Z5155,Z1336,Z1336⟩,⟨Z1983,(R (R Z5843 u56 56) u120 120),Z1983,Z1983⟩,⟨(R u113 Z2921 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4406 u56 56) u120 120),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u84 Z1450 84),(R Z5280 u79 79),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2231,Z6362,Z2231,Z2231⟩,⟨(R Z3207 u125 125),(R (R Z7424 u16 16) u80 80),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3540,(R Z7560 u64 64),(R u1 Z100 1)⟩,⟨(R u84 Z1036 84),(R (R Z4693 u56 56) u120 120),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5568 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2482 u108 108),Z6840,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z316,Z3811,(R Z7740 u64 64),Z316⟩,⟨Z1180,Z5042,Z1180,Z1180⟩,⟨Z1856,Z5720,Z1856,Z1856⟩,⟨(R u113 Z2615 113),(R (R Z7070 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z508,Z4164,Z508,Z508⟩,⟨Z1357,(R (R Z5183 u56 56) u120 120),Z1357,Z1357⟩,⟨(R u8 Z2043 8),Z6062,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2979,Z7257,Z2979,Z2979⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4455 u56 56) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1487 93),(R (R (R Z5308 u56 56) u79 79) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u60 (R u44 Z2252 44) 60),(R Z6489 u64 64),(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨(R u127 Z3300 127),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3357,(R (R Z7476 u16 16) u80 80),(R u1 Z16 1)⟩,⟨Z908,(R (R Z4539 u56 56) u120 120),Z908,Z908⟩,⟨(R u93 Z1528 93),(R (R Z5460 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2315 109),Z6734,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3617,Z7644,(R u84 Z175 84)⟩,⟨Z1101,(R Z4928 u79 79),Z1101,Z1101⟩,⟨Z1762,Z5611,Z1762,Z1762⟩,⟨(R u113 Z2512 113),Z6889,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3878,(R Z7816 u64 64),(R (R u8 Z379 8) u16 16)⟩,⟨(R u84 Z1232 84),(R (R Z5098 u56 56) u120 120),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1940,Z5769,Z1940,Z1940⟩,⟨(R Z2755 u56 56),Z7099,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R Z561 u79 79),(R Z4227 u79 79),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1394,(R Z5238 u79 79),Z1394,Z1394⟩,⟨Z2136,Z6202,Z2136,Z2136⟩,⟨(R u127 Z3043 127),Z7316,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3455,Z7497,(R u65 Z34 65)⟩,⟨(R u84 Z967 84),(R (R Z4606 u56 56) u120 120),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u29 Z1567 29),Z5492,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2336 45),(R (R Z6782 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z244,Z3679,Z7664,Z244⟩,⟨Z1131,Z4979,Z1131,Z1131⟩,⟨(R Z1817 u103 103),(R (R Z5643 u56 56) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2531 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z472,Z4094,Z472,Z472⟩,⟨Z1309,Z5138,Z1309,Z1309⟩,⟨Z1963,(R (R Z5807 u56 56) u120 120),Z1963,Z1963⟩,⟨Z2785,Z7148,Z2785,Z2785⟩⟩,⟨⟨Z593,(R Z4339 u103 103),Z593,Z593⟩,⟨(R u60 Z1423 60),(R Z5263 u79 79),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2187,(R (R Z6315 u16 16) u80 80),Z2187,Z2187⟩,⟨Z3158,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3500,Z7520,(R u65 Z67 65)⟩,⟨(R u84 Z1024 84),Z4654,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1643,(R (R Z5538 u56 56) u120 120),Z1643,Z1643⟩,⟨(R u45 Z2386 45),Z6820,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z295 u72 72),Z3762,Z7720,(R Z295 u72 72)⟩,⟨Z1155,Z5016,Z1155,Z1155⟩,⟨(R u44 Z1833 44),Z5688,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u49 Z2587 49),Z7004,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z496,Z4142,Z496,Z496⟩,⟨Z1344,Z5160,Z1344,Z1344⟩,⟨Z1994,Z5855,Z1994,Z1994⟩,⟨(R u113 Z2934 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z671,Z4426,Z671,Z671⟩,⟨(R Z1462 u124 124),(R (R Z5286 u79 79) u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R Z2237 u108 108),Z6390,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3243 127),(R (R Z7429 u16 16) u80 80),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3564,Z7570,(R u1 Z104 1)⟩,⟨(R u84 Z1040 84),Z4702,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5579,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6847 u64 64),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3821,Z7745,(R (R Z349 u72 72) u103 103)⟩,⟨Z1187,(R (R Z5052 u56 56) u120 120),Z1187,Z1187⟩,⟨(R Z1865 u108 108),(R Z5727 u103 103),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z7074 u16 16) u80 80),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z512,(R (R Z4175 u56 56) u120 120),Z512,Z512⟩,⟨Z1362,(R Z5212 u79 79),Z1362,Z1362⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6106,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2991,(R (R Z7293 u16 16) u80 80),Z2991,Z2991⟩⟩,⟨⟨Z750,Z4479,Z750,Z750⟩,⟨(R u93 Z1493 93),Z5433,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 (R u44 Z2256 44) 60),Z6534,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨Z3318,(R (R Z7448 u16 16) u80 80),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3395,(R (R Z7481 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u84 Z923 84),Z4548,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1532 93),(R (R Z5469 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2321 109),Z6743,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z182,Z3632,Z7649,Z182⟩,⟨Z1108,(R (R (R Z4933 u56 56) u79 79) u120 120),Z1108,Z1108⟩,⟨Z1782,Z5618,Z1782,Z1782⟩,⟨(R u113 Z2516 113),Z6912,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4050,(R Z7847 u64 64),(R u1 Z420 1)⟩,⟨(R u29 Z1255 29),(R (R Z5111 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1947,Z5777,Z1947,Z1947⟩,⟨(R Z2760 u56 56),Z7112,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z565,(R Z4233 u79 79),Z565,Z565⟩,⟨Z1407,(R (R (R Z5243 u56 56) u79 79) u120 120),Z1407,Z1407⟩,⟨(R u44 Z2152 44),Z6278,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u60 Z3054 60),Z7345,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3462,Z7501,(R u1 Z38 1)⟩,⟨(R u84 Z971 84),Z4615,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u93 Z1590 93),Z5501,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2356 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u8 Z261 8),Z3688,Z7679,(R u8 Z261 8)⟩,⟨Z1138,(R (R Z4987 u56 56) u120 120),Z1138,Z1138⟩,⟨Z1821,Z5654,Z1821,Z1821⟩,⟨(R u113 Z2551 113),Z6972,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z480,Z4104,Z480,Z480⟩,⟨Z1321,Z5143,Z1321,Z1321⟩,⟨Z1969,(R Z5821 u103 103),Z1969,Z1969⟩,⟨(R Z2810 u56 56),Z7164,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4350,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u60 Z1432 60),(R (R Z5269 u79 79) u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u44 Z2198 44),(R (R Z6337 u16 16) u80 80),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3183,(R (R Z7414 u16 16) u80 80),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3506,Z7526,(R u65 Z71 65)⟩,⟨(R u84 Z1028 84),(R (R Z4660 u56 56) u120 120),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1654,Z5553,Z1654,Z1654⟩,⟨(R u109 Z2409 109),Z6825,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z299 u72 72),Z3767,Z7730,(R Z299 u72 72)⟩,⟨Z1167,(R (R Z5025 u56 56) u120 120),Z1167,Z1167⟩,⟨Z1837,Z5700,Z1837,Z1837⟩,⟨(R u49 Z2591 49),(R (R Z7038 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z500,Z4150,Z500,Z500⟩,⟨Z1348,(R Z5167 u103 103),Z1348,Z1348⟩,⟨Z2001,Z5907,Z2001,Z2001⟩,⟨(R u60 Z2947 60),Z7209,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z695 u16 16),Z4435,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1472 29),(R Z5292 u79 79),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2241,Z6418,Z2241,Z2241⟩,⟨(R u127 Z3255 127),(R (R Z7434 u16 16) u80 80),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3575,Z7607,(R u65 Z118 65)⟩,⟨(R u29 Z1050 29),(R Z4904 u79 79),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1735,Z5593,Z1735,Z1735⟩,⟨(R u49 Z2493 49),Z6852,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3841,Z7760,(R u8 Z354 8)⟩,⟨Z1197,(R Z5062 u79 79),Z1197,Z1197⟩,⟨(R Z1869 u108 108),(R (R Z5734 u56 56) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2682 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z522,(R Z4195 u79 79),Z522,Z522⟩,⟨Z1369,(R (R (R Z5218 u56 56) u79 79) u120 120),Z1369,Z1369⟩,⟨Z2083,Z6114,Z2083,Z2083⟩,⟨(R Z2995 u124 124),(R (R Z7298 u16 16) u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4498 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1500,Z5437,Z1500,Z1500⟩,⟨(R u60 (R u44 Z2261 44) 60),Z6570,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨Z3325,(R (R Z7453 u16 16) u80 80),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3418,(R (R Z7486 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z934,(R (R Z4575 u56 56) u120 120),Z934,Z934⟩,⟨(R u93 Z1536 93),Z5476,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6755,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z194,Z3642,Z7655,Z194⟩,⟨Z1116,(R Z4958 u103 103),Z1116,Z1116⟩,⟨Z1789,(R Z5625 u103 103),Z1789,Z1789⟩,⟨(R u113 Z2521 113),(R (R Z6934 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4070,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1281 93),(R Z5119 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1951,(R Z5790 u103 103),Z1951,Z1951⟩,⟨Z2777,Z7118,Z2777,Z2777⟩⟩,⟨⟨Z573,(R (R (R Z4239 u56 56) u79 79) u120 120),Z573,Z573⟩,⟨Z1411,(R Z5251 u79 79),Z1411,Z1411⟩,⟨Z2171,(R (R Z6302 u16 16) u80 80),Z2171,Z2171⟩,⟨(R u60 Z3061 60),(R (R Z7400 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3467,Z7508,(R u1 Z42 1)⟩,⟨(R u84 Z1016 84),(R Z4632 u103 103),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1627 u16 16),(R (R Z5517 u56 56) u120 120),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2360 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z281,Z3733,Z7689,Z281⟩,⟨Z1142,Z5002,Z1142,Z1142⟩,⟨Z1825,(R Z5664 u103 103),Z1825,Z1825⟩,⟨(R u113 Z2555 113),Z6984,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z484,Z4115,Z484,Z484⟩,⟨Z1328,(R Z5149 u103 103),Z1328,Z1328⟩,⟨Z1973,(R Z5830 u103 103),Z1973,Z1973⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7189 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4370,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1442,(R Z5275 u79 79),Z1442,Z1442⟩,⟨Z2209,(R (R Z6343 u16 16) u80 80),Z2209,Z2209⟩,⟨Z3199,(R (R Z7420 u16 16) u80 80),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3531,Z7533,(R u1 Z90 1)⟩,⟨(R u84 Z1032 84),(R (R Z4678 u56 56) u120 120),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1658 u80 80),(R Z5561 u103 103),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u44 Z2440 44),Z6829,(R u44 Z2440 44),(R u44 Z2440 44)⟩⟩,⟨⟨(R u8 Z307 8),Z3794,Z7735,(R u8 Z307 8)⟩,⟨Z1175,(R (R (R Z5032 u56 56) u103 103) u120 120),Z1175,Z1175⟩,⟨Z1848,Z5712,Z1848,Z1848⟩,⟨(R u113 Z2605 113),Z7054,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z504,Z4156,Z504,Z504⟩,⟨Z1353,(R (R Z5174 u56 56) u120 120),Z1353,Z1353⟩,⟨Z2032,(R (R Z6042 u16 16) u80 80),Z2032,Z2032⟩,⟨(R u60 Z2961 60),Z7245,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R Z719 u80 80),Z4446,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1483 29),(R Z5298 u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u60 (R u44 Z2248 44) 60),Z6458,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R (R Z7439 u16 16) u80 80),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3591,(R Z7611 u64 64),(R u65 Z128 65)⟩,⟨(R u93 Z1077 93),(R Z4913 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1750,(R Z5600 u103 103),Z1750,Z1750⟩,⟨(R u49 Z2502 49),Z6859,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u8 Z360 8),Z3861,Z7773,(R u8 Z360 8)⟩,⟨Z1201,(R Z5066 u79 79),Z1201,Z1201⟩,⟨(R u45 Z1886 45),(R (R Z5743 u56 56) u120 120),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2714 113),Z7084,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z536,(R Z4208 u79 79),Z536,Z536⟩,⟨Z1380,(R Z5228 u79 79),Z1380,Z1380⟩,⟨(R u45 Z2096 45),Z6130,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2999,(R (R Z7305 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4515,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1504 29),Z5444,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2300 45),Z6614,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3333,(R (R Z7459 u16 16) u80 80),Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3351,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u1 Z7 1)⟩,⟨(R Z905 u20 20),Z4534,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1509 29),(R Z5456 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2312 45),Z6723,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u8 Z152 8),Z3614,Z7641,(R u8 Z152 8)⟩,⟨Z1095,(R Z4924 u79 79),Z1095,Z1095⟩,⟨Z1759,Z5608,Z1759,Z1759⟩,⟨(R u113 Z2509 113),Z6875,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u8 Z372 8),Z3875,Z7808,(R u8 Z372 8)⟩,⟨(R (R Z1223 u20 20) u56 56),Z5095,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z1924,(R Z5762 u103 103),Z1924,Z1924⟩,⟨Z2744,Z7092,Z2744,Z2744⟩⟩,⟨⟨Z548,(R (R Z4222 u79 79) u103 103),Z548,Z548⟩,⟨Z1385,(R Z5235 u79 79),Z1385,Z1385⟩,⟨(R u109 Z2121 109),Z6178,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u127 Z3037 127),Z7310,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3451,Z7491,(R u65 Z30 65)⟩,⟨(R Z959 u20 20),Z4594,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1556 29),(R Z5486 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2333 45),(R (R Z6779 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3672,Z7661,(R u65 Z227 65)⟩,⟨Z1125,(R Z4971 u103 103),Z1125,Z1125⟩,⟨(R Z1813 u103 103),(R (R Z5634 u56 56) u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2528 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z459,Z4083,Z459,Z459⟩,⟨(R u93 Z1299 93),Z5127,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1960,(R (R Z5798 u56 56) u120 120),Z1960,Z1960⟩,⟨(R Z2782 u120 120),Z7137,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u44 Z581 44),Z4322,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u60 Z1417 60),(R Z5259 u79 79),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2184 u108 108),(R (R Z6310 u16 16) u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u60 (R u44 Z3072 44) 60),(R (R Z7406 u16 16) u80 80),(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3495,Z7516,(R u65 Z63 65)⟩,⟨(R u84 Z1021 84),(R Z4643 u103 103),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5534 u103 103),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u109 Z2365 109),Z6810,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z292,Z3756,Z7709,Z292⟩,⟨Z1147,(R (R Z5008 u56 56) u120 120),Z1147,Z1147⟩,⟨Z1830,(R (R Z5676 u56 56) u120 120),Z1830,Z1830⟩,⟨(R u49 Z2576 49),Z6993,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z491,Z4134,Z491,Z491⟩,⟨Z1337,(R Z5157 u103 103),Z1337,Z1337⟩,⟨Z1984,Z5845,Z1984,Z1984⟩,⟨(R u113 Z2927 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4414,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1451,(R (R (R Z5281 u56 56) u79 79) u120 120),Z1451,Z1451⟩,⟨Z2232,Z6366,Z2232,Z2232⟩,⟨(R Z3208 u125 125),(R (R Z7425 u16 16) u80 80),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3547,(R Z7565 u64 64),(R u1 Z101 1)⟩,⟨(R u84 Z1037 84),(R (R Z4694 u56 56) u120 120),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5570,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6842,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z320,Z3813,Z7742,Z320⟩,⟨Z1181,(R (R Z5043 u56 56) u120 120),Z1181,Z1181⟩,⟨Z1857,(R (R Z5721 u56 56) u120 120),Z1857,Z1857⟩,⟨(R u113 Z2616 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z509,Z4166,Z509,Z509⟩,⟨Z1358,Z5185,Z1358,Z1358⟩,⟨(R u8 Z2045 8),Z6090,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2982,Z7284,Z2982,Z2982⟩⟩,⟨⟨(R Z746 u16 16),Z4462,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1489 93),Z5426,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u44 Z2253 44),(R Z6490 u64 64),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3306,(R (R Z7444 u16 16) u80 80),Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3359,(R (R Z7477 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u84 Z920 84),(R (R Z4540 u56 56) u120 120),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1529 93),Z5462,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2317 109),Z6736,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z176,Z3618,Z7646,Z176⟩,⟨Z1102,(R (R Z4929 u79 79) u103 103),Z1102,Z1102⟩,⟨Z1763,Z5612,Z1763,Z1763⟩,⟨(R u113 Z2513 113),Z6890,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z406,Z3879,Z7840,Z406⟩,⟨(R u84 Z1238 84),(R Z5107 u103 103),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1943,(R (R Z5770 u56 56) u120 120),Z1943,Z1943⟩,⟨(R Z2756 u56 56),Z7108,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z562,(R Z4228 u79 79),Z562,Z562⟩,⟨Z1396,(R (R Z5239 u79 79) u103 103),Z1396,Z1396⟩,⟨(R u44 Z2140 44),(R (R Z6235 u16 16) u80 80),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3044 127),Z7318,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨Z35,Z3456,Z7498,Z35⟩,⟨(R u84 Z968 84),(R (R Z4607 u56 56) u120 120),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u93 Z1580 93),Z5494,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2337 45),(R (R Z6783 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z247,Z3680,Z7665,Z247⟩,⟨Z1133,Z4980,Z1133,Z1133⟩,⟨Z1818,Z5645,Z1818,Z1818⟩,⟨(R u49 Z2532 49),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z475,Z4095,Z475,Z475⟩,⟨Z1310,Z5139,Z1310,Z1310⟩,⟨Z1966,Z5809,Z1966,Z1966⟩,⟨(R Z2786 u120 120),Z7149,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z594,Z4343,Z594,Z594⟩,⟨Z1425,(R (R (R Z5264 u56 56) u79 79) u120 120),Z1425,Z1425⟩,⟨(R Z2188 u108 108),(R (R Z6326 u16 16) u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3180 u64 64),(R (R Z7411 u16 16) u80 80),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3501,(R Z7521 u64 64),(R u65 Z68 65)⟩,⟨(R u84 Z1025 84),Z4656,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1645,Z5540,Z1645,Z1645⟩,⟨(R u45 Z2393 45),Z6821,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R Z296 u72 72),Z3763,Z7721,(R Z296 u72 72)⟩,⟨Z1158,(R (R Z5017 u56 56) u120 120),Z1158,Z1158⟩,⟨Z1834,(R (R Z5689 u56 56) u120 120),Z1834,Z1834⟩,⟨(R u49 Z2588 49),Z7010,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z497,Z4144,Z497,Z497⟩,⟨Z1345,(R (R Z5161 u56 56) u120 120),Z1345,Z1345⟩,⟨Z1996,(R (R Z5858 u56 56) u120 120),Z1996,Z1996⟩,⟨(R u113 Z2939 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z692 u16 16),Z4427,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1468 29),(R (R Z5287 u79 79) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2238 u108 108),Z6402,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3244 127),(R (R Z7431 u16 16) u80 80),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3566,Z7580,(R u65 Z115 65)⟩,⟨(R u84 Z1041 84),(R (R Z4714 u56 56) u120 120),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1712,(R (R Z5582 u56 56) u120 120),Z1712,Z1712⟩,⟨(R (R Z2487 u80 80) u108 108),Z6848,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3823,Z7746,(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1193,(R Z5058 u79 79),Z1193,Z1193⟩,⟨(R Z1866 u108 108),(R (R (R Z5728 u56 56) u103 103) u120 120),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u84 Z2664 84),(R (R Z7076 u16 16) u80 80),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z515,(R (R Z4176 u56 56) u120 120),Z515,Z515⟩,⟨Z1363,(R Z5213 u79 79),Z1363,Z1363⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R Z6109 u16 16) u80 80),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2992,(R (R Z7294 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨Z830,(R Z4483 u103 103),Z830,Z830⟩,⟨(R u93 Z1494 93),Z5434,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u60 (R u44 Z2258 44) 60),Z6538,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,⟨Z3319,(R (R Z7450 u16 16) u80 80),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3410,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z22 65)⟩,⟨(R u84 Z924 84),Z4555,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1533 93),Z5471,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2322 109),Z6745,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3633,Z7650,(R u84 Z183 84)⟩,⟨Z1111,Z4953,Z1111,Z1111⟩,⟨Z1783,Z5620,Z1783,Z1783⟩,⟨(R u113 Z2517 113),Z6927,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z429,(R Z4054 u79 79),(R Z7852 u64 64),Z429⟩,⟨(R u29 Z1266 29),Z5116,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1948,(R (R Z5779 u56 56) u120 120),Z1948,Z1948⟩,⟨Z2768,Z7113,Z2768,Z2768⟩⟩,⟨⟨Z567,(R Z4235 u79 79),Z567,Z567⟩,⟨Z1408,(R Z5245 u79 79),Z1408,Z1408⟩,⟨Z2156,Z6286,Z2156,Z2156⟩,⟨(R u60 (R u44 Z3055 44) 60),Z7375,(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3463,Z7502,(R u1 Z39 1)⟩,⟨Z979,(R Z4623 u103 103),Z979,Z979⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z5504 u56 56) u120 120),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u109 Z2357 109),(R (R Z6788 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u8 Z262 8),Z3699,Z7682,(R u8 Z262 8)⟩,⟨Z1139,Z4991,Z1139,Z1139⟩,⟨Z1822,Z5656,Z1822,Z1822⟩,⟨(R u113 Z2552 113),Z6973,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z481,(R (R Z4106 u56 56) u120 120),Z481,Z481⟩,⟨Z1322,(R (R Z5144 u56 56) u120 120),Z1322,Z1322⟩,⟨Z1970,(R Z5823 u103 103),Z1970,Z1970⟩,⟨(R (R Z2812 u56 56) u63 63),(R Z7172 u64 64),(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4352,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R Z1434 u20 20),(R Z5270 u79 79),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u44 Z2199 44),(R (R Z6338 u16 16) u80 80),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3195,(R (R Z7415 u16 16) u80 80),Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z87,Z3527,Z7528,Z87⟩,⟨(R u84 Z1029 84),Z4666,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1655 u80 80),Z5554,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6826,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z300,Z3773,(R Z7731 u64 64),Z300⟩,⟨Z1169,(R Z5029 u103 103),Z1169,Z1169⟩,⟨(R u44 Z1838 44),(R (R Z5703 u56 56) u120 120),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2602 113),Z7039,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z501,Z4152,Z501,Z501⟩,⟨Z1349,(R (R (R Z5168 u56 56) u103 103) u120 120),Z1349,Z1349⟩,⟨Z2002,(R (R Z5970 u16 16) u80 80),Z2002,Z2002⟩,⟨(R u60 Z2950 60),Z7212,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z714,Z4436,Z714,Z714⟩,⟨(R u29 Z1473 29),(R Z5293 u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 (R u44 Z2245 44) 60),Z6434,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨(R u127 (R Z3258 u125 125) 127),(R (R Z7435 u16 16) u80 80),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3578,Z7608,(R u65 Z125 65)⟩,⟨(R u29 Z1051 29),Z4906,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1736,(R (R Z5594 u56 56) u120 120),Z1736,Z1736⟩,⟨(R u49 Z2494 49),Z6853,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u8 Z356 8),Z3854,Z7770,(R u8 Z356 8)⟩,⟨Z1198,(R Z5063 u79 79),Z1198,Z1198⟩,⟨(R Z1870 u108 108),Z5736,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u49 Z2694 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z528,(R Z4198 u79 79),Z528,Z528⟩,⟨Z1370,(R Z5220 u79 79),Z1370,Z1370⟩,⟨(R u45 Z2084 45),Z6118,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2996 u124 124),(R (R Z7299 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4506,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1501 29),Z5438,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u60 (R u44 Z2262 44) 60),Z6578,(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,⟨Z3326,(R (R Z7455 u16 16) u80 80),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3424,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z26 65)⟩,⟨Z936,(R (R Z4576 u56 56) u120 120),Z936,Z936⟩,⟨Z1552,(R (R Z5477 u56 56) u120 120),Z1552,Z1552⟩,⟨Z2329,Z6756,Z2329,Z2329⟩⟩,⟨⟨(R u1 Z195 1),Z3644,Z7656,(R u1 Z195 1)⟩,⟨Z1118,Z4959,Z1118,Z1118⟩,⟨Z1799,(R Z5627 u103 103),Z1799,Z1799⟩,⟨Z2522,(R (R Z6935 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z446 65),Z4071,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1286 93),Z5120,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1953,(R (R (R Z5792 u56 56) u103 103) u120 120),Z1953,Z1953⟩,⟨Z2778,Z7120,Z2778,Z2778⟩⟩,⟨⟨(R u44 Z574 44),(R Z4246 u79 79),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1412,(R Z5253 u79 79),Z1412,Z1412⟩,⟨Z2179,(R (R Z6303 u16 16) u80 80),Z2179,Z2179⟩,⟨(R u60 (R u44 Z3062 44) 60),(R (R Z7401 u16 16) u80 80),(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3488,Z7509,(R u1 Z43 1)⟩,⟨(R u84 Z1017 84),(R (R (R Z4634 u56 56) u103 103) u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1628 u64 64),Z5522,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 Z2361 109),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z282,Z3735,Z7692,Z282⟩,⟨Z1143,Z5003,Z1143,Z1143⟩,⟨(R u44 Z1826 44),Z5667,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2556 113),Z6987,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z485,Z4116,Z485,Z485⟩,⟨Z1329,Z5150,Z1329,Z1329⟩,⟨Z1974,(R (R (R Z5833 u56 56) u103 103) u120 120),Z1974,Z1974⟩,⟨Z2893,(R (R Z7190 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z618,Z4378,Z618,Z618⟩,⟨(R u84 Z1444 84),(R (R Z5277 u79 79) u103 103),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2215,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2215,Z2215⟩,⟨Z3202,(R (R Z7421 u16 16) u80 80),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3533,Z7534,(R u1 Z91 1)⟩,⟨(R u84 Z1033 84),(R (R Z4679 u56 56) u120 120),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5562 u56 56) u103 103) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6830,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u8 Z308 8),Z3799,Z7736,(R u8 Z308 8)⟩,⟨Z1177,Z5036,Z1177,Z1177⟩,⟨Z1850,(R (R Z5713 u56 56) u120 120),Z1850,Z1850⟩,⟨(R u113 Z2612 113),Z7060,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z505,(R Z4158 u103 103),Z505,Z505⟩,⟨Z1354,Z5176,Z1354,Z1354⟩,⟨(R u8 Z2034 8),Z6046,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u60 Z2962 60),Z7248,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z720 u80 80),Z4450,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1484 93),(R (R (R Z5299 u56 56) u79 79) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u44 Z2249 44),Z6462,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R (R Z7440 u16 16) u80 80),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3594,Z7633,(R u65 Z129 65)⟩,⟨(R u93 Z1082 93),Z4916,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1751,Z5601,Z1751,Z1751⟩,⟨(R u49 Z2505 49),Z6860,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u8 Z363 8),Z3866,Z7774,(R u8 Z363 8)⟩,⟨Z1203,(R Z5068 u79 79),Z1203,Z1203⟩,⟨(R u109 Z1905 109),Z5745,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2719 113),Z7085,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z541,(R Z4210 u79 79),Z541,Z541⟩,⟨Z1381,(R Z5229 u79 79),Z1381,Z1381⟩,⟨Z2107,Z6134,Z2107,Z2107⟩,⟨(R u60 Z3003 60),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4518,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1505 29),Z5447,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2301 45),Z6713,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3335,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3352,(R (R Z7474 u16 16) u80 80),(R u1 Z10 1)⟩,⟨(R Z906 u20 20),Z4536,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1510 29),Z5457,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2313 109),Z6729,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u8 Z159 8),Z3615,(R Z7642 u64 64),(R u8 Z159 8)⟩,⟨Z1096,(R Z4926 u79 79),Z1096,Z1096⟩,⟨Z1760,(R Z5609 u103 103),Z1760,Z1760⟩,⟨(R u113 Z2510 113),(R Z6877 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3876,Z7809,(R (R u8 Z377 8) u16 16)⟩,⟨(R u84 Z1228 84),Z5096,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1936,(R (R (R Z5764 u56 56) u103 103) u120 120),Z1936,Z1936⟩,⟨Z2752,Z7093,Z2752,Z2752⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z4224 u79 79) u103 103),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1390,(R Z5236 u79 79),Z1390,Z1390⟩,⟨(R u109 Z2122 109),Z6186,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u127 Z3038 127),Z7311,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3452,Z7492,(R u65 Z31 65)⟩,⟨(R Z960 u20 20),Z4595,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 Z1564 29),Z5489,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2334 45),(R (R Z6780 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3675,Z7662,(R u65 Z232 65)⟩,⟨Z1127,Z4974,Z1127,Z1127⟩,⟨(R Z1814 u103 103),Z5636,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2529 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z465,Z4086,Z465,Z465⟩,⟨Z1304,Z5133,Z1304,Z1304⟩,⟨Z1961,Z5802,Z1961,Z1961⟩,⟨(R Z2783 u120 120),Z7146,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u44 Z585 44),Z4326,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1419,(R (R Z5260 u79 79) u103 103),Z1419,Z1419⟩,⟨(R Z2185 u108 108),(R (R Z6311 u16 16) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7408 u16 16) u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3496,Z7517,(R u65 Z65 65)⟩,⟨(R u84 Z1022 84),Z4651,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1639,Z5535,Z1639,Z1639⟩,⟨Z2382,Z6813,Z2382,Z2382⟩⟩,⟨⟨Z293,Z3758,Z7710,Z293⟩,⟨Z1148,(R Z5013 u103 103),Z1148,Z1148⟩,⟨Z1831,(R Z5682 u103 103),Z1831,Z1831⟩,⟨(R u49 Z2578 49),Z6995,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z492,Z4138,Z492,Z492⟩,⟨Z1341,Z5158,Z1341,Z1341⟩,⟨Z1987,(R (R Z5848 u56 56) u120 120),Z1987,Z1987⟩,⟨(R u113 Z2928 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4422,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u84 Z1453 84),(R Z5283 u79 79),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2235,Z6378,Z2235,Z2235⟩,⟨(R Z3209 u125 125),(R (R Z7426 u16 16) u80 80),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3555,Z7568,(R u1 Z102 1)⟩,⟨(R u84 Z1038 84),(R (R Z4695 u56 56) u120 120),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5573 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6844,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3817,Z7743,(R (R Z347 u72 72) u79 79)⟩,⟨Z1184,(R (R Z5047 u56 56) u120 120),Z1184,Z1184⟩,⟨Z1860,Z5723,Z1860,Z1860⟩,⟨(R u113 Z2617 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z510,Z4168,Z510,Z510⟩,⟨Z1359,(R (R Z5188 u56 56) u120 120),Z1359,Z1359⟩,⟨(R u8 Z2048 8),(R Z6098 u64 64),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2989,Z7290,Z2989,Z2989⟩⟩,⟨⟨(R Z747 u16 16),Z4463,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1490 93),(R (R Z5427 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 (R u44 Z2254 44) 60),Z6502,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨(R (R Z3316 u120 120) u124 124),(R (R Z7445 u16 16) u80 80),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3366,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z19 65)⟩,⟨(R u84 Z921 84),Z4546,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1530 93),(R Z5465 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2318 109),Z6737,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3619,Z7647,(R u84 Z177 84)⟩,⟨Z1106,(R Z4930 u79 79),Z1106,Z1106⟩,⟨Z1765,(R (R Z5613 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u113 Z2514 113),Z6893,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3881,(R Z7841 u64 64),(R u1 Z408 1)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5108,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1945,Z5772,Z1945,Z1945⟩,⟨(R Z2757 u56 56),Z7109,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z563 u79 79),(R Z4231 u79 79),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1402,(R Z5240 u79 79),Z1402,Z1402⟩,⟨(R u44 Z2150 44),Z6242,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3045,(R Z7319 u64 64),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3458,Z7499,(R u1 Z36 1)⟩,⟨(R u84 Z969 84),(R (R Z4608 u56 56) u120 120),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u93 Z1581 93),(R (R Z5495 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2338 45),(R (R Z6784 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u8 Z251 8),Z3682,(R Z7666 u64 64),(R u8 Z251 8)⟩,⟨Z1135,Z4981,Z1135,Z1135⟩,⟨Z1819,(R (R Z5648 u56 56) u120 120),Z1819,Z1819⟩,⟨(R u113 Z2549 113),Z6950,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z476,Z4099,Z476,Z476⟩,⟨Z1315,(R Z5140 u103 103),Z1315,Z1315⟩,⟨Z1967,(R (R Z5812 u56 56) u120 120),Z1967,Z1967⟩,⟨Z2787,(R Z7151 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z599,Z4346,Z599,Z599⟩,⟨(R u60 Z1426 60),(R Z5266 u79 79),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2189,(R (R Z6327 u16 16) u80 80),Z2189,Z2189⟩,⟨(R Z3181 u64 64),(R (R Z7412 u16 16) u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3503,Z7522,(R u65 Z69 65)⟩,⟨(R u84 Z1026 84),(R (R Z4658 u56 56) u120 120),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1650,(R Z5543 u103 103),Z1650,Z1650⟩,⟨(R u45 Z2395 45),Z6823,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z297 u72 72),Z3764,Z7724,(R Z297 u72 72)⟩,⟨Z1160,Z5019,Z1160,Z1160⟩,⟨(R u44 Z1835 44),(R (R Z5694 u56 56) u120 120),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u49 Z2589 49),(R Z7026 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z498,Z4146,Z498,Z498⟩,⟨Z1346,Z5163,Z1346,Z1346⟩,⟨Z1998,(R (R Z5864 u56 56) u120 120),Z1998,Z1998⟩,⟨(R Z2942 u125 125),(R (R (R Z7201 u16 16) u64 64) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z693 u16 16),Z4430,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1469 29),(R (R (R (R Z5288 u56 56) u79 79) u103 103) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2239 u108 108),Z6410,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u127 Z3245 127),(R (R Z7432 u16 16) u80 80),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3572,Z7589,(R u65 Z116 65)⟩,⟨Z1042,(R (R Z4715 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1723,Z5587,Z1723,Z1723⟩,⟨(R u49 Z2490 49),Z6850,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3825,(R Z7747 u64 64),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1195,(R Z5060 u79 79),Z1195,Z1195⟩,⟨Z1867,(R Z5730 u103 103),Z1867,Z1867⟩,⟨(R u84 Z2670 84),(R (R Z7077 u16 16) u80 80),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z518,Z4184,Z518,Z518⟩,⟨Z1365,(R Z5215 u79 79),Z1365,Z1365⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z6110 u16 16) u80 80),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R Z2993 u124 124),(R (R Z7295 u16 16) u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4487,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1496 93),(R Z5435 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u60 (R u44 Z2259 44) 60),Z6546,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨Z3320,(R (R Z7451 u16 16) u80 80),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3413,(R (R Z7484 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z926,Z4563,Z926,Z926⟩,⟨(R u93 Z1534 93),(R Z5473 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2324 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u84 Z187 84),Z3639,(R Z7651 u64 64),(R u84 Z187 84)⟩,⟨Z1113,Z4955,Z1113,Z1113⟩,⟨Z1787,(R (R Z5621 u56 56) u120 120),Z1787,Z1787⟩,⟨(R u113 Z2518 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4055 u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1267 29),Z5117,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1949,(R (R Z5784 u56 56) u120 120),Z1949,Z1949⟩,⟨Z2769,Z7115,Z2769,Z2769⟩⟩,⟨⟨Z568,(R Z4236 u79 79),Z568,Z568⟩,⟨Z1409,(R Z5249 u79 79),Z1409,Z1409⟩,⟨Z2161,(R (R Z6294 u16 16) u80 80),Z2161,Z2161⟩,⟨(R u60 Z3056 60),(R (R Z7398 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3464,Z7503,(R u1 Z40 1)⟩,⟨Z980,(R Z4624 u103 103),Z980,Z980⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5514,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u109 Z2358 109),(R (R Z6789 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u8 Z263 8),Z3710,(R Z7686 u64 64),(R u8 Z263 8)⟩,⟨Z1140,Z4997,Z1140,Z1140⟩,⟨(R u44 Z1823 44),Z5658,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2553 113),Z6974,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z482,(R (R Z4108 u56 56) u120 120),Z482,Z482⟩,⟨Z1323,Z5146,Z1323,Z1323⟩,⟨Z1971,(R (R (R Z5824 u56 56) u103 103) u120 120),Z1971,Z1971⟩,⟨(R u127 Z2828 127),(R (R Z7173 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4354 u56 56) u120 120),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1440,(R Z5272 u79 79),Z1440,Z1440⟩,⟨Z2204,(R (R Z6341 u16 16) u80 80),Z2204,Z2204⟩,⟨Z3196,(R (R Z7417 u16 16) u80 80),Z3196,Z3196⟩⟩⟩,⟨⟨⟨Z88,Z3528,Z7529,Z88⟩,⟨(R u84 Z1030 84),Z4667,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1656 u80 80),(R (R Z5555 u56 56) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6827,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R u8 Z303 8),Z3774,(R Z7732 u64 64),(R u8 Z303 8)⟩,⟨Z1172,(R Z5030 u103 103),Z1172,Z1172⟩,⟨Z1845,(R Z5709 u103 103),Z1845,Z1845⟩,⟨(R u113 Z2603 113),Z7045,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z502,Z4154,Z502,Z502⟩,⟨Z1351,(R Z5170 u103 103),Z1351,Z1351⟩,⟨Z2003,(R Z6026 u64 64),Z2003,Z2003⟩,⟨(R u60 Z2958 60),Z7224,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z715,Z4442,Z715,Z715⟩,⟨(R u29 Z1474 29),(R (R (R Z5294 u56 56) u79 79) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u44 Z2246 44),Z6450,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R Z7436 u16 16) u80 80),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3585,Z7609,(R u65 Z126 65)⟩,⟨(R u93 Z1070 93),Z4910,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1737,Z5598,Z1737,Z1737⟩,⟨(R u49 Z2495 49),Z6857,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u8 Z357 8),Z3855,Z7771,(R u8 Z357 8)⟩,⟨Z1199,(R Z5064 u79 79),Z1199,Z1199⟩,⟨Z1871,Z5738,Z1871,Z1871⟩,⟨(R u113 Z2708 113),Z7082,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z531,(R Z4202 u79 79),Z531,Z531⟩,⟨Z1374,(R Z5223 u79 79),Z1374,Z1374⟩,⟨(R u45 Z2090 45),Z6122,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2997,(R (R Z7301 u16 16) u80 80),Z2997,Z2997⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4507,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1502 29),(R (R Z5439 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2297 45),Z6586,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3328,(R (R Z7456 u16 16) u80 80),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3427,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z27 65)⟩,⟨Z956,Z4582,Z956,Z956⟩,⟨Z1553,(R Z5481 u103 103),Z1553,Z1553⟩,⟨(R u45 Z2330 45),Z6761,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z218,Z3649,Z7657,Z218⟩,⟨Z1119,Z4961,Z1119,Z1119⟩,⟨Z1800,(R (R (R Z5628 u56 56) u103 103) u120 120),Z1800,Z1800⟩,⟨(R u49 Z2523 49),(R (R Z6936 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4075,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1287 93),Z5122,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1954,(R Z5794 u103 103),Z1954,Z1954⟩,⟨Z2779,(R Z7127 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R u44 Z575 44),(R Z4248 u79 79),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1413,(R (R (R Z5254 u56 56) u79 79) u120 120),Z1413,Z1413⟩,⟨Z2180,(R (R Z6306 u16 16) u80 80),Z2180,Z2180⟩,⟨(R u60 (R u44 Z3066 44) 60),(R (R Z7402 u16 16) u80 80),(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3489,Z7510,(R u1 Z44 1)⟩,⟨(R u84 Z1018 84),(R (R (R Z4635 u56 56) u103 103) u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5524 u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2362 109),Z6797,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z283,Z3738,Z7697,Z283⟩,⟨Z1144,(R Z5004 u103 103),Z1144,Z1144⟩,⟨(R u44 Z1827 44),(R (R Z5668 u56 56) u120 120),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2557 113),Z6989,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z486,(R Z4122 u79 79),Z486,Z486⟩,⟨Z1330,Z5152,Z1330,Z1330⟩,⟨Z1975,Z5838,Z1975,Z1975⟩,⟨(R u49 Z2895 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4390 u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1445,(R Z5278 u79 79),Z1445,Z1445⟩,⟨Z2229,(R (R (R Z6347 u16 16) u64 64) u80 80),Z2229,Z2229⟩,⟨(R Z3205 u125 125),(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3536,Z7537,(R u1 Z92 1)⟩,⟨(R u84 Z1034 84),Z4687,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5564 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2469,Z6831,Z2469,Z2469⟩⟩,⟨⟨(R u8 Z309 8),Z3800,Z7737,(R u8 Z309 8)⟩,⟨Z1178,Z5037,Z1178,Z1178⟩,⟨Z1851,Z5715,Z1851,Z1851⟩,⟨(R u113 Z2613 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z506,(R Z4159 u103 103),Z506,Z506⟩,⟨Z1355,Z5178,Z1355,Z1355⟩,⟨(R u8 Z2037 8),Z6055,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2965,Z7249,Z2965,Z2965⟩⟩,⟨⟨(R Z721 u80 80),Z4452,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1485 93),(R (R (R Z5303 u56 56) u79 79) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 (R u44 Z2250 44) 60),Z6478,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨(R u127 Z3293 127),(R (R Z7441 u16 16) u80 80),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3595,Z7634,(R u65 Z130 65)⟩,⟨(R u93 Z1083 93),(R (R Z4917 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1753,Z5603,Z1753,Z1753⟩,⟨(R u113 Z2506 113),Z6861,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u8 Z365 8),Z3868,(R Z7775 u64 64),(R u8 Z365 8)⟩,⟨(R u8 Z1204 8),(R (R (R Z5069 u56 56) u79 79) u120 120),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u109 Z1906 109),(R (R Z5748 u56 56) u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2720 113),Z7086,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z542,(R Z4218 u79 79),Z542,Z542⟩,⟨Z1382,(R Z5230 u79 79),Z1382,Z1382⟩,⟨(R u109 Z2110 109),Z6138,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z3008 60),Z7307,(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨Z883,Z4519,Z883,Z883⟩,⟨(R u29 Z1506 29),Z5449,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2303 45),(R (R Z6716 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3337,(R (R Z7462 u16 16) u80 80),Z3337,Z3337⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32977 ok32977)
