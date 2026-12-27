import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s25461 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178841) (lf 57349) (lf 57349)) (node (lf 55528894341157) (lf 9371810766343270563868) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592303) (lf 1130522263792844822) (lf 4362592303) (lf 4362592303)) (node (lf 7047274535) (lf 8707691956389057855526) (lf 7047274535) (lf 7047274535))) (node (node (lf 1122313) (lf 756688304778575896) (lf 1122313) (lf 1122313)) (node (lf 11611234443) (lf 8855337967672552390696) (lf 11611234443) (lf 11611234443)) (node (lf 57729259987013) (lf 1130512370469748792) (lf 57729259987013) (lf 57729259987013)) (lf 17114734831)) (node (node (lf 1171593) (lf 1080963973643788342) (lf 1171593) (lf 1171593)) (node (lf 7717953587) (lf 7379562419573154644020) (lf 7717953587) (lf 7717953587)) (node (lf 16443285653) (lf 8560027915313891016712) (lf 16443285653) (lf 16443285653)) (lf 1720444884563640382)) (node (node (lf 7896026205551489900678) (lf 8855247886883911794712) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 31339772813353) (lf 138004682096667) (lf 31339772813353) (lf 31339772813353)) (node (lf 17114603743) (lf 11140726822) (lf 17114603743) (lf 17114603743)) (lf 3440927))) (node (node (node (lf 1335443) (lf 3260771) (lf 1335443) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 6420241643651337650206) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819226783) (lf 16845930564) (lf 12819226783) (lf 12819226783)) (lf 16577781927)) (node (node (lf 13490135177) (lf 819740898585133084) (lf 13490135177) (lf 13490135177)) (node (lf 15906218155) (lf 7084360466799689891884) (lf 15906218155) (lf 15906218155)) (node (lf 57729796874249) (lf 1130531062973005892) (lf 57729796874249) (lf 57729796874249)) (lf 132507192107241)) (node (node (lf 10182836929063844724740) (lf 14362001475) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 64325524299813) (lf 9371954894725486215220) (lf 64325524299813) (lf 64325524299813)) (node (lf 119311441649815) (lf 972852292208951304) (lf 119311441649815) (lf 119311441649815)) (lf 141304291786976)) (node (node (lf 119307280507029) (lf 9371846792941266337816) (lf 119307280507029) (lf 119307280507029)) (node (lf 864792845495992488) (lf 137997836746760) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 17181712606) (lf 127556503011396) (lf 17181712606) (lf 17181712606)) (lf 3375405))) (node (node (node (lf 10000343173) (lf 3375473) (lf 10000343173) (lf 10000343173)) (node (lf 31338833158153) (lf 8264961087021922041886) (lf 31338833158153) (lf 31338833158153)) (node (lf 565315) (lf 16846340214) (lf 565315) (lf 565315)) (lf 1080992019110232232)) (node (node (lf 1206988891270258692) (lf 10940039198) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 11142328850567594852366) (lf 9371909854331165917228) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1044953874296242312) (lf 138004547862608) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 7852564533)) (node (node (lf 6641530511650192507012) (lf 7379400274593406222360) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002839869819446395028) (lf 131953610063926) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101272279) (lf 17181032462) (lf 15101272279) (lf 15101272279)) (lf 3375365)) (node (node (lf 1269899) (lf 7084261378811794538524) (lf 1269899) (lf 1269899)) (node (lf 2056381) (lf 137998105182220) (lf 2056381) (lf 2056381)) (node (lf 1892515) (lf 17181769832) (lf 1892515) (lf 1892515)) (lf 3359035))) (node (node (node (lf 2617368583) (lf 3391869) (lf 2617368583) (lf 2617368583)) (node (lf 12416524453) (lf 9372026940224896368670) (lf 12416524453) (lf 12416524453)) (node (lf 1613957) (lf 1130538757407031332) (lf 1613957) (lf 1613957)) (lf 15906726061)) (node (node (lf 1215988393071165446) (lf 1008900880973791267) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1581231) (lf 8855337970971087274030) (lf 1581231) (lf 1581231)) (node (lf 1513271053890756680) (lf 1130537662861443182) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 140204310192311)) (node (node (lf 118207768879251) (lf 6420241640352802766872) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802102669491) (lf 9371909869724328706120) (lf 135802102669491) (lf 135802102669491)) (node (lf 1826971) (lf 7231862349700968775702) (lf 1826971) (lf 1826971)) (lf 3211535)) (node (node (lf 999886538786652302) (lf 9371729701549977747484) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 532541) (lf 1130512368053829652) (lf 532541) (lf 532541)) (node (lf 7852564517) (lf 9076626836764408348708) (lf 7852564517) (lf 7852564517)) (lf 3342661)))) (node (node (node (node (lf 548871) (lf 3490139) (lf 548871) (lf 548871)) (node (lf 125906229469349) (lf 8265105201110486532124) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228309023) (lf 1130534358420930582) (lf 4228309023) (lf 4228309023)) (node (lf 7986798663) (lf 1153056756886061112) (lf 7986798663) (lf 7986798663))) (node (node (lf 9740205152082650513412) (lf 900803493190197272) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8633859947400709554314) (lf 117659019165736) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120453641) (lf 1130531062167699512) (lf 44535120453641) (lf 44535120453641)) (lf 17114718439)) (node (node (lf 1543675923) (lf 900825483422752832) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 105565196386356) (lf 12282388627) (lf 12282388627)) (node (lf 134154915709076) (lf 7305658325498614562824) (lf 134154915709076) (lf 134154915709076)) (lf 141304358953183)) (node (node (lf 31337759301653) (lf 7379517368183718068248) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339772715033) (lf 1130485978969063432) (lf 31339772715033) (lf 31339772715033)) (node (lf 14967038111) (lf 135251071254566) (lf 14967038111) (lf 14967038111)) (lf 3195173))) (node (node (node (lf 872488965) (lf 3178857) (lf 872488965) (lf 872488965)) (node (lf 6715398561535624495238) (lf 94568603549726) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1581121) (lf 1269840) (lf 1581121) (lf 1581121)) (lf 62129453998121)) (node (node (lf 1006739467) (lf 10940022812) (lf 1006739467) (lf 1006739467)) (node (lf 12684992653) (lf 9371756731943835041836) (lf 12684992653) (lf 12684992653)) (node (lf 110514274869385) (lf 1130538759554515012) (lf 110514274869385) (lf 110514274869385)) (lf 17248952559)) (node (node (lf 99516339626131) (lf 15033172035) (lf 99516339626131) (lf 99516339626131)) (node (lf 99517816152213) (lf 7379562420672666271798) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571270) (lf 90169349013516) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1157564758318907584)) (node (node (lf 119307280490633) (lf 9371909843336049639448) (lf 119307280490633) (lf 119307280490633)) (node (lf 864792845361676440) (lf 1130531058946473992) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 942181) (lf 118760544075846) (lf 942181) (lf 942181)) (lf 3359023))) (node (node (node (lf 11074117765) (lf 3195253) (lf 11074117765) (lf 11074117765)) (node (lf 10920724715757726105608) (lf 9371810767442782191646) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1614019) (lf 747687708499165220) (lf 1614019) (lf 1614019)) (lf 16040960235)) (node (node (lf 10537246859) (lf 783718705078321192) (lf 10537246859) (lf 10537246859)) (node (lf 11745419407) (lf 139649520484396) (lf 11745419407) (lf 11745419407)) (node (lf 1605772) (lf 1130531064315183192) (lf 1605772) (lf 1605772)) (lf 134706416615604)) (node (node (lf 47830433718291) (lf 85772107743256) (lf 47830433718291) (lf 47830433718291)) (node (lf 31339772698647) (lf 109964048269376) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441666201) (lf 17181081620) (lf 119311441666201) (lf 119311441666201)) (lf 3514795)) (node (node (lf 10478164998020038606860) (lf 9371657643955939688476) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056383) (lf 738675560569667598) (lf 2056383) (lf 2056383)) (node (lf 1990851) (lf 17181818990) (lf 1990851) (lf 1990851)) (lf 3350935))) (node (node (node (lf 4765048839) (lf 3506557) (lf 4765048839) (lf 4765048839)) (node (lf 128105521160357) (lf 7084333443002902364200) (lf 128105521160357) (lf 128105521160357)) (node (lf 98531217821732469624815622) (lf 1130512369261789222) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1080994218402152620)) (node (node (lf 1171595) (lf 13087637548) (lf 1171595) (lf 1171595)) (node (lf 1417385) (lf 117659421818926) (lf 1417385) (lf 1417385)) (node (lf 1513271053890756680) (lf 6124994647185017716744) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 1112522164304265398)) (node (node (lf 100615582834823) (lf 94568200896536) (lf 100615582834823) (lf 100615582834823)) (node (lf 135802102669463) (lf 139651399532616) (lf 135802102669463) (lf 135802102669463)) (node (lf 794717) (lf 91270471270436) (lf 794717) (lf 794717)) (lf 3277077)) (node (node (lf 1335331) (lf 8855247889082935050268) (lf 1335331) (lf 1335331)) (node (lf 4094009373) (lf 1130533258775068692) (lf 4094009373) (lf 4094009373)) (node (lf 15638241477) (lf 8781532974780047196196) (lf 15638241477) (lf 15638241477)) (lf 3260743)))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 1138821) (lf 1138821)) (node (lf 8412490009117514285188) (lf 8855446047466539712540) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523341855) (lf 11007123492) (lf 8523341855) (lf 8523341855)) (node (lf 16040927463) (lf 8560262135479863541828) (lf 16040927463) (lf 16040927463))) (node (node (lf 10268778631) (lf 10939990040) (lf 10268778631) (lf 10268778631)) (node (lf 59926403915789) (lf 131952670539816) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933703852101) (lf 1130537659237564472) (lf 48933703852101) (lf 48933703852101)) (lf 62129856946281)) (node (node (lf 14161191059) (lf 12886237248) (lf 14161191059) (lf 14161191059)) (node (lf 31339638579237) (lf 109963242962996) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106488855) (lf 8560117987306438590472) (lf 48934106488855) (lf 48934106488855)) (lf 9445881521099734106334)) (node (node (lf 48932092846103) (lf 7896071238244798824472) (lf 48932092846103) (lf 48932092846103)) (node (lf 35737953443865) (lf 1130493675550572552) (lf 35737953443865) (lf 35737953443865)) (node (lf 1843297) (lf 12348686392) (lf 1843297) (lf 1843297)) (lf 3326245))) (node (node (node (lf 1409392645) (lf 3309929) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 95668115193886) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 175926223028284) (lf 15570526312) (lf 175926223028284) (lf 175926223028284)) (lf 13282128667113555558440)) (node (node (lf 11476787339) (lf 783715955963707422) (lf 11476787339) (lf 11476787339)) (node (lf 130303739076749) (lf 105564659515436) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906181) (lf 1044943975603830854) (lf 128107668906181) (lf 128107668906181)) (lf 1990771)) (node (node (lf 99516339658901) (lf 1144046257687216240) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702591025317) (lf 9371810780636921724982) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061472918) (lf 7231862344203410636812) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3195139)) (node (node (lf 972878684850667668) (lf 131951596797976) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 516139) (lf 1130537656016338952) (lf 516139) (lf 516139)) (node (lf 106994141370981130044981282) (lf 14496235600) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391797))) (node (node (node (lf 13221798021) (lf 3162487) (lf 13221798021) (lf 13221798021)) (node (lf 92919941079177) (lf 8265105202209998159902) (lf 92919941079177) (lf 92919941079177)) (node (lf 1459221259681833026) (lf 891802896575283236) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 1941613)) (node (node (lf 1155205) (lf 1080956280485314600) (lf 1155205) (lf 1155205)) (node (lf 131403384938639) (lf 8264961095818015064110) (lf 131403384938639) (lf 131403384938639)) (node (lf 14966907023) (lf 1130537661385048152) (lf 14966907023) (lf 14966907023)) (lf 69826975162455)) (node (node (lf 30238650327059) (lf 8264852997332330070040) (lf 30238650327059) (lf 30238650327059)) (node (lf 65424633258023) (lf 117660629778496) (lf 65424633258023) (lf 65424633258023)) (node (lf 1008925627905540248) (lf 90170020102166) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3293449)) (node (node (lf 103364630364300) (lf 7895981168451274506268) (lf 103364630364300) (lf 103364630364300)) (node (lf 1400987) (lf 1044920335231418382) (lf 1400987) (lf 1400987)) (node (lf 7315726437) (lf 7969741127546529169444) (lf 7315726437) (lf 7315726437)) (lf 3473729))) (node (node (node (lf 13355786375) (lf 3408255) (lf 13355786375) (lf 13355786375)) (node (lf 15637749897) (lf 8264952085320225423400) (lf 15637749897) (lf 15637749897)) (node (lf 127008023060679) (lf 1130531060959739942) (lf 127008023060679) (lf 127008023060679)) (lf 69826572574767)) (node (node (lf 1302671) (lf 900818886352986164) (lf 1302671) (lf 1302671)) (node (lf 1974445) (lf 131953073193006) (lf 1974445) (lf 1974445)) (node (lf 14430134419) (lf 101164197019656) (lf 14430134419) (lf 14430134419)) (lf 2056435)) (node (node (lf 118208171532435) (lf 8264925054926368129048) (lf 118208171532435) (lf 118208171532435)) (node (lf 7010591510958326464662) (lf 131955757547606) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510338135) (lf 11006509092) (lf 6510338135) (lf 6510338135)) (lf 3326231)) (node (node (lf 417827) (lf 7896026204447548293148) (lf 417827) (lf 417827)) (node (lf 12953559213) (lf 10403102742) (lf 12953559213) (lf 12953559213)) (node (lf 15906676901) (lf 7969885242734605287460) (lf 15906676901) (lf 15906676901)) (lf 3342667)))) (node (node (node (node (lf 1138823) (lf 3539297) (lf 1138823) (lf 1138823)) (node (lf 30239724216359) (lf 9372026939125384740892) (lf 30239724216359) (lf 30239724216359)) (node (lf 17114341567) (lf 12349300792) (lf 17114341567) (lf 17114341567)) (lf 16577847527)) (node (node (lf 13490004101) (lf 711654507528044572) (lf 13490004101) (lf 13490004101)) (node (lf 11068532865973856059404) (lf 7379481350381815316524) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48933166948361) (lf 138001863278660) (lf 48933166948361) (lf 48933166948361)) (lf 1657386792662171752)) (node (node (lf 29139004465171) (lf 13422362659) (lf 29139004465171) (lf 29139004465171)) (node (lf 64324987412501) (lf 117659824472116) (lf 64324987412501) (lf 64324987412501)) (node (lf 103366625961301253300994070) (lf 882780299124572168) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 9408965512754617893054)) (node (node (lf 48932092846089) (lf 7896107267041817853976) (lf 48932092846089) (lf 48932092846089)) (node (lf 101717107974297) (lf 1130504670667014152) (lf 101717107974297) (lf 101717107974297)) (node (lf 1585320401457315920) (lf 17181376568) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3260711))) (node (node (node (lf 4630683653) (lf 3309933) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241189) (lf 8264952079822667284510) (lf 57727112241189) (lf 57727112241189)) (node (lf 141300197728441) (lf 16846274670) (lf 141300197728441) (lf 141300197728441)) (lf 1080992019110461640)) (node (node (lf 24740957888517) (lf 900806791725080606) (lf 24740957888517) (lf 24740957888517)) (node (lf 61027123585063) (lf 9371846803936382615596) (lf 61027123585063) (lf 61027123585063)) (node (lf 1044953874296258756) (lf 1130537660177088582) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 16577896691)) (node (node (lf 12147957909) (lf 5829873772398985314328) (lf 12147957909) (lf 12147957909)) (node (lf 134702322458773) (lf 117659958689846) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287348761) (lf 9076536751577721241612) (lf 53332287348761) (lf 53332287348761)) (lf 3293443)) (node (node (lf 253979) (lf 6346391615862070296604) (lf 253979) (lf 253979)) (node (lf 1564861) (lf 1130484879725854732) (lf 1564861) (lf 1564861)) (node (lf 1876131) (lf 127557845188696) (lf 1876131) (lf 1876131)) (lf 3424567))) (node (node (node (lf 1543577607) (lf 3449251) (lf 1543577607) (lf 1543577607)) (node (lf 15637749927) (lf 8855446048566051340318) (lf 15637749927) (lf 15637749927)) (node (lf 1646789) (lf 1130533259848810532) (lf 1646789) (lf 1646789)) (lf 7584194605)) (node (node (lf 11611119757) (lf 819749701120606252) (lf 11611119757) (lf 11611119757)) (node (lf 1433773) (lf 8265006131814288850990) (lf 1433773) (lf 1433773)) (node (lf 15973531790) (lf 1130538761970434152) (lf 15973531790) (lf 15973531790)) (lf 140204310421719)) (node (node (lf 84022336846697872777953286) (lf 7084306412609045069848) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93694038668630720082395158) (lf 131954281152576) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778267) (lf 135249997512726) (lf 778267) (lf 778267)) (lf 3244301)) (node (node (lf 10551960982613777399830) (lf 7084333436405832597532) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548349) (lf 16845537300) (lf 1548349) (lf 1548349)) (node (lf 7852630117) (lf 7231952429390097743908) (lf 7852630117) (lf 7852630117)) (lf 3178821))) (node (node (node (lf 11208417415) (lf 1335363) (lf 11208417415) (lf 11208417415)) (node (lf 3020251147) (lf 100066832859176) (lf 3020251147) (lf 3020251147)) (node (lf 8486466154191170060422) (lf 1130537658029604902) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 140203907735787)) (node (node (lf 10671480967) (lf 1144013269854748707) (lf 10671480967) (lf 10671480967)) (node (lf 1080969475363537064) (lf 8264961099116549947444) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 14161584277) (lf 135249057988616) (lf 14161584277) (lf 14161584277)) (lf 208914457788476)) (node (node (lf 6715326495144419672198) (lf 7084360455804573614104) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651826838) (lf 9372026976508780085344) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376054815) (lf 134151425392676) (lf 6376054815) (lf 6376054815)) (lf 3490077)) (node (node (lf 1466531) (lf 7896071240443822080028) (lf 1466531) (lf 1466531)) (node (lf 12684992669) (lf 1130504671606538262) (lf 12684992669) (lf 12684992669)) (node (lf 1892455) (lf 9076770951952484466724) (lf 1892455) (lf 1892455)) (lf 3408215))))) (node (node (node (node (node (lf 90117) (lf 3342681) (lf 90117) (lf 90117)) (node (lf 88255274378863047984037892) (lf 7896107269240841109532) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592287) (lf 1044920335768289302) (lf 4362592287) (lf 4362592287)) (node (lf 7986864231) (lf 1153022670817132582) (lf 7986864231) (lf 7986864231))) (node (node (lf 40134926082057) (lf 810731499300347928) (lf 40134926082057) (lf 40134926082057)) (node (lf 15772000427) (lf 109962437656616) (lf 15772000427) (lf 15772000427)) (node (lf 40136939708425) (lf 138001057972280) (lf 40136939708425) (lf 40136939708425)) (lf 140203907735727)) (node (node (lf 1155209) (lf 12215148598) (lf 1155209) (lf 1155209)) (node (lf 92487031301390908245950482) (lf 7896071253637961613364) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134154915823812) (lf 8707601867903835865096) (lf 134154915823812) (lf 134154915823812)) (lf 1720444884563509310)) (node (node (lf 7896026205551422750854) (lf 98966247473176) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 31339772813337) (lf 1130481580922486792) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101321375) (lf 118758396592166) (lf 15101321375) (lf 15101321375)) (lf 3490079))) (node (node (node (lf 1597587) (lf 3309923) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 6641602572536254922782) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 17114325167) (lf 13288128539) (lf 17114325167) (lf 17114325167)) (lf 15503777959)) (node (node (lf 13490266249) (lf 878307490923020316) (lf 13490266249) (lf 13490266249)) (node (lf 12684992677) (lf 8264952087519248678956) (lf 12684992677) (lf 12684992677)) (node (lf 57730333745161) (lf 1130533261996294212) (lf 57730333745161) (lf 57730333745161)) (lf 16175194349)) (node (node (lf 86321931657363) (lf 14362894422) (lf 86321931657363) (lf 86321931657363)) (node (lf 64324987297813) (lf 131953475846196) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415255) (lf 1153049057083326472) (lf 135804250415255) (lf 135804250415255)) (lf 141304291786944)) (node (node (lf 101715094462601) (lf 8265105198911463276568) (lf 101715094462601) (lf 101715094462601)) (node (lf 864792845495992472) (lf 972862740790706184) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 17181712600) (lf 135253084520516) (lf 17181712600) (lf 17181712600)) (lf 3391789))) (node (node (node (lf 11074084997) (lf 3457393) (lf 11074084997) (lf 11074084997)) (node (lf 57728185999397) (lf 100066161770526) (lf 57728185999397) (lf 57728185999397)) (node (lf 581699) (lf 2097179) (lf 581699) (lf 581699)) (lf 1080992018976014504)) (node (node (lf 10537246859) (lf 10603749406) (lf 10537246859) (lf 10537246859)) (node (lf 11745452199) (lf 8855446056262632734764) (lf 11745452199) (lf 11745452199)) (node (lf 1486246156182241290) (lf 138004682096720) (lf 1486246156182241290) (lf 1486246156182241290)) (lf 1675403390463279156)) (node (node (lf 1237015) (lf 7895909108658213191704) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 9372026953419035902006) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384969) (lf 7969732108252646506510) (lf 14564384969) (lf 14564384969)) (lf 3416479)) (node (node (lf 1286173) (lf 8264852999531353325596) (lf 1286173) (lf 1286173)) (node (lf 1564851) (lf 1130531059214909452) (lf 1564851) (lf 1564851)) (node (lf 1990891) (lf 135255768875116) (lf 1990891) (lf 1990891)) (lf 3391803))) (node (node (node (lf 4764852231) (lf 3416479) (lf 4764852231) (lf 4764852231)) (node (lf 11342749833) (lf 139648580960286) (lf 11342749833) (lf 11342749833)) (node (lf 1630279) (lf 828753601303609382) (lf 1630279) (lf 1630279)) (lf 16175177957)) (node (node (lf 1215997189164187654) (lf 1008900885470511148) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 16174817455) (lf 109962840309806) (lf 16174817455) (lf 16174817455)) (node (lf 184724396580936) (lf 1108016360619688046) (lf 184724396580936) (lf 184724396580936)) (lf 1144050111280365782)) (node (node (lf 87421443301511) (lf 7379472332187444281368) (lf 87421443301511) (lf 87421443301511)) (node (lf 105015777091751) (lf 123158724870216) (lf 105015777091751) (lf 105015777091751)) (node (lf 2056403) (lf 8560027923010472411158) (lf 2056403) (lf 2056403)) (lf 3244303)) (node (node (lf 999903581552459926) (lf 7379508363183486566428) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4094074925) (lf 137998642053140) (lf 4094074925) (lf 4094074925)) (node (lf 6778560549) (lf 1153022670682914852) (lf 6778560549) (lf 6778560549)) (lf 3162439)))) (node (node (node (node (lf 155659) (lf 3539291) (lf 155659) (lf 155659)) (node (lf 125906229502117) (lf 8855401011470265925660) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341879) (lf 1130537656955863062) (lf 8523341879) (lf 8523341879)) (node (lf 7986798631) (lf 891820483728162884) (lf 7986798631) (lf 7986798631))) (node (node (lf 79791760605869319544422404) (lf 963877532842246168) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1417261) (lf 8855446054063609479208) (lf 1417261) (lf 1417261)) (node (lf 57730333745223) (lf 1130533261190987832) (lf 57730333745223) (lf 57730333745223)) (lf 17114718383)) (node (node (lf 3422724115) (lf 1008911880586788928) (lf 3422724115) (lf 3422724115)) (node (lf 16308953267) (lf 9371810779537410097204) (lf 16308953267) (lf 16308953267)) (node (lf 1761367) (lf 8560036922513145774088) (lf 1761367) (lf 1761367)) (lf 141304358887615)) (node (node (lf 48929945346069) (lf 8264961083723387158552) (lf 48929945346069) (lf 48929945346069)) (node (lf 35737953542185) (lf 10402988040) (lf 35737953542185) (lf 35737953542185)) (node (lf 2089183) (lf 17181229094) (lf 2089183) (lf 2089183)) (lf 3227941))) (node (node (node (lf 1409359877) (lf 3211625) (lf 1409359877) (lf 1409359877)) (node (lf 8486322024707362447522) (lf 9371720695450234617886) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1441187619047702584) (lf 2056272) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 13282160193960349040712)) (node (node (lf 5033287691) (lf 10469531676) (lf 5033287691) (lf 5033287691)) (node (lf 15906349229) (lf 8264961094718503436332) (lf 15906349229) (lf 15906349229)) (node (lf 128107668906183) (lf 138001997496390) (lf 128107668906183) (lf 128107668906183)) (lf 16175177961)) (node (node (lf 10537312403) (lf 15033983072) (lf 10537312403) (lf 10537312403)) (node (lf 103916265447589) (lf 8265006136212335362102) (lf 103916265447589) (lf 103916265447589)) (node (lf 8191327264458147414166) (lf 135249326424076) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 141303352131776)) (node (node (lf 119309428007049) (lf 8855446045267516456984) (lf 119309428007049) (lf 119309428007049)) (node (lf 516157) (lf 1130533257969762312) (lf 516157) (lf 516157)) (node (lf 827427) (lf 127556637229126) (lf 827427) (lf 827427)) (lf 3408175))) (node (node (node (lf 13221601413) (lf 3277173) (lf 13221601413) (lf 13221601413)) (node (lf 10920940896786378440712) (lf 7896107270340352737310) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1630403) (lf 1130494776941264932) (lf 1630403) (lf 1630403)) (lf 15906726059)) (node (node (lf 11610988683) (lf 819747502097350696) (lf 11610988683) (lf 11610988683)) (node (lf 16040452263) (lf 8264952088618760306734) (lf 16040452263) (lf 16040452263)) (node (lf 15839297676) (lf 1130533263338471512) (lf 15839297676) (lf 15839297676)) (lf 2023543)) (node (node (lf 30238650343447) (lf 9371648634557661675544) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424767508519) (lf 9371846814931498893376) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101272265) (lf 6789140490831622602772) (lf 15101272265) (lf 15101272265)) (lf 3547567)) (node (node (lf 85837127663780156267462668) (lf 8264898035527627112476) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1466539) (lf 1130512367651176462) (lf 1466539) (lf 1466539)) (node (lf 1990819) (lf 135256305746036) (lf 1990819) (lf 1990819)) (lf 3375425))) (node (node (node (lf 9597689991) (lf 3539325) (lf 9597689991) (lf 9597689991)) (node (lf 128104447385737) (lf 8264925063722461151272) (lf 128104447385737) (lf 128104447385737)) (node (lf 14430052551) (lf 137999850012710) (lf 14430052551) (lf 14430052551)) (lf 1957999)) (node (node (lf 10671480967) (lf 864786796906020910) (lf 10671480967) (lf 10671480967)) (node (lf 16174653609) (lf 8855446057362144362542) (lf 16174653609) (lf 16174653609)) (node (lf 1761491) (lf 7305586267904576503816) (lf 1761491) (lf 1761491)) (lf 1144050110474928310)) (node (node (lf 118207768879239) (lf 9371720692151699734552) (lf 118207768879239) (lf 118207768879239)) (node (lf 100617327796375) (lf 8855446079352376918102) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321693) (lf 101166076067876) (lf 6510321693) (lf 6510321693)) (lf 3162391)) (node (node (lf 303139) (lf 98966515908636) (lf 303139) (lf 303139)) (node (lf 499757) (lf 1130534358286712852) (lf 499757) (lf 499757)) (node (lf 15638241445) (lf 9002893903664964468772) (lf 15638241445) (lf 15638241445)) (lf 3293511)))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 1204357) (lf 1204357)) (node (lf 8412526037914533249156) (lf 123155772080156) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575607) (lf 16845668388) (lf 12953575607) (lf 12953575607)) (node (lf 16577798375) (lf 972886377069412422) (lf 16577798375) (lf 16577798375))) (node (node (lf 13490004103) (lf 10201096216) (lf 13490004103) (lf 13490004103)) (node (lf 11068316684945203691532) (lf 9372026945722454507560) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57729796874309) (lf 1130538758749208632) (lf 57729796874309) (lf 57729796874309)) (lf 62129856946257)) (node (node (lf 14161207443) (lf 12885450816) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864371) (lf 9371846808334429126708) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426915254295) (lf 8707691939896383438856) (lf 65426915254295) (lf 65426915254295)) (lf 9445881521099734106302)) (node (node (lf 31337759285257) (lf 8265006119719660945432) (lf 31337759285257) (lf 31337759285257)) (node (lf 11511025036863824265240) (lf 747682759421771784) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12986944728738600517712) (lf 127555697705016) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162407))) (node (node (node (lf 2483134469) (lf 3342697) (lf 2483134469) (lf 2483134469)) (node (lf 1384489) (lf 9371729702649489375262) (lf 1384489) (lf 1384489)) (node (lf 175926223028280) (lf 16846225512) (lf 175926223028280) (lf 175926223028280)) (lf 13282160193960348811304)) (node (node (lf 765696608578928779) (lf 864780749256523806) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 8707709974640019669132) (lf 9371810775139363586092) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119310502109321) (lf 1130531063107223622) (lf 119310502109321) (lf 119310502109321)) (lf 7986913395)) (node (node (lf 10537345173) (lf 17046986878) (lf 10537345173) (lf 10537345173)) (node (lf 134702591025301) (lf 109963377180726) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798001593970114710) (lf 7969732107153134878732) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3219847)) (node (node (lf 972878684850667656) (lf 9372026936926361485336) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 516123) (lf 1107970729612066824) (lf 516123) (lf 516123)) (node (lf 1892581) (lf 15570108496) (lf 1892581) (lf 1892581)) (lf 3424565))) (node (node (node (lf 7231862348606289805445) (lf 3252619) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104447402149) (lf 8855401012569777553438) (lf 128104447402149) (lf 128104447402149)) (node (lf 1459205866317692932) (lf 1130512369127571492) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 7584194667)) (node (node (lf 1286285) (lf 11275624488) (lf 1286285) (lf 1286285)) (node (lf 8781505959233624260750) (lf 8855256906177794457646) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040648847) (lf 1130538760896692312) (lf 16040648847) (lf 16040648847)) (lf 69826975031351)) (node (node (lf 47830836371475) (lf 86871619387416) (lf 47830836371475) (lf 47830836371475)) (node (lf 65424633258007) (lf 9371909865326282195008) (lf 65424633258007) (lf 65424633258007)) (node (lf 778333) (lf 101165136543766) (lf 778333) (lf 778333)) (lf 3326217)) (node (node (lf 846763051944411276) (lf 8264916049926136627228) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 2056363) (lf 1130485979774369812) (lf 2056363) (lf 2056363)) (node (lf 7852597349) (lf 8560036937906308562980) (lf 7852597349) (lf 7852597349)) (lf 3506497))) (node (node (node (lf 10134610055) (lf 3441023) (lf 10134610055) (lf 10134610055)) (node (lf 128105521160329) (lf 98967321215016) (lf 128105521160329) (lf 128105521160329)) (node (lf 118210990497927) (lf 1130533259983028262) (lf 118210990497927) (lf 118210990497927)) (lf 69826438324271)) (node (node (lf 1433743) (lf 1080962877555081268) (lf 1433743) (lf 1433743)) (node (lf 1581225) (lf 139649654702126) (lf 1581225) (lf 1581225)) (node (lf 14564352197) (lf 107761266884616) (lf 14564352197) (lf 14564352197)) (lf 2056427)) (node (node (lf 100615985488007) (lf 8855220865286147522584) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653869361651925158) (lf 9372026971011221946454) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8523620447) (lf 118758262374436) (lf 8523620447) (lf 8523620447)) (lf 3424537)) (node (node (lf 1351843) (lf 8264961085922410414108) (lf 1351843) (lf 1351843)) (node (lf 12953559197) (lf 16845553686) (lf 12953559197) (lf 12953559197)) (node (lf 16443547845) (lf 8560181053094384680996) (lf 16443547845) (lf 16443547845)) (lf 3178833)))) (node (node (node (node (lf 1204359) (lf 3162467) (lf 1204359) (lf 1204359)) (node (lf 56628003282983) (lf 139648446742556) (lf 56628003282983) (lf 56628003282983)) (node (lf 12819292335) (lf 16845832248) (lf 12819292335) (lf 12819292335)) (lf 16040911047)) (node (node (lf 92919001325701) (lf 878288799225069596) (lf 92919001325701) (lf 92919001325701)) (node (lf 11068532865973856010252) (lf 7895990184446622285868) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57729259970569) (lf 972885282054144068) (lf 57729259970569) (lf 57729259970569)) (lf 1657386792662171728)) (node (node (lf 29139004497941) (lf 13422362691) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638464533) (lf 9371909858729212428340) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151126) (lf 7969876220142187741192) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141304358904033)) (node (node (lf 10330428896601853558792) (lf 8265042148516679974936) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115288719513) (lf 1130511267736879112) (lf 106115288719513) (lf 106115288719513)) (node (lf 1585320401323098192) (lf 108864805060676) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3309863))) (node (node (node (lf 4630814725) (lf 3211631) (lf 4630814725) (lf 4630814725)) (node (lf 31338833174537) (lf 8855247890182446678046) (lf 31338833174537) (lf 31338833174537)) (node (lf 17248559293) (lf 16846323828) (lf 17248559293) (lf 17248559293)) (lf 1080992019110461608)) (node (node (lf 1206980094170578948) (lf 963857187447791646) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 61026049777679) (lf 8265105209906579554348) (lf 61026049777679) (lf 61026049777679)) (node (lf 972888033719779464) (lf 1130538759688732742) (lf 972888033719779464) (lf 972888033719779464)) (lf 16577880275)) (node (node (lf 99516339626117) (lf 6420169582758764707864) (lf 99516339626117) (lf 99516339626117)) (node (lf 6936804533563976614036) (lf 8855446061760190873654) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106505241) (lf 1153011673955860492) (lf 48934106505241) (lf 48934106505241)) (lf 3318163)) (node (node (lf 1286299) (lf 6420178592157042720796) (lf 1286299) (lf 1286299)) (node (lf 1548467) (lf 1130494775330652172) (lf 1548467) (lf 1548467)) (node (lf 1925351) (lf 135254426697816) (lf 1925351) (lf 1925351)) (lf 3178809))) (node (node (node (lf 2617319431) (lf 3187075) (lf 2617319431) (lf 2617319431)) (node (lf 101716168335497) (lf 123155906297886) (lf 101716168335497) (lf 101716168335497)) (node (lf 15369576645) (lf 1071946881670430756) (lf 15369576645) (lf 15369576645)) (lf 7315693613)) (node (node (lf 1171471) (lf 864785690750451747) (lf 1171471) (lf 1171471)) (node (lf 12953444521) (lf 105564793733166) (lf 12953444521) (lf 12953444521)) (node (lf 15973728398) (lf 1130534364192292972) (lf 15973728398) (lf 15973728398)) (lf 140204310421687)) (node (node (lf 84023517546404981246148614) (lf 7379454317788934766616) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855654) (lf 139650862661696) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12765570287955020955674) (lf 17181098006) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3293453)) (node (node (lf 10551960982613777399822) (lf 7895990175650529263644) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575925) (lf 1130493676355878932) (lf 4362575925) (lf 4362575925)) (node (lf 7315693637) (lf 7969822192339821985828) (lf 7315693637) (lf 7315693637)) (lf 3195205))) (node (node (node (lf 13355901063) (lf 878287699444989976) (lf 13355901063) (lf 13355901063)) (node (lf 7181017131) (lf 8265006128515753967656) (lf 7181017131) (lf 7181017131)) (node (lf 1646665) (lf 1130538757541249062) (lf 1646665) (lf 1646665)) (lf 16175194347)) (node (node (lf 11745222791) (lf 864791188510081078) (lf 11745222791) (lf 11745222791)) (node (lf 1466419) (lf 8855256909476329340980) (lf 1466419) (lf 1466419)) (node (lf 16443449541) (lf 17180983304) (lf 16443449541) (lf 16443449541)) (lf 1711431637323710524)) (node (node (lf 7895918115861830975622) (lf 7379508360984463310872) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653868811560468630) (lf 139653010145376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8523603999) (lf 135250937036836) (lf 8523603999) (lf 8523603999)) (lf 3522845)) (node (node (lf 1351717) (lf 8265006121918684200988) (lf 1351717) (lf 1351717)) (node (lf 864795044384964764) (lf 1130511268676403222) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 7449944167) (lf 9076843009546522525732) (lf 7449944167) (lf 7449944167)) (lf 3424599))))) (node (node (node (node (node (lf 155653) (lf 3359067) (lf 155653) (lf 155653)) (node (lf 88255274414891845003001860) (lf 109961632350236) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523358271) (lf 1130531059885998102) (lf 8523358271) (lf 8523358271)) (node (lf 7449927751) (lf 1153049059096592422) (lf 7449927751) (lf 7449927751))) (node (node (lf 9740061028098481635332) (lf 878301993096364056) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11745452171) (lf 9371846801737359360040) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852103) (lf 1130522266074546232) (lf 48933703852103) (lf 48933703852103)) (lf 16175194287)) (node (node (lf 9530605704) (lf 12214362166) (lf 9530605704) (lf 9530605704)) (node (lf 12282405043) (lf 8265006135112823734324) (lf 12282405043) (lf 12282405043)) (node (lf 118761350267028) (lf 1153011673687425032) (lf 118761350267028) (lf 118761350267028)) (lf 1720444884026638398)) (node (node (lf 1253401) (lf 9371756720948718764056) (lf 1253401) (lf 1253401)) (node (lf 35737953558569) (lf 1130484879457419272) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827031) (lf 127554489745446) (lf 1827031) (lf 1827031)) (lf 3522847))) (node (node (node (lf 7158066364012550996100) (lf 3342691) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100617059377319) (lf 8264916051025648255006) (lf 100617059377319) (lf 100617059377319)) (node (lf 17114325151) (lf 13288824902) (lf 17114325151) (lf 17114325151)) (lf 9076870068535266164902)) (node (node (lf 7379454317793297612932) (lf 963856087936163868) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11611185293) (lf 8855247897879028072492) (lf 11611185293) (lf 11611185293)) (node (lf 119310502125765) (lf 1071964473856475204) (lf 119310502125765) (lf 119310502125765)) (lf 141303419363561)) (node (node (lf 99516071190675) (lf 1080987066810892384) (lf 99516071190675) (lf 99516071190675)) (node (lf 93089501971846011145191444) (lf 9372026952319524274228) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 118211661586583) (lf 6051198665889813790732) (lf 118211661586583) (lf 118211661586583)) (lf 141304291655872)) (node (node (lf 119307280507017) (lf 8855401009271242670104) (lf 119307280507017) (lf 119307280507017)) (node (lf 833265998702641304) (lf 1130522262853320712) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 843877) (lf 17181474884) (lf 843877) (lf 843877)) (lf 3457325))) (node (node (node (lf 13221568645) (lf 3482023) (lf 13221568645) (lf 13221568645)) (node (lf 57727112224777) (lf 8265006123018195828766) (lf 57727112224777) (lf 57727112224777)) (node (lf 614467) (lf 2097307) (lf 614467) (lf 614467)) (lf 1925227)) (node (node (lf 11610988683) (lf 13087522846) (lf 11610988683) (lf 11610988683)) (node (lf 11745452175) (lf 123156845821996) (lf 11745452175) (lf 11745452175)) (node (lf 15906414733) (lf 138005084799056) (lf 15906414733) (lf 15906414733)) (lf 16443662517)) (node (node (lf 17044108140563) (lf 8264843990133075312664) (lf 17044108140563) (lf 17044108140563)) (node (lf 9002857885867424645268) (lf 139650191573046) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564384921) (lf 90169885884436) (lf 14564384921) (lf 14564384921)) (lf 3449251)) (node (node (lf 10478020865789331144716) (lf 8855148809891132719132) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564843) (lf 1130537656284774412) (lf 1564843) (lf 1564843)) (node (lf 1925315) (lf 17181802604) (lf 1925315) (lf 1925315)) (lf 3473723))) (node (node (node (lf 2617434119) (lf 3441021) (lf 2617434119) (lf 2617434119)) (node (lf 15637749925) (lf 8264916056523206393896) (lf 15637749925) (lf 15637749925)) (node (lf 12027664485213765386246) (lf 1130504672680280102) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 16175177901)) (node (node (lf 10671480971) (lf 11543085091) (lf 10671480971) (lf 10671480971)) (node (lf 1974447) (lf 9371846805035894243374) (lf 1974447) (lf 1974447)) (node (lf 184725470322760) (lf 1130538762373087342) (lf 184725470322760) (lf 184725470322760)) (lf 1144050111280365750)) (node (node (lf 100615985504407) (lf 7895981166252251250712) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107859607) (lf 131954818023496) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728667) (lf 9076536757075279380502) (lf 1728667) (lf 1728667)) (lf 3178773)) (node (node (lf 999903581552459918) (lf 7896017197248293535772) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4094074909) (lf 1130522263658627092) (lf 4094074909) (lf 4094074909)) (node (lf 15906709733) (lf 7969876235535350530084) (lf 15906709733) (lf 15906709733)) (lf 3211591)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6641602578041397330052) (lf 117658213859356) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228243487) (lf 1130538756467507222) (lf 4228243487) (lf 4228243487)) (node (lf 6912794663) (lf 7969885260326791331908) (lf 6912794663) (lf 6912794663))) (node (node (lf 9740205152083657170950) (lf 1008889885857439768) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 24741897609229) (lf 123156577386536) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933166964745) (lf 1071957876786708536) (lf 48933166964745) (lf 48933166964745)) (lf 9372026984762366017710)) (node (node (lf 3422740499) (lf 1080969474624847936) (lf 3422740499) (lf 3422740499)) (node (lf 16308920467) (lf 7896107282434980642868) (lf 16308920467) (lf 16308920467)) (node (lf 48934106587159) (lf 8707610875103090622472) (lf 48934106587159) (lf 48934106587159)) (lf 140204310388927)) (node (node (lf 31337759301641) (lf 100065759117336) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953542169) (lf 16845438984) (lf 35737953542169) (lf 35737953542169)) (node (lf 1826975) (lf 107764488110136) (lf 1826975) (lf 1826975)) (lf 3260709))) (node (node (node (lf 2483101701) (lf 3228009) (lf 2483101701) (lf 2483101701)) (node (lf 8486285992611741450374) (lf 8264925058224903012382) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1441187619047702584) (lf 14496235547) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 13282160193960349040680)) (node (node (lf 9597722763) (lf 13087506460) (lf 9597722763) (lf 9597722763)) (node (lf 15906218125) (lf 100067101294636) (lf 15906218125) (lf 15906218125)) (node (lf 119310502125705) (lf 972886381565771846) (lf 119310502125705) (lf 119310502125705)) (lf 17248952557)) (node (node (lf 12147925139) (lf 16107462768) (lf 12147925139) (lf 12147925139)) (node (lf 103916265447573) (lf 8855301946572114755638) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061571222) (lf 17181016076) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162371)) (node (node (lf 828746454143238280) (lf 123155503644696) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499755) (lf 1130534357481406472) (lf 499755) (lf 499755)) (node (lf 942183) (lf 135253218738246) (lf 942183) (lf 942183)) (lf 3457327))) (node (node (node (lf 11074183301) (lf 3309941) (lf 11074183301) (lf 11074183301)) (node (lf 11342766245) (lf 109961766567966) (lf 11342766245) (lf 11342766245)) (node (lf 1728707) (lf 828752501791981604) (lf 1728707) (lf 1728707)) (lf 16040943787)) (node (node (lf 10537246853) (lf 864783498371137576) (lf 10537246853) (lf 10537246853)) (node (lf 16040583343) (lf 8855247898978539700270) (lf 16040583343) (lf 16040583343)) (node (lf 1933452) (lf 1071975468972752984) (lf 1933452) (lf 1933452)) (lf 69826975260759)) (node (node (lf 47830836387863) (lf 7379409281792660979736) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424767508503) (lf 8265105220901695832128) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101272217) (lf 7231862348601457147924) (lf 15101272217) (lf 15101272217)) (lf 3178761)) (node (node (lf 86321998758028) (lf 92369446043676) (lf 86321998758028) (lf 86321998758028)) (node (lf 1466523) (lf 137998239399950) (lf 1466523) (lf 1466523)) (node (lf 8929278100447367282850) (lf 17181884534) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408193))) (node (node (node (lf 10134560903) (lf 3359103) (lf 10134560903) (lf 10134560903)) (node (lf 12416524425) (lf 95668786282536) (lf 12416524425) (lf 12416524425)) (node (lf 15503794375) (lf 1130522264866586662) (lf 15503794375) (lf 15503794375)) (lf 62129856929839)) (node (node (lf 1171591) (lf 1080959579020197934) (lf 1171591) (lf 1171591)) (node (lf 1581229) (lf 123156980039726) (lf 1581229) (lf 1581229)) (node (lf 1990867) (lf 90169080578056) (lf 1990867) (lf 1990867)) (lf 9372058511608756486326)) (node (node (lf 118209782161559) (lf 7084333434206809341976) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642742935) (lf 123159664394326) (lf 105015642742935) (lf 105015642742935)) (node (lf 761885) (lf 107763145932836) (lf 761885) (lf 761885)) (lf 3211543)) (node (node (lf 319523) (lf 9371756723147742019612) (lf 319523) (lf 319523)) (node (lf 499741) (lf 1130537656821645332) (lf 499741) (lf 499741)) (node (lf 16443613413) (lf 9076680879959936892964) (lf 16443613413) (lf 16443613413)) (lf 3342663)))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 9371954881531346681884) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575599) (lf 11141341222) (lf 12953575599) (lf 12953575599)) (node (lf 15638257863) (lf 1044953867785797712) (lf 15638257863) (lf 15638257863))) (node (node (lf 92919001325703) (lf 13087473688) (lf 92919001325703) (lf 92919001325703)) (node (lf 11068532865973856059428) (lf 139649252048936) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 44535120437257) (lf 891820488761327684) (lf 44535120437257) (lf 44535120437257)) (lf 62129856913489)) (node (node (lf 7748434236364146507923) (lf 13087801408) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 29140480991253) (lf 8265105214304626065460) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426781003799) (lf 1153022668803866632) (lf 65426781003799) (lf 65426781003799)) (lf 9445881521099733975230)) (node (node (lf 48929945329673) (lf 105563317338136) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115288719541) (lf 1130494775062216712) (lf 106115288719541) (lf 106115288719541)) (node (lf 1585320401457348696) (lf 129754720993336) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3211559))) (node (node (node (lf 4630618117) (lf 3195245) (lf 4630618117) (lf 4630618117)) (node (lf 31338833174565) (lf 7084360459103108497438) (lf 31338833174565) (lf 31338833174565)) (node (lf 175926223011896) (lf 15838961772) (lf 175926223011896) (lf 175926223011896)) (lf 13282160193960214593576)) (node (node (lf 1155085) (lf 864777994370547742) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 7896107278036934131756) (lf 1433647) (lf 1433647)) (node (lf 128106595131529) (lf 1130533262130511942) (lf 128106595131529) (lf 128106595131529)) (lf 7852679219)) (node (node (lf 99516071190661) (lf 17046683715) (lf 99516071190661) (lf 99516071190661)) (node (lf 103915996881045) (lf 8265105215404137693238) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777753) (lf 8560027917512914272268) (lf 1777753) (lf 1777753)) (lf 3227907)) (node (node (lf 972878684850651272) (lf 139648178307096) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 417835) (lf 1130538755527983112) (lf 417835) (lf 417835)) (node (lf 1925349) (lf 16509747280) (lf 1925349) (lf 1925349)) (lf 3359031))) (node (node (node (lf 1105927) (lf 3277175) (lf 1105927) (lf 1105927)) (node (lf 12416524455) (lf 117658348077086) (lf 12416524455) (lf 12416524455)) (node (lf 11953940559313576148996) (lf 1130522264732368932) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7315742765)) (node (node (lf 1417357) (lf 783720904101576748) (lf 1417357) (lf 1417357)) (node (lf 11745468585) (lf 100067235512366) (lf 11745468585) (lf 11745468585)) (node (lf 15973728454) (lf 1130537662458789992) (lf 15973728454) (lf 15973728454)) (lf 13798700558169410289718)) (node (node (lf 47830836371463) (lf 9371657641756916432920) (lf 47830836371463) (lf 47830836371463)) (node (lf 65425170161703) (lf 123158187999296) (lf 65425170161703) (lf 65425170161703)) (node (lf 761939) (lf 108861718052886) (lf 761939) (lf 761939)) (lf 3178765)) (node (node (lf 1302559) (lf 94568469331996) (lf 1302559) (lf 1302559)) (node (lf 2056347) (lf 9932333076) (lf 2056347) (lf 2056347)) (node (lf 7047258181) (lf 8707610890496253411364) (lf 7047258181) (lf 7047258181)) (lf 3522881))) (node (node (node (lf 11208351879) (lf 3506559) (lf 11208351879) (lf 11208351879)) (node (lf 8560118005452542083208) (lf 7379517376979811090472) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15503909063) (lf 1071947981182058534) (lf 15503909063) (lf 15503909063)) (lf 69826438291503)) (node (node (lf 10671480971) (lf 12080930868) (lf 10671480971) (lf 10671480971)) (node (lf 1974441) (lf 7084369478396991160372) (lf 1974441) (lf 1974441)) (node (lf 16443449555) (lf 108860778528776) (lf 16443449555) (lf 16443449555)) (lf 208914994790460)) (node (node (lf 118208171532423) (lf 95667712540696) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653869361651925142) (lf 139652339056726) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338079) (lf 127554355527716) (lf 6510338079) (lf 6510338079)) (lf 3375389)) (node (node (lf 1368227) (lf 100066027552796) (lf 1368227) (lf 1368227)) (node (lf 12685058221) (lf 738675561106538518) (lf 12685058221) (lf 12685058221)) (node (lf 16443547813) (lf 8560262117887677497380) (lf 16443547813) (lf 16443547813)) (lf 3211601)))) (node (node (node (node (lf 1335431) (lf 3195235) (lf 1335431) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 8264898036627138740254) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12819292319) (lf 13153894427) (lf 12819292319) (lf 12819292319)) (lf 16040911015)) (node (node (lf 110511187370117) (lf 756694358065217564) (lf 110511187370117) (lf 110511187370117)) (node (lf 11611234469) (lf 8264925065921484406828) (lf 11611234469) (lf 11611234469)) (node (lf 57730333810761) (lf 1130522266879852612) (lf 57730333810761) (lf 57730333810761)) (lf 1657386792662138960)) (node (node (lf 29139004465157) (lf 13423370312) (lf 29139004465157) (lf 29139004465157)) (node (lf 64325255864357) (lf 8855446060660679245876) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441748119) (lf 891787498379329544) (lf 119311441748119) (lf 119311441748119)) (lf 141304358904001)) (node (node (lf 84122774184073) (lf 8855337958876459368472) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288703129) (lf 891797947497889800) (lf 106115288703129) (lf 106115288703129)) (node (lf 141302345490649) (lf 13153992772) (lf 141302345490649) (lf 141302345490649)) (lf 3326247))) (node (node (node (lf 78582687194285503361908741) (lf 3244399) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 57728185999399) (lf 98966650126366) (lf 57728185999399) (lf 57728185999399)) (node (lf 17248559289) (lf 16509747227) (lf 17248559289) (lf 17248559289)) (lf 8855486620552901755048)) (node (node (lf 1206988890263601156) (lf 963877533244899358) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11142112669538808283150) (lf 8855401020266358947884) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1044945627757707400) (lf 138003205521488) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 2007157)) (node (node (lf 10537312389) (lf 6641530511643681980440) (lf 10537312389) (lf 10537312389)) (node (lf 9002857885867424759972) (lf 123157516910646) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287234073) (lf 90169483231246) (lf 53332287234073) (lf 53332287234073)) (lf 3326211)) (node (node (lf 1302683) (lf 6641539521041959993372) (lf 1302683) (lf 1302683)) (node (lf 1548459) (lf 1130504670935449612) (lf 1548459) (lf 1548459)) (node (lf 1990887) (lf 17181638744) (lf 1990887) (lf 1990887)) (lf 3211577))) (node (node (node (lf 4764803079) (lf 3219847) (lf 4764803079) (lf 4764803079)) (node (lf 128105521160359) (lf 9371954882630858309662) (lf 128105521160359) (lf 128105521160359)) (node (lf 13490495621) (lf 1130534359360454692) (lf 13490495621) (lf 13490495621)) (lf 13429734148749317144620)) (node (node (lf 25840603750411) (lf 864785697394393132) (lf 25840603750411) (lf 25840603750411)) (node (lf 1433769) (lf 9371810776238875213870) (lf 1433769) (lf 1433769)) (node (lf 130856783495310) (lf 1130537662727225452) (lf 130856783495310) (lf 130856783495310)) (lf 140204310323415)) (node (node (lf 87421443301523) (lf 8264898033328603856920) (lf 87421443301523) (lf 87421443301523)) (node (lf 93696104730989123407855638) (lf 8855401035659521736776) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827027) (lf 6125057705276382412822) (lf 1827027) (lf 1827027)) (lf 3326221)) (node (node (lf 105014031999119) (lf 8264925057125391384604) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362575917) (lf 1130494775867523092) (lf 4362575917) (lf 4362575917)) (node (lf 7315693605) (lf 8560118002699601379364) (lf 7315693605) (lf 7315693605)) (lf 3227973))) (node (node (node (lf 13356032135) (lf 711652308504789016) (lf 13356032135) (lf 13356032135)) (node (lf 7181033515) (lf 105564391079976) (lf 7181033515) (lf 7181033515)) (node (lf 44535120453701) (lf 140754334040102) (lf 44535120453701) (lf 44535120453701)) (lf 140203907735783)) (node (node (lf 11745353871) (lf 1008906383028650038) (lf 11745353871) (lf 11745353871)) (node (lf 3691421747) (lf 100067638165556) (lf 3691421747) (lf 3691421747)) (node (lf 14564237461) (lf 6125057697579801018376) (lf 14564237461) (lf 14564237461)) (lf 2089087)) (node (node (lf 7896026205551489900690) (lf 7896017195049270280216) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1515577) (lf 139654083887216) (lf 1515577) (lf 1515577)) (node (lf 15101321431) (lf 17181212708) (lf 15101321431) (lf 15101321431)) (lf 3359007)) (node (node (lf 29140078370853) (lf 8855301932278463594524) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564735) (lf 1130512368188047382) (lf 1564735) (lf 1564735)) (node (lf 7986815079) (lf 1153049058962374692) (lf 7986815079) (lf 7986815079)) (lf 3490135))))) (node (node (node (node (node (lf 548869) (lf 3391835) (lf 548869) (lf 548869)) (node (lf 99517413531813) (lf 9371846795140289593372) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228309039) (lf 1130533258909286422) (lf 4228309039) (lf 4228309039)) (node (lf 7449927719) (lf 1153049060304551992) (lf 7449927719) (lf 7449927719))) (node (node (lf 9740205143286557491204) (lf 864774695835664408) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15772016811) (lf 8855401018067335692328) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874311) (lf 1044936279022436408) (lf 57729796874311) (lf 57729796874311)) (lf 17114718443)) (node (node (lf 1204243) (lf 13087719478) (lf 1204243) (lf 1204243)) (node (lf 12148170899) (lf 8855301945472603127860) (lf 12148170899) (lf 12148170899)) (node (lf 134154915823764) (lf 6789149491433807593480) (lf 134154915823764) (lf 134154915823764)) (lf 141304358953199)) (node (node (lf 13745439023113) (lf 7084369463003828371480) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953558553) (lf 698140414741495816) (lf 35737953558553) (lf 35737953558553)) (node (lf 17114587351) (lf 130853024677926) (lf 17114587351) (lf 17114587351)) (lf 3178789))) (node (node (node (lf 1089541) (lf 3424615) (lf 1089541) (lf 1089541)) (node (lf 100617059360903) (lf 8855211861385427648542) (lf 100617059360903) (lf 100617059360903)) (node (lf 9371810785588483047582) (lf 16845946950) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1908841)) (node (node (lf 1138699) (lf 963877533110681628) (lf 1138699) (lf 1138699)) (node (lf 15906218149) (lf 98967589650476) (lf 15906218149) (lf 15906218149)) (node (lf 128106595147973) (lf 1130534361507938372) (lf 128106595147973) (lf 128106595147973)) (lf 16175194345)) (node (node (lf 10268876947) (lf 15033720928) (lf 10268876947) (lf 10268876947)) (node (lf 101716973740197) (lf 139650057355316) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116066455) (lf 6051207673089068548108) (lf 135804116066455) (lf 135804116066455)) (lf 1157564758318907584)) (node (node (lf 101715094446217) (lf 117657945423896) (lf 101715094446217) (lf 101715094446217)) (node (lf 864792845495894168) (lf 1044920334828765192) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 876645) (lf 13288210502) (lf 876645) (lf 876645)) (lf 3506477))) (node (node (node (lf 10000375941) (lf 3178869) (lf 10000375941) (lf 10000375941)) (node (lf 57728185999369) (lf 105563719991326) (lf 57728185999369) (lf 57728185999369)) (node (lf 680003) (lf 2097403) (lf 680003) (lf 680003)) (lf 7449976939)) (node (node (lf 1155211) (lf 774711505823563816) (lf 1155211) (lf 1155211)) (node (lf 12819226791) (lf 131952938975276) (lf 12819226791) (lf 12819226791)) (node (lf 1933508) (lf 1044953871208480856) (lf 1933508) (lf 1933508)) (lf 16443547829)) (node (node (lf 30238247673875) (lf 8855139800492854706200) (lf 30238247673875) (lf 30238247673875)) (node (lf 1499191) (lf 7896107289032050409536) (lf 1499191) (lf 1499191)) (node (lf 123709622509721) (lf 135249863294996) (lf 123709622509721) (lf 123709622509721)) (lf 3482023)) (node (node (lf 10478164998020038606868) (lf 86871887822876) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564827) (lf 16845488142) (lf 1564827) (lf 1564827)) (node (lf 1925283) (lf 135255903092846) (lf 1925283) (lf 1925283)) (lf 3522875))) (node (node (node (lf 4764917767) (lf 3473789) (lf 4764917767) (lf 4764917767)) (node (lf 101716168319113) (lf 94569274638376) (lf 101716168319113) (lf 101716168319113)) (node (lf 12027736542807803314182) (lf 1130511269750145062) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 15906676909)) (node (node (lf 11745222795) (lf 11544059948) (lf 11745222795) (lf 11745222795)) (node (lf 12953428137) (lf 8855401021365870575662) (lf 12953428137) (lf 12953428137)) (node (lf 1513271053890756680) (lf 1130538762775740532) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 1144050111280234678)) (node (node (lf 118208171548823) (lf 8264916047727113371672) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802102669479) (lf 9372026963314640552008) (lf 135802102669479) (lf 135802102669479)) (node (lf 137453853360282) (lf 7305658333195195957270) (lf 137453853360282) (lf 137453853360282)) (lf 3227925)) (node (node (lf 8191210140077751713934) (lf 8264952078723155656732) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 499765) (lf 1130531059751780372) (lf 499765) (lf 499765)) (node (lf 16443580645) (lf 8560172045895129923620) (lf 16443580645) (lf 16443580645)) (lf 3227975)))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 1106053) (lf 1106053)) (node (lf 8412526040113757855906) (lf 9371909845535072895004) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8523341871) (lf 11006148635) (lf 8523341871) (lf 8523341871)) (node (lf 108203214782563847118569510) (lf 972885277557784644) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 9740205152083657170948) (lf 10200834072) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 59926403964941) (lf 9371954888128416448552) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729259986953) (lf 1130534360702631992) (lf 57729259986953) (lf 57729259986953)) (lf 1974385)) (node (node (lf 10134659219) (lf 12885426211) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 8855337974269622157364) (lf 1482805) (lf 1482805)) (node (lf 65426915254343) (lf 1153012773199069192) (lf 65426915254343) (lf 65426915254343)) (lf 140203773386943)) (node (node (lf 48929945346057) (lf 7379562404179991855128) (lf 48929945346057) (lf 48929945346057)) (node (lf 31339638497305) (lf 738675560167014408) (lf 31339638497305) (lf 31339638497305)) (node (lf 17114587295) (lf 108863999754296) (lf 17114587295) (lf 17114587295)) (lf 3309861))) (node (node (node (lf 4630585349) (lf 3260777) (lf 4630585349) (lf 4630585349)) (node (lf 8486322021408760414342) (lf 8855220868584682405918) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1441187619047702584) (lf 14496784472) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 108807456308923179341512744)) (node (node (lf 11476770955) (lf 756694358199435294) (lf 11476770955) (lf 11476770955)) (node (lf 103915460010125) (lf 8265006130714777223212) (lf 103915460010125) (lf 103915460010125)) (node (lf 128106595147913) (lf 1130522267014070342) (lf 128106595147913) (lf 128106595147913)) (lf 17248952553)) (node (node (lf 86321931657349) (lf 16107724912) (lf 86321931657349) (lf 86321931657349)) (node (lf 101716973625493) (lf 105565330604086) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076770979996205891734) (lf 6789140486433576091660) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3187075)) (node (node (lf 972861642219094152) (lf 9371954879332323426328) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 516147) (lf 1098963530357309448) (lf 516147) (lf 516147)) (node (lf 843843) (lf 17181491270) (lf 843843) (lf 843843)) (lf 3277107))) (node (node (node (lf 13221666949) (lf 3342709) (lf 13221666949) (lf 13221666949)) (node (lf 101716168335525) (lf 9371846796239801221150) (lf 101716168335525) (lf 101716168335525)) (node (lf 1613893) (lf 1130504672546062372) (lf 1613893) (lf 1613893)) (lf 1126030764565946538)) (node (node (lf 11610988677) (lf 1008898681950502947) (lf 11610988677) (lf 11610988677)) (node (lf 16040452239) (lf 98967723868206) (lf 16040452239) (lf 16040452239)) (node (lf 15839297676) (lf 1130534362850115672) (lf 15839297676) (lf 15839297676)) (lf 69826975260727)) (node (node (lf 47832447000599) (lf 7895918115857467949080) (lf 47832447000599) (lf 47832447000599)) (node (lf 30239992635415) (lf 8855401031261475225664) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564270233) (lf 9076536755975767752724) (lf 14564270233) (lf 14564270233)) (lf 3211529)) (node (node (lf 103364630364308) (lf 6641602571436743295004) (lf 103364630364308) (lf 103364630364308)) (node (lf 2056371) (lf 1130522263255973902) (lf 2056371) (lf 2056371)) (node (lf 1876069) (lf 6789149506826970382372) (lf 1876069) (lf 1876069)) (lf 3440961))) (node (node (node (lf 11208302727) (lf 3383707) (lf 11208302727) (lf 11208302727)) (node (lf 15637881001) (lf 7379508369780556333096) (lf 15637881001) (lf 15637881001)) (node (lf 13490512007) (lf 1044926383417786406) (lf 13490512007) (lf 13490512007)) (lf 62129856897071)) (node (node (lf 11745353871) (lf 11678277678) (lf 11745353871) (lf 11745353871)) (node (lf 16174817453) (lf 9371954891426951331886) (lf 16174817453) (lf 16174817453)) (node (lf 1728659) (lf 91268592222216) (lf 1728659) (lf 1728659)) (lf 2089211)) (node (node (lf 100615985488019) (lf 7895990173451506008088) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968320663) (lf 9371954913417183887446) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826911) (lf 108862657576996) (lf 1826911) (lf 1826911)) (lf 3277079)) (node (node (lf 352291) (lf 7379517370382741323804) (lf 352291) (lf 352291)) (node (lf 12953559221) (lf 1130538756333289492) (lf 12953559221) (lf 12953559221)) (node (lf 15906676933) (lf 1153029267752779812) (lf 15906676933) (lf 15906676933)) (lf 3244363)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 131951865233436) (lf 1368103) (lf 1368103)) (node (lf 12953575583) (lf 16845684774) (lf 12953575583) (lf 12953575583)) (lf 15638257831)) (node (node (lf 10268778629) (lf 1143997876691820568) (lf 10268778629) (lf 10268778629)) (node (lf 11068532857727317475340) (lf 7084333445201925619756) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57730333745221) (lf 1130512371275055172) (lf 57730333745221) (lf 57730333745221)) (lf 62129722695761)) (node (node (lf 1220629) (lf 963880277192015939) (lf 1220629) (lf 1220629)) (node (lf 64324987412517) (lf 8855401024664405458996) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426780905495) (lf 7305793433487435923464) (lf 65426780905495) (lf 65426780905495)) (lf 9445881521099197104318)) (node (node (lf 48932092846101) (lf 9371810764144247308312) (lf 48932092846101) (lf 48932092846101)) (node (lf 101717107974313) (lf 828747552714588168) (lf 101717107974313) (lf 101717107974313)) (node (lf 1585320401457348688) (lf 135252279214136) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3227943))) (node (node (node (lf 2483200005) (lf 3244397) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 7379508364282998194206) (lf 22542605918217) (lf 22542605918217)) (node (lf 17248559295) (lf 16846258284) (lf 17248559295) (lf 17248559295)) (lf 132506789404873)) (node (node (lf 24740957888523) (lf 900806791724818462) (lf 24740957888523) (lf 24740957888523)) (node (lf 25841409253391) (lf 109962706092076) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107668906121) (lf 1130534361642156102) (lf 128107668906121) (lf 128107668906121)) (lf 7986896947)) (node (node (lf 10268876933) (lf 17047249022) (lf 10268876933) (lf 10268876933)) (node (lf 134702859460757) (lf 8855401025763917086774) (lf 134702859460757) (lf 134702859460757)) (node (lf 53332287348809) (lf 8781388846397831544844) (lf 53332287348809) (lf 53332287348809)) (lf 3260675)) (node (node (lf 237595) (lf 6198817663272125448220) (lf 237595) (lf 237595)) (node (lf 11584834534455200006170) (lf 140754333794312) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1876163) (lf 2097232) (lf 1876163) (lf 1876163)) (lf 3408183))) (node (node (node (lf 1006706695) (lf 3309943) (lf 1006706695) (lf 1006706695)) (node (lf 11342766217) (lf 9371909846634584522782) (lf 11342766217) (lf 11342766217)) (node (lf 11953940559313576148996) (lf 1044925283906158628) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7584194661)) (node (node (lf 10537246853) (lf 810742494416699427) (lf 10537246853) (lf 10537246853)) (node (lf 12953444525) (lf 7896071250339426730030) (lf 12953444525) (lf 12953444525)) (node (lf 14899789966) (lf 1108013062084804712) (lf 14899789966) (lf 14899789966)) (lf 113039213249465437307715638)) (node (node (lf 47832447049751) (lf 6715371531134182948888) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424633159703) (lf 9371954901322555981888) (lf 65424633159703) (lf 65424633159703)) (node (lf 761883) (lf 127553416003606) (lf 761883) (lf 761883)) (lf 3195149)) (node (node (lf 10551816850382935736334) (lf 9371720694350722990108) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 9224227824150015983770) (lf 10403086356) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7047258149) (lf 1153012775078117412) (lf 7047258149) (lf 7047258149)) (lf 3547567))) (node (node (node (lf 13355835527) (lf 3539327) (lf 13355835527) (lf 13355835527)) (node (lf 3154485291) (lf 8264961092519480180776) (lf 3154485291) (lf 3154485291)) (node (lf 14430036103) (lf 1130534359494672422) (lf 14430036103) (lf 14430036103)) (lf 13503521126143666995246)) (node (node (lf 11745222795) (lf 13087703092) (lf 11745222795) (lf 11745222795)) (node (lf 1974465) (lf 7896026217641687826484) (lf 1974465) (lf 1974465)) (node (lf 14564352149) (lf 127552476479496) (lf 14564352149) (lf 14564352149)) (lf 208914994659388)) (node (node (lf 118209782210711) (lf 9371729699350954491928) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076626847213796245654) (lf 131956428636256) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8523604055) (lf 130852890460196) (lf 8523604055) (lf 8523604055)) (lf 3391773)) (node (node (lf 1400995) (lf 9371765730346996776988) (lf 1400995) (lf 1400995)) (node (lf 12685058205) (lf 1130494776001740822) (lf 12685058205) (lf 12685058205)) (node (lf 15369543845) (lf 8781623046772594769956) (lf 15369543845) (lf 15369543845)) (lf 3244369)))) (node (node (node (node (lf 1597575) (lf 3228003) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 92369580261406) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 17114325175) (lf 13154607172) (lf 17114325175) (lf 17114325175)) (lf 16577781959)) (node (node (lf 11342651529) (lf 783715955829489692) (lf 11342651529) (lf 11342651529)) (node (lf 11611234445) (lf 95669054717996) (lf 11611234445) (lf 11611234445)) (node (lf 48933703852041) (lf 1044942876092203076) (lf 48933703852041) (lf 48933703852041)) (lf 1657386792527921232)) (node (node (lf 10182728842672787832836) (lf 14362632278) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 64325255864341) (lf 123157382692916) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804250415303) (lf 7969885227341442498568) (lf 135804250415303) (lf 135804250415303)) (lf 141304358772929)) (node (node (lf 101715094462613) (lf 109961363914776) (lf 101715094462613) (lf 101715094462613)) (node (lf 7084382990303170461848) (lf 1130512367248523272) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 15101313240) (lf 118760409858116) (lf 15101313240) (lf 15101313240)) (lf 3457321))) (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241161) (lf 9371756724247253647390) (lf 57727112241161) (lf 57727112241161)) (node (lf 1153027620231151800) (lf 16510050422) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1049465172316979368)) (node (node (lf 1206988891270258698) (lf 1080953531370700830) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 11142328850567594852390) (lf 117659287601196) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1044953874296258696) (lf 138004279394384) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 7852679221)) (node (node (lf 12147990677) (lf 7084252369413516525592) (lf 12147990677) (lf 12147990677)) (node (lf 9002857885867424759956) (lf 9371954895824997842998) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1549287205854838808) (lf 135249460641806) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3350935)) (node (node (lf 1269907) (lf 6715326497336932417564) (lf 1269907) (lf 1269907)) (node (lf 1548443) (lf 1130512367516958732) (lf 1548443) (lf 1548443)) (node (lf 1892547) (lf 135255500439656) (lf 1892547) (lf 1892547)) (lf 3277113))) (node (node (node (lf 1543626759) (lf 3375485) (lf 1543626759) (lf 1543626759)) (node (lf 128104447402121) (lf 131951999451166) (lf 128104447402121) (lf 128104447402121)) (node (lf 1876165) (lf 1130537657895387172) (lf 1876165) (lf 1876165)) (lf 16175177963)) (node (node (lf 25840603750407) (lf 963864884028997667) (lf 25840603750407) (lf 25840603750407)) (node (lf 16174669993) (lf 7896107279136445759534) (lf 16174669993) (lf 16174669993)) (node (lf 62128917192777) (lf 1099009161364930670) (lf 62128917192777) (lf 62128917192777)) (lf 140204310323383)) (node (node (lf 100615582834835) (lf 92369177608216) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107957927) (lf 117661166649416) (lf 101717107957927) (lf 101717107957927)) (node (lf 2056415) (lf 6789140491931134230550) (lf 2056415) (lf 2056415)) (lf 3162383)) (node (node (lf 855771350710796430) (lf 95667980976156) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362575901) (lf 1130504671472320532) (lf 4362575901) (lf 4362575901)) (node (lf 7852564549) (lf 8707691955289546227748) (lf 7852564549) (lf 7852564549)) (lf 3293509))) (node (node (node (lf 7305658333200028598407) (lf 878288798956634136) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745468587) (lf 7896107275837910876200) (lf 11745468587) (lf 11745468587)) (node (lf 48933166964805) (lf 1130511270958104632) (lf 48933166964805) (lf 48933166964805)) (lf 16175194343)) (node (node (lf 1171597) (lf 1080963977066709046) (lf 1171597) (lf 1171597)) (node (lf 3557187603) (lf 9371765743541136310324) (lf 3557187603) (lf 3557187603)) (node (lf 16443449493) (lf 6789140484234552836104) (lf 16443449493) (lf 16443449493)) (lf 69826975227967)) (node (node (lf 7896026202252887867526) (lf 8264952076524132401176) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953558581) (lf 137997836312584) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843423) (lf 101166210285606) (lf 1843423) (lf 1843423)) (lf 3408159)) (node (node (lf 29140078338053) (lf 105563585773596) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362592311) (lf 137998776270870) (lf 4362592311) (lf 4362592311)) (node (lf 7047274567) (lf 8560118003799113007142) (lf 7047274567) (lf 7047274567)) (lf 3539287))))))
set_option maxRecDepth 524288 in
private def p25461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcb41d44f6d9e863ce40474f6b80ba3d1e7a3808a811f07b40474f698a161b9a7b3c10902b53c8630a844b09563c8273dc2c91cf53d962df85c100493d8e22183571e563d2c79ccf390fd53d562f48f549cfb112c30984ab1cf90b16302846681630b1415080b105113d8602e8f429ebf0964355863a90af129c31e46d790ba20742d846098c12110c79585170fd61b5c40688568fbf07d4117473b8e761f7a428c85b10a13d7630a84a71eb717a431f4f598fca3b627abcf47010d3b760f6805b011f182c76e408d811a00040474f55894e18e27a9c367045d3d46220802f08ad39c60cf8e709e9f1a9c3204ec99d921f6a7a6c02f0a613d2e0f6860d04413a0630b8e809e931fac79c821e9e8f1d4c7a2c7c90fda3b627a1c4430c12143c2344f41859639ea79fc4251e7b163c0f14f1b906218c2419c8330f390aa61a4831f1d363c6a14fc2a9053e0f5a79dce590fc93ce6406879a8b87170c3464f378ba218c228ec51d0acd3cd63188f339d5620a2298c4410bbe115a297c52f0aba14c2798c54509d614b2797c6b90be61732002c05902b600140454f2d86ae3c6a419c7c9106618b2795c6090a2e11a2794cf0100ba20c40458751901a1d42793c1a500da02921bcc61f00e211e21bbc37707860de2792c5e70c7d3a7e0f58e9e9e3707b478d4f2383da0d2c11e82211d8e18ca3b1c8530ec53c8629084789e3f003c0bd4f1d8b9616f4164807504593c6e300806504411dbe0f6810903120d24110815b0f320d1641f876e86830d141dd83409e3306e42b984110e061e0c0ec4f178b0a11ac2944f158afa167a72bc07d1cad3c4e2bf85a09e23162c34087109cbb108c72e418187c20fac550417d8302006c0be4f0f9e1e3c446ba82411b253c4612282471ad53c3e67b8cf1048633b2786c1f300920832785c4030aea3a3a784c98307222c22783c10f02813c1614c8f0390ce1e9642287a49e0317fc3184eff84ee0b0277ec5f704290efe27c856683cb0efc1dc858303c93bee07a80249df319ac26a4231883a10841184ef788360dc277ac10f02f53bce2d98ef18b6a1a32777c7c910653bb62f7869a9dd7180403486310e5f1cbc414420383d600cc14882029dd304fc19f4ee78b0a159a375c6ef0e491b9e37385bd0dd53ace1db8eb310bd044e0de81130acd3b9631082308f8f0edc3eb87c69dc70d7443987b990b21ee272fc4211cbd07460dd81d0882b10543464ee18b06167a424c85d10913b7e0fb828100493b0e02e8ec29dbb0d2c1104edb8e9a1cbe39787e308cd3b6630684678886119a76bc2cd0e161a3276ac44300d211a2769c78d109720fc4254ed1860a0f5a767c34307513b36714874c9d9715fc26b47898f123b2642e874e9d8f38a44144ec59d561fca761c44308ce3b060448ebf8fc6216c3a64ebd8942121c5cf4ebb99220c6c5f646bb8b9a1bc435d85669d7316443954eb78c2218ea75ac3b70f963ace43787c09d63152c3954861880210b23a1c8610e8620442ca4eaf87be10ba756c3e10de9115622084549d57216c3f14ea983d6080a753c07109ad3a961f386f49d4711042ea849308a93a862bf859e9d3f0c6c2eb803704093a762ea84970c613a6e1c9879310b61eea74cc58f084a1c5a716c41d1c593a3e74785949d2f11642644e958dde161c37087149d2706e4204814b03b139de2008e769d23165c747c4311d1b205440b87d283c706f40f14e8b88321c5a399c7450f01099e0f980430bea0cc413382128e63003439987309d13165c743c7051d0b386c407477390b21dca741c4230e313a060fa836504ba08ba73fc5d704051c4e20f87129cfb147c23c4e7b83ea185c12c822c9cf30c141b94e7787c210c273ace630f7939ce42d88289ce3043c0bf47198dde1c623dfc83f0f7d39be22481f300a20092736c4eb0acd213673586308e771cec4264e6b9056398e42e87888f230c3c1d1473f8e7e1e42059c1c101650b0e16382c307ad1df6731877c9cd318841174e67821e05e2732c3f9039d398e437880e825704f40958024826f049c09b80249cc31ff42cb4e5f8b1a06f407e81e49cbb1bbc2c5868b0e2d396e0fa862304611d6642987589ca706ec7294769907e1da241bc853106d396642e87da9caf188c1174e558eee20423d1c8630f451ff671088108ff7205c3fe47458e8a1fea729c3f303a139463ef880d0f1d1c4e37787129c9f18c4726c7db10ba20aa34dc6490cd1190e420869a8c8319042d9864290db10d443448438c321b92420c86d10de21023a3c747108538e61f48e389c97386c42f4e4986f60f2c1694e4783ee07e41eb4e458f9a1dde43187769c8738cc21641138226078a3d8c8630f61390622685669c7f045c71ec6bd0a0d38ee32c82989c7315b432c86f89c6f0c1413fc27f07ea0f5a71ac1b70ada071a719ce210f9904c61fb8131086538c62b686f69c5f04e40da4e2d837a05940f14e2b8f0e38a642d87929c4f21dc3eac42d0e971d2c3ea481b8e5e206c2d847ad908a1eb23d4c86f0f51389608780249c4706f40f24e2190c6218270fc7cb1c3b21bc3be478390ea205c3c14e1b90de21b270cc4310ef321b443787ca8e9306ec06c83f903a110d63a48778839f06ec09981ce886706ec0e743ab886a0eac2194e17836e15ac1ef81c68b3706e42ba840303b116662cd85530b31) (q (ReplayFast.packedGroup 6 0x3d8e70e81d89e9317543174ec58c3611e2273cec509cd169e2d3806d1ad6068c13680a49e7335d424e8d729e5f3ce47a545a780da169c0528f27033a3cac43784d9159a208c2f485049e5735cc6b88d751e5613646fc849d1ad208f45414f2b9aea127479545a784e2169a19bc3370a05169e2d38d711e920694797806d04ae040c69e87971ade35a46948063020e043c22181ed1db202a46a287e51ebf00c43984f498b4e01b404f8d730f2e043c6a28197133d3cbe0368f2b88f220ec71d861b1a7a20f66ba8d691af620f46bb4f29821e1e5a566c55d09ad169e6b88acd0b4d3c8e6ba84871add2b360d2837d00da09c412b82f505ba34f46ba8d690f2e121c249810f1ade35b46a2847909f6186c1a08d791aee0c7c34a82bb1599169e2d38d709be335cc2428d6e8b4f08cc036827104ae37c441d85a7093a35d276bc6a905f13b1e06180249c9f160c7114df3806a17547278ea29be337cc6f884871be93a6e2bf84da9cff13646fcc2cb1bef18741164dd18b1a10947114d438ed2003241ec0610d2a216a2d3cd431bea37446fc80610b4e023a3cbc17b02fe10742c68e228b4f1804030879b0fd6169c6f8848708cd169e71488290f2e20f430084790c36169c6fb4df3893a12146f94e3b8c4611e2437c61508f1218e06e87308b4f1a5415d85a690bb062c7b8477183161dc2117c255045d216e3008f2290b3123c79448558c023b1a429c6051e91211602d8e9a8c13019c304483f80d23dda413c3eb1c7520962458fa4904718447cd482180b63e622d5c0650b55207e2f28f5e902f1124797481580d23d8a406c4431e552006034880090171aa476b480983d639fa0e3c1b7038d075e0dc81d683b706e40ed420583d608120e4c1b70391072e0db81ca838b06dc0e2445188821142229c44108a507660dc81d8844707b4111421d83da0872234c44308d1087e0f6821e8faf125c7e047858fae1e123bdc7d70ef51f0e40b87c28f93205c40a473d8f921cf23aec7c90eb91d4e3e487528e73203439c47eb901a1faa3adc80d0eb51e7e422879e8c1f216430747b390b21eca3d7c8630f5d1cde43187368f8b21bc3e247b590de1ed2181c83f0605201e41f88548e83214c3a047f790a61fda3abc85d0ead1cb642d872c8c1f209c30745b1904a16c2402c8230b611fc641085b08fdf207c2d8455b9016156a3e2c8050ab51f0e404855a8f5f201c2ad44c38fe2130a3a0c7ef09850ede3e283b68e6f1f0c1db43038f5e0c0a01ec7410079003639b800c8e6b1cd4006472d8e5a003239cc73900191cf639e800c858b018c1624f158a823c527a5c0691e950de622583789ec312347b0423183ea08c277ec1f31df9080e2ee82029e231bbc7884ed980d23b6274fc2431d3d3a2e3778e8a822b06fc08a428983ee0a22388c6ef0e211c5637787148e2f1bbc38b422d83ea08b2115c1f5045507360dd81cc83a706ec0e9421583e60852109c1f30425083e0f9820e842307cc108422983ea08a2327c6f30c9d11e62258478841b07cc10641e1837a07820f3c1bd03cd077e0de81de9c630fb4718436f80f20dba41dc61f10753a0603c8e80816307dc0584e7b80ea39ea74ac41f1d293a663778e989cb701f472d4fc987960f141b94fc782ba00927dcc4971f713f1612d8e56844318040f68e6904413f0e03781f504ae0b2411646778d2218aa2d3c6770b4e18b27e0c03908ad39ce2fe8e691e5938de256844b0a3e0de23c9c5ff0f2639cc7804439883638da196c43906591e763e4879c8fc71c1c373464b847a192a3c9c1ed08861e4c3f1822108d20d1c285817e9f7f0d7c1eb4faf8c323eba7dec04509663c9a7ddc5ff0e5d3ee601c8e9d1f6f393422b42a9847a0aa2763c23d011e39a6763863086df07d41b78e689e673ccc317436783ea0d9c310822a845f07d4117822d06be0b0a7a9c1f51ea5115e22085d508ad3ed612a8e569f47016c3188fa31f553ece722842a9f4f110c7d34fb18ba618c27b7c1ed0441192e0f686011edd02c632580b09e9307b416282bb1e913b6e2ff8eda9f5f1c1c3714ee580f207d41b78ee49f5b17fc2334e5783ea395a7d5c02b032a022a7d4c0f700493e9e28884689caf0d9472b4fa58ba63c027a9c6211ea53bbe3a98eef0c5d3e8e77787529f433b240454f9f8212062c0ad4f91834e3e42790c07b1e4113de27b85669f3b13442b3483b889601ec2938478903b191c33b85b11076217440e476f80ca1dba7cdc2711f353d3e1388f4e8017002c0714e898ae63a227cdc6a70c793e660c9831f1d3520d642e88349f2f177c3614f9583aa05ea74dc23b06963a6c047475f90b61d7a41ec85310793e4e0d48f91808202927c7c0a701c53e3604786b3109f1e7436187c9109d3e2e38d8f898b0216823e0c86f0f820eda7aac6151ea93e1e14f81049f0b1ae43714f839ee60b127c0cf7d010d3dde2888f769eff16942334f7d8ea61f243f68465888611927bbc443047618347bb880186923d2a29fc7e310b6200429f480380d2200c7a54f7b83ea395a7bcc19d01493db60348f6c9e8b01a404788039e8a1e723b8c10902b614fc3b887c910053dde79c84689eeb119c7b9c0e30ec61f9a7acc6130c751f6e3ed885d00d23d627adc4b51eb53dc601c810908ae056c3ec876b90b61daa2d5c5ab0b4a3dbe1a48220865b) (ReplayFast.packedGroup 6 0x37ee7548e5108a937de30b85eb08731f7c1168213087208426fac5f7042537b62fb82109bd3357c26c4de7854a08426f2c18b1bc334dc288853e9bb3010c1064d798c0235de74f85d7109935ce2c284da9adf398c1024d6d8b1a078a6b0c7690f1935762eb86309aa31fac4188d4f8c02358a6a6c03b08a93516300823f043d34f639b87b706b934ee02d823f1f5534e60878efb1de90b461688df682b304240c481589a6f019c7d347f3806a13922d3c5950f5e2042272c4e50fea1fcc72c8eab0b4d34d6182833a9a6718841164d318a020cf2697c2870b9919362ae84da8147158426b409b9e760b1204ac0950146026c0378df908c61362057c64d015e0a2204ac09b00de025423d8d7104ae35bc6fc84af095235dc6ba8d6d0bf61a542ea862b0baa34a64158e5908a1349e19681489a4b393431543798c221794350863a865b3574272409b9ad2026c1bc832c92af1a9c75b4379812a11ec76c83790fca39640818d29006a114a45bc7e50fd339643cbc03908a50de625a8d6c865b025404d84af1add041e20f83d68137026c1bc80951ae2041c6b48d6f1aea11ec0818ed90fca39646b681491a51041e2598d72813734f46b483790146026c6b8809508f61e5c083832d1ade138e76c87e70fee138a196c37d0a6a025423d8d6f1f82110c76c8d7d0fca10f43f48117065a2d4408181d1075628343e6883d8eee385a3f4c1031fa1041e03681031ade110c76c87e50fce1d8c03081ed1a5202a407081d502f63bd40838f5f1a891f8e1de81d08f2f02540d181a700c214d423d8d6f1a8a3f046a88ed90fd20d147cf834706ae35ec6be87e309b1026e04d8d748c97174434b862a81370de404a847b00c235bc6b58ed9047a3aac4298f6d105235dc6bd88251af2026c6be43799ad20de469e463580ca192a1bcc0a306f2025423d8d710c6a040c6ba80611a5202a40a480350fb21f743af87590fee038c05e84e5056a0a2c34782f9087a35f235cc3330a0518d604a84a91ad90de66ba8379047a35aa1bcc095095212b423d8d7106f239fc08186351bea379441e8d328c6b040c31a8d6d1aea018430085d51d3a08844158829068e39647148149043e349c15d88811a6e34e43f18d3a8c6b01c4081806103da35b422086351a6a02a401a86b90fb2114a35cc75f0e5a03840838f948c6b18042ea8e9d1f72088441583471cb239c435c4379812a12b46b98d71012a11ec2548061095a028c73f863506f2040c6ba86011bd220ac4148e591c523dbc3cb81491a4e0d2469747979ac20d246ec437980e23ca41bc895e8d73052469246358d7218d41bb87971bb237846ee88818baa39ca3cbcf7f0322255a35cc07100c207b40818f29116e0de435c88811bce37ec69a8797011e02a401a81071e551ae63008061116e0de44408797020e34c435c8fb90696353a698c06103da37b46a68d31011e02a40188f2a9cff028404a4deb9be618ca233c4670d2a3cca6f4c6310c66174c2ea86951bd237aa6f9c8291be33aac76c4def8bfe119c2ea8f349bd337a404d8dee9ac717543184d4b8b1a135a48bc5d10d2e18ba45bcddd0c02352a051c0a3012920f63008df28d73175411043799a8a35ac0cb8d72812b025403783791c7639fa1bcc2570129052601a8ea281371ae47d74095812a3f2c7a740959a7a35a404a8df10292026c0818d6f133e017c76c87e70ec60de46f8814d16bd0de66b180e08137026c6a841499be2025404d8d7100e23b141bc80a5004e011401f80411f32354402f883d122e292c45c8149116e358e0548d28922f017c6ba8d69028a05346948d6d03da245c0548d62907b017c4448d691a5235dc7e880a905761d8407143799be201c4762837904da20f46b847358e6a038a6f8c0951ee23c8c6f885511f9e3c4a7b8c2711e4735c479180711d8a37c404a8f7109b53ce6309863e9be335c46f8807110de3ce27a7cf4f09b1376e20b81de9acb10740ef483d907a35aa6a5cdd91a9637747dc8dda812b040c04a84c89ac73ddc75148b781c222dc39ac7630e69357e12b806f1bf135763fb87dc8c6b358c6af8d611aca35742ea806110a9025669e80950bd23f2c7e646338c6a169431940959f4a3e6c0d380949fa7160c0f04095812a026c04f809109b23f4c6fc8d689fa735bc2218ed90fca3f4603081ed1a8a34a46a88109006202a43984f9b9f4a3e6c037809f1cfd3f066b78d730a2235427cdcfa5012a026c6b48d6b1f823e6c4018d6e8bdf17bc2664fc1869235427d2c09b00e20de471d8fc103563e927e0c09b012a01c41bc8e3b1d8a11e42de85b309b615747d2826d1f22141c7e08d691aa235ec1ab8b329f4b027c7d24fcf8d5e19027e5c07110dd3d6e30884d8812b3f3c03880951f9613643088f5a9f9f3f2c43785e909b2184431c86a109993f3641184d89f9735c47e580711e453f2e6b88fcb1e4531466288c530acd3f2e04f809b1ae20de471d8fa503563ce27e0c3990d91392620d8e489f4b0ddc6b58d691efe29e47cdc23d1ae93e662c681e09eff0d241a58d649e571ce43cd45a79efe115204dc09b1e5506962f286a10c79026e036809b10de169c020804503493dde39687d89e5701b42d380130f2d06960d28acd0a09026e2d3801300da1e5c036809b034606947958d6a813701b42d3801301361e5a7b8c57f0aa1))) (q (ReplayFast.packedGroup 6 0x42ea04ec03f046630646188243217500fe11985610aca00fc0c281ab034642dc79c81f51ea6428c29690a1013a38ec24b8bf1184a30bc61f80670a7d02760fa81a30356069c0df81c108f602747b280250fbe112c1a38bf1184a2f5c0338c2f0a221dc2850c1ab0ac2068c2b28f530a5a3f2c84f4f39807e068c0d582330ac2159485090b90bca12bc79c8fcaa143428485c50b7846601ac0378071216e42e611990b9217742ec60850b78ac20de426e403f846642ec01f81bf037a2fc4036817b02f20da41b28c1121721aac85b50bb808640d285bc6410ac2159425784b70a513f7635585e51fb900fe85b803f008a132285bc143046642dc08090bb014a040c26485610aca12d425990a3095214ac0fa90b9012942ee0388101014542e660a8239186142de1199035854e40d27f9cec91f553aa62fa8ff29ac317841918d609c5738ac75450b5837e07040fa807d004942ce123818d011942c630a863aa1530b2403a8df9215142be11b8088a15b15ec0ed50ab8ba208fc31750a98ac23e9c26a50a78ada0fb437c50199c3e10ba7d3c07d1f4d3fc63e6842a9fbf12842eb82451fe1350e3d287d0995b12247ef4c9f9a86048264dc5e50c7920fe246883e992b063c2889018892f32548538481092e32b264acc95193e122c64d50a7996211fc6634f758bfe018c7ba50a588961352851c1bf0382112402280248d43179432486a10cd142861198561213f0de426a509d8c2e18ea84dcca5191a14c483d8cdea1333b242294f399e7214b212ec61704b9425e3028ec284bb097431d4339809a0ce284ac2330c753dd60548f74a127151423c509180c63dd2847c05d08d11ae60df81bb0aca1ae40a0508d8ea220c4845c5fd0c61422611d819901153d960df81c11ec9421e348862ca10b126c22a50838aea0eb27b3c50b068e01640c38f66a103185c116507f8a3e0dd283ec403085d3d0e2ff8ec28a7f143c29f8f428873188c03e8438873f04fc099839ea0f70cc410750798cbe198c2e650778ad24112835c6f30acd05d62b5902882e305c40ba802486730ce483550758892131a839c41d0b1205dc0f15071883a05940ef41e18b12059c0f0506f883a05cc0ef44718c6e11c425c43ad83b60a6e3be8594852f0a6c1d682969e3313ac2c2846b0a863c5c29586cb02863c62524c5730aea2922836c3dd209941ae2fa8214a0d304cc0e65067883e1ba2832c7790e05418e06981cca0c31ea415e505f89e2045282ec3ef073a10fa82dc075045141663389057882215ec38250358be208422e1c117206916f62de85c2a00f09dc8034f898e3e3e223d0c7c10f420a5282ac5f1041d1a6613b885f10ce1ea43d28747057e0a5411c8698a0a7034c729504d84ee0a623fdc4050e05146e3fd851a819f033c8265051871610b2827c6710e0941360628024a09703a405950498b46167c2c08722a08f1b2c0a18376a08b10b4821ce330df11ee63dc8780a08308ac72d868909b140fe30e822aa07b13bc08a503b87da15b481cc6510df140de275852aa06b1af419f435b84320d6a819c139067d40c62a68ea08c8719c43218704a05f160c71647ad8cb238e47818294876f0bf410c83b70f5a0afa80fc421203d40b6208870320571e0c0ed50298236071a813c13f086540963e1887489eb13d42b350238da61c0a810c2fd0f81407e0778e4e8ff71fec43a501d8bea083a80dc04d0419359e0a186cb06e934262f5820e99d7104c1cd843e99d3359c675806900ce33a2675cd671a1201946754d6780b2016c02e8d66a033016c246860d01163afc2344ef5833a3bd280bc5eb202b010c1084fcb895e3f2a42bc5e910ad404e7f1831d1ce9394601d8fe31ca214c2712c0731c4940462eb802d0e9e1d347318e29101208146a283e304ee403e300805b1a8a3dbc17e840705821eb41db4fa19f4214c2168c07505a140363a888312017180431850098c023a72803c7c10f420a62431c02b093211522d7c049042108763e5843082b31d343b58e290e9e07b47a78349021216bc10e886302b1401625586408f1302143c482049fcf01347f34d4d8bc63532801c5891c453c1e3df8392887317dc0288438866b013419a820d07f23c1a800c04d0bea0ce41094fff8ba63ff6015819310b139ce04487511ce53fee017808a9ff31a3c3194ff78052015c0444ff58a42129471d4ff384c20cc41094ff1805217ec777c6951dde02227f7ce4d08a935866b082049e371d4478d4fed857635127f5c19901193fa60c3808a88cf17ec2334df784a637da7f3c2690bd63f9619782129fc70c742f082049fc3178c22a4fdf8c0a00a47614fdd8c2a18f27edc30506e939d673a83929ac335840904fd98bd212c431f4fd78c2a129c7924fd580fa08ba766c60700b60aec0448ecd043d3f4630a84ab0c7d3f0603c8df69f733ebc11785b304260844193829d05860f5c1b182289f5f0a8c195820c9f4f188c1164fa5853a0f5a7cdc057058a3afc04342af86560aba7cac06f01493dfe3968f778eaa02f27b8c4551c9a18ba7afc4b7008609ac7934f4f80ca0d247b74e7f8076120473f82049adf35bc4154f3b860a106c1ba4f358bd612bc799c6150c7d05860b081149e5701b40d180a49e4709ac021806f1bed3b9e2f582109cff398c4158f009ce720c43194e7189d63b9a157c2af0419) (q (ReplayFast.packedGroup 6 0x274a86bc66b21ad43962c28cd68c9f197c327453f873214fa836cd4320d9438e13e866d0581438634090caa1bf162c26d50dd88d6136286dcca50f071e0c0ec4d67994a359c0ec50d58b1a1a1486a50d983b6435e06d84daa1ab03f426d50d383f242e2868c86d17a115662ac82be9f8f058c7e350cf8cb209dc14a50cda18238d277dc139067503e607c8efaa197162c38b50c99c421be27d4c0fb1f51431e2b683ed218e071a820d05b2081431e4368e30a18b2a341c28b3ca18701e411650618b1e38b209dd0610f9504a6094813b004943067228430a17f0d0467185089dd30fdc77450bd9c3e076a697c401080628b20b8c17103c50f461e583bd07a234ba85dc9a302ae254259ac125004929064c58b35029a290285cc3070049422636f90888dd3187c3744d819b6635c411c8d809a5f391c69783d6a16f012477350b1880242c285ace45075542c61ff8ad0906f112422584b88f1720dc3c5428387ae391c14185cca15740647494fa587ea0c9c7d250a980de08a2851c4590a9e1422850c0b50999427e2c784250e31426e361884b0fe1425609f81d2a1131b6c2e6507b8506193a83bc57903b5413e20181daa05b036426650298f9610aa813c74b0861408e20e83d69bcf01246f3501788b2131a804c3f7204d3fd60ab857903b13fb61fa813f1fc303640e94fd787220eaa7eac6591b8919ee33d867f0b99056603281588f5b0fb43d647f388fa1fca7dcc24f1f712ece2408bb2908f121c4234fc18d5a00fa7d7c60121553e5e1f090769f07016c8444f658c463f527acc0631f05119e24384669cff178c73f4f5384a63f026f7c4811bdd3516207904e8cef17ec33b4b8f9a8a2e3a7a6c5d3211521462f088509e7315ec8164efd87ca40a277cc23d201134ee2518d3a9def016c7f64ef580663f82181c1f106051d0622287408987111426142a983120aa2652c57b1949326e2058c9a97a30fb45e842b184b20ac242bc61510ad3a9624c8f4c9cc300e42984e5780da3bd2157c049055d393e1308fae9c7701ec7fa480d80ce20326fdc4171c9d37b67218ea49acb0fcc0e741e78b1a079a6a2c44b2169338e0288dec99bf09ac80b4cd780fa38ea666c0511df9331e21981d1015a04aa658c86b0e9639da652c4110e05170e1f6856d0eee38840e385c31c61327e1128ef6993715dc8114c8d87ba10aa643c57b1c3a386c0ec834d0e05079e21080fd03cd31d62b985948bdf17bc2644c6f8e563972631c0d320d11c062b8856b0b2905de0bb8d648ab3386c38287010ab20d443e04c5b815200c464f4c578af205340ec4c4d8a721662624c58d186b03c47114c2f8b2a3a143814643880a190a5fac165083a0dc25f8c6811d312f462b681c89793010c131903497671754780802f1fdd2ebe72c8454846308c40f14ba7805a175c42c4ba380b635125cece591a9919de2e88676972739c47e54b8f894e01f45c3ce7110dd2ce6036810f033a05fa429ce63040521461918204908f01a423347fd84c20cfa3c8c34904411dc660f8c2f08fe309239dc5e3007637ea35cc06910a5159626f8c288a531e1c3b5815a86f306143c8419f9cc21be204ec7fd0df1009e024809c801730d4013800a807f10f43914027807e15840cf86151df2009a0cfc6ab0bca425201fc6ab0bca08cc7ac402784660de40cf803f0bca2f441198c7518b63334671823b206a0a9c5cb8c8d004e083c652907b061e126466f873b2135067e11985e50d56427201fc6ab0bca08cc84e803f033e2e1c5c98bd117461aac2f282330ac20f1c1e685651eb214b41bd8bb306ae144c59c419f807e2e4c1198771033e31240269034833f2f4435585e5046606fc2b08565037a3d640cf8bc9108e1ae4007817b216214a2423c347007e08cc2f28f591766182c7f38b8f174606fc0dd804f174e05045d7830f0bc21acc361884710a21b547aa850f17392f262b08565037a399c0be807b0a511dc65e885650ee2141c5d3c2330ac23f5c84f4b9780a240d23b8cbd10aca1412005cc35001617c411982a70ee241ec5e8903500a2207e02685088e771acc39d400b989a08cc5e88771007e2fc45cb8bf5103e331c005807d196214442468c57005a063c02c8f80801708cc5e88771007e2fc45cb8bf5103e315c0168cc7031e01642b085651ea6335c296800b0e9a021c23d848d1c7632c2005c513031e01641198eab0ebe1dac7b08cb11f4e3dec15a82c9068e2f24005815a972f06fc2b08565037a01e41b783651cae14a40c1481f848a30423b8c03f18c6207c3b88c86903f2e5c40f8ba698c700fc119903517ae08cc0078c6297af2f5c5d38b93047a2e5a624cc49171e2e4c11a8b9697a300fc119856119362f442f28c6e993708cc81a804900a2132262dcc75046e316a637cfd1213d318e6fc85612152136a5f8cc6f17e22e9a601c04702092f4679c8b8a8e771cec7cb4bc997a209145e44bf5980609145fa4c4d807e2e2a5ebcbd719353126626824104763122626cc63046e313279ccc11048a30c2643cc87048a31323b8c2470ee131be79c8c6f046e315a79cc23f048a312264dcc87047e318a5f8cb9304722e3a5ebc247047631ba40fc243048e2e3a3b8cba70482315a29fc16d03610ac63558617193502762f882b1042100fe04e803f182a125e30b881e807f00fc60c8233046a) (ReplayFast.packedGroup 6 0xe0606a84cc86c31074624435b880a100c52e41cb81e23742057cb1f20a60bb41ad8e5d15da0bcc1ad858b1d1619ac05787b923462a3452d840d158a0f9c1c040af86b639742c58e8b08321c5437781cb03760fcc21f82ed06c20f5c05781d083970bb40e5439b881a315a0e5c2f306b639742c58e8b0d0e1a243dc91a308321c5436d8b77151a0e6c1ec8a5b158a2bb4509916d1256249c13b840d219e173432c856d0f4e1e943d0843510ce1bec18c81cb016a17ba1cdc35b1cba1ee474a8ceb14b60e6c2068aec8737284c5b689ac86b7414c58f8b7b05e61ee41cd82ed05c2342c8d18a8d06b627cc4e989dd22360f8c8d2435b85c22bb417987b907360bb4170835b151a468c562867107ca342c1c0c277076e2cf21adcd0b23462de45088a8b14b22b0c5758b3b0af60e0417e8781193e26ac3bf87b71fea07641ad8b6b02861b2c798439b963e1ee48d182f30736294467583f105c22ddc5098e35158a45b43d68aec9c6b2a3c50e8a6514d610442bd919910e23512528c39b05e629421cdce350736366271acb7b14262ddc17082ed05e638d44ae89670f6a25c271ac2f30f720bb41708b771d2615ec1f2811b1c6a1dd43bd8e1b10d6351471c8a9c9d2728745128a2d0f6b07f43d6c2770f591e0617e811b0f021ed411b91348f030bf41f2811b1d261e0419247b58822052c3da4c359d6e18447784b6d8ada3bf43ba8e1d18ae2db23dcc58d082e30d23dac7b91d250d6670e87b50f82075c15b83589c97392c37c516da3562c7a528d16d151929065288a40a35f179434d50bb8bea1b2210ac5cd002e0852528ca51217544868908a7714e20dfc53d51ad88d6135a8d5c1fd158946a611490a900f206b28d1c1b70372270a097c12f2345389e7138c9aa1db163487641718b1205c27f0c3f91fc1469e1c58b54a0ab41548bbcf0d199a133a146c3e3051a0c741889176a26b102c2bd814b226a07628d2c277076d468e06b81cc95a32b2c1bf8ad0a1b70f8437c46bb8c3e1aea64fc27707c61cda37dc3e70df5089620d8225082215ec64f90db06e5468671086f5233f1e8c39b83170529467632c83eb1c4246648cdc5570df1461634d86492309466613b83eb0f461cdc18890cea16b0e3485a8efca32f0dfc80c5195a2d61dfa8b4d1691c69464e0348deea3231a0484f518f883e162c8c686870e310d761c1835ca043101c810518d8b16173484486890e310c2e1858372a2a310148a8487790ee1c128c5c56d23110c36378830d07ad21de1f68876a3130e347d98efc90ef21c443b87d5a2d61f528c3d16b0f9943ce8b590f2842f0ed417d8216a30b16cc3464ee3829e3b8a8b9d1730f95460e838895ca1df107c8774d0b9a162b442058aeea3030c54149517f844a39228bec403228145ae1f6916aa2f702d4899421786e6085c15f4ee388161b4c7718c9aa2f3046408e873ca2ef1f1c43586f4a2eb17ac10951739c3a18da8b8c6930df145be0b68f318b0a3cc28b6cb1f071e26b28b5c7771c4238d418f8e30a2d30c8c71851678d4e3a627fac4091fe945963bb81c69beb01446fa47818f661e028b1c5e70d9144868908af907162caa890c381070a2c126c9d1211b25458659e8b7b0da62db28afc3dd05291ff63fe83429c131b9c70450ad8af610440ec4c878822321a31bc411215911b631b846d097945768a580430675456e72291308d0b1a1426d4d0f847a343a07ec0fd09ad45662c780fd0d171a2c26d515787fe10aa87dc46b0b0a43ea528c14f029629428aac54309d6454e22c8504a2a3389c382514f850a02ca8a6cf030de916be1fb9095027e16ba3dcc7b906b140ae82b84110af640aa8a5c33b227208428a4c5f10cd1451e275854308b2140a677c17302de00921a9c40b0af632941a981d899db33dc677823919d945162508db6a0db41b48a0514389e2159a8a0c3dd086144fe0dd8e408b5f44e42d7833aa27b036c89dc66b1ae5359e2bd84111c3a386c6b35139867617d419f5137883a0dca811c305204544d63c087730335156620787a90ab144ce32884cca263101421851238832448a897c27705251c7620c871d20b944b62c5868109b544ae7198e30a2533e9c26c51278b1a136a716c61f0dc9342e203840f167d341e2c68e2c99fb10d443a46799a0e33f41218d0a8c9f19e4327512587de1c7421f51238e3a438287ad0f521fe29ea890c2391afd44260fd9108a1d743ac5aa50ffa1fe2cf288fc61d0d1944762c587170e2a1a1c84450db8d96050c86d511b942219c44ee511987da38d288bc2191b15445634582d28f0710442bd878320ad444e6c5834b1b3144461828370a21f078c0398e22a21b15740f1510b88d6442a682cd051a1d442e2c284d4a213045c19d51078af2104464d81570f0544168828241047635a2882ccef046a33b2881d103047a08ec67b51039b0a091c67750ff871226b25fac16521fe2fd2880c2431ad143fe1ba8621045a01d40ef50fd80de34ca3efc06f0fbd409e813886aa1db050c0f1505b8b0a107c37090eca07f40fc82d4e938af63a4a87dcacd0a5543e617d833aa0b7396c82d84d89a0b341411c8d22a1ef41cc4d150f5a1ea0e441c38a76a1eb262c1c2895c9da73b4c36150f38f9a39da878c3e10ded43be3708718a1db1a0438c50eb935a0e4454650e98dd6311a873c3df07ba)))) (q (q (ReplayFast.packedGroup 6 0x2340c68845061e016c047879b0ea21e4425084a3091e14ac36a8799194e13f427d8beb055233823ccc61b238e326236ac6cb0abe158c2998c9709fa13ec427452b995e3274667861b238d145e132826304662ea45ca8b890c0214ac36a8801175a186c5cf88150a2e47642458ba48dab08cc7968e2910521e64403834b0c02098c31685a90baa174c36a8b9b1762144c27d8ba490031bcc3478691175617d615391488a5708cc13191c7173622042498ba0800b09941e783c906e2098c11986f10dde00142958e2d176914ae22586f30de20f542af86ef03e614ac6388bf718f601640c6861f0d76471c37685f518ce147c63c879118da20043a7452b80b614ac30f8cd9181a18d40c6879b0ea21e44654808d0946334c27e84fb15ed1e4624d8ffa8a57016c22586f30de21bbc0f991c70b9a173c2fa852b17da1e44376851f17f51e463c88c0c97f71bc42af86ef0ac61b942964bed8a561bc43778c0519b2328466a818d0dda00bc045851f0e9e3324400ce591d4914ae37886ef0a56336465086ed0932147c664452b8de21bbc251849b1952327428f86ec800b09941e783c906e2098c11986f10dde14ac8e3800523ae47548e08bed0dda470c2858801091e126c64b480184c647645cf400599d21bc437780050dca2ed2002c801000a2fea400c6f10dde1b9460640058692063400288010c6a32ca002c6f10dde1e643cd83450ea20014045850b005e1bb46544bfb8de21bbc8e5452b84c633a413283cf07920dc411986ef0bf214ac6388b9517ee31a463d848f17f61d347558f6908d12fee0c6848f01192f9e2338c6a8a57098c13282330a56186466c8bb5181a32ec2478635031a1e6c312c751011914ae1318ce904ca0f3c1e4837104661bbc3128be706922e24602852b0dcd2f4e0cc8193180213f45e9452b97fa123c2fc855f0ac6142c29584690fca1fac72c88311f62302c27d8bfb0baa3d425f3c5f904ca098c119855f0ac63dbc3cc879b068a1d443f591cd0a1614ac5f38cb317fa2e7c3b7818d17c2001424d84fd192d2f9e131823308d247642478c0523821dbc27e8be6a3b3098c1198ba9171212043b78b9b09fa2e12843c5d1210d475e5da8cbb090632a28eacb9518d2120c63351d398ca2fe4640881519252fb65f68ba5195e120c64e4bed97da2e6c2468c9697db11fc24c8b9e95ef2fbc1548ce6909f470c4278bf718d22f7463c834d0a2e0c7c57b484f86962fb46058bd317fa174c18f86b3109e3d2a5f6c6350f32201c5f6851719720aa45f04bed86961dbc57b86d50d7e2fb28e8d1d1090e124c64b51d19956120464c51cf890e32f28e6c6ef0dcd472e3728c7aa393187c29386eca38f1bcc37881f3089217dc2e651c58bb211428e1c5ff0c0231a28e0ccb31942120c5d451bf87e6074a8dec5eb04ca0a9c1074f798d26191c148865c9daf10f476b4d6999da091411f8d6898070104601435988060f6c17e842b06b21f2a744c6711d11380620185751d2121261f58659033d1ef62c1841703c51eee03680411ef11b0e1a483930f761b0c71485aa8d871ef43dd88491c5238022d6c5ad0d8542de13290b6a15f00b485750c1854a338a85bc2a5216d3b563068ed4a0cb0d1c3ef4e018d8616b47a74ddf9ad635fc11b8cf09bab430470b4d13880a15dc83284f09a1b01c40524d039baa340c68982351a1937566ef8241047637526efcddf046e38020b8c41702e137b61ed86591bd946ee0a5840905353b8e17e8ee2a37345cc1d55033860a0e6481951b787c219648219140a36b1a242c584d4a3670f940e351b180ea42028d5c40f185d2e9e1228ba690a300dc428425d8bce09720bac3e502e9453e07b914ea01f08fc8075011847e40423c9c0690f25139623e84e49a7301cc69c485d888221720cfc569033d3ece1ef8fb2861b06fc1864a69880a103c5344e878ae63a1c2ca51a58a42408a8b6c59105ee377289ac9a10a6e26a2898c9690a722afa88dc3eb0ded43261f481c899fb33f470b50bd87c243227d9cfb3039105860928160a17315cc2ba857114ad0cfe27d833ea12b100c62b4eaf88063aba820c55f09b540b62c2852aa04f0c140c1502380f611e280ac6230b993cc64da853d16d13bf62b98e909de3157c26a4ee58b0a4292183c013060e04b48a54e9387ee4252745c1bd204539761ef81c889e30f84898416189e2058271ac5e70bd60cf26ffc6d316a137766c98724985f15cc6174dd387c241f26e7c143053508c63108ee50461364e340858b1b26136a6cac0d10049364e35680ff099934ce2f8901482c30c1c0b04d11880610c2685c6c706792db603a8b6c876f0edc29c853d16bd34066c98d6a99ff1ab4266428387ea0a0a5bdc569124d2db62c590411a66107c38c4b6b9ad60a446ca4b3580822cd4052430b883e1b6c1854b3b826a014a14dc5750536076210ece1d07c20872545c4032179041e3778305020d19e65458b6b167608e4122867896d72a2c123823d0cf12cee67f823f1b9d2a2e5458b3b046a090433c4b3b9bfe08dc6884a8b9bba374c11d8d00822b0c1c092811494bb39647a84a519c8e42e41eb49f39c660eaa332c6652059249e1f0902721e11e9e06981d08f0315d40ed43f18b2e1df40ed43d9a032076a1d6c57508060eb21dbc9a70a6e267a0f0c0f103c10d6620681b906b1) (q (ReplayFast.packedGroup 6 0x173c376847b068e088219fc2330baa126c19f8e59105618cc805868f0bea31cc34b8c6a867f175424d8f5085cf3fbc31841a18de60f542af8ca9192e112c35d406998360cfc03481a10a2e00141c9810f091e08cc1738469005214ac2e885d319a2337423a8f828a5700a4247900b10b220c40c281990ea21e4c7fb8073179d145e280839288d3145c2e885d308d1145e1198c1b067e01a40d0839305ce123c77542e780ba471c63682e700522eec152833918f2174c41288291d563d8463d861917ce31da173cc6d03320b9c42c82a70ba60ce463c4393891e0174119839318da2f740158fab05ce11d63a885f510623fe21c9c393091e01748e382331e8e123c015851717ca2f8c2628f6d17d22fbc2e88619108e2faa1c9c19903262f92173cc6d18e606642e8885883430cfc034848f00ba08cc0d082e709f631e2173d1c70bf21cbc7d841a180d20cfc8e38c1b000a0b9c30c84fb238e17e411983c1079e06843fe8ccd054a11d428b852b03260e4c6568bb88a57123c7b54517805200ac5dc447599c23ffc5f54393891e0e4c66241a1891e471c2fc810f034211d46618cc50d72174c5e680730f2511d62478df110523ec46708695195a3ebc234cbc5098a3372173c33f00d2123c8e385f9183608cc17384fb19ce0e4e6f98fb085cf123c1198f4480d30cfc1318c1b000a2e541c984fb00d2471c131823307820f3c5d885d309fa2e143fe831f199a0bac17384691f1a2ed2234c6ef0d9618642918bad10022c1c5928d13162d0e4e13191c704662e942458f6d176a18645d688011bd50cfe8e385f90bee11241318c1b04661bcc1ea855f07921bbc1e781f3067e2e545cf81ed0d76186c1b98bb5175a0d2c4008bb707262e9423485170bea2d0c4808bab0ba2191c843882b0dae1b3423a8b368a2f471c2fc826304660bac3568ccd06722eac1878b85210e065c783882e88d32ed411986ef1762174c3598b41120a2d1431682df10562b5433986d68727098c1e083cf09fa2e1427d8bb10ffa0c7c66682eb15f50cfe60d8233072611a419f8c69196a016c2628cab177e12840148e72867f11a460d83930bee112437983d50abe07cc35d833f0a2e0bd42fa451798e6370c665805b0946216a19fc55f0bee07cc22486f307aa1aec1e083cf09fa13ec3fe8ccd054e31cc19f8dc288d308cc60d83930bee112437983d50782157c1e483cf03e6145c35d837308d213f427d87fd199a0bac1738b2316b20dfc5a04469a38e157c2fb81f308921bcc1ea86bb0ba217e42958469182d14ae8e385f919a6128c0cc8f370c4a20c228bc5d10466306c1c991c70bf20014634805b08d232ec28b8829106238a43a88f6f068e14ac65784a31fd514ae37785230dcd145e8e385f90ba211a465d8619210e32da234c8331db90e4e8e3844f0d1e17d41c98c69196a016c2e88691196e186465d8855094614ac27e84fb17c2208465c4393a38e17dc22486f307aa157c0f986bb0c360e4c67286911b850e4e8e3861b089e0d3466d8c770ba2016c42a84a30a5613f427d8beb104233821a6c6910d2a330219fcbe91042337210ac0290111081e30f86e2800b098c11986f107921bbc1e7837104ca00145cc8c6519122fe402d8601042a324c19f820718fe0d3441883930ea232043c8861f031e1bb428f8c84869b1bc43778f490d1e17d4421834d19150e4e300805b105220c47148eab0ea23d2c234814f0f21081e8e38619191e157c0f984490de60f542fb86bb1902098c5cc8265191208cc378851719220e4c10390ba8a2f174c4238c828727157c0f984490de60f542fb86bb19020ce45ef802b192a13ec642433f8936123c63f8c810c3e471a10ac263000a2e64632805b17f20994644823307820f3c796879b1c521d4441482150726128c24d8c8518fe13f419f8ccc87273d34648833917be00ac7f4421584ca00146448c6504662fe47968e29105218041318b99054e085464584a1122d08561328005191231941198bf91e5a38a441487951cb218041318b99054e0a946458bbd042a0e4c2478c810f32421c64743938ba231945fc8f2d1c5220a4365860123a618bc3cc834d8d22323a10ac0290ba24212002c2650466001428b821518e2301402d8edd031a1e6c3a8834d194200bc0458495197d0d36119826518e23b743cd8751031a0d34666830f10890d361328c7100b608cc1528bc30052021210ac005079e0f241b88215072617d436a8bf718e60d343488b408dab0e4c2fe851704663b747148829210e17d461b43938a2e08cc34782eb072618cc250849b18d63264666830f108a06345e94393905220bc4188e290f7e1d4476e8bf700b20d340c683930f220c3c6668c66842b001428b83cf07920dc4119880705d6085463b86a918f9085640a85fd00b63b7442d8e290942128c24d848f105214ac31685cf042a0c3c422818d17fd085637986f103e61b5466682150c36329a403c8150bea213c2e88c07100e31ca427c5fd0c5a20a4714884f09423b744408c76909f213c02d8854909f2fdc1a68b40902b17f434785f5102a31cc5fb8c770ba21a5c02c818d110218c441488311d561d444068791109d220624d848f109f1e6463448158d1e17d42fe805b011e38a441488071812301c79b86970936123c3cc8bfc8beb1bcc2fa480780b6023c3cd8751031a) (ReplayFast.packedGroup 6 0x3092226c44b089a14ca451c0fd08961354885858b120d21ee07e8c0710f62efc8b6892a90f703f4885809d17fa0ea41d38c070892112c5dc868f060a0df407e85bf0046007c2e4817b177e2e7c49b80f312561b8c11690091b4a36bc6db8d5b06f633a445185690fe621ec1fe8fb298cb107c38b4c0797fa16fc2db8c06985311ec07e844b089237246d28daf184a33ea5fec26f17f93096017909697071cac04ec09d0e922e0a497c413125d30361ca8e78981715cc6a24be5881e3a225eecd891b8e0aec69f4afb81b624de07e844b09b124be1ca8fda91d3104462b48bd912a23140a68922906f341411b82451c09171657d8d7c813b23a407e8449098e194449b910b0b8a0b3c495892f106e14d42b483eb013a22f22e2c68f0b8a16dc2248669098d24de48e82f717ba2f923a1c7430df120de3558836920f241c49b86d3124502560808094981303bc0bb48a7914e05d207ec44901fa131a210c0ef08412fb6725905681fb1a8c07e8b830dde2fb2603c63b17f9301620084308973035426440fd8b7e171434684b90cd603f429a844b089203cc26b84c90afe034c4958937118a22b4208856b1d0d2ffe2088e8681fb112c2c680fc97fb112c22484bc97f7100c1ef843097f30f847474beba12a387c83e4be597ca112c2248d9d17d6369a442c15711092fde2b583df1c012fbe2b483e11e152fb62c5913e97d33a342174be79b2643825c1cb831159228e5c188a297c70e5421f4b9f8896162c5cf469f8c521a7a299c5870a652f162418cf697870fbc1ce82f320ba0f0c176914a977b39140e34b89860a0e542098370914f39542cc489b881e3a1a43dc87b114e053444d4afb99f608dc6c54823a20a377a3b8c5730ff5164e74285928c73112c2248bc2897312e42df85b70ee218e2135c26b04251dc62db844b089212ec25c85bf04e218ea25cc4850896112425c891c8b3b105c80144858b3a1214225847f0922369a242c44b089216746ce84851b3516762ce844910462bec138877095f7112c6d44823889636a423d85bf0b6e18fc22487718ee2383c2408e148ee3121c23e8e108b3b2bec22584490b3a346c68f847d1a41167622584490b3a122424a8e0c8b3b112c2248e0f0906384a210c4211c450b3e5c187710b3a0b3a352c54b1d410b3e5c485c50b7e112c226857f0ace0b3c778459d9e2616745c1877110462ef4225844909721a945df459d8b3a24725dfc57f2149208e225855f188e1aa426a4771837622b22cec44b08922efc411859d0ee2309423e8bc49047112c613848108fa2fa4619459d97c62efc22688230b3a159a411c44b17ce2fa44114be3977e112c6d78be308fe2f146de4bbf977e112c2248c211b4a366c60f8485177a367a5f5c4811b652fa66db847b0b7e16dc357863897cf124423e8da897cb112c2248be51b36121c6d04be588fa124c6d54be3889611246d2847d1b5d2f762df85b70c712bee57d844b08922f7468b84851a312f76248847f1a392bee24c8afa976f2edc88c4bd38af2100c0ec4bcf83de07c439b4bc5985230ac5de8db69787028425d4bbf889236725dec59d1c812ee6225858d177122f645e85949777101421748bd8ae215d42b7844b117a2ee607884d6976f21b48534b9f8d0213525cdc6bd022e431a5c4c6ef0b0239025c1c44920ea13243288b45816a2cde86890a695f7112c224849f091a382a0a4c1490926349257bc3631f7d245e0378f909203015c250808890b7016442d48818bae18ba42dc02d031a0904045484f87d619642b486f8908b0fcc66348438bb61bca411c8231b7236c42438da88a1f143c6aa85131b59143e288850f1ab120be3148a5e9047208c6d9848b1b4d208e24e84851b551f6e23e87db1a99208625a85e91045205e5468b770c522d8a30fc61f102d20561f68e43214d14ae2c88720800314ac000480785924102400d1c51cb220ac32547fd8206412a3dfc5311c9a3a723ccc0630fe50b3e34682cf09ad1e560318fac8e5f3a8c72685ff0d2e3d22379c03508a91bb660b823d18351b960c88de08dab01747d646bb80ba00ac0c9808a8d731bcc37782cb223d19760268fe480030004013c4c9004e131a312cebd1742123c65544dd8abe1372310ccb3194211f465f45f9995e473c66445f582061332295c001172e430426645278c8e1a4432e422383da1acc1ab85b10f3a088a291d1790b61145e7bd907f19ad11d602c818d0f2111a637986f1089640521c9cf7d011500061268000867f148c37886ef0c421b8a0a3c6f10dde051a103c6f10dde38b20d0cba1093a2e920a3c61f0a3e1b8a000c2610001023e0a3873080d31bc437786e30dca142c1a38004800300041328c32800b3cbc76a400198360014131823300d206845ca8b9b0c02175419f8b9f011e00040308b83040e18b440084d31759081e4158e5904c63a8c5d0408f84c60cfc5cf860104661bc43778207105238a40478f6f176a0d1c8e4420784c60cfc5cf807b0baa18041198ef9174a14841038bb510aa18b423d88011d8a2eb2103c6f10dde081a19fc233232506860348233034201746f7848f0bfe0cfc1c98632867f123c02e8fba834301a460d8005046607cc19f8c6700b6068476e8e29105211a42508c9888d3180442d83939e6e1a3c2fa8ca28343325c37886ef19520684293861f1076))) (q (q (ReplayFast.packedGroup 6 0x51e0a3800700021bc41e083cf05d6001c0d08001079e0f0419e8b1106aa304a0a3c1a106f209ec003800105ce31546428c9d091611a43a7882b0b6e20ec600885b028e2e922dbc00118aa321412185d72116334a234c00118aa00ec234448b8002315401d8c850486175c6578f01105611a672c8ea319790b9e0d0827b000e0b9c43d8c211836309c12185d71e022e74415434d8d2a0522173c87b06f207d423481a104f6001c6238147091616dc34786b91842090c01d8e510b9e0d342f68ce10bf60b9a1a6c34d187116de5b286ad098d122e2e78c7f173200ec122848b0be61aa42db45f38076122c2e786b90b6f323c2fd8f7089171a3c35c8c8f0bf61a443df8c8b0bda32420d0c27b06f2122c0d086270bf1122e245849d195606860a381a08ac739ac74f437984f60de40d0827b0c4e001c000837904ea13863768a8286f3311c1bc86ad0be90dee1bf915686f3311c2af86ef10190d561aa8c1a84f730cc6238fcf1866311c35786ef04f50d5618e8c3a863f00041aa8c4f18be0c7c5ed43559d760c741918bde84bf01bc12f8f9285d714042f9833b0d9109f677a8ec9042909ee1798722840f095c7ca414784ae357c403403f80b642ba004c6191871001e62380010dde002400385d70ba23f0462c4007828e311c4458007001213841bd8c1700b60d1c000827b007e20ac41488311cc63aac3a8843d040e09f4630420780b6000437782070dce142c76a8c5304fb00b41028379011500fe30086ef007e18ba13dc0091116001c0a384e1182e1824175827d0012222c60b860103da398c13d86d685d7001c48d427d9116001c004814709c2158c1bd427b988e222c2db80070012051c270837b182e0d441aa837d0dde1884542843d16960f8421687cb0f9a388413d8ab905aa0bac5728b6704fa19b45c087c084f709ec32a919b0f81188630080010c6220a44188e290ea22e8c339827d198631745c0802d040a202448083e3201d158e37786cf16d11386000823f048a312a1bdc1470012001c623888b0b6e0004377837b18ba31dc21e860100b63dbc714872310521a3c440437b828e00240038c4700021bbc2fd84e100b63dbc1bd8e291ae220a421e86951f5e1c8c3568c5889c3222c60b437b8bf63dbc71488290dde220401fc68f007d051e0a38009000e311c44585b717422e545d6869500022e4411c8601110220b43fb8ba1087a1bac2c884e0828f311c2db855f0202136a004c83d1865001e41e8c33111620f4623843d000e31ac442887f0942124c0a38b9518ce13ec0044007988e10f42db80010dde18040038d711986175c11c87230d1e1ab43168cc1105620a47318e2904062f040818ba11dee03fc5e64007890e311c41e888b087a16dc00083d30abe0f242b186eb06f6001c0a38625196e3144136810104720b4c5e582bb14d9001e623843d0dd60dec24984a1090e001c6548bb5197613ec451437b8abe167a003cc470dde10f439186ad0942001c27d84c6800f311c41e888b0dde10f439186ad0b6e0df444a8009000e2ec2004c3c9079e09b40d588a3074e0dec31040078d6618040f680010dde2eb45c88b7f175608e43239087105620a473186d71c52001c004893512262024102821f0dfe0f842168317193e1f32451c00107820f3c136807103563e4476745b7887a1aa42db48958002175c2e98c5e8343068425084a31979222e623888b0d521ae2310d1d10c41222e12a88071de118963128cbf175212246594807900e3e9a442cc7118d2121c635487f98d61274636487b8002304a41ecc4704de3f3a1bdcfbd06f520362cf87208c730d2c57e46099056402a089c11102260ee421945c983761bbc06985c920c514760de8ee10a3a078a302c38d17d517262c583bf877e13221dec3cb077a0cea2dfc0a91eb116de3778722852f07f414b45a9802e031c6ca42cf802e033476340c3802e300c01280c3028102764af8a73071a29f2011c02f21320222009c0131e3d005e0118bb9118a248c2d482cf1256027400b891d0a6e2bec1d6856b18c622b22d4c0170a9e18e22c9c3db20a114ce202914089cb03bc8384485880a15cc2b48bf8889b15ac63a8e8d003d027604e8914889720f4408444987b60e34217422d89be164c6a241798b12108207ec7231e25005e00b891d002e0b3c2428551004703f4772401f87be2eea00bc01701fa112c08084d8802f0b3c43d8023173e007c6cc80171851007e5cf8b82802f16fc2db801f002e08cc31d91031e1e08b416c82108047008c04e82cf125621ec23d85bf0b921b8c226850b0b52027407e844b089237246d28daf19f61814017805d211e1fb43a9808701120e4448a4023889611243048da51b5e33ec272887b059e11ec0bc802308f6112c224853309791396017805d0d1e13946db460990f60b3c23d81790046027449585a9a2da1ca2226c09d089611246c68d8f19e23664017805d0e521a3c2728d9080470d1c07e844b0046007c22486fd213e107c38c858702f63f6c226887f1b1a363c6788d53101a18243f285a914b921fe04e8895122a0e3447b444d8046007c0bd88bd1ab105e604e82cf10f603f4011801f1146373467c8d97120e1ca484f81791ab211340c6888b110a21fa483c44b08921abc25e4533813a03f42df85b708961124394863b1b9236946d78cfb0466) (ReplayFast.packedGroup 6 0x362c62185c70b7204046a0835105d209b43348bb111b237121a8c8cd1192232c15b835107c23ad473b474383e635f42eb805b005a451484680888dc7171c2e081f51b16202c6c3435787561f2c70e893703ae15d41ab88fc8cf7100c8cb8ff48a470f7c6ea4479880a3bf2159c46b0e85068e338893282cf0ee40fb81f302ce0354159417f803e24420b3c2ad0a46171c2e0880b07920f1c2dc84d9020a09ec3c84021834606ac29640159f32170400e8021020a136400a817f014211e200ac015003a059c23580a48a470ba421b83fd0772040407f85228b63007c393452383ee07cc159874901b603c44548651214e15b442f8e1d0a4617040fa81f3108e242c46684c91d423f645bf4523908e1e0445943238646249a217c6c10d7e16c21b9c385085d0dc629b8700803f3c5400f433d93e638e20f4c56d07be10c419e8926803f0dcc00f88a903d21c6c2e085cb1e22419c87041e983d219ec20183ff118240bc48141e986fa247c496852311ce07a447a916b06fe1dfc481902f06e223040a18bd28a4715b48db84030802148c46041e987ea07a21b9c8911152007c1b98ba1176a15b449686e311ce0fd485a88f48dc715b48db84010a47407c4774373803a00840bd889106e60df41c3837112050dce44883df123e2fac460433d8d7a1f3441d834083d307e40f9833d17360cea00fc8a907be17040f485cb0dc62ee4499840510f2247c2bb83730a462244406801f102a2eac3e585d91c361c143fd86470da21b3484d45238aee15b443c840507be07a481788c120fa245440a8bab107a3ecc3e5814302aa176470e8e1b170a076c652905711ea02a436886cd0c8e148a1b9c1f503f20df41bb837302862e041dc841d1776230447a919503b12eee0fc81f31df52ee6499891f12061b4c6894bb58e362fc25d8d1131b992e160fa81f903e60e6488883b91df523665c288d8975b15a48784baba25610ba5d0c1bd17412ea659a87cc974b15cc3824ba384ee19c42ac4ba18dde10947234b9f84ee3aca5ccc4f30acd2e5638286930b2d2e461198b8d8b8216e431d4b858cb223fa5c1c4931ee1238e32c88e2970307d400e802103f205ec89b817e96ff35a46768d85046e35d257dcd7d1b320c6c57d4b438eee38848b591691ad52cd63bb8e210ca92bee18e90c695a71cdc7f84a8b87ca46221b8c5c103ea172c0fc837106ee107c3714a7386363a7c0cb8e7494bb1f2c2a98f6294a307340e883c1077d24de54583aa86bb0bf41ae492b89ba1c4a491c6830e3124762c291ac922b40640ec4907880a10045a1915915a523de0a68539053523160788f98917b19ac26c48ad848a3702451c5390b292256072801690ab0fcc0e888550865222e2c688859c46443c245487f8dba1b641aa487b8a721c0242ac7bd0dda37ea37dd19f0df5211e1f0904308612116235902c907b0f7c5de801e9077045c3bb9118905b38742cd480d880a0f6c8c546898eee388488c8e3f0ded1a1e344868706a9201e24a827c86cb0d9485447f7805a08dc02d8e2b1edd1e4633482ad09911d0e5668f168e5f17fc2ea84810c551bfe2ea805b047e40343c846ed815a011c00b46eb89323faa36bce230772074236acce31a66132a267c34119c6133a0d2c61103491926324861b06a91b3e1f08d108d93446462d8bd08c4b15ec31246b98eea217c32a467b8ada3ecc8bd88148cdb117406b84c88cab2f4431cd17b214d18962088e1d1c3618dc38280db0cd63a6a0b4c15f02d216a2310c58b0d0e136a304c61d05962bdc1154017802e38922fcc017108905c600b81708507005c14145f3802e434a2e7c01714a1173600b8b348253005c09445b7802e33ba2d6c0171f8d158e00b918c8a3f005c8c744ff802e19ea273c0172239138600b8fa881f3005c07c43d1802e0f4226ec0172111122e00b8cc6826f005c09b4469802e41e2095c0170255033e00b80ce8873005c69c4375802e3b7a1aac0170b99009600b8024867f12546a642eb8c02016c2eb8241005a0bac7b7833f01160e0c6b7900a867f175c78d42eb8c02175c1208e6885cf016c808803e85b7121c273879484f701c42548e7108f109d62e985ad1f6109ae0268df683bb01e40ee836d1ccd051e126843880d3010c13540099fe6218a003c00905b6051c13d800700020f041e483cf182e304c60d82e7185612842498b8d184213ec71b833d06aa0dcc31c8c4080130b6c0a3827b0c4e001c000833f05d609d437680011856305c6098c1b178e175c0308855188238dc6138847001201a219fc00704f60b6c37686270002040413a8a82863f15a42b9874285d7001c13d84e105b7311c003814705b60bac6af810109b90bae003837505d6311c13d814705b611a4000831f0c4e13fc19f8f0f091513fe00083cf07820cec0d68bf312f62e340c38bd8891700042458c8118a632e465d8be10ac63d32245c89500023c0441588291cc63aac36a8b9117323a7c5c2446980020f3c1e0833b05b6189c37886c909f611a21bac14706f20dd2234c5ed1e1e00046138c13171a30846158c37005a1cba1bcc06f04ae3e4a1bacc47000e09ec0a384fd09fe0b6c31380011e1e309c6098c2106aa39fa175cc47000e09ec0a382db05cf309c2438c2a85b70f3c66b851f0792188c8d283751cb6145c37782db05be1c8a0d0c2cb1cb5)) (q (ReplayFast.packedGroup 6 0x36ec0108cf9048e18ac6d684a31a8e30fc0a38d890c0234ec3a888311e6e18cc6e1868f054e36d434a8eed1b8d18ae6a38dbb004233e40398dbf094601743158d97048e1aee76d86ba8c5701cc6df85ff1a8e36ec0108cf9032a128c0158c3f0c5635ec0288ea91b96174c42c8de5047e35646c4807909cd18ae0ca8ba6804336ec4378d7b004236b40398dbf0bfe24dc2eb8a5d0fd620c4318862b047236246af8b879b8e2e1634a8db494bb01cc6df81011b6a0f4469f40219b7621bc6bd893700e636fc6a380210466095c1368d891af2365a010cdbb10de35ec0398dbf008a24dc25480211b2e090c541402180e204040528a83047236246af90e519ae1934010493780e636fc498c49d1b6921be5e485f704c6379c26641599db23622042c4a11b6901fe7388cd680e701cc2f48c3f188201fc258808519f22e4c7e640859a8e01cc03f8db51a7e02140ac8f5b1fb116967cd8dc682b317a47e840858056015c119826f04ca09646cb8d7b1b1224dc18d80850e9e05647318d59040a3c842d28b831b5901fe039807f19f212d66208c3f172617a425a8fcc80ff36ec0398d3f1a8e020402b802b032a01fc437823304de09946cb8d7b063636d424f80870e9e398c10285dd11eb1314082486f9a7e36d424f81af1b5a215c3578dcc835f015c043874d1d563b647cd8d891e82371a03fcd471b76065401580731a7e015c03f8d5900f601e46d68d89091a3d5a03fcd471b76065401580731a7e015c0408143035e01fc119826f04b2365c6c48159010901fe0408dbb040635ec3b78d8900fe08dc253893112b51dbe69f805700fa36b4287848d1f01080e007886e80e7351c101807300d601dc03a8d5919f236b46c48187005629746bd8b851b7623d4246876f1d7e3b525c2c2650962245e7e78dcc8407080c6bd805104ca21be81a90b709991dbe02d80868a4b129c5c342039a8e080c73d8d888407040467c8237170a36b4253886f09a6142c6e38db50c0e03fc69582031b863f741378d970a4a1dbc24f89171ab12e1601b8db50c1a040467c8237170712247614a5d820233e411b802d00e601dc6ac8dad192a36ec27e84fb1a8e372c0c38a51821235824f9cdf11b5914960808cf9005a08dc02d893701161d347558e29187e31042858ed51b5a134c2688dc70c0e3d3c6ac85250acd24de0cc81931b7613f46a342e785ce03fc69542e781b630f40808cf900b612847ef82e69267134c69f44c5898a370a498c49f1b6924b624a8db49247368c23ec47d1b69247e2438db4922f14846dd48358bf61a5411984931e9220ac72c85d5170635340178d7b04c633e233bc24719f1149e6cb82431af62f246e1847b1abe371c12b890b19c619dc145882b106a149a485c90b1b452446037804309cd242e23d8db5121636243008239047a35ec6cb8bc904ce370c4008dca921717546af8dc70d2a17ec0a48903820634aa47fc2431af523f63768d4691eb01cc03b850e91e713b42b348ef8376239e2c38e6c893300bc24c8fa08f17010c7ca42038bba080c3c58f7891b30fac4f986f89197100c8a08a5d236d230629c8e86917f204443d48b382ea395443d4877880a15cc43b48af8b6e079a44ac3df1d1d062e1ef87cb0f9a38743bb859b0316071a448c2471ff918161ed8604828f00040a3426b800209aa23ac24708e9149e2e8852690f30e0c771483b80023d4a3cac42312451e462098c0c84bf12dc12f425b84b6245a1e8c4870f290f161e283d08f03000479140698bd601a23a1c66120f50ebe1f1919e851b0a441464217875e085a387c3e522d11c36200906c8ac7107c2b1470b80023e9231ec3eb219d139e0008fb887a7107c27343d187a60f422e5ce71014607040df84770b52009420ac46109910d5e2c2868486a33cf444a8dd0869f2fa42ca4283a17a1f320fcc1f51b1607cc6be82bb1a820bc417a810101fe33ec6968db7046e016c7ef88c71b820a443558dc483d307d46c581f31afa07a41a582bb1a82040407f8cfb1a5a36dc11b805b1fbe201c6568dc11b4a3d546d741e99892068c45f83510b161c5c0fb8c47188a07e41eb81f51b1607cc6be8c4308020f8421482b50b8216e42e58e770f961f3470e8e2106ae350415b87c10c7a16848788925062e166c479834f050607a447f839705f10d460d181f51b160ad42e385c10d1a24c46e482bb22e639da0d1ce770f9a38843478401056a171c2e081a306a23724346858b188a18f420a8db68c7b15b445480d314a1105634785c10b7246dc86d86971b8218ec17488e686af07d46c580db09a6076c6db8daf020215d4271848919f50d4673b87cd1c421f2c70e81f51b16100415d81db0aa6436c3498db683471a3c15a85c70b820d4434681a31b9107a60f983f703d222a2166c715059a1c421a8c1cb11810d2e1668dc9086e05fc1dc87a682ff05fc39542cd86960b3438587228697171c2e0841908290b362e385c10b7207d43a18dc1059a1a3420c841f0e1a0d2c33482f91b8a09bc5d888d88697171c2e082cd0d1a1c34387841f084a10643a18dc107fa07cc6be81f51b1617042dc834b046608dc31e8cfb095e040426b434b9b9a07d46c58c4305d2168446688cb115e0d441a583568e8707cc6be81f51b1608e41fe85c70b820b343468419083e1c346e687810e8633ea3c0cdcd03ea) (ReplayFast.packedGroup 6 0x8ec361830f199a1d240a04147804202146df84fd1b7630fc62081471b5a129c27c824f1ab2063c7ce81ae849f18547389022835f34fc6da8021009e02146df8c41028e36b45c78d8900b608dc2808dcb005a13f46dd849f1d9a022c6e3874f0d4e398c42b8fe304de365a0a3c02d004202146df84fd1b7612340a38237048236246cb8e7b1d0234fc6ac818f0ede06ba0a3c02109fa36ec246805d08c600b40a38d590a1e063c1c94147828e362401080851b7e13f46dd848d005a3a0403c8d97033239ec0d78d3e828f36d4065c02d0c1a2e0a042c0851b12032c6d6802b08f6008422d8db504aa35ec0a3824f00ea01e46cb8d3f1ab20f4475f90b284ab02146c480cb1b5a17fc122802d17050216015845b04aa008404282611af502166da80850ea220c411f8601005611ec040888105ce1a5c47a4085805611ec042803f1af5021612a808500410986130865c84ab08fc300802b08f600846cb82eb1af6098c12a8d2b054a0ce46e58fb110523aac23d8ed9011a36b40cc84a51b75098e300802b08f600843a888311f62023a12ac05b08f60852065c07d0195093e127865c828f00840278c3f028e091c1228d9709ce35ea0a3c0cb1b5a00ac23d81471b8e37e41268d7b005a3d0a0a3c0cb1b5a01746da8467195a17442628d2a819700ac23d8c3f094a36ec6da80cb1b8e17ec34a81471af60914016888110621d444808d3f05923e9c12a8feb1b2d032e06581a1846637e2065c0cb0c66365a065c02b094a36ec0108c3f0332051c1658d7b1cb600b41a39013011f14046e540738d2e36d2015c08f1af601cc01085011b9600ac0d08cf9005a3f8c731882b0f1a212c18e84fd04ea128c6dd408f834233e404781f5004214046e580730056174c0278c3f188213f403f8dbb1b5a128c0cc85ff1bc221644cf8d590052049c09c80791a5600940658ccc8343023c010804f00de06846bd85f704a2084c09c80a4834306846dd8073005600842808dcb063a098c3c68e63109620ac498827484c700842808dcb1fc600cc48142219abe371a0d0c08f06f20082047c02109fa36ec4988073004214046c486011b9600ac7d88a83105620c47318751011e33e413181031af634ac0198fe2811f3fac6dd40738042365c0398d7b010b098401b40739b2e01cc04282551b1102166cb808500e600ac01085011b96174c61e860104da33e4016805b011e36ec8058221105620a44188e631c521d444048205043e022c18b8321080e09dc0c78d3c811f13f4010408580e609b449b407380e633e4042802b150501ce0f5802b0042013c12d8f2b1f22069c6c48d5900aa01ac0388d3f1b5a110c0818db51a56121c1e880a90066256c3f2808f100500ae01082330056365c01b8d7b048a08e467c825b1b1100de2fb865c805708cc010804f048e090c11e8cf91af636243c585f70272084a010c0731b7e00840158d9709e600dc1198247048608f467c8d7b1b12011427d878b0bee084410982a305b240cc8544037806e36b40d08d5900ce14a40158d9700e636fc6a38b9b1b9622441548cf91b12357c6e384671b6913ce01b8dad0056365c01080731b7e351c23d84b319f2091c02e86ba834300ac6cb80731b7e14a427988ff034114a601080731b7e174c3c341a180421e1c0158d9700e636fc6a384f31af63a7c731882b006e36b40d0891f1f6113ce01b8dad0056365c01080731b7e351c4488cf904c63ef201bc1a10056365c01080731b7e351c61f8c41094a00dc6bd81471b1213ec279823d1b96174c1548d59234a186c7ce8dc717ba34fc0308db5043e1a544194037804212940d0802b1b2e01cc6df8d47006e175c74f82431cc620ac2948cf909f6372c31685a51ab20aa40c48d892026188c12b90648b4b469430d8b868a5300ac6cb80731b7e14a46c48a5d05d514a60158d971a8e01cc6df8e9f0f1e1d440108e3b1ab2021442d41a18056365c01080731b7e351c61f85ff0c0217ec6d68d891b8e12940a38e3b19ae357c1658d7b1ab2142c67c8e5b1d3e01640c38109068e14a2015c0731b7e00ac028c5ff10de36b2015c02100e636fc6a38c3f188206846c482550ed633e4315802b1af601442fb8e4f028e139c1088dad00ea01e414e848f1a7e356430481870b4918ae0d08d8904aa00843b58cf900e636fc122862a8f0f13ec6e5476b808a12cc0d58f948c5718ac5cd8dca8c5706846c48255004201cc6df8d4710a21e1c3b5884d14e633e4022862a94e711ec12a848f1b5a3ed47bd8cd71ece3562426cd4710a2398c41580731aba36fa0d0c1a11af601cc6df823914e6175c6a38b9b1b9621344284b9b89f60082539c02100e636fc52e8cf9008a09b43154a5d80e602146df4937810a33e2315c47b035602940388db5090e36b20d0c05104c240d42fb8381042100860398dbf1a8e30fc6dd802119f2128c3158dad0342365c43789371af6014475481471b9636242e9823f1f4524de0398dbf0c5636b40d08d9710de36ec0108cf90946351c2eb8245126e3e8c6c4493780e636fc0108cf9048a175c3158dad0342365c4378d471b76128c0158fb500fa09546ac8df900b2371c7778db490df18042fd8d891b8e01f4319c2551bf106863158dad00e636fc6dd802119f2128c6a382470c6635ec1758d7714e636242fd83470342371a319c0731b7e))))) (q (q (q (ReplayFast.packedGroup 6 0x87c7b786b5040a0ae464f87b706b9013600d8d890042365c0238fe71af6371c01c8dc30c8e00146d185db0c0e07b4220804d0d62206c3ec833f1b6901361999162808f006c6c48029000a368c01c8dc30bb6351c431805b005e06543f08753010d00e601485350042365c00d8d89000a00e411b8d7b1fce46f41988508807300a40108d970036362402d80051b4600e46bd8fe71a8e00242ef8dcb066246f201ccdc70036362402d80051b4600bc13e8ecd1a5603fc69f40298042365c00d8d89000a368c6dd80291af609bc6da80391b8e011c7e887db1b59011e00d8d890c0e08dc0028da30bc600bc0f684410bca179c6e18dcb067e191c3ec87e110361cfc35f8204807336ec0108d97003636240148d7b1b6a09bc0028da30d4e190419f84ab13e61f62014c0211b2e36ec2f582691fa236b40108d9704d2006c6c4805b000a368c85b8d2b1b6a1fcc34786411b9a10f475840218036362402d80051b4600bc11d802100521e6c3a887eb1f06022c6dd818d1ab23c8401b40298036362411d805b000a368c01780290fb21f843a98f83011636ec0c68d591e4227ca014c01b1b1208ec0028da3005e00a46ac85ab08a900a60028da3007236b40148d7b1e4236ec7528dcb008e1e5c6a3404784ca400201cc01b1b1208ec02d80051b4600bc760801b02b100a601080290e9e00ae72c802a806f3b646d6402b800a35346d140298036362402d80051b46008411d802f01110086002892d1b45006e12c801b1a8e00146d1802119f236d424a8029007239ec69f8057010e1fa43a74029804233e400d8d470326061c6cb8e811ab100860028da30036351c01c8c3f0f0201bc6bd9081056a040c6958e7b1a7e02a46da8d5f1b8e008405e82911b860ac423d84af0b7e36b2010c5e30eb61d6441c87dd1ef23bd46e1847b0561006e30b81f5000a30fc620801b0a16008467c825f00de1f7c0208fcb1b76420420d850f021e067472b836b004a10e471182850aba0f5c0598337018500866da80051b4600bc24a802b1ab201640108d7b1fce40046cb8dcb031a177c0438baf0e9d00860158d59000a368c6da84950102185c61f8c41006e365c73d802104560d8c1af84971b8600a46e38dcd1f0e3b5a01bc0051b461254031885a805736d430b81f5187e043c74080792186365c13582b5006e35ec0268dad1e4236ec0cc802b000a368c24a802f00ae201c0458d2b0e9a011c3af8f8f0049013661f807904d635ec7408d970c2e430c01b80051b4636d424a802f00ba02245ce874e803700146d1801b1fce35ec6da804d21023e9c02a806f1b5a33e42418465009e1f92026c0051b46006c7f38d7b00763a046ac804d19f2096c0d3847b095e36b403384650fca39642988dcb04ba0ccc17183a8809b006c7f38d7b1b6a00860028da3092a0b2c6e3802100533534349832c8037185c0028da31b2e006c67c80291cf634fc6da8495009a00dc17282b105962a046e186931b8d01360028da3092a015c0178fa7218601346d64029803633e46cb8c3f005236b4255807d1f4e36ec13580371af600146d18cf91b6a1bac031c74f009f396419f402988f600146d1801b19f200bc6cb861700ba00a4861804d9ab206347c040299b2e006c67c803708f600a201bcc3f188209046bd804d1dce45d4163832904fd00a667c805d000a368c0178f7d0111006e0fa806f0082420415a801b0f76043c23d84af004a039c6d680a71a7e018c7b98464803701bc84086170fbe30fc3c08d7b1ab23cec00d847b095e36b40338028805739ec69f4029800a368c2328b9d0fc9008624b8dc28037010403786170fbe420461f87811af6097c6dd80051b46029416c801b1b5a45bc7e5401b88c611fc2978a7f161a07f455a4005800a36fc00d8cf9020212d2002c0291b5a006c67c8021005611ec01b8d7b010a1f9c3b1808f1a7e018c0a3806d033a040c69580a901c2075472b8e670a160d1c0278d8904720012027c0291b5a17fc015847b011e34fc00d8cf9009e051c6da80371af6040c69580a921220ad403185d71abe0d940a04147803633e4014808f028e37a46c441478052006c67c802b096636ec2878d59010a1fac41887ed0f3a013c01b8d7b08f636b401082390c6a00144128d97068e372c0d38333074905066e3852708cd023e00d810119f1021600d8cf91b6a00a46d683d1020234fa027c0371af6006c67c8db5005236b402788291d560f4469f82e704ae3622027c233006e35ec2eb802b08f600a47808dac806f0084047802b08f600a46d685ff003633e42598dbb006e356469b87eb106236d4412864b04662e5c6e140378bee006c67c802b08f600a46d685ff0042013c61f8c41021e01b40ce8e6f014e00dc6c482510422084c19a837506520f5c1b681dd215234fc15a9090806f006c67c802b0042043c0ce85011b96174c036847b005236b43c98233047a00dc6cb4029803633e461f8c41172612a40158dbe803730fc62080851b7e006c6ac80291b5a01ec2924029828e35ec0428dbf187e0084027801b1ab220ec6c4860d1fce365c11d90b71a5636d40148b82803700840428dbf09fa36ec0a38d7b1fce365c61f801b1b5a20fc6c4826b04a6080a00dc021010a36fc27e81471af63f9c0408143036636ec6cb8199009e30fc6208525171e140400d8d891b96) (q (ReplayFast.packedGroup 6 0x14635685f500a10156200840311610146357804f03ea07cc5bf401586c23124027804705ea07cc0208103002a19ac35486a70dc635f411c8dc0809f0bd4469404785ea011c469404d83ea07cc35686ab009320dc6828dd7047e37f2023c101008307d40f985c50d5e2dfa01dc1f503ee108c88a40398dde00de0dd83f91c8d00d670e86b88037386c70e857b00360762015c3f5020d007e00f872a805315a442340219c3a386c856801ba08e329200ccce3103d0046084805f0e59002602f80a90e6900160048dbf000a368c00884931b6900460028da3001236fc00c8cf9005e00a40158d970012001400c8021097a36d46d18cf9005e00446df890108ea34fc6ac803500b6362431182c92186006c41a8dc6806b00240108005003212f42608cf90056365c6d18dbf08ea3564290802f002236d44808d3f011608540c281931a562e0447e402b8012001400c8da319f200bc6df8fb7001200140158da30022358c6df401b80ae24ca00cc011000a368c0048dbf0baa00646e18db50d2e006c694862e803700246df86010bf608846c44019979235ec00c8dc71abe362400d80091b7e18040028da30076004401080351b961efc6dd84ad006d00d635180051b4600442f6869b05161cea00cc0051b462f246bd803b002200246df85d50bf63dc40048b851b7d004600c8dc3002200e467c4011806a362411980091b7e30fc6208247048a365c0088d7a807300840048dbf000a242a01ac0091b7e08fc11c803919f100660108005001236fc00c8d89047e00d200cc021000a00246df80191af6091401ac90b19f100660108035046600146d180091b7e175461f80191bf2371c2fd869109ce01246958d25108500d60048dbf1b2e149c33b4019846600246df80051b4630fc6208019001e01d4037807d1a7e33e46d682471b2e393c01a82a5053a34ac304804f108500d6727820d04220c9c2d985b5058608ac1448af68043008467c8035008236d2008c5f1054e40d41078011001e0cac193822f058616ec1448af7045101060048dbf048a35ec11f8d890466010434a86971b8e370c0d0800f206901060208dad001236fc0028da3005e1cbc4158e591d4501060048dbf048e365c01582451af608fc6c48233000a368c2ea8c3f188201f47b281a1055e371c1a68d2a806b00146d180091b7e175401a80411b5a011c4378630808f00146d1802119f200bc0048fb71b7d01060028da3004233e40048bb31b7d00d60108cf9001236fc0028da3008200d45d98dac808300146d1802119f200bc0048dbf005300a43a740359b6a365c0028da3004233e401780091b7e175448084751a7e35642698dc70bf61a543188149105634ac72c80351b76218c7c18d471b1207d43764035804233e40048dbf000a368c29091a519ae17046c486ed0dfe064c6a3402b801201446df4021805636b40108d89001236fc0028da31abe040c0808dc71a5634fc6da86950f3100ae0108d8919ae142c31190e500de07d40028da3001236fc2ea825702063f0c7bd8fa71a7e0d1c8a7802b1b7600d46a387d70fc21cfc02080431af63a7c6cb8fc51ab2017c42e404180de07d4103802502da0c2482f403580821eec01281110a5900ae08182571f4e453c16382b51ef60d1c3118fc31a7e335c285806f03ea00246df83790a42351c6ac810900be00ac6cb851703120c240ad80250eda010c7318e9f1af500ae0818d2b015200146d18035088230fc4888d7b03d61cd2010c0091b7e00146d18601004235ec015823d1b2e099c5e48dcb1b8620046da402b8056370c0108039979235ea015c0091b7e18040028da30baa00ac317882b1cb2210c481402b801201cc6df4021801236fc11c802b10560082014ce5908ad00860028d4f1b45006e0028da3001236fc11c8d508013006c6c480391af600840048cf9000a368c6a687d91d5600a42578036805300a448b4039804200a40048cf9000a368c2f580431e6a36b401c8dbb096e011c6a3804d0356099c052863f1b9601ac3088e611a7e013e04d8dc6809b002467c80391b763d7c6ac84b70042006c6c48d9706ee0d245994047801233e401c8dbb1ebe356425b8cdf004200a400d8d891fce06a46cb83770692262453a839105da2ca201cc00919f200a479a8dad19be07cc010801b1b1200146d18535009a351c7f390010072372c285852f0bbe3b54036810f0fca033c72c8046809b002467c80291e6a36b4010801b1b1200146d188b71db1011e3798d2a8073365c00d8d89001233e40148f351b5a183466f806907ea008462086e51ab22ce472b8fc91d15008601480051b4600846dd84911b6900a6004827119f1008623d80211af617ac0148f331b5900a60028922804300a46cb847b000a368c01080051b4600ec00d8d89046a002467c80710c2a3c847c98f251ab2351c6e5818914a100a623d800919f20014139864102061aac265402188fa36b2004c0051b4624b40108d97003636240028da3005200e40238d47001235ec2f5826912ad002602d85e3046e0022023c039005200846cb801b1b123f9c6bd804704de179c4ab4047800a368c6e58ea50fc21d4c01f40399b8e00e46e18647000a368c2ed801b1b12181c01480211b2e016c01781ed088230f40238fe71af608dc0268dcb1d4a126439d87d90fc2063c714881b0e7e) (ReplayFast.packedGroup 6 0x11140dc9025015901ce72981cd0266221a00ac073002a221a039c0c901ae14d40398d65039e04cc48483b9221a454a02ed06301a604bc091805c815b10440d7408b8ae615a40d1407780ee06ec0e783c11ce101de02588930a7a1bf4067900912363c64461858920e603e4482872512260e8c1c38d98802f03d400b404b80ee22ac0fb813d124215a42b98447088a07a404585a7015a012c46140ad8882307427e8c2c81171214489404b8b121104221859d082e46fc05681e30116012c6cf85211b3507de03b88ab1242084449a41f58e2a1c64340872a83d3111c22281b90aea169a0a0ce71028e07040df8c1f01da05020e8c0f3028d044e33580f31ae501de03b88aa80bb07441dc805d03be058c089807280ef01dc09e857103ea06e40f441f59aca04f42b8856903ea22d41f081f683eb06ec0e7812f20d20ee41e080c900e6078c0ef855d03e907de2b48447088a169c1d98e8e83d3111422385690b4d01de03b889281d7023c20e81df02de030c089819e811f03ac837407783d2053403b8899029e228420e90ec80ef07a40a7814d027a15c403b81f70882111c222856907c2169c0478c1d185a062427e8bd483ef050c45a88fb083a35b20fac447088611142d38f9d184506ce0d98566811f111c222834f0766169a03bc3f30866053446181431bb6023c03b84410886366c27e8da883d304f422184470ae214643a28813034106ce277805c82ff05fc6e841a18ad216520cfc04d039905fe07581e8802b0fcc20b801481f30fcc20b80f8827b24a4067c13d1226033c7c48934819f3c544908213036606840bf80cf0d4a359448d81f51186067c44941b382fe22aa0d0c17f0366084a067cf150aee15ec45280cf117505fe8188213036e3c54352891b1242224c0fb85770342230c3de81430ada05fa10ac6250d71084e09e891282ff111c221817e84231bbc47741e981ca0134831416b9ce213ac0e081bf033a05ac23b9036833b014401284610a0905062308024827b07a449a85810b3e07a449a8447088a04f445581b70ada05042a389210396230c2bc81f8828307a449a86a5123615040ce81cb118504f60f489350d4a246c83187a70772318c2a0813d033a0504461420781a6418c102c4fd099107a6750854d1d421a9448d8541124206740f488c306c224120cec921112607dc0ce41af835e080e2898ca483f31f1435c41f7924207d629d889283d31bf41a381e883e71b9c002419d8af20674399909483d31b9c369800483bb405c3288b451d2d05fe0bf87f90a3106a60d486f88367033c45541af8372111c222855b0f0a07620d4c651202d069e05081048347111c222855b0e9613c20d0c579033f06743ff878511d106762238443029a14620ccc3ef1da1064e35e911a831f101413b83dd15a5061e7038d23047638120bfc445088e1eba0b8c3ed033d05b634e884120ad05a60b48383070e2c220b4c98306fe2652089c0c30fc602ca00bc58d00ba044c1e483c103c6005c21941138376044c2b341678fa61f243e58e1b080a15cc2b48b950051056e2bf84d482b33b4c1024015802a222a0a4c015115d051e00a85ca828300541a84137802a1bb2095c015125504a600a816882230054324410f802a1a1a083c01510fd03e600a8884819f005442a40c3802a0b3a053c0150b51026e00a861e802f005400b408f802a17e2045c01502e1022600a85cc810b00540944075802a16da039c0150b5901be00a856280d7005428f4069802a13fa033c01507a5018e00a84e080bb005407c405b802a137202cc0150915014600a8136809f0054234404d802a04aa01fc01506a9009600a802480731abc8b34037884e173a016c3690741007e1ed867a803b0f1c2b08716802b007c789804f006e00542e385b903ea07cc01c82e905ba19a402a8d8b1afa36dc6e2804d00b21a5c26f8dc104de09c46cc8cfb003a00fc07f874f10a634b200ec1f31afa00b42dc85c70cd237142ee8db703ea362c6238c450b8200746a0806100a237241a5868d1c8e162c16683fb09ae0c3c73e8dbd03321e2202cc90d03d223b2028c693057623b201cc01f009e00dc00a8039119900ee069858d01e21b5a01cc8d10b8e16e40d188c905b2231c3348fd4803f00dc00a804f003e059c16c82e9119a232420083810ca200ec01c87228077233444e856d108d007e0278037002a171c2dc866900aa007c16e80f3007616c4466401f809e005400f80511219007e02785b90b8e00543348055003d014602785b90b8e005433480551152237432c8051214d015606984cc80a321ac3a5804f00a2237473b88d480a316e42e380150cd2013c1f584cd10d61d2c43387a5016a0a6482683b1086223aa027c037002a171c2dc82e105e60bb482988d1118e2324334889d0cb20fac13b84cd214e02d47824037802a171c2dc8055020600dc1768669099900de00a804f00aa1c8c080823302fe1bbc01d8051006e0be2028c43700a1015600a81f503e62e445bf405182ce0be2027c233002a07d40f98b8d1afa370411c8d8a809b238c4924047846a3812020ce071c0608e46f14015802a06ec02780470b82034c26684c90d460134820827b09b1005600a82f705ca010402888eb113e15b402a9133108d0106027810300810146028804f03ea07cc6c58d7d03f208e46e486a71b81))) (q (q (ReplayFast.packedGroup 6 0x44426b414981de05dc2c681e709b605cc0b784d7014e3b148a784c908ba0522089ca1504d215ec089443994722fac58a4293a2be45ec1494437885a21842028aee885f439c68389af085e25442bb90f6819f033c264411382261c12215cb6f1642007c59f423b942a15ec21541c58eee08ec0e2442f92e207e44d7442b942a07e44ee43b388520eca1fdc58b01e61a2a1d9c3fb163d02ee3aa80ba84d3100c4f3826914110d165658aa316420f741d9414b953a2aac0a5834484d309a462b40e581ca027c1fc81ac884f03b40124423880a389a20bc2170f81102e048802487f7469c5464351883e39e47ed83510e310fe6092813500490a06140904a87e7152487d41f183de07c43e043f18da626321e9c3e707da24f21e8c67117d90f266a1832286e710041b943bf87da1a221ddc38513190ee60fe8958876b3e9c06d88bc831f0dfc17e818e876715ec0fc43a58982185425d42578212095a0cfc56921b5053e2d9867d0255033629c857308161b4c0668555185d03ae2b987750eee1dec70d881110d6415c8b88596819b326c0a783a48187101403ac5731d1d016620791ab0f8e1b343688240809b023c07580e500b2067c02683bb019a030c03a903c876315c445143af872a34d214ec29d07790c0e29c834e84830c0c120432587b607f48af83b506490e96369851a80f324bc3c8807902f508e611c8760872f37fc5974393882223da1c1c7b916b50dee20888f714190de620688f686eb137c2cc418b8806084a0c4c3df0ad615d4201818b0b2a0d3c0c4829a83233884427418b87be0dd40c5907d0eea064441643759c2e0f7c0c5819720f90db68be89ce86d70f744dc4369875236641b2c09d071e3c221afca1f03fa28a21aec721087d0d6629e8ae486ab1ee45184353949a14f44a943518c3a430a1a6c62915c50b3e167897483130624225418b8ad6062a111c065044504462de8110819f06f40674199882606621a5c6f111e50d261f68b42868b0dfc1ac433f8806245219cc57d0a39088e305822285670f7c0fc42b1a1ba0ac430c82b2866f10042018a30866b1004202840314650cc62008403145d0cb61ff8906865715a41f0834e865315ac1ef834e82d721c43bf816a801b1da4006432788024502191c3dd10c10c860e58a4682233bcc088431d88262f8a18dc67111350bae26f8be4856311ac051846b0b0a437456682b0825f1614377812e85cf001c73842cf8a7a2b8a166ccfb047e362a164c56923750b1e2c390ee858712fc25d85e91d6d0aee1688b6c84b7357c894423d80da01c481b42358b0a04ba023cd01008e08f488040479aea08d46c240418082011c11e82431bad061e0c3825b1a2a08fc7014047808e37f215cd0a70df20f9c4f442b1a0d61a32157d10b000d04b6096915284df1b1c13742a98e4a3112152c59118dd048e2c38122815b150c27580ad1089099640888190e960992151ce1d1c3618dc86b905685333ae4148cc47188a39c2141c283052212045e242919b56126c67a42839b3636842478cf284ff06fc8a1410f89aa17bc08740d981b23f8213ec57507e103660dd80d9077d05a613e8169165d09f60b4898d071a2bf201fc6670cc200fa13dc4050891096e12d818684eb0e9c1a04273870e0e3457f42719ce23a5c003426f88be140a136c3db06f509ae00a89a684d338741ed838d205108ee3d183db080209dc8c08c9e840307fc100823a84cf0d14006426587c245ac83e426387ca0722130cba90861033e377858f11e6033a12fce39049f3c0c413423b8476093a12ec42317cd096e1238d0e84b3117c2634015871a2c62008c0150021002600a800884af00543644223802a088a006c0150019095600a873c84a700543964251802a1fba127c0151009090600a87f08477005439c4239802a1cc2117ce2121b608bc756423787c2100421587cd236e196413b8ded045f155c1d7422b81ae067a114d0a117a108962ca8221966a204210fc1dd076d084e1c390aa842338e47198c8c83f3101470c8d4483ef00c405e416782ce39da0fac4011d2107a61f6847883c7017c06e81cf8eee00541f6856d2232072408480311efd06be20881b91c3a386c1a987c08033083480e801883470c141cb8224827b00542bd841107b610c43e58e1b0e0a1c0c3018b7b0052059c35f86c1103904de00a83e508621f343bb856d124e211c5e891190c8e02a48bc842e8117059c2784015835e06f400a808b026d005609e89210ae200541f6813d0ad606dc22384450345073620f86e101f106be461813d0aea00542b581b7088e11140fc41a38ab61f0c3bd8869034504de49a813d0ae600542b58447088a06dc3e18869026e1dec1f681a397a245ec37c416ba0ae44f431b4137802a04f42b581b7088e11142b9855a8267163407884da825f15140b541238dc21e52067c45f08c2043c0d984da802b033c00a892881f3162c0fa40f585061122056c4eb123a454c09b8e96802b0054455404b8f96450200ac04b002a318c0dd88930a7224d4490808b8dde239a03bc65911b101ce18d83aa802b012c03b89210a6e14e4056808b002a01ca045c9210a7214dc8048569088210140458c1d08b222243a48441183a3334607813308b22f5419188f0815b15a42b98921015a14dc29c8441117221f46b28459116a307404540ad888e) (ReplayFast.packedGroup 6 0x65e2b585731d0e45445d2819719f907b62b5840103aa09dc19385230f961f343d487771cba00c405b822303da08a6335912683db0afc16081ed0471088e0db810b0f81085e3928e088423405c50241d78b220edc2a88dbc82570e1421141298ad62252058c57107fe0f842b48387060502be1f1840d0255026636f802d8db6013c26640118252049c053400b8022002c17b8721015d002e008802d00161ee451c400b805a004417b8b1d05c22b2c1768aa320a6279c71c88670f4a18f40fd885f05e629c432c800b036e09dc1f584190dde103434c87c10cd60bec057858b013210ec21e84db07ae04040588d02805b00443dc81d700220bcc170905305da084406d8217143a233c53289cb005a29aa10bc22315d9084600890532346075c20c82f705e60bb410880af0b1610f426d866b0e0e08a450e8a6513960f9c20682770cb238e4032885f0f561f0410b826884530044108905303ae0bb4111cac50f6a284a108c01105c22bb20ebc01105ee2dda01fc381069600fa008c01116a901961f391a0805b103413b865903720f9c2b68e39166e02dc016885f10ce1dfc3d587c10f4a075c77f82bd21c60c0417f863d00ca19bc100414b899a3bb4264402d87ce388437d4011802200b416c8acb0e92279c2b6840101df047c423402d81de397c0168011154603bc01d8acb08022c7409b89e681df03bc0a582e9076505ce2018e770f961f3470e81db03c607620a5c0ef002228e40168b1d154604ec4f3814b05ba0bf4631897e8297004451c814b005a0d1458e414b81de052c16e83b282970044565802d163a28e4551813b13ce034c20191b71cee162c02a84c90aa61f2c7768e1d21b104ee20181378ada46da077c01101de2a8c3a480111472100c1f0842d01de2a8c3e68e2104f2279a08fc651070103be0088a3908060f840168b1d0cb208444f381bb0791033e8258067884e0412008c02d0022019c06a82d902e603540674067802200b408f838b071a019c16e80ef23064482033c38d00ce01744b889ab0276259a033c067153a43cc4e9406780ce0e3409b813b880239dc8ce87cc826f0754568897120c210ba033cac315d6019c193411f802200b408f803b07561f3471087770f9604dc09d865513a504ee19e8a12826f0f6c5618a11036e15b48538e3117a2446485a828f063226ac3e084e50659047e01d83ab00ce2b1411b833d13b90046016801105d20b7408f412b84ee19640a58311051a401a08fcd2f07b610c43e6811f027604ac1c68137233a318c4b8413798c626aa095c13b026e04aa09dc0d303762894631896704e2181455d4137846e2bb2095c3db1a5e10c43e68ac315d609dc02a8651045d047e1ed8d2f08621f348d1811f22d6274c4ee91991421047e697812b0756019e3e68e210f461ddc1ed8ac315d6284413b870f05250046033835b00220c4c1ed82d9086e1f3401687491c4203541ed829707423884191823a8023047c0088a5a823f019c1ad83db023d0046016806705f200440698137083603cc02a84c90bde3bb433484db09b20a1c1698e9721c904de016806705f20044069835b07b610c43e68e210f96386c70e82b50e4e03cc02a84c90bde194477686691ae61bd426c864508561b047bd90ad194a088c6c5401186b60f6c21887cb1c3638743e691a3179e00445bc8a59142246e48568ca520ae017c301813680230d6c0088a250422270a008c3db08621f3471087770caa0042089d17b17a100461ed84310f96386c089801113a5019e114813b005a1cac06a80670cce1332189c3db07161d241894297942209e681d838082572b141088a12823f0bf41c5812b062500461ed84310f9a06e45e787b10f461f2c70e8077067a232c32c8553139608bc192829703b609e4018801102121d9408f43a193860c8e89990a682774484016813a845300b41fd82f882771cac1d08d98805b04ec1b082f5064629c4582802d16420bc40c082290ca2002c20283b3079341142b689e701a6318c138843912fd08a602a89e722b608a209dc2f106462a8c1728acb04ee06040168b21160a0bd48908af9027610dc21180db0f962c5489d855886470c8c1c7c1bd01e216341a584db0d460964034432396aa00b417282f505e20f841ad832314ca28740dc83b3071d0c4e4e591870861052e3d0831302950e3e5358277086e1f2c3e687c10f46388411782930ca20c5c02a8e3113950c8e1788ac5071600b41ad82e507c210dc3e687a303fa111c13b912f22f608ba09dc277160a1004538912115f20c8c10c813a805b2c7c17a802d151904ae631895c805b00b40958b548297453414a402d85ea0bc479f844523220e3c01c836f22ee00b433c412b85e204ac562838b07c207f422383230f9a1e8c850912e82570e2c17883e105ca198c35686a30cbe04ac858842d0f9a388432890a7088e0f2451289d30296318c4b343c987ce07f413b83c90529111e1728aec888b04046e8438f8d461ab474c42fd871e0bf453d42bb80f605ea04ccfa705761362049c0990126009221cc3e108710e3e1c783911609110e7d386788473018411c80e0888300447bb443f835a0c2604f915c824f0c24093903c85fb0e34538426994e20bf453b41e78142153c0da4177872a0c1471a863b213a184c3c8416f81e216340b7417381e21634266816f89b6)) (q (ReplayFast.packedGroup 6 0x298c0498199090a291a068c6031c4238c43598e2107da429c7188bcf0f82176432382408127008c18782e30191021e2b483ed060101f626f859680af387c8be4025880610244c34023861e032419e802303ae311c0e84023861e032407380870a6a008c09680928047063419e8cfb010e14d418780c908f6039c6a0810500ae034422c812d1b4a130425d8025004642dc03e85c4810f0cf423d830f01920ad46de80870206040425b84ad1a5a35046e08f751b5d021e19e8dbd03320c3c06484590a863694043818d81fe3a5a043ccfb005e11ec22987e10ea61f6475582dd05c23504082805701a2008c043818d044e370485b84ab0b8a36bc16582c51b9106361d3817d1b3206346ad422785ba3114121823f048a36646c58d7d044e139a096c4ef0259039e14280e7018e02ca19ec30f01920fec295433381e6247218ed147066645520cbc405032d0c46276804e848f459440842438486091c6be8cfb0553040c36a42098a161b9c00281d387e226d20e3c3e90ad6071a0ccc30f1cbe0322042c08503a50326188831d01920bdc1ca841303310326064801d0622414c2b482090efa0aa2104c2af003a0c44064831d007e254c206839507de15c40ec90770286036c5c4892f060a162c31084d700b608247d3431d81920c4400e803f20a6254c4c68ff51c3a203c177c569055315c4285821f0b2903a607680e9014e1054012428987de0c72064c01d06220abc01f80c8849b1bbc2c5856681930aa419e82ef049a0e54182833d07de142c0648569076220442e189c6819303241ca84132249093619e9123068106661f7859106b903261ca830507de06ec749813f1dd216bc0648d35000209340cc8791051216ec7c2434194860334531433d8ad20ec4408833d1fda2cd44e3433d8ad20ec44088e2114be213c514432d9ab610f46a94323909e297a188c03f003a0c4419189530a162fbc804821f843e2522191c99506230074157803f0ad20ec440c874b1cee0aa452342fb81aa3a5a154c56906f1007615482f700390aa600e82ed007e0abc00e82a914aa0c445b88abf20a615a41ce83ef05f62832188c03f055e00741548a5506220c8c55e88df12ca0b0429e81dd15690c8e10f832285f70fa413b840d037238e442f886710d21f043d2843505f618f488481c6864715ac2ba859510221ddc710863921910c4e0a584da862315d48298a0b13a2093c0b180b51d2e280a181c9d702c6281a180c0eb038d0bf604b840a857f0afc4e242a98552007215ec535011e0d4a154c2f70b2209fc390829084ff161c37781418282051c13f844f01da029c264424f84ee093c427404b87be15d4200832700961f3470e8777057a166a0e0c3ed0aea420c14d85951caa095a00ec2a9017a0abc0e090090ad200741f08a0d16ea044e658915b0226436a0e0c2a916a100763408be71b26162c00e84d50e22107c1a586e8833b06740e0856680d3161403483d504690b9e09c85450a7d0aa605e85910b0a01a41e38be705510b4e747812906d50afe42789b8853319641f583d0817b0a645b882af20120afc14c8b51081a15d41f084310f961f3470e87770f46076c2cd80dd01be28342b581890a463974084803102421d943b382530eb207ac31e80bc858315ac20685750536420c2ca805f01ba204471082c0859f04ec0b942c19c72073a15fc03f05322952157cacf04d309a4157803f14620bb42ba839d153e04e40f38ae302c60bdc57842bd84ae076a157c03f14622b6c134813113be2fbc0ee800715c614dc11a8ae884af017c12b81c682a315d470e8c870b36076c7d9883d02a20aba134c269159d0abe0188008850f194402a4269807e0a1c1348974851b2ffc89e908284d3414c4ef828d20a6277c2b58a310aea0fbc8dd859515aa09a440842978376042a143c03f15b60a1c4ba428d83ba0b3a143d009146206244ef4271866e10c2047c459228e11c4362804f098d00fe01f808f0f722b6a134c305072a170a12ccae90dce001457986d315a9023e3dc808f007e2c22047c1cb011d08ee1a084fb167506ce0de81b284130824685416389be2122047c03f02c61ee40478b5a83db2d4429b8b48811f023c0f081ec847307745a441ed8dce0e5c0024163807e058c3dc900913fd0596710877707da2f4488c86f9016a045c32884ce82c700fc1c1840f0ad606f4099810b0cd6087c743410b9ce202b400340e58a7214dc0ee89a080b3103c13b83e90ad606dc3808e8723560c7c4078811103219cc369865b0f821ddc5e780590216071a034ce7100d20aba01fc0e5159e05740e5803f01ca10040b1803b01e2163426d89ed127a279433585691181058e2008589007603c448e84db13da24f44f1866b0ad214f4743403f8b1a03c426b84db0c360f7c0de803f03d903960ae900902c6277c0b180e502c9067e436884e82cb0f7c2b5897515d221ec40887771c42072405a84cd0ca2067a034c67f069601a4027825881cb06f4078891d05cd023e20e830520e20e640b28bf5011e03920b1c1cb02c508be29e8374845307845b8416382c6069e0de80f10b1a136c26b861b007d058e114815d81e216340f088c502ba058c26b80a709b6069c7624229a01208a4078912713aa19ac20083270f96386c5d28a1a84530f840f6c40101e207b456489690452065a111c007028d) (ReplayFast.packedGroup 6 0x57402f89c5066215ac09481a30ae229840978a5280bf007c0e0815d00be0f6c073881900e61d2c6028a2081cf057410e81a30e02166426f81d70dde051c0ee8a4a80e7057440c874b064e28c202fc01d043e288a00fc073001a007c2b58a16803f00342b589d5001a15ac0b28403228206343e585991c3a137c2cd8143003e0fec02f401f880645043e58e1d0b36050c26f8e1b01ce1dc482b86cb0cd6136c6b9864d09b2007c090c54f035d007e501801f024106be8a9846f00a104868728e4913dd017e0d78a07003e028422c854f1d2e27dc25d801188de0042006c5750b2a20643a588110eee100c14d83ad030a45f4109805f003a0db446b8e171cba00c4084812101520032039c56902ba01cc0d183fb03af05740eb81dd149d01ce0ae807309be297a039c073038315ac10e40738b3220643a588110eee057400e83fb0382075c70b8e5d016a132466680731ae1080e0ae8a468393387470d818f840642b205bc18f07be15ac201857503720c9c8ad87cb0a46072470e8e1b03e2047408c80b70b36076c381851301be099c7cf418f8372063c0a8c3df04da05443e540d186fe034211cc2e513bd06468be81910f99087e1578401236d08760ae89c684270f6c78541d7834627220e0c01d034628fa029c0531a120a0a0d8c1dd156d068686a803e833308841b841938ad607a20b2c01d13d505162008128827f14dc5b2413183f22ae2096c401080a2782091cc9b0ef209b204fc09f143502ae29e85371321027e36989f4811f03a402cc1bf09de0932025c31f0cb6023a00ec12d00960c3c055801d0ae200fc1348569013e271c1f58059148e10040c98e8e80b30c3c01181390ae20e740f38a4d0a6e058c02c8a5f0e3a298a04fc30f027e012e0968569061e02ac00e8131013e09a40118185028a10340dc850b07d608e419387cb0f9a07c4710804b0245051618780ab003a04c429b8269081a008c09c8571030a05940cc41318ad2008c098830f015600742b8859510321d2c408877704d2103414d880f013e008c0c281a1064e05144ff41a1881a0c3c011818513aa05161f68240813f0c3c0558269081a008c09c801d0a1600fc1f7839d028a14d42b481d70362027c0488307204e45720ccc9d507da041c7184165956e1af485141458ad20c3c011839d07de02ac134840d02720a6c0a181e703ae10fc003809701220f0c1e583cd0ffa173a09fc0ab007e28a2055c0ab0046397c09889c7004604c40558e5f0ad605141cc82dd05ce295409f881106e205920a2c1990ad6008c09880ab1cbe05145218a5507fe15c40c982d2828b05142b581990156008c72f8a4307fe46dc0348a5e833302ac72f8212832714dc0b2c1dd149905160a280ab85ca02aa083c85f10d2387421a8242815715a401180ab073204e40b2813105ba100c08391410f9a38840cc8535032642fa083c9d50ad20f842018575061e008c09c81850342165429a90bf0d7a1bdc083824510bd06862b483e1080615d440788111c3a1ddc2cd81c103b502ae0b2840301560c3c0118131056a06140d091410f961f3470e8e2101c6087c2b491b71fea282a0d0c165061e008c09883e1080602ac16e8575030a15a410e81a10b36076c29a810713aa07064728256834315d40d0880f1c3a070455641658156008c09882e10aea15a40b28595047307b40ee89fe82cb008c170813105ba08e41cc8ab10ad22044710911b109e1af40b289fc847302ac011813105c215d455889ff0ad608e42ca81dd03d902ae01181390a8a0b9c11f80aa848b09044164107804604e43bb877b0f9a21ac6e98bad06fa041a11fc4eb0d9e1f347108e3d175902ae011813105c215a4275854502722ac41f5823f10be21a421a830f00460b842b485751c3a06144ff80ab048709040ec40ab882210240558b30848338740dc81db03e2095a11fce3d223508e640788111c3a38844278b2d1fea2d3a113c23503d9087e4278b4084270b8452341d7836a06b429a8dce83833fd455f41af941e0fcc50341518ad6100c0a881ef035d038e2b584030aea450429187cb0f9a38743bb859b03b6432402f8109017202dc09080e30ebe1d920d1c573080a0b4a0ccc5750b2a063640c874b22f9055e85680090c6d04fe71081650d7a04fa0a2ce5f145104fe718911b137104b60988022824714dc2b481a91409041e35e90be81a3055c19f40ab8b2209746374023861e032416c80228127253c29b894c811f06e42ca880f1c3a20442088e87185e18dc8568bcf0c8e180c366851504a2169c05587408047048c0689009043e048c29a8023061e0324275808f04de024c79886830b0e3a0c36c86dd020e0f143274093824614d40688093132a0f842b4819912a613ac0b58e21077e1bdc4a486bd027e141a091c0d1061e048c04990090ad22654447894908060702091c0d10332254a068d009025a0344049802307c216440cc853d0a720c3c064818d0aea0624201821313ea2834502814502461c9418e83911b31063615e8a54825b402404980d10a7a08e44ff40d1825a2fbc068414593ea05140d189cc828b27d450d8123141903460498023061e0324068825d16b5034609685750ad21654408880f1c3a46ec0dc809308223a1c61790ad028a40247108777061e27fc55880d117a20a3c853412d80460c3c064825d0332)))) (q (q (ReplayFast.packedGroup 6 0x774007405f816e00246b28a170012359400e82e1109e219c3d289eb13be18f40fe82f31399014e42780e300f9006e11a814a801f002417b800e80333f2c26c400f80120bcc00c8b6500321904004801d01ce003c548800703fa02546be400f9e1a406c00740198c82042402f801b0012061400c80530242213c43387a5150607f46ba863d05c20d32029c3e90ad615d442783fb010e041a00cc1270211003e666820d041e376400c8053001e16cc849405f801235944e68a170012359432c884f10ce28143a384df0d3d006e00482f3000e042400e81110ad60fa4089801b14de2a0402f8a8480370fa42b58575024e2a4c00d8235150d049e2ba8162822704240888185003a1644089812703fa1c8482a8d7c824f0fa42b58575161e2c4c4278411020d044e084811107d215ac2ba801d0b2219043908dc10c522c8c5be81fd003635f45b88545003104460048d65139a00240888108812b10f47878235012904466b28a171436281431484df02da0b8433889de821302dc0ae8a5f0012057400e811305e63594088810903ba26da084c2e10211044e00482f302ba007409081131479048600e90548227190450f8a4d06be20bc6ba411183ba26f2086c58b00b203a41894109938e1ed45184087881a0aba02fc659109e021c14c805f166d038e0e4885e818f15d41238594817327b447c82c1164902de17b8008814f104484185131e7100c62b98030811f0e2c192407387ba0c9c78581c90f9500c6202834e8013318c00440118166102c08240098062004400480db01e601cc2ba80e900b2013c01a81da80e70044101404f8822103456e403193fe00460188009002215d406d840303b6012e70e87cb17f50046004808f0096057419a804f002200c2034c15f024d013e01883df00120574079804f144e288420084310f96386c60580e900b228aa027c0f307be057413887cd1c420c8a025c0f3001100c600480db043a15d420181db1c3a1f2c8be89d4803f21c43bf8811031e1652006c3df04c10026004912d02ba00345248009003e01a40ee856b03da089200fc00d13fd006e29b804a801b00248968009001a007c018801b014211642a78e97202e11b425d80c7009e13b4090401b87be15ac00d811300e501fe65886f880e701a42ba8b75028a14dc5b4401b80d2057419a8af315d20abc0a880070ad615d45718ad506e214dc40783291d0e0a8c1be866b0ac2006c03f84d880630024006801f00d2057419a8a1b13be283400e89d50aea06e41ee8277064e1f2c3e68e1d1c3607c43e087a30b36076c82b8771021a1adc149815501ba19d4339820113d5007e0ae800d066a002410e8011803e01a485c8a5514620044526401f814211642a783a50a46045c80b831122a5004629b8144801b0b94004c00d0022002400f858b04fe136c03981ec803f14d40718007044d0036008800d0aea002400e801f0ad6165440887771c4200c486480a7016a133432882b8806315d42b5859510221ddc00e88db15422a5c13191b3081a00c4841829b01ba1102053c00d0aea007c2b5859510221ddc86480b5014e13342f786210cd1029e006801f00fa00245ad407d8aea15ac2ca831b014d01ce05084590a9e405c35084c0802300245ac8009156201cc00f800d00120fec29a82b5003a1644393829100fa14dc05c80b70142116425d80111d2d02de1f4856b000e02dc5a58087109e03ac5e8805f8062046402f885e80fb077403e40b983ba02e203ec56b0aea2d4c5a380a700f902e629b8b4b220e2ca205bcb010a6e051c581407387f601ca053c80f1c3a42b440887770ad60fa40e390c90172029a039c009001a007c2b585750b2a20443bb880f056a007405b8073154102de4088777101e38742b582b507d2071c864803116b642b4053c10900bd01ce1f282632366047408c8ab300bf38740dc8051882207c40ab401f801227fa006c15d148e00260398ac7001a007c0048073142e007402886ef07be06e400e805f028e2b9c58b83270f9a071405a8e970295017e29a858b09b6017c09f40518a6a029c05b811100a2116406384c88223029c11180b795ce2c5c05b8b72814f14d429b8b23014e038e05084591d2e405c25d80c7022219340d740a796ce02dc57040738012007c006807301c6029c097813103ba09fc55a412f814e14d429b858b09b62adc02fc0a108b2017a053c3df0aea14d4053812f05622b040fc8a9a825f0f7c2ba812f0263137c5fb40a787be15d429a8537025e028422c84bb1d2e11bc06380a709de06ba097c1311531038e00f813b00e500260718009025e00320a5c13f16e104be0ee8007025e07445b8412f8a6e04a60ee8b6481cf007459140e3942e002615a801f001a06142c880e70ad600241fd87270522038c56081dd03d2137c55a40e3830a002429b81b080130f7c2b584030aea038c8be85230f961f3408e81191c3a1ddc3d1859b03b6397400481ef03d60a4a073c01f00e706444ea4051814211648aa84bb08e6014200fc15d003e297c0ae821d145215ac039858b09b6052c05a819f1cb901ce19a91b6803f057452f801f01ce01cc202815d07f6298a073c15d145101ce2b591b6803f05740398405003d01ce0ae801d137a0f6c21887cd1c420afa00fc3fb13910036006801e80bf405c8d784c0801b15a4006401f803e) (q (ReplayFast.packedGroup 6 0x298a001c56907260f9c206857503723514338829917ca0c6c438887310ea386c3c18bed09be144c288850d1c422f3c0aa8153014e195c32986970f861bdc06e84c30e821afc0e787530eba09543ee82510006114430782b704361cdc0468319062e00f2004c0090037003c01140098012006c8ac803e8037002451e85750052006c087800907c200740c58b1920b62bf200ec00f0039006e00d80bb054900a605d80091611006e004800f017e00fc51e8009055e006c00780bf004a06242008009013227aa012c575001e100444189810ad246dc01481730ca2015449e401d8012260a00dc0090176003c05f8b08801300240bf801a8013006c14b8009003600741c683fb066e0a1c7cb401d8ad202ec2c88b51148e0de456d858b00b231bc34280f700c603ec115401b804a00240c2801d071a0c3c00d4025801200740128a0d0312072c52a4025871a15a42b8810f0a7222cc1d88131142e20644ef80770e9627547eb82d51399007605d89ff116609fc5a8401b817616440e6810b07463062004c0090e92003c00d801d04fe269a00ec12700e5006e05d89948013002405d801b0ad20fec4ca8975080200e200dc3fb0396007434780bb001225240db85910ad20f9c187801b074605a46cc872b0252254c01280c90df2205442f896d027a261a064c65105ea0c3c0648b6b1ad63ecc1dc401b801226c405d800907ce006c18782f50752032457d83490d521f341638271132104a6004896881770fec05d8185017e414c094814b13d5053e0ee8b0c8297052c13f8b188297088443d41298252052c829827f141904a605d814b22461ee40ba877b10d6429c328811b218e1af41f38569030a04a471c814f04fe0e04898414f8236229c06384df14aa451c52641298ad2297c094853d018d052e3dc80bb20a615a4091c8b3024502ee17680ba81bf250c0ee899881771ee48919053003b002405d801d12e902ee0048952803b002400e8983001200741e98969081a15d40dc856904ee26c432c884f049e019442f886710d21dfc3e081f10f4a10d40ed82ff052a037406f81ff062a094c8d980ba828b15c42b989a8827f1ddc131413d84ee4082036c06d02f5004604b8101002103ce0798356825b049c01f83db071a04bc459810f0ae204b422487d30f92313426f813302de19ac8a89017140d04c61c68401065504be0e5810f024e00fc4598a1910f20d845a04127801e017c01f8127025e1ee44bc412f801e017c01f8127021e26041fd808b1309049e16c801c80bf072c02f4121928e07e449d405f861e1ee4087850b001e017a087c10f0242049c09790530a7215c42b48595101e38740608b090182425451e412f821e048429c85710ad2165440880c1166a27aa093c1a10243048406983e70ad2043c29c85710b2a204471091330df1048e4e3837913bd048617b8569021e14e42b8859510321d2c45989ff0892100411c41139166044c29c85710b2a20643a588b3072609ec4e04113940218144e4410f8036414c084c00f1292088417740d1880a026608780548037003c011801b130500e614388468037003c4ca8039003601cc06983db0ae2003c2c8895301a2263420f809901f101ce007894912a60994177401b801e265400d82b50072003c4da888f027a254a00dc00f132a003c4ba8039136a006c4a9856900e619944b4401b801e26d44a4840500360bba01cc2e5001e008c084858f084a443c17a8445232200e4064823116fe257a088c6a90265042600783610411041e35184cc817b022c4c040b787b607e202fc59106c21ca41d1816903a63822010ce1d1c36008431b83b520ad003e00782fb0011006e1f288110faa2062007c00905b2017c0848009001e006c2ba8ae3123205cc1768b488037017c00d81cb1499017e00482d900120bb4084811300be041c18780bd016e14dc5f78b59121e0b02083c05f0aea0424089856b001e041c56d8b59121e103426f827d0b2e037c06e880f102238740e781d8820f042402f81130b22041c395813104ca0dc41488b70820f04c4591405f80360c84089801b021215ac1ef81cb14be28c426f81f50ae209fc52a401b80be0b8400d8b690226006c5a4808b16c9017e02f82ed0011017e00d8b690036044c084857315c62d241598b648037041c00482ed0226042400d8b5b16fa137c5fb815d14c5006e08981090ad6017c00d8adb05d62d6200dc573000e15ac1ef812102220abc0fc801a82230f7c003856b0222137c00dc01b1e15048652f8a4703f228c202fc57302260424004805f07ca04841b0812703f22d040918228824f078412c41218ae604242b58adb16b208b40f081ec82270bc4004411187ca15ac700410980120bc400482ed021239940044067812a019a084c9ff142e04240888569020e100c08984df0052194410841138aea0f6c0fa89de8223041c0048113039626ec2008110822705744dd8167139104260848009080604461c0810f8ca200a2084c00900be271a083c2d90011039e1f7817681c716340d940c985e24152027c403009d03162dd814e801f0a2c00740c1830a008a05fc30f019102de1878268812b031414040878b16043a03ec5e102b1000e0608003017d017e16c803e8013017c004800f0361017e02f847b000e003c11a8abe80bf0664004c00f001235944ea400f80be) (ReplayFast.packedGroup 6 0x15cc2ca88110eee05d440c874b0062003c014826d132900a6007898702d21132011c0310072008c02780090006007401480cd141a05e44e34029937e05e401489f08073000c00480390ad600ec0ba8777102216542b78421013242e201dc023001e000c004895500be05e44d44029813e07ca011c029004615d40dc8003056a15ac1f280c70b2a047408c880f102200ec09f4023805200c4011801d007a28342b4803e807b21e44fa40298062003c00e803d0ad60f94063811b005100f6004894b059227da018c00305c2000c15a803d0ae600c40db856b07ca165440788110eee098c8d9811d023200ec0ba800f12a6017c604899104d6113201dce1d00a100c601d8030809f003c00e80031272017c0bc894280770b840014031813200ec01e801d0ad200c44fc403b8076000c0a4801d001215a4089403b807a003c00e85690075013604c8a0c807f10441464023801e008a01ec003007215ac01e800f001200fc00780030012043c3808127136620444aa8e2104ca38e44cb82d712d500f60ba87771022165404c803c807f02644d4403d8012052485c403b806224fa01cc01d011900c620283db00e9008e4a4801d803a030401180310a7206ec0858b188063009401d80310ad200e2018c749007600c4011801d0182022c552403b804600740608009000600ec1728b2480770074060800900461d24554803107c215a403b8f0b04e6013451f403980620f740614031a0a6008c00e80c10062414c011801d018215a40048b0b0ae6000c2ca88111c421d24550884f05ca2c1a018c53d007a2c02011c023004b0b940014023804600740188405004900c60018009003a008c214838d0b221c9c01c81bb021600c201cc04d20c6366416e839e80630074069803100460e340048a6114ae0eac3e987c9189a137c74b8a4e8063000c1728009003a008c1c683db20fa1f2c70d857500721fec36591510cd6000c20183d901b60cfc0a18429018216443948429006100e600e80d300460f6c1c6907d0fa61f2430281bb007100c60c283691b3245fc1d14023a0a6008c00e859100121c94060818500060b7c1b4402387ce008c00e800316b200c418f865905b22ac2018c53d007a2d22011d0530045007e045899c803b414c00e801f001e000c4ca89a7011603cc4d8401f801e043c4d8808b1329000e00187b90062013c01d8055000600fc0de810b00c62b5c4ed8405003d018e01f8009116604b44ec405580aa0e3c0014055809e00ec2078003007e01542b5817515161dd470d8c0b0f722d6202ac0030f72000c0de810b006228340188003001204b44ff404f809e00c401d8573000600fc0de800f07ce017c099866b00aa21dc1c7812080ab042c4c8403b8076013e3dc8002807700c4001838f003a15a40048003007e1634078813302de026426b8381202e186c81181df07fa00ec5078a8b16a500ee001803f001215c44598303025d00c601d8002803f15ac545401d801e00a2001c0031462000c00780bf147a02642b4800314aa0074091801e803b003c05f8003147a007c00e840f004b0f9c02a80250ca214e418f401f801e000c4a9401d803a000e001804f003e15a41578031013201ca00fc00f00fe24ec2b4809900c625bc4b98053003e2584710827880ff003c829896d011625cc031c00f021e02644b740318132104415788f713b6414c0698ad71d2e0f6c1c68adf0a7a00c2027c003055e003c00489770ad20f9c02789e10236031c0ee8358809f002400182af001e25dc2ba9053009e2b741c6832b0a7a00f45724003801e02fc053800300c615a41c98575013201cc59a88110b2a14f40a740738ad20e4c1f6817502361dec063886b0a7a06a45af4063801e0264031810f134d018e0e18109038615a400789a517ca137c06f4003814e003c05f800300c601cc04c856906f501ce2b48393081a06ec8298055004a19940858651030201fc5814063814e000c00780bf0ad20e4c2ba806300e627a44f28be5015a137c4f140738376414c069805502163a5c32880731605018e2b48393081a0f9c0128099141619c414c8bed023e2742012c3e70ad206ec82980d300aa042c74b8651063e03d429e8b468007003c05f8003021e018c1f380250132250a031c00f017e24f482980d112f100962b4800f20a6015432886f91c4232c40b58990800715a42ba800f004a000c031894712862f9405684df1281018e00781bb20a6042c031899080070f9c2b4800f0006007c4a38e2120720152012c00f127a00948298978814f103400780bf016e043c05380b90aea043c2b4800901762cd458d8811015a165429e8b108173003c00489a903ba001c2c28140816f003c05f80a70ad202dc1bc81c3081a002405d80b903ba14f458940bb87da15a42ba800902ea046c3ba877b018e3874435853d03b606a406d8007028e2d8205bc00f001226cc44b82c101ca07744d489a10aca042a053c569081a003c05f80a706f2002405b8099141d02de2b480090376414c02a8651016e03d40858b52816f15a400488471615029e2b4840d001e00244a5905300aa265c32888468133042c0df83d501d2051a046c009143501ce58b8b0d09be190a031c9a5016e25f201cc10b007100f60698e96807300245b98e97045e2d8200fc575003d00a600489b4804700245ad401d8012))) (q (q (ReplayFast.packedGroup 6 0x1cac00e874921d231146cc808d00ce0d8c1b3870b053e03e408291b1012d019e17682f105d21cac042800b0032019c2e28d8b059a11ec1058dc11b6e3f4403f408580320bc417482d905da040412d872b00ce36dc6c5847b095a01fe07a8dae8093012453e406187220e2459740478e92069c023808d05d200dc17680d500320bc42bf8f130992133415082ab0cc20114030845d01fa129406791b5010e1354405830c80c313242308007099215fc06781bf1731011608084b3008a3a9c052404785d20b6481f80d5003200dc176804700c101ce2588fce80c30ba406a8019006e0bb40058381054e132427e84fb04e9011e78984c9099a0e9c1538823008e12cc7e7404987220e1c53c40199d4201cc0808103010200dc17882e905b20bb41458019009207541b08445118a042c8548727028601fc6968d8b1a820eac03080a90f9e03843b9876103361d5c0fb407fa152017403f911701b90126176874905b20234024805d010a017a046c2ed05d20b6403f8063010b000c2b680ee80930bb4039804901920bb43a480770ada0fb400c8099019a0e6c3bf8e2120720e02024c0730e92006416c83910006012404c80d1023e2052024c7491fae1f2c3e68e1d1c420e6c13c80ca8033040401b82f105d20b64176828b0186031c07180a70e9202e400c891d0182012404680f280930f841b08445017e04ac05e4019814e02ec0808103016218a402480851ae60062042c821034a132a039c07305e20ba404285a300cd021617882ed1d421caa039c0731d42002a039c3f5012a00dc17882e905b20bb4750872b003a02ac06a8105014603b40428cfb1b7a36640398d49032a02da039c117065e171403f806300e629a404f40ab806e0bb475082f105d203542c5801d0e5604146cc83a718ca134c16140a39f4e46c425f409f87c2433201bc09f0a9a00da04fcea1006d026e18481b4809f00c43dc868f009d0246170800e80030f3c000833a803b007405b405980b203a4896401d830a03ec17a8009030a03ec174802300aa0e3400e809b022e024416e800e812310048db856d012200fa04dc05505d2008c32c8bb7201200fa04bc72719f622b46be409187ee10ca046c57902e5022639580678c8204646e040498e56370201bc0d5012a002c01b8135024a0bf4033403785da002416c815d18c600dc1be83810ca2023404d4037801601240ae808907ea0bb416c80d5012a0a7404f81050146135c04880970abe162c01b409f80160fd406a809501da04040da8381054e0cec11d85f281130fd406a83050732022419d409b80060f84822408d8ada00fa024c0d50092022615384cc8093047400583f505d2035404a808900921322044c0a10122025c08082fd011217cc32681151e560cea024c2e905e2215c145815d18c6035416c82ed023a1d0c7d3800b07ea025408280ed09a20fe4024872b21961c441e1809b06850126393804900c601fc04680ab013e01cc2bd8172823b002c06a809509a60414050809105fa05847624003800634ba08dc00305b5046600188168227000c520410f8006468a085c00321e9042600190fe81f7000c87540f78006431207ac00309c503ce001895081e3000c47040eb80062a72072c0031459038e001897081bf000c27440dd80062caa06bc003157503460018a08819b000c5a640cb8006270a064c0031489031e00189928187000c44640c18006268a05fc003131502f600189ae8177000c4d540b98006251205bc003135902c6001899a815f000c51240ad80062aba055c003119d029e001895c813f000c535409380062992046c0031439022e0018a7680ff000c53d4077800627ea03ac003142901ce0018a8e80c7000c4e5405f8006277202ec00315b101560018b7680a7000c5ab40518e363a52027c5830b42072c39140179dc2160c0dd8017000e01365cc84f7099210cc06b80e303c9005e02e866d002e3f4c0f28d4b00f63ca4219403f8006284a01ecd6b19e2032c6c8402180421f2a01dc1b9015d00e616e8a1e8017000c005403180062d8a014c003151900960018b3c8047000c562401f8006296a00ec003163d006e0019160801f000c576400996aa000e00d8003001203cc00f8009021e2c62004c0230f72007400483ed001e008c00f8003026619ac0cb809902922c0c0668af4801f0024011801d001e007c0018981024e25e44be819309be0ccc4bd400980460074007801f000600245928985004a05e401488bf1635009600f800300460024585802501322c6a012c009001e2614058814915fd008e00e801f000600940118573006228ec01c817109be077451b40398cb20b5c5114031813200742b5803100460e4c00f8b188063003c00f89828053007c00180091c42213c16b8aa8804b0074007801f004a00c40148a3b011628d2018c01f001e007401280bd12f100a600e856b003e06241c98099160500960048b0b130a062451f401d803a007c4f5402380122c9c00fc0250062008c00f85390a7a077404c817507ca15ac0048b6116ba20340758b470f72292a00fc0310046077404c800f000600240a28039003e14dc4d284df02c6064c4b282d70155007e0078039000626744cc80290126007c029898f05ae258a01cc009226900c6011800f003a013429c8948805314e4093402380060b84011856b0072) (ReplayFast.packedGroup 6 0x2c523800d10ca219c43587b30f4a1d2c00789c72012418c51e8117071a023c11b8a1f05ba28c2007c00b0012291c0028a29001a04dc19b8fd70071001e0058019003e27fc004800d0002003c0a6850b030a41242a5802315b60b7453e86410026001c6ab802b19ed008e00680350735007e000800b003b034c83182052091006600690951c3a1f2c00c8403001a1124002917d13aa40245534019801a012c84a400f801a002c0028b59158e015c84a400d800200642a6800b132a003417289b105ba0074201800512d2257c09d8659129240248318983022e003a006c01d0016001400f896912ea006c4d880310cb208cc006401f936a25d40028969003a008c4a4813b003d008e0028969003a00048048f8b130626c401d82368043081c00c401f803626c200ec00912a5006e000857f1e261ab435484cd01fe136a00ccea1000100260e5801905ea002400040198002160c2d0800b1cbe044401840098016160c004401197523aba007c5930f9a1e8c3d8808e801b09dc338905710e238843d181b9081e0fac032863d104e1cdc37a80330d6a01f2005c2f3000a002c533800b20a600047c480190f72003c1798a1f152a27342b682988017000478980010e3e10f417b82f305c20014008800d01fe040c74d8ecb001630d422140118022000200cc7b900020bdc7c4801914be08545be4019a0a60bdc50b401185ee0bcc750815b200a000417982e1000a3a6c080815b1f4e002c33c400f8002003c38f82e115e60d54829821513bd003e7898000801b4614266400b99c6009a004c7230b41000e01083268003000416e803d000a0bcc17a80550016402400482770032000c03b80c90ada097c14c80b5021a014a001c00105ea015400c82dd00060014179800b201200f4004865907d610c48db870d026e1f2c2a980b50196387470d8d45209e1334264807501b6009486f4009803203c405680af13aa0b3c2bc809901ad000600082f70016001400481030daa003409c800f077a00440b08069009a016400d400d8206000408082f70d1e00343928db71a8234b426686ab1b82012408d8da51b5e11642308d0c801b007467f8d99074e041c016400980020bdc6ee80010d1e36dc67d800900ba013c02d8da51b823d746d7400988b201846d287f5005e396402f40018016402400280550032000404880550046002401f813b003d000602a800b2012001415a803107de00a41ce813903ce0004320800d060a33ac819803722ba44e404d843f0e421b140fd806d00820dbc03540418f222f5c38484f4801b0ad4018800b00520e7409c81e70c82000400283ef060e402402a8019021e46a40218041001a1c8427585450b0e38bc11e819c8087024c045806300da101c0fd90f900890036002800b060e04e40068679077a040408180b305f90036002800b060e04e402a801919c6010c0d6818300f60032021c005055101061ce8bc30082010c0c34029856a00c402a801900ce00a41be8099022605f4196402980aa006415a8067013200a40be81130212354a036c0930f5a018a033c00b00620fbc02a8019000a039c1ca8413060e019c037807122220aec036800c80e3002c02a8019006200141f78395060e019c037807901ce3e9c87e800c80df00c4005839505121c842c386e106a1019e1828ce31a6234d2016c0c5005a1c4a026c0f7001100963518eec801f003c0d58ea0801f003c1cc800a801f003c1ce800a801f003c05082e50111003e00481ab00520284854837d0102003c1f0802504320dcc3e8879f0496092431381fb1b0201346c1406188f6037a02fc47b08a5001e314800680bb1254003405b8912001a027c4a1000d013624e80068093124c6934047830a0d92000c3c1000101161f68b9f1c7100c600282f88037006c10b4017802e01841dd8994802f01244af40138106001a006c4bd0506001e0228b6900262d242028007001a2812003c0070062005c5268ee10afe06ec0264017802e2d940228b6900262d2401886250cca1f2c8be8ab6802f00c42bf804516d2004c5a48007002e293431287cb01b214cc55b401780262d240228b69000e10140188e5f15c619c43a48ab707ba450413b87cb0ab2005c20e8b328027004c1708ae28027011c0278a4d008a2da448c801320a62812023c2f716c901162e480451409005e19c8016808b00140228b651f1600c2022c0310b02013c526804516921c7c2d0404582762ada01ec00b0122001417a900900ba03ac02a805f003204ec072403787de0eba009c56d0532004a00cc7b90032002c01b900900ed00de00c87b9000a02b41f58e5f00ba38e442f81cb06c2014c5d180dc803300642008037026e00140114037807e402400540199cbe003a009c67120b21e0c81581e310e1001600280d50bdd0016174801905e2001432084b10971001625c82ed05b20ba417880370032069c0238067000a004c1d48f13070200f439186611f4e0c2c037403d82b63b2c1688df5075219e404e8d7f007a363a009c3a90202096c76584ad1c6e01c41bb80a50a42004a015c0131e4d00161c0801900ce01fc2bf8047068e00dc17882e905da0a2c15682a1054e12e42f786610e460114039802b00b601bc0828b8b182230c40028f1d0bfa175c3fb8c1480ff3c4c033c085008e002c18281a7006e0bc417482d905da)) (q (ReplayFast.packedGroup 3 0x282a002c099000e001455f4001801a0e44003800d030a0024005800506fa000c00082dd002e011c50f8a671512106c182917d0f96359c54a86e1058e0b2c73c4001801a000c1c6800106fa001c0c280090016001419b8013002a2c8c0b48aa7147a2b3c13b81b907ba45f43e58e1b0f524164593841f0dc20b1c33584168027000c00080070012001404c8a5516e22afc09d90091419003e09d8a0c8007001c005809916a1000600582f514fa003400582f5030a005c172800106fa001c0048005143e299c5368a8900a2000c54a4007803600240038a5f000a28a40058001001e38e400e89c6801f00240028a290cb2) (ReplayFast.packedGroup 1 0xd80050042000c04c8007001200040078a548003000c0108001000e02640048a530022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25461 : (runProg 6 (evenMask 217) (s25461,get4 s25461 0) p25461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h16 h60 h62 h64 h72 h80 h88 h102 h103 h104 h106 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u102 Z2360 102) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s25461 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3725,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z901,Z5147,Z901,Z901⟩,⟨(R u29 Z1555 29),Z6268,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2579 49),Z7583,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z141,Z4059,Z141,Z141⟩,⟨(R u93 Z1076 93),Z5378,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1821,Z6500,Z1821,Z1821⟩,(R u103 Z2821 103)⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z4499,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u29 Z1261 29),Z5598,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u106 Z2182 106),Z6800,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z563,Z4987,Z563,Z563⟩,⟨Z1415,Z5938,Z1415,Z1415⟩,⟨(R u109 Z2411 109),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3771,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z960,Z5208,Z960,Z960⟩,⟨(R u93 Z1593 93),(R (R Z6312 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2616 113)⟩,⟨⟨(R u72 Z185 72),Z4143,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u88 Z1125 88),Z5432,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1837,Z6548,Z1837,Z1837⟩,Z2867⟩,⟨⟨(R Z483 u42 42),(R (R Z4683 u60 60) u124 124),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1325,Z5646,Z1325,Z1325⟩,⟨Z2224,(R Z6856 u104 104),Z2224,Z2224⟩,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨Z595,Z5020,Z595,Z595⟩,⟨(R Z1461 u124 124),(R Z6000 u104 104),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u110 110),(R (R Z7447 u16 16) u80 80),(R (R (R Z2485 u80 80) u104 104) u110 110),(R (R (R Z2485 u80 80) u104 104) u110 110)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3826,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1003,Z5253,Z1003,Z1003⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6344 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2679 u124 124)⟩,⟨⟨(R (R Z273 u8 8) u38 38),(R (R Z4242 u60 60) u124 124),(R (R Z273 u8 8) u38 38),(R (R Z273 u8 8) u38 38)⟩,⟨(R Z1172 u24 24),Z5498,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z1870 u104 104),(R Z6612 u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u62 Z2964 62)⟩,⟨⟨Z506,Z4911,Z506,Z506⟩,⟨Z1357,(R (R Z5702 u60 60) u124 124),Z1357,Z1357⟩,⟨(R u106 Z2269 106),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3329⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5062,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1488 93),(R Z6072 u104 104),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2514 113),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3874,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1026 88),Z5309,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z6396,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,(R u102 Z2770 102)⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4349,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u88 (R u72 Z1235 72) 88),Z5547,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R (R Z2051 u38 38) u39 39),Z6692,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,Z3044⟩,⟨⟨Z542,Z4952,Z542,Z542⟩,⟨Z1390,Z5778,Z1390,Z1390⟩,⟨(R u109 Z2321 109),Z7310,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3384⟩,⟨⟨(R Z772 u80 80),Z5114,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6200,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2531 49),Z7520,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3739,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z924,Z5178,Z924,Z924⟩,⟨(R u29 Z1565 29),Z6280,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2589 49),(R Z7732 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z164 u8 8),Z4083,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1091,(R (R Z5405 u60 60) u124 124),Z1091,Z1091⟩,⟨Z1825,Z6512,Z1825,Z1825⟩,(R u103 Z2830 103)⟩,⟨⟨(R u1 Z408 1),Z4515,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1292 93),(R (R Z5605 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u106 Z2188 106) u110 110),Z6809,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,Z3243⟩,⟨⟨Z568,Z4992,Z568,Z568⟩,⟨Z1421,Z5968,Z1421,Z1421⟩,⟨(R u109 Z2421 109),(R (R Z7421 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3793,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z983,(R (R Z5219 u60 60) u124 124),Z983,Z983⟩,⟨Z1606,(R (R (R Z6318 u16 16) u80 80) u104 104),Z1606,Z1606⟩,Z2647⟩,⟨⟨(R u1 Z195 1),(R (R Z4178 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1135 88),Z5442,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1848,Z6564,Z1848,Z1848⟩,(R u88 Z2875 88)⟩,⟨⟨Z491,(R (R Z4699 u60 60) u124 124),Z491,Z491⟩,⟨Z1341,Z5653,Z1341,Z1341⟩,⟨Z2236,(R (R Z6932 u16 16) u80 80),Z2236,Z2236⟩,(R Z3315 u124 124)⟩,⟨⟨Z606,Z5046,Z606,Z606⟩,⟨(R Z1465 u124 124),Z6008,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u49 Z2492 49),(R (R Z7454 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3843,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1010 u24 24),Z5267,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6350,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2708 113)⟩,⟨⟨(R u102 Z282 102),Z4258,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u88 Z1180 88),(R (R Z5507 u60 60) u124 124),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),Z6632,(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z516,(R (R Z4918 u60 60) u124 124),Z516,Z516⟩,⟨Z1368,(R (R Z5714 u60 60) u124 124),Z1368,Z1368⟩,⟨Z2277,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2277,Z2277⟩,Z3337⟩,⟨⟨(R Z695 u16 16),Z5072,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1492 93),Z6114,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2518 113),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3878,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1030,Z5329,Z1030,Z1030⟩,⟨Z1789,Z6416,Z1789,Z1789⟩,(R Z2782 u126 126)⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R (R Z4360 u60 60) u124 124),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u88 (R u72 Z1239 72) 88),(R (R Z5574 u60 60) u124 124),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R (R Z2056 u8 8) u38 38),Z6766,(R (R Z2056 u8 8) u38 38),(R (R Z2056 u8 8) u38 38)⟩,(R Z3049 u124 124)⟩,⟨⟨Z546,(R (R Z4963 u60 60) u124 124),Z546,Z546⟩,⟨Z1396,(R (R Z5787 u60 60) u124 124),Z1396,Z1396⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z7398 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3417⟩,⟨⟨Z830,Z5123,Z830,Z830⟩,⟨(R u29 Z1508 29),Z6216,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2551 113),Z7527,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z932,Z5183,Z932,Z932⟩,⟨(R u29 Z1569 29),(R (R Z6294 u16 16) u80 80),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2602 113),Z7748,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z172 72),(R (R Z4110 u60 60) u124 124),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1114,(R (R Z5412 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1829,Z6524,Z1829,Z1829⟩,Z2841⟩,⟨⟨(R u65 Z441 65),(R (R Z4542 u60 60) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1309,(R (R Z5614 u60 60) u124 124),Z1309,Z1309⟩,⟨Z2198,Z6833,Z2198,Z2198⟩,Z3258⟩,⟨⟨Z575,Z5006,Z575,Z575⟩,⟨Z1430,Z5976,Z1430,Z1430⟩,⟨Z2435,(R (R (R Z7436 u16 16) u80 80) u104 104),Z2435,Z2435⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3799,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z988,(R (R Z5232 u60 60) u124 124),Z988,Z988⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z6326 u16 16) u80 80),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R Z2652 u60 60)⟩,⟨⟨(R u65 Z232 65),Z4198,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1140,(R (R Z5461 u60 60) u124 124),Z1140,Z1140⟩,⟨Z1858,Z6578,Z1858,Z1858⟩,Z2893⟩,⟨⟨Z497,Z4718,Z497,Z497⟩,⟨Z1348,Z5662,Z1348,Z1348⟩,⟨Z2240,Z6949,Z2240,Z2240⟩,Z3319⟩,⟨⟨(R Z614 u80 80),(R (R Z5051 u60 60) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1474 29),Z6020,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2505 49),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3850,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1018,Z5298,Z1018,Z1018⟩,⟨(R (R Z1733 u38 38) u42 42),Z6366,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,Z2734⟩,⟨⟨(R u102 (R u72 Z286 72) 102),Z4298,(R u102 (R u72 Z286 72) 102),(R u102 (R u72 Z286 72) 102)⟩,⟨Z1193,Z5527,Z1193,Z1193⟩,⟨(R u103 Z2021 103),Z6644,(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z3016⟩,⟨⟨Z524,Z4932,Z524,Z524⟩,⟨Z1375,(R (R Z5740 u60 60) u124 124),Z1375,Z1375⟩,⟨(R Z2293 u124 124),(R (R Z7293 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3357⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z5096,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u93 Z1496 93),Z6146,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2523 49),Z7494,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3882,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1034 88),Z5347,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1799,Z6428,Z1799,Z1799⟩,Z2796⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z4431,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨(R u88 (R u72 Z1243 72) 88),(R (R Z5581 u60 60) u124 124),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R u109 Z2122 109),(R (R Z6782 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z551,Z4974,Z551,Z551⟩,⟨Z1407,(R (R Z5857 u60 60) u124 124),Z1407,Z1407⟩,⟨(R u45 Z2383 45),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3430⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5132,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1528 93),(R (R Z6234 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2555 113),Z7532,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3764,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z941,Z5189,Z941,Z941⟩,⟨(R u93 Z1583 93),(R (R Z6306 u16 16) u80 80),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2612 113)⟩,⟨⟨(R u72 Z180 72),Z4123,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1119 u24 24),Z5421,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1833,(R Z6540 u104 104),Z1833,Z1833⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨Z465,(R (R Z4577 u60 60) u124 124),Z465,Z465⟩,⟨Z1317,(R (R Z5640 u60 60) u124 124),Z1317,Z1317⟩,⟨Z2211,(R Z6840 u104 104),Z2211,Z2211⟩,Z3263⟩,⟨⟨Z585,Z5015,Z585,Z585⟩,⟨Z1442,Z5988,Z1442,Z1442⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3816,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z993,Z5242,Z993,Z993⟩,⟨Z1645,(R (R Z6336 u16 16) u80 80),Z1645,Z1645⟩,(R Z2675 u124 124)⟩,⟨⟨Z264,Z4215,Z264,Z264⟩,⟨Z1166,Z5472,Z1166,Z1166⟩,⟨(R Z1865 u104 104),Z6592,(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u106 Z501 106),Z4904,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1353,(R (R Z5695 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2249,Z6957,Z2249,Z2249⟩,Z3325⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5058,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1484 93),Z6036,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2510 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3861,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1022 88),Z5303,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z6384,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,(R u62 Z2749 62)⟩,⟨⟨(R u102 Z293 102),Z4322,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z5537,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),Z6668,(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,Z3037⟩,⟨⟨Z533,Z4941,Z533,Z533⟩,⟨Z1381,(R (R Z5747 u60 60) u124 124),Z1381,Z1381⟩,⟨(R u45 Z2305 45),(R (R Z7305 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3375⟩,⟨⟨(R Z747 u16 16),Z5104,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1500,(R (R Z6176 u16 16) u80 80),Z1500,Z1500⟩,⟨(R u49 Z2527 49),Z7512,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3963 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1050 29),(R (R Z5360 u60 60) u124 124),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1815,Z6440,Z1815,Z1815⟩,Z2815⟩,⟨⟨(R u103 Z344 103),Z4465,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u88 Z1249 88),Z5593,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R u106 Z2171 106),(R (R Z6791 u16 16) u80 80),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨Z559,Z4980,Z559,Z559⟩,⟨Z1411,Z5865,Z1411,Z1411⟩,⟨(R u45 Z2395 45),(R (R Z7408 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3456⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5142,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1534 93),Z6252,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2575,Z7550,Z2575,Z2575⟩,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3732,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z906,Z5151,Z906,Z906⟩,⟨(R u29 Z1556 29),Z6270,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2586 49),(R Z7587 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z161,Z4069,Z161,Z161⟩,⟨(R u93 Z1077 93),(R (R Z5379 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1822,(R Z6504 u104 104),Z1822,Z1822⟩,Z2822⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R (R Z4502 u60 60) u124 124),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1278,Z5602,Z1278,Z1278⟩,⟨(R (R u106 Z2183 106) u110 110),Z6801,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z564,(R (R Z4988 u60 60) u124 124),Z564,Z564⟩,⟨Z1416,Z5960,Z1416,Z1416⟩,⟨(R u109 Z2412 109),(R (R Z7416 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3773,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z962,Z5209,Z962,Z962⟩,⟨(R u93 Z1594 93),(R (R Z6313 u16 16) u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2617 113)⟩,⟨⟨(R u72 Z186 72),Z4148,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u88 Z1132 88),Z5438,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1838,Z6552,Z1838,Z1838⟩,(R u88 Z2870 88)⟩,⟨⟨Z486,(R (R Z4684 u60 60) u124 124),Z486,Z486⟩,⟨Z1327,(R (R Z5647 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2225,(R Z6873 u64 64),Z2225,Z2225⟩,(R (R Z3312 u124 124) u126 126)⟩,⟨⟨Z599,Z5042,Z599,Z599⟩,⟨(R Z1462 u124 124),Z6002,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u110 110),(R (R Z7451 u16 16) u80 80),(R (R (R Z2487 u80 80) u104 104) u110 110),(R (R (R Z2487 u80 80) u104 104) u110 110)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3829,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1004,(R (R Z5255 u60 60) u124 124),Z1004,Z1004⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2680 u124 124)⟩,⟨⟨(R u72 Z275 72),(R (R Z4243 u60 60) u124 124),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u88 Z1175 88),Z5499,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R (R Z1894 u38 38) u39 39),(R Z6616 u104 104),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,(R (R Z2970 u42 42) u60 60)⟩,⟨⟨Z512,Z4915,Z512,Z512⟩,⟨Z1358,Z5704,Z1358,Z1358⟩,⟨(R u106 Z2270 106),Z7088,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3331⟩,⟨⟨Z671,Z5068,Z671,Z671⟩,⟨(R u93 Z1489 93),Z6080,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2515 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3875,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1027 88),(R (R Z5311 u60 60) u124 124),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1765,Z6406,Z1765,Z1765⟩,(R u102 Z2772 102)⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4350,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u88 Z1236 88),(R (R Z5548 u60 60) u124 124),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R (R (R Z2052 u8 8) u38 38) u39 39),Z6694,(R (R (R Z2052 u8 8) u38 38) u39 39),(R (R (R Z2052 u8 8) u38 38) u39 39)⟩,(R Z3046 u124 124)⟩,⟨⟨Z543,Z4956,Z543,Z543⟩,⟨Z1391,(R (R Z5780 u60 60) u124 124),Z1391,Z1391⟩,⟨(R u109 Z2323 109),Z7314,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3385⟩,⟨⟨(R Z773 u80 80),Z5117,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1505 29),(R Z6204 u104 104),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2532 49),(R Z7521 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3741,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z927,Z5179,Z927,Z927⟩,⟨(R u29 Z1566 29),Z6284,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2590 49),(R Z7733 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z165,Z4100,Z165,Z165⟩,⟨Z1095,Z5408,Z1095,Z1095⟩,⟨Z1826,Z6516,Z1826,Z1826⟩,(R u103 Z2833 103)⟩,⟨⟨(R u1 Z414 1),Z4534,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1293 93),Z5607,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2189,Z6812,Z2189,Z2189⟩,Z3246⟩,⟨⟨Z569,Z4997,Z569,Z569⟩,⟨Z1424,(R (R Z5970 u16 16) u80 80),Z1424,Z1424⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3794,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z984,Z5221,Z984,Z984⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R (R Z6320 u16 16) u80 80) u104 104),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R Z2649 u60 60)⟩,⟨⟨(R u1 Z207 1),(R (R Z4179 u60 60) u124 124),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 Z1136 88),Z5449,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1852,(R Z6572 u104 104),Z1852,Z1852⟩,(R u88 Z2879 88)⟩,⟨⟨(R u106 Z492 106),(R (R Z4700 u60 60) u124 124),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1344,Z5658,Z1344,Z1344⟩,⟨Z2237,(R (R Z6944 u16 16) u80 80),Z2237,Z2237⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨Z611,Z5047,Z611,Z611⟩,⟨(R u29 Z1468 29),Z6012,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2494 49),(R (R Z7455 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3847,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1014 u24 24),Z5271,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6352,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2714 113)⟩,⟨⟨(R u102 Z283 102),Z4266,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u88 Z1181 88),Z5516,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),Z6636,(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,Z2999⟩,⟨⟨Z518,Z4920,Z518,Z518⟩,⟨Z1369,Z5716,Z1369,Z1369⟩,⟨(R u106 Z2279 106),Z7204,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3339⟩,⟨⟨Z696,Z5083,Z696,Z696⟩,⟨(R u93 Z1493 93),Z6136,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2519 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3879,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1031,Z5335,Z1031,Z1031⟩,⟨(R u103 Z1796 103),(R Z6420 u104 104),(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2787⟩,⟨⟨(R u72 Z331 72),Z4378,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u88 Z1240 88),Z5577,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6770,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R Z3050 u124 124)⟩,⟨⟨Z547,Z4965,Z547,Z547⟩,⟨Z1400,Z5853,Z1400,Z1400⟩,⟨(R u45 Z2333 45),(R (R Z7400 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3422⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5124 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6220,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2552 113),Z7528,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z933,(R (R Z5184 u60 60) u124 124),Z933,Z933⟩,⟨(R u93 Z1580 93),(R (R Z6296 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2603 113),(R Z7769 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u72 Z174 72),(R (R Z4111 u60 60) u124 124),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1116 u24 24),Z5414,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1830,Z6528,Z1830,Z1830⟩,Z2843⟩,⟨⟨(R u65 Z447 65),(R (R Z4543 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1311,Z5616,Z1311,Z1311⟩,⟨Z2199,Z6834,Z2199,Z2199⟩,Z3259⟩,⟨⟨Z579,Z5007,Z579,Z579⟩,⟨(R Z1437 u60 60),Z5978,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R Z2456 u64 64),(R (R Z7438 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3800,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z989,Z5234,Z989,Z989⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z6328 u16 16) u80 80),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R Z2653 u60 60)⟩,⟨⟨(R Z244 u101 101),Z4210,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1146,Z5463,Z1146,Z1146⟩,⟨Z1859,Z6580,Z1859,Z1859⟩,(R u49 Z2895 49)⟩,⟨⟨(R u106 Z498 106),(R (R Z4726 u60 60) u124 124),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1349,(R (R Z5669 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2241,Z6952,Z2241,Z2241⟩,Z3320⟩,⟨⟨(R Z616 u80 80),Z5053,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1475 29),Z6022,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2506 113),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3566⟩⟩,⟨⟨⟨Z87,Z3854,Z87,Z87⟩,⟨Z1019,Z5299,Z1019,Z1019⟩,⟨(R (R Z1734 u38 38) u42 42),Z6368,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,(R u62 Z2736 62)⟩,⟨⟨(R u102 (R u72 Z288 72) 102),(R (R Z4302 u60 60) u124 124),(R u102 (R u72 Z288 72) 102),(R u102 (R u72 Z288 72) 102)⟩,⟨Z1200,Z5528,Z1200,Z1200⟩,⟨(R u103 Z2022 103),Z6648,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z3018⟩,⟨⟨Z525,(R (R Z4934 u60 60) u124 124),Z525,Z525⟩,⟨Z1376,Z5742,Z1376,Z1376⟩,⟨(R u45 Z2297 45),(R (R Z7296 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3359⟩,⟨⟨(R Z722 u110 110),Z5097,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u93 Z1497 93),Z6172,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2524 49),Z7495,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3883,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1035,(R (R Z5349 u60 60) u124 124),Z1035,Z1035⟩,⟨Z1800,Z6432,Z1800,Z1800⟩,Z2802⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4454,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u88 (R u72 Z1244 72) 88),(R (R Z5585 u60 60) u124 124),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u106 Z2164 106),(R (R Z6783 u16 16) u80 80),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z555,Z4975,Z555,Z555⟩,⟨Z1408,Z5859,Z1408,Z1408⟩,⟨(R u45 Z2385 45),(R (R Z7404 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3434⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5133,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1529 93),(R (R Z6236 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2556 113),Z7533,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3765,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z943,(R (R Z5191 u60 60) u124 124),Z943,Z943⟩,⟨(R u93 Z1590 93),(R (R Z6308 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2613 113)⟩,⟨⟨Z181,Z4124,Z181,Z181⟩,⟨(R Z1121 u24 24),Z5425,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1834,Z6542,Z1834,Z1834⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨Z471,(R (R Z4579 u60 60) u124 124),Z471,Z471⟩,⟨Z1321,Z5642,Z1321,Z1321⟩,⟨Z2212,Z6841,Z2212,Z2212⟩,Z3298⟩,⟨⟨(R Z586 u16 16),Z5016,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1445,Z5992,Z1445,Z1445⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7444 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3820,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z997,Z5243,Z997,Z997⟩,⟨(R u88 Z1647 88),(R (R Z6340 u16 16) u80 80),(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R Z2676 u124 124)⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4231,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1167,Z5494,Z1167,Z1167⟩,⟨(R Z1866 u104 104),Z6596,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u113 Z2933 113)⟩,⟨⟨Z502,Z4907,Z502,Z502⟩,⟨Z1354,Z5698,Z1354,Z1354⟩,⟨Z2251,(R Z6958 u64 64),Z2251,Z2251⟩,Z3326⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5059,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1485 93),Z6052,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2511 113),(R (R Z7472 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3866,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1023,(R (R Z5304 u60 60) u124 124),Z1023,Z1023⟩,⟨(R u102 Z1750 102),Z6386,(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u62 Z2752 62)⟩,⟨⟨Z300,Z4325,Z300,Z300⟩,⟨(R u88 Z1232 88),(R (R Z5539 u60 60) u124 124),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),Z6676,(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,Z3038⟩,⟨⟨Z536,Z4942,Z536,Z536⟩,⟨Z1382,(R (R Z5751 u60 60) u124 124),Z1382,Z1382⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3378⟩,⟨⟨(R Z748 u16 16),Z5109,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1501 29),Z6180,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2528 49),Z7515,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4052,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1051 29),Z5368,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1818,Z6444,Z1818,Z1818⟩,(R u103 Z2816 103)⟩,⟨⟨(R u103 Z345 103),Z4471,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1254,Z5594,Z1254,Z1254⟩,⟨(R u106 Z2176 106),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨Z560,Z4981,Z560,Z560⟩,⟨Z1412,(R (R Z5867 u60 60) u124 124),Z1412,Z1412⟩,⟨(R u45 Z2398 45),(R (R Z7409 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3458⟩,⟨⟨Z883,Z5143,Z883,Z883⟩,⟨(R Z1552 u126 126),Z6256,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2576 49),Z7555,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z907,(R (R Z5154 u60 60) u124 124),Z907,Z907⟩,⟨(R u29 Z1557 29),Z6272,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2587 49),(R Z7622 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z162 u8 8),Z4076,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u93 Z1082 93),Z5381,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1823,Z6508,Z1823,Z1823⟩,(R u103 Z2823 103)⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),(R (R Z4503 u60 60) u124 124),(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨(R u93 Z1281 93),Z5603,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z6805 u64 64),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z565,Z4990,Z565,Z565⟩,⟨Z1418,Z5964,Z1418,Z1418⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7417 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3774,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z967,Z5217,Z967,Z967⟩,⟨(R u93 Z1595 93),(R (R Z6314 u16 16) u80 80),(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2626⟩,⟨⟨Z191,Z4167,Z191,Z191⟩,⟨(R u88 Z1133 88),Z5439,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1846,Z6554,Z1846,Z1846⟩,Z2871⟩,⟨⟨Z488,Z4694,Z488,Z488⟩,⟨Z1328,Z5649,Z1328,Z1328⟩,⟨Z2230,Z6903,Z2230,Z2230⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨Z600,Z5043,Z600,Z600⟩,⟨(R Z1463 u124 124),Z6004,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u49 Z2490 49),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1005,Z5263,Z1005,Z1005⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2681⟩,⟨⟨(R u72 Z276 72),(R (R Z4244 u60 60) u124 124),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u88 Z1177 88),(R (R Z5500 u60 60) u124 124),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u102 Z1969 102),(R Z6620 u104 104),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u106 Z2982 106)⟩,⟨⟨Z513,Z4916,Z513,Z513⟩,⟨Z1359,(R (R Z5706 u60 60) u124 124),Z1359,Z1359⟩,⟨(R u106 Z2272 106),(R (R Z7188 u16 16) u80 80),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3333⟩,⟨⟨(R Z692 u16 16),Z5069,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1490 93),Z6092,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2516 113),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3876,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1028 88),Z5322,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R Z1787 u39 39),Z6408,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u102 Z2776 102)⟩,⟨⟨(R u72 Z328 72),(R (R Z4357 u60 60) u124 124),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u88 (R u72 Z1237 72) 88),Z5550,(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨(R (R (R Z2053 u8 8) u38 38) u39 39),Z6696,(R (R (R Z2053 u8 8) u38 38) u39 39),(R (R (R Z2053 u8 8) u38 38) u39 39)⟩,(R Z3047 u124 124)⟩,⟨⟨Z544,Z4960,Z544,Z544⟩,⟨Z1394,(R (R Z5783 u60 60) u124 124),Z1394,Z1394⟩,⟨(R u109 Z2324 109),Z7318,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3412⟩,⟨⟨(R Z774 u80 80),Z5121,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1506 29),Z6208,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2549 113),Z7524,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z930,(R (R Z5180 u60 60) u124 124),Z930,Z930⟩,⟨(R u29 Z1567 29),Z6288,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2591 49),Z7734,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z166 u8 8),Z4101,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1101,(R (R Z5409 u60 60) u124 124),Z1101,Z1101⟩,⟨Z1827,Z6518,Z1827,Z1827⟩,Z2835⟩,⟨⟨(R u1 Z420 1),Z4538,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1299 93),Z5611,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2193,Z6813,Z2193,Z2193⟩,Z3255⟩,⟨⟨Z573,(R (R Z4999 u60 60) u124 124),Z573,Z573⟩,⟨Z1425,(R (R Z5972 u16 16) u80 80),Z1425,Z1425⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7434 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3795,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z985,Z5230,Z985,Z985⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z6321 u16 16) u80 80),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R Z2650 u60 60)⟩,⟨⟨(R u65 Z221 65),(R (R Z4180 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1137 88),(R (R Z5451 u60 60) u124 124),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1853,Z6574,Z1853,Z1853⟩,(R u88 Z2881 88)⟩,⟨⟨(R u106 Z495 106),(R (R Z4710 u60 60) u124 124),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1345,Z5659,Z1345,Z1345⟩,⟨Z2238,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2238,Z2238⟩,Z3317⟩,⟨⟨(R Z612 u80 80),(R (R Z5048 u60 60) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1470 29),Z6016,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2496 49),(R (R Z7459 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3848,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1016 88),(R (R Z5274 u60 60) u124 124),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6358,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2720 113)⟩,⟨⟨(R u72 Z284 72),Z4270,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u88 Z1183 88),Z5517,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),Z6638,(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110)⟩,Z3011⟩,⟨⟨Z519,Z4927,Z519,Z519⟩,⟨Z1370,Z5738,Z1370,Z1370⟩,⟨(R u106 Z2281 106),Z7205,(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3351⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R (R Z5085 u60 60) u124 124),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u93 Z1494 93),(R Z6140 u104 104),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2521 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3880,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1032 88),(R (R Z5337 u60 60) u124 124),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u103 Z1797 103),Z6424,(R u103 Z1797 103),(R u103 Z1797 103)⟩,Z2791⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4406,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u88 (R u72 Z1241 72) 88),(R (R Z5578 u60 60) u124 124),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z6779 u16 16) u80 80),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,Z3051⟩,⟨⟨Z548,Z4968,Z548,Z548⟩,⟨Z1403,(R (R Z5854 u60 60) u124 124),Z1403,Z1403⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z7401 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3424⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5126,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6224,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2553 113),Z7529,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z934,Z5186,Z934,Z934⟩,⟨(R u93 Z1581 93),(R (R Z6298 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2604 113),(R Z7797 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z175,(R (R Z4112 u60 60) u124 124),Z175,Z175⟩,⟨(R Z1117 u24 24),(R (R Z5416 u60 60) u124 124),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1831,Z6534,Z1831,Z1831⟩,Z2846⟩,⟨⟨Z455,(R (R Z4544 u60 60) u124 124),Z455,Z455⟩,⟨Z1315,Z5638,Z1315,Z1315⟩,⟨Z2205,(R Z6838 u64 64),Z2205,Z2205⟩,Z3260⟩,⟨⟨Z580,(R (R Z5009 u60 60) u124 124),Z580,Z580⟩,⟨Z1440,Z5980,Z1440,Z1440⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7439 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3811,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z991,Z5236,Z991,Z991⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z6330 u16 16) u80 80),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R Z2654 u60 60)⟩,⟨⟨Z247,Z4211,Z247,Z247⟩,⟨Z1148,Z5467,Z1148,Z1148⟩,⟨Z1860,Z6584,Z1860,Z1860⟩,(R u49 Z2902 49)⟩,⟨⟨Z499,(R (R Z4727 u60 60) u124 124),Z499,Z499⟩,⟨Z1350,Z5693,Z1350,Z1350⟩,⟨Z2242,Z6953,Z2242,Z2242⟩,Z3321⟩,⟨⟨(R Z617 u80 80),(R (R Z5055 u60 60) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1477 29),Z6024,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2507 113),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3572⟩⟩,⟨⟨⟨Z88,Z3855,Z88,Z88⟩,⟨(R u88 Z1020 88),(R (R Z5300 u60 60) u124 124),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R Z1735 u38 38),Z6376,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u62 Z2743 62)⟩,⟨⟨(R u102 (R u72 Z289 72) 102),Z4314,(R u102 (R u72 Z289 72) 102),(R u102 (R u72 Z289 72) 102)⟩,⟨(R u88 Z1228 88),(R (R Z5529 u60 60) u124 124),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u104 104),Z6664,(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104)⟩,(R Z3023 u60 60)⟩,⟨⟨Z530,Z4936,Z530,Z530⟩,⟨Z1378,(R (R Z5744 u60 60) u124 124),Z1378,Z1378⟩,⟨(R u45 Z2298 45),(R (R Z7298 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3372⟩,⟨⟨Z724,(R (R Z5099 u60 60) u124 124),Z724,Z724⟩,⟨(R u93 Z1498 93),(R (R Z6173 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2525 49),Z7496,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1039,Z5353,Z1039,Z1039⟩,⟨(R u103 Z1808 103),Z6434,(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2805⟩,⟨⟨(R u103 Z341 103),(R (R Z4458 u60 60) u124 124),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u88 (R u72 Z1246 72) 88),Z5587,(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨(R u106 Z2165 106),(R (R Z6784 u16 16) u80 80),(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨Z556,(R (R Z4976 u60 60) u124 124),Z556,Z556⟩,⟨Z1409,(R (R Z5861 u60 60) u124 124),Z1409,Z1409⟩,⟨(R u45 Z2386 45),(R (R Z7405 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3451⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5135 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1531 93),Z6238,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2557 113),Z7546,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3767,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z957,Z5203,Z957,Z957⟩,⟨(R u93 Z1591 93),(R (R Z6309 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2614 113)⟩,⟨⟨Z182,Z4126,Z182,Z182⟩,⟨(R u88 Z1122 88),Z5426,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1835,Z6544,Z1835,Z1835⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨Z476,(R (R Z4580 u60 60) u124 124),Z476,Z476⟩,⟨Z1322,Z5643,Z1322,Z1322⟩,⟨Z2219,(R Z6848 u104 104),Z2219,Z2219⟩,Z3299⟩,⟨⟨Z593,Z5017,Z593,Z593⟩,⟨Z1451,Z5994,Z1451,Z1451⟩,⟨Z2467,(R (R (R Z7445 u16 16) u80 80) u104 104),Z2467,Z2467⟩,Z3506⟩⟩,⟨⟨⟨Z61,Z3821,Z61,Z61⟩,⟨Z998,(R (R Z5244 u60 60) u124 124),Z998,Z998⟩,⟨(R u88 Z1650 88),(R (R Z6341 u16 16) u80 80),(R u88 Z1650 88),(R u88 Z1650 88)⟩,Z2677⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4232,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1169 u24 24),Z5495,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1867 u104 104),(R Z6604 u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2946⟩,⟨⟨(R u106 Z503 106),Z4908,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1355,(R (R Z5699 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2260,(R (R Z7068 u16 16) u80 80),Z2260,Z2260⟩,Z3327⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5060,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1486 93),Z6060,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2512 113),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3868,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1024,Z5306,Z1024,Z1024⟩,⟨(R u102 Z1751 102),Z6388,(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R Z2757 u38 38)⟩,⟨⟨Z314,Z4326,Z314,Z314⟩,⟨(R u88 (R u72 Z1233 72) 88),Z5541,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u103 (R Z2029 u101 101) 103),Z6680,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,Z3042⟩,⟨⟨Z539,Z4947,Z539,Z539⟩,⟨Z1383,Z5775,Z1383,Z1383⟩,⟨(R u109 Z2318 109),Z7307,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3380⟩,⟨⟨Z767,Z5110,Z767,Z767⟩,⟨(R u29 Z1502 29),Z6184,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2529 49),Z7516,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4055,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1057 29),(R (R Z5370 u60 60) u124 124),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1819,(R Z6448 u64 64),Z1819,Z1819⟩,Z2818⟩,⟨⟨(R u103 Z346 103),Z4494,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 Z1255 29),(R (R Z5595 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 Z2177 106),Z6793,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3211⟩,⟨⟨Z561,Z4985,Z561,Z561⟩,⟨Z1413,(R (R Z5870 u60 60) u124 124),Z1413,Z1413⟩,⟨(R u109 Z2409 109),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3460⟩,⟨⟨Z894,Z5144,Z894,Z894⟩,⟨Z1553,Z6260,Z1553,Z1553⟩,⟨(R u49 Z2577 49),(R Z7556 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3735,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z920,Z5156,Z920,Z920⟩,⟨(R u29 Z1564 29),Z6276,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2588 49),(R Z7722 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z163 u8 8),Z4079,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u93 Z1083 93),Z5404,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1824,Z6510,Z1824,Z1824⟩,(R u103 Z2827 103)⟩,⟨⟨Z406,(R (R Z4504 u60 60) u124 124),Z406,Z406⟩,⟨(R u93 Z1286 93),Z5604,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u106 Z2185 106) u110 110),Z6807,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,Z3242⟩,⟨⟨Z567,Z4991,Z567,Z567⟩,⟨Z1419,Z5966,Z1419,Z1419⟩,⟨(R u109 Z2420 109),(R (R Z7419 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3488⟩⟩,⟨⟨⟨Z35,Z3787,Z35,Z35⟩,⟨Z979,Z5218,Z979,Z979⟩,⟨Z1604,(R (R Z6316 u16 16) u80 80),Z1604,Z1604⟩,Z2628⟩,⟨⟨Z194,Z4168,Z194,Z194⟩,⟨(R u88 Z1134 88),(R (R Z5440 u60 60) u124 124),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1847,Z6556,Z1847,Z1847⟩,(R u88 Z2873 88)⟩,⟨⟨(R u106 Z489 106),(R (R Z4698 u60 60) u124 124),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1335,(R (R Z5651 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2235,Z6918,Z2235,Z2235⟩,(R Z3314 u126 126)⟩,⟨⟨Z605,(R (R Z5044 u60 60) u124 124),Z605,Z605⟩,⟨(R Z1464 u124 124),Z6006,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u49 Z2491 49),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3842,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1009,(R (R Z5265 u60 60) u124 124),Z1009,Z1009⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2682 49)⟩,⟨⟨(R u102 (R u72 Z277 72) 102),Z4254,(R u102 (R u72 Z277 72) 102),(R u102 (R u72 Z277 72) 102)⟩,⟨(R u88 Z1179 88),(R (R Z5503 u60 60) u124 124),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),Z6630,(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110)⟩,(R u106 Z2992 106)⟩,⟨⟨Z515,Z4917,Z515,Z515⟩,⟨Z1360,Z5711,Z1360,Z1360⟩,⟨Z2275,(R (R Z7200 u16 16) u80 80),Z2275,Z2275⟩,Z3335⟩,⟨⟨(R Z694 u16 16),(R (R Z5070 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z6112 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2517 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3877,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1029,(R (R Z5324 u60 60) u124 124),Z1029,Z1029⟩,⟨(R Z1788 u39 39),Z6412,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u102 Z2779 102)⟩,⟨⟨(R u72 Z329 72),(R (R Z4358 u60 60) u124 124),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u88 Z1238 88),Z5573,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R (R Z2055 u8 8) u39 39),Z6704,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,(R Z3048 u124 124)⟩,⟨⟨Z545,Z4961,Z545,Z545⟩,⟨Z1395,Z5785,Z1395,Z1395⟩,⟨(R (R u109 (R Z2328 u101 101) 109) u110 110),Z7323,(R (R u109 (R Z2328 u101 101) 109) u110 110),(R (R u109 (R Z2328 u101 101) 109) u110 110)⟩,Z3415⟩,⟨⟨Z776,Z5122,Z776,Z776⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6212,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2550 113),Z7525,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z931,Z5182,Z931,Z931⟩,⟨(R u29 Z1568 29),(R (R Z6293 u16 16) u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2600,(R Z7741 u104 104),Z2600,Z2600⟩⟩,⟨⟨(R Z167 u8 8),(R (R Z4109 u60 60) u124 124),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1105,Z5411,Z1105,Z1105⟩,⟨Z1828,Z6520,Z1828,Z1828⟩,Z2840⟩,⟨⟨(R u65 Z434 65),(R (R Z4541 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1307,Z5613,Z1307,Z1307⟩,⟨Z2197,(R Z6817 u64 64),Z2197,Z2197⟩,Z3257⟩,⟨⟨Z574,Z5002,Z574,Z574⟩,⟨Z1427,Z5974,Z1427,Z1427⟩,⟨(R u109 Z2424 109),(R (R Z7435 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3797,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z986,Z5231,Z986,Z986⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6322 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2651⟩,⟨⟨(R u65 Z226 65),Z4190,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1138,Z5459,Z1138,Z1138⟩,⟨Z1854,Z6576,Z1854,Z1854⟩,(R u88 Z2884 88)⟩,⟨⟨Z496,(R (R Z4712 u60 60) u124 124),Z496,Z496⟩,⟨Z1347,(R (R Z5660 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2239,Z6948,Z2239,Z2239⟩,Z3318⟩,⟨⟨(R Z613 u80 80),Z5050,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1473 29),Z6018,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2497 49),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3849,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1017,Z5276,Z1017,Z1017⟩,⟨Z1712,Z6360,Z1712,Z1712⟩,(R Z2731 u101 101)⟩,⟨⟨(R u72 Z285 72),Z4293,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u88 Z1184 88),(R (R Z5518 u60 60) u124 124),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),Z6640,(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,Z3012⟩,⟨⟨Z522,Z4931,Z522,Z522⟩,⟨Z1374,Z5739,Z1374,Z1374⟩,⟨(R u106 Z2283 106),Z7213,(R u106 Z2283 106),(R u106 Z2283 106)⟩,Z3352⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z5089,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u93 Z1495 93),Z6144,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2522,Z7490,Z2522,Z2522⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1033 88),Z5342,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u103 Z1798 103),Z6426,(R u103 Z1798 103),(R u103 Z1798 103)⟩,Z2794⟩,⟨⟨(R u72 Z334 72),(R (R Z4410 u60 60) u124 124),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u88 Z1242 88),Z5580,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z6780 u16 16) u80 80),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z550,Z4973,Z550,Z550⟩,⟨Z1406,Z5856,Z1406,Z1406⟩,⟨Z2382,(R (R Z7402 u16 16) u80 80),Z2382,Z2382⟩,Z3427⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5128,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1527 93),Z6228,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2554 113),(R Z7530 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z936,(R (R Z5187 u60 60) u124 124),Z936,Z936⟩,⟨(R u93 Z1582 93),(R (R Z6300 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2605 113)⟩,⟨⟨(R u72 Z178 72),Z4117,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R Z1118 u24 24),Z5420,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1832,Z6536,Z1832,Z1832⟩,Z2852⟩,⟨⟨Z459,Z4567,Z459,Z459⟩,⟨Z1316,Z5639,Z1316,Z1316⟩,⟨Z2209,Z6839,Z2209,Z2209⟩,Z3261⟩,⟨⟨Z581,Z5011,Z581,Z581⟩,⟨Z1441,Z5986,Z1441,Z1441⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7442 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3813,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z992,Z5237,Z992,Z992⟩,⟨(R u88 Z1641 88),(R (R Z6332 u16 16) u80 80),(R u88 Z1641 88),(R u88 Z1641 88)⟩,Z2660⟩,⟨⟨Z255,Z4213,Z255,Z255⟩,⟨Z1160,(R (R Z5470 u60 60) u124 124),Z1160,Z1160⟩,⟨Z1864,Z6588,Z1864,Z1864⟩,(R u49 Z2908 49)⟩,⟨⟨(R u106 Z500 106),(R (R Z4728 u60 60) u124 124),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1352,Z5694,Z1352,Z1352⟩,⟨Z2247,Z6955,Z2247,Z2247⟩,Z3323⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5057,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z6028 u64 64),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2509 113),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3856,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1021 88),Z5302,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R Z1736 u42 42),Z6378,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u62 Z2745 62)⟩,⟨⟨(R u102 Z291 102),Z4317,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u88 Z1229 88),Z5536,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u104 104),Z6666,(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104)⟩,Z3025⟩,⟨⟨Z531,Z4940,Z531,Z531⟩,⟨Z1380,Z5746,Z1380,Z1380⟩,⟨(R u45 Z2301 45),(R (R Z7301 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3373⟩,⟨⟨(R Z745 u16 16),Z5101,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1499 93),(R (R Z6174 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2526 49),(R Z7500 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1044 29),Z5358,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1809 103),Z6436,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R Z2810 u39 39)⟩,⟨⟨(R u103 Z342 103),(R (R Z4460 u60 60) u124 124),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u88 (R u72 Z1247 72) 88),Z5592,(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨(R u106 Z2166 106),(R (R Z6787 u16 16) u80 80),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨Z557,Z4978,Z557,Z557⟩,⟨Z1410,(R (R Z5863 u60 60) u124 124),Z1410,Z1410⟩,⟨(R u45 Z2394 45),(R (R Z7407 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3452⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5137,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1532 93),Z6244,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2558 113),Z7548,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3769,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z959,(R (R Z5205 u60 60) u124 124),Z959,Z959⟩,⟨(R u93 Z1592 93),(R (R Z6310 u16 16) u80 80),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2615 113)⟩,⟨⟨(R u72 Z184 72),Z4134,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u88 Z1124 88),(R (R Z5428 u60 60) u124 124),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1836,Z6546,Z1836,Z1836⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R Z481 u42 42),(R (R Z4682 u60 60) u124 124),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1323,(R (R Z5644 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2223,Z6849,Z2223,Z2223⟩,Z3300⟩,⟨⟨Z594,(R (R Z5018 u60 60) u124 124),Z594,Z594⟩,⟨Z1460,Z5996,Z1460,Z1460⟩,⟨(R (R (R Z2483 u80 80) u104 104) u110 110),(R (R Z7446 u16 16) u80 80),(R (R (R Z2483 u80 80) u104 104) u110 110),(R (R (R Z2483 u80 80) u104 104) u110 110)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z999,Z5246,Z999,Z999⟩,⟨(R Z1655 u80 80),(R (R Z6342 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R Z2678 u124 124)⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4238,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1170 u24 24),(R (R Z5496 u60 60) u124 124),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1869 u104 104),(R Z6608 u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u62 Z2953 62)⟩,⟨⟨(R u106 Z504 106),Z4910,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1356,Z5701,Z1356,Z1356⟩,⟨(R (R Z2266 u42 42) u60 60),(R (R Z7080 u16 16) u80 80),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,Z3328⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5061,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1487 93),Z6068,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2513 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3873,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1025,(R (R Z5307 u60 60) u124 124),Z1025,Z1025⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6392,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,(R u102 Z2763 102)⟩,⟨⟨Z317,Z4345,Z317,Z317⟩,⟨(R u88 Z1234 88),Z5545,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨Z2047,Z6690,Z2047,Z2047⟩,Z3043⟩,⟨⟨Z541,(R (R Z4949 u60 60) u124 124),Z541,Z541⟩,⟨Z1388,(R (R Z5776 u60 60) u124 124),Z1388,Z1388⟩,⟨(R u109 Z2320 109),Z7309,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3382⟩,⟨⟨(R Z771 u80 80),(R (R Z5112 u60 60) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1503 29),Z6192,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2530 49),Z7517,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3639⟩⟩,⟨⟨⟨Z139,Z4056,Z139,Z139⟩,⟨(R u93 Z1070 93),Z5376,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1820,Z6496,Z1820,Z1820⟩,(R u103 Z2819 103)⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z4498,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u29 Z1260 29),Z5597,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u106 Z2178 106),Z6795,(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3229⟩,⟨⟨Z562,Z4986,Z562,Z562⟩,⟨Z1414,Z5874,Z1414,Z1414⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7412 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3462⟩,⟨⟨Z900,(R (R Z5145 u60 60) u124 124),Z900,Z900⟩,⟨(R u29 Z1554 29),(R Z6264 u104 104),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2578 49),Z7582,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3724⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25461 ok25461)
