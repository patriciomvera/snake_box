import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s29070 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1597456) (lf 140753998577782) (lf 57349)) (node (lf 130304007577765) (lf 786448) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724033677) (lf 9371864822732938641460) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980533461) (lf 107760394633284) (lf 16980533461) (lf 16980533461))) (node (node (lf 13355901063) (lf 95668450885678) (lf 13355901063) (lf 13355901063)) (node (lf 6936804533563976614036) (lf 112155286831134) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108007568553951382) (lf 2031680) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1711436586065690716) (lf 1044909887320686600) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 46732801122309) (lf 1135019269370642508) (lf 46732801122309) (lf 46732801122309)) (node (lf 12685058221) (lf 109958679560232) (lf 12685058221) (lf 12685058221)) (node (lf 1876131) (lf 138552693194836) (lf 1876131) (lf 1876131)) (node (lf 3408159) (lf 7305658332095684329492) (lf 3408159) (lf 3408159))) (node (node (lf 29139809902597) (lf 16643325968) (lf 29139809902597) (lf 29139809902597)) (node (lf 1035937878814244998) (lf 1144008871808598060) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 128108541542600) (lf 1130531059349127182) (lf 128108541542600) (lf 128108541542600)) (node (lf 3277145) (lf 1153049058962374692) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1335431) (lf 107214061027358) (lf 9076861041537218084932) (lf 1335431)) (node (lf 97318524510351) (lf 138546787516432) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535388905489) (lf 1135006070466281524) (lf 44535388905489) (lf 44535388905489)) (node (lf 1135043460841767092) (lf 138002668650576) (lf 1135043460841767092) (lf 1135043460841767092))) (node (node (lf 109960357789828) (lf 107214464090164) (lf 109960357789828) (lf 109960357789828)) (node (lf 105015642742935) (lf 1135019264605519902) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810643) (lf 138546787516480) (lf 1810643) (lf 1810643)) (node (lf 140203773386943) (lf 6051207674188580175886) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12147925125) (lf 16913031292) (lf 12147925125) (lf 12147925125)) (node (lf 12819292335) (lf 139646433230888) (lf 12819292335) (lf 12819292335)) (node (lf 6778560549) (lf 139654889193596) (lf 6778560549) (lf 6778560549)) (node (lf 3244331) (lf 7231871356900223533078) (lf 3244331) (lf 3244331))) (node (node (lf 1368103) (lf 11677319184) (lf 1368103) (lf 1368103)) (node (lf 57730333745221) (lf 136351119310894) (lf 57730333745221) (lf 57730333745221)) (node (lf 68727060930605) (lf 140754333892628) (lf 68727060930605) (lf 68727060930605)) (node (lf 3342691) (lf 7305793449980110340134) (lf 3342691) (lf 3342691)))) (node (node (node (lf 4630683653) (lf 13087014942) (lf 4630683653) (lf 4630683653)) (node (lf 8781505959233624260750) (lf 94562295316510) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295916691) (lf 1117004869988352054) (lf 14295916691) (lf 14295916691)) (node (lf 136905775440055) (lf 140754334580840) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 11610988683) (lf 1144021519950659638) (lf 11610988683) (lf 11610988683)) (node (lf 12416639157) (lf 117655261069342) (lf 12416639157) (lf 12416639157)) (node (lf 8389369933) (lf 1144024264971386952) (lf 8389369933) (lf 8389369933)) (node (lf 3219847) (lf 7305658328797149446158) (lf 3219847) (lf 3219847))) (node (node (lf 118209782145171) (lf 117660831318102) (lf 118209782145171) (lf 118209782145171)) (node (lf 1663171) (lf 9297978762848117375020) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 1144052852273938528) (lf 7047274535) (lf 7047274535)) (node (lf 3391803) (lf 140749300744214) (lf 3391803) (lf 3391803))) (node (node (lf 31338833174537) (lf 100059853537296) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107132035209) (lf 138550143057966) (lf 128107132035209) (lf 128107132035209)) (node (lf 1135037413527748780) (lf 1130512369261789222) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3482023) (lf 8781587019075087368230) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617319431) (lf 1335336) (lf 2617319431) (lf 2617319431)) (node (lf 1482805) (lf 1135002771930857502) (lf 1482805) (lf 1482805)) (node (lf 65426915254343) (lf 1144014369366736950) (lf 65426915254343) (lf 65426915254343)) (node (lf 16712130793) (lf 96766150770696) (lf 16712130793) (lf 16712130793))) (node (node (lf 95667109314694) (lf 13422362691) (lf 95667109314694) (lf 95667109314694)) (node (lf 1548459) (lf 900815587817930792) (lf 1548459) (lf 1548459)) (node (lf 12986944728738600517712) (lf 963882477960216652) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326217) (lf 7674737325460087685134) (lf 3326217) (lf 3326217))) (node (node (lf 1810573) (lf 109955994861584) (lf 1810573) (lf 1810573)) (node (lf 8412670172896167502018) (lf 11543642156) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15503777959) (lf 140754333794312) (lf 15503777959) (lf 15503777959)) (node (lf 3227975) (lf 891809494249029668) (lf 3227975) (lf 3227975))) (node (node (lf 11745452171) (lf 918844280247222288) (lf 11745452171) (lf 11745452171)) (node (lf 59928551710789) (lf 7822239241346715402292) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129856946281) (lf 17181925552) (lf 62129856946281) (lf 62129856946281)) (node (lf 3506559) (lf 108863463030854) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 90119) (lf 10939531280) (lf 1153049060304551992) (lf 90119)) (node (lf 103915460010125) (lf 17046683664) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960629957) (lf 12080513076) (lf 130306960629957) (lf 130306960629957)) (node (lf 16980582581) (lf 1130534361507938372) (lf 16980582581) (lf 16980582581))) (node (node (lf 22541129293831) (lf 107214061436974) (lf 22541129293831) (lf 22541129293831)) (node (lf 65424767508503) (lf 7516717086) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287348821) (lf 116555749425216) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249050861) (lf 792711609138135052) (lf 17249050861) (lf 17249050861))) (node (node (lf 10182981059645083369476) (lf 786467) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16980091053) (lf 112157702848552) (lf 16980091053) (lf 16980091053)) (node (lf 1892515) (lf 16644751446) (lf 1892515) (lf 1892515)) (node (lf 3178789) (lf 828759098391986196) (lf 3178789) (lf 3178789))) (node (node (lf 55528357404677) (lf 819749693805658128) (lf 55528357404677) (lf 55528357404677)) (node (lf 44535120453701) (lf 1135043457082949676) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449976939) (lf 1130485979774369812) (lf 7449976939) (lf 7449976939)) (node (lf 3391835) (lf 891809494383247398) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597579) (lf 10939269150) (lf 1044949469739286608) (lf 1597579)) (node (lf 131403519221927) (lf 1144052852273938448) (lf 131403519221927) (lf 131403519221927)) (node (lf 62128917192777) (lf 918834384642506806) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826975162455) (lf 1130538760359821392) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 9597722763) (lf 100059853537315) (lf 9597722763) (lf 9597722763)) (node (lf 9076653869361651925158) (lf 786462) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827019) (lf 112163608428616) (lf 1827019) (lf 1827019)) (node (lf 9445881521099197104318) (lf 7305586271203111387150) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 30238650327059) (lf 963886874261880899) (lf 30238650327059) (lf 30238650327059)) (node (lf 1441187619047702584) (lf 783720897457799212) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241477) (lf 136353669840980) (lf 15638241477) (lf 15638241477)) (node (lf 3457325) (lf 8560036930209727168534) (lf 3457325) (lf 3457325))) (node (node (lf 88859811120685952352403462) (lf 1135002771930857488) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852041) (lf 112161863598126) (lf 48933703852041) (lf 48933703852041)) (node (lf 139104127639757) (lf 1130511268676403222) (lf 139104127639757) (lf 139104127639757)) (node (lf 3228009) (lf 8707745999584586399782) (lf 3228009) (lf 3228009)))) (node (node (node (lf 11074084997) (lf 16644333598) (lf 11074084997) (lf 11074084997)) (node (lf 1450158) (lf 94564442800158) (lf 1450158) (lf 1450158)) (node (lf 1744981) (lf 117659958689846) (lf 1744981) (lf 1744981)) (node (lf 135805995245751) (lf 1130538762373087342) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 13758472325) (lf 548928) (lf 13758472325) (lf 13758472325)) (node (lf 136351858475188) (lf 7516979230) (lf 136351858475188) (lf 136351858475188)) (node (lf 16980353229) (lf 116561923440716) (lf 16980353229) (lf 16980353229)) (node (lf 3293443) (lf 8707610878401625505806) (lf 3293443) (lf 3293443))) (node (node (lf 12416376981) (lf 13087146080) (lf 12416376981) (lf 12416376981)) (node (lf 55531042086981) (lf 94564442964012) (lf 55531042086981) (lf 55531042086981)) (node (lf 7986798663) (lf 1130484879457419272) (lf 7986798663) (lf 7986798663)) (node (lf 3440961) (lf 140747555405846) (lf 3440961) (lf 3440961))) (node (node (lf 57728185999397) (lf 136351656099856) (lf 57728185999397) (lf 57728185999397)) (node (lf 1044945627757707400) (lf 963865985285799982) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 69826572574767) (lf 1130534359494672422) (lf 69826572574767) (lf 69826572574767)) (node (lf 3187075) (lf 1071947978161979430) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764852231) (lf 13087014952) (lf 4764852231) (lf 4764852231)) (node (lf 11363464596172608782356) (lf 12080021534) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 65426780905495) (lf 13422362688) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249018089) (lf 7305793433487435923464) (lf 17249018089) (lf 17249018089))) (node (node (lf 44531361898509) (lf 13691543628) (lf 44531361898509) (lf 44531361898509)) (node (lf 2056383) (lf 900819985864507432) (lf 2056383) (lf 2056383)) (node (lf 1585320401457315920) (lf 1135019264605683788) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211535) (lf 8781541969884674048014) (lf 3211535) (lf 3211535))) (node (node (lf 10551960982613777399830) (lf 6442696720) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412670172895966150788) (lf 954857685445673004) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731139051561) (lf 1130511268005314572) (lf 57731139051561) (lf 57731139051561)) (node (lf 3293515) (lf 1107982276363206692) (lf 3293515) (lf 3293515))) (node (node (lf 59926403964965) (lf 136352864206864) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551661581) (lf 9371765743541136310324) (lf 59928551661581) (lf 59928551661581)) (node (lf 1657386792662171728) (lf 138001058037816) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 10939072528) (lf 1107994371796418630) (lf 10939072528) (lf 10939072528))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16643285008) (lf 8560181070686570725444) (lf 77978150488493595035746308)) (node (lf 8707655931444491223180) (lf 1135023662652096528) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8117504253868195217548) (lf 7896161325630509187124) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980418773) (lf 140754334285892) (lf 16980418773) (lf 16980418773))) (node (node (lf 9740061023700435124228) (lf 1144021519413788718) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 93696104730989123407855638) (lf 13422362654) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549291054346977352) (lf 117655261069376) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 2089087) (lf 140749300662284) (lf 2089087) (lf 2089087))) (node (node (lf 14295408787) (lf 917539) (lf 14295408787) (lf 14295408787)) (node (lf 4362592303) (lf 14227767336) (lf 4362592303) (lf 4362592303)) (node (lf 1990851) (lf 2031712) (lf 1990851) (lf 1990851)) (node (lf 3326245) (lf 140749300727828) (lf 3326245) (lf 3326245))) (node (node (lf 88255274414894044026257412) (lf 954857684640038928) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48933703852103) (lf 810743596881182766) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040943819) (lf 1130511268542185492) (lf 16040943819) (lf 16040943819)) (node (lf 3408225) (lf 1071953479478394918) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1089541) (lf 1335326) (lf 9076861048134287851600) (lf 1089541)) (node (lf 96218744414351) (lf 6442778654) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396716465226405969936) (lf 100063074844726) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 13798700558169410289718) (lf 138004682096728) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 909820592747806859) (lf 963877534855512118) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 9076653868811560468630) (lf 17046683678) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056395) (lf 13422559304) (lf 2056395) (lf 2056395)) (node (lf 141304291885304) (lf 8707538820807587446798) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 47832447049751) (lf 116555749425219) (lf 47832447049751) (lf 47832447049751)) (node (lf 175926223028280) (lf 7527082324569524437036) (lf 175926223028280) (lf 175926223028280)) (node (lf 15906676901) (lf 9372081013107238862932) (lf 15906676901) (lf 15906676901)) (node (lf 3391797) (lf 1153012774138593302) (lf 3391797) (lf 3391797))) (node (node (lf 819750800901554310) (lf 918833285130780688) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128106595147973) (lf 918829989012013102) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127590573) (lf 1130534358420930582) (lf 139104127590573) (lf 139104127590573)) (node (lf 3244397) (lf 891803991590617126) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13221601413) (lf 139648916504606) (lf 13221601413) (lf 13221601413)) (node (lf 3557187603) (lf 1144008871808172062) (lf 3557187603) (lf 3557187603)) (node (lf 12544200349672429731860) (lf 138550679928886) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 135805189939383) (lf 792711608869699592) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 17043571204107) (lf 10939662400) (lf 17043571204107) (lf 17043571204107)) (node (lf 1007677) (lf 16643915806) (lf 1007677) (lf 1007677)) (node (lf 6510338135) (lf 16644669516) (lf 6510338135) (lf 6510338135)) (node (lf 3482023) (lf 891809492772634638) (lf 3482023) (lf 3482023))) (node (node (lf 1220745) (lf 139646433230915) (lf 1220745) (lf 1220745)) (node (lf 97926090784102505085681668) (lf 112161729380396) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577798375) (lf 1130511267736879112) (lf 16577798375) (lf 16577798375)) (node (lf 3547567) (lf 7231871364596804927524) (lf 3547567) (lf 3547567))) (node (node (lf 1400875) (lf 112155286831120) (lf 1400875) (lf 1400875)) (node (lf 7181279307) (lf 1135002771931267118) (lf 7181279307) (lf 7181279307)) (node (lf 140203773485231) (lf 138001864065092) (lf 140203773485231) (lf 140203773485231)) (node (lf 3416479) (lf 882806693846089784) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9597689991) (lf 139651063988264) (lf 9597689991) (lf 9597689991)) (node (lf 12148170917) (lf 1135006070465789982) (lf 12148170917) (lf 12148170917)) (node (lf 118211661586583) (lf 954875276826345536) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315186360) (lf 1153029265873731592) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1225023080250834952) (lf 954875276826345539) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1126004373065187498) (lf 136351656099880) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 827459) (lf 1144026463994773580) (lf 827459) (lf 827459)) (node (lf 3178773) (lf 9076861011850404134926) (lf 3178773) (lf 3178773))) (node (node (lf 352291) (lf 139646432690192) (lf 352291) (lf 352291)) (node (lf 12027736542807803314182) (lf 9371900847131911159852) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 108807456308923179341512744) (lf 1130531059214909452) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3244369) (lf 7674728330355460833316) (lf 3244369) (lf 3244369))) (node (node (lf 11068532857727317475340) (lf 954875276826345488) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344827939109294114947084) (lf 98963563216948) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1990867) (lf 1130538758749208632) (lf 1990867) (lf 1990867)) (node (lf 98966985670672) (lf 1071971072335528016) (lf 98966985670672) (lf 98966985670672))))) (node (node (node (node (lf 1335429) (lf 139646432993296) (lf 8707800059272789360708) (lf 1335429)) (node (lf 1433647) (lf 16643784720) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 98963563479092) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135043461781422260) (lf 1130533262130511942) (lf 1135043461781422260) (lf 1135043461781422260))) (node (node (lf 9740205152083120300038) (lf 918841538447507508) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 135802102669479) (lf 963882476215304222) (lf 135802102669479) (lf 135802102669479)) (node (lf 761883) (lf 7516979264) (lf 761883) (lf 761883)) (node (lf 141304358953151) (lf 9076861010750892507148) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1482901) (lf 2031811) (lf 1482901) (lf 1482901)) (node (lf 8523341879) (lf 16912449576) (lf 8523341879) (lf 8523341879)) (node (lf 7315726437) (lf 16912449648) (lf 7315726437) (lf 7315726437)) (node (lf 3260711) (lf 6125057705276382412822) (lf 3260711) (lf 3260711))) (node (node (lf 1026919682631049378) (lf 1135001672419213328) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729259986953) (lf 954858784151830574) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930667) (lf 1130531059751780372) (lf 68727060930667) (lf 68727060930667)) (node (lf 3539297) (lf 7674674288259443916838) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4630585349) (lf 116561319460894) (lf 9076861061328427384936) (lf 4630585349)) (node (lf 8781505959783715651750) (lf 139646432772126) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712328) (lf 7896107283534492270646) (lf 1712328) (lf 1712328)) (node (lf 140204444672231) (lf 17181925464) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 9887652990688889487364) (lf 136351656099875) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 35737953558569) (lf 136353669611550) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510321741) (lf 139651399532616) (lf 6510321741) (lf 6510321741)) (node (lf 17249042680) (lf 7305649321597894688782) (lf 17249042680) (lf 17249042680))) (node (node (lf 14429642899) (lf 1144030862041055267) (lf 14429642899) (lf 14429642899)) (node (lf 614467) (lf 9297969755648862617644) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 16643915872) (lf 1892455) (lf 1892455)) (node (lf 3211577) (lf 96767090294806) (lf 3211577) (lf 3211577))) (node (node (lf 8486322024707295297670) (lf 98963563118608) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595147913) (lf 117659421818926) (lf 128106595147913) (lf 128106595147913)) (node (lf 1135037413930598572) (lf 140754334023716) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3309935) (lf 9076689888258703278118) (lf 3309935) (lf 3309935)))) (node (node (node (lf 7231862348606289805445) (lf 109962102112296) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16308936883) (lf 954858784151683102) (lf 16308936883) (lf 16308936883)) (node (lf 14295802005) (lf 963870383332311094) (lf 14295802005) (lf 14295802005)) (node (lf 9150697582724241866934) (lf 792724803009429512) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 25840603750407) (lf 138551552344128) (lf 25840603750407) (lf 25840603750407)) (node (lf 417835) (lf 139654620758046) (lf 417835) (lf 417835)) (node (lf 6376054815) (lf 954875278705459276) (lf 6376054815) (lf 6376054815)) (node (lf 3211529) (lf 1107982274886811662) (lf 3211529) (lf 3211529))) (node (node (lf 101165137297544) (lf 95660598870032) (lf 101165137297544) (lf 101165137297544)) (node (lf 125907840344261) (lf 1117004869317263404) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911047) (lf 1130531058946473992) (lf 16040911047) (lf 16040911047)) (node (lf 3260741) (lf 8560036937906308562980) (lf 3260741) (lf 3260741))) (node (node (lf 90068884478223274941366282) (lf 7516717072) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13758980235) (lf 9372080992216517935150) (lf 13758980235) (lf 13758980235)) (node (lf 131407344877742) (lf 138004279984232) (lf 131407344877742) (lf 131407344877742)) (node (lf 3539325) (lf 140749837828152) (lf 3539325) (lf 3539325)))) (node (node (node (lf 10134610055) (lf 107213927219244) (lf 10134610055) (lf 10134610055)) (node (lf 101716973625493) (lf 100063074762782) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653068439) (lf 14227767360) (lf 135804653068439) (lf 135804653068439)) (node (lf 2089211) (lf 1153030365385375752) (lf 2089211) (lf 2089211))) (node (node (lf 12013707411) (lf 112156629106755) (lf 12013707411) (lf 12013707411)) (node (lf 8389140541) (lf 918844280247222312) (lf 8389140541) (lf 8389140541)) (node (lf 1892581) (lf 117661971955796) (lf 1892581) (lf 1892581)) (node (lf 3162391) (lf 7674584206371291693076) (lf 3162391) (lf 3162391))) (node (node (lf 1400995) (lf 112155286634512) (lf 1400995) (lf 1400995)) (node (lf 118210990497927) (lf 9371909854331165917228) (lf 118210990497927) (lf 118210990497927)) (node (lf 136904835915977) (lf 1130494775464869902) (lf 136904835915977) (lf 136904835915977)) (node (lf 3539285) (lf 8707800041680603316260) (lf 3539285) (lf 3539285))) (node (node (lf 97318390292621) (lf 1135019264605519888) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886871749) (lf 7896125296833490157620) (lf 130305886871749) (lf 130305886871749)) (node (lf 16309182643) (lf 936856480001851419) (lf 16309182643) (lf 16309182643)) (node (lf 109964249595920) (lf 140753059053672) (lf 109964249595920) (lf 109964249595920)))))) (node (node (node (node (node (lf 90117) (lf 116553870237712) (lf 7305793459875714990136) (lf 90117)) (node (lf 103915728511117) (lf 917520) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306960662733) (lf 116560312827956) (lf 130306960662733) (lf 130306960662733)) (node (lf 16980533429) (lf 138001863344196) (lf 16980533429) (lf 16980533429))) (node (node (lf 13356032135) (lf 918829992434565166) (lf 13356032135) (lf 13356032135)) (node (lf 1499191) (lf 524318) (lf 1499191) (lf 1499191)) (node (lf 1108003719927611542) (lf 16912449600) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1711436586065690684) (lf 140746615881736) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1243022085866012676) (lf 14227767363) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1548469) (lf 136352864206888) (lf 1548469) (lf 1548469)) (node (lf 1925351) (lf 139652204838996) (lf 1925351) (lf 1925351)) (node (lf 3473695) (lf 7674593213570546450452) (lf 3473695) (lf 3473695))) (node (node (lf 55528894308389) (lf 138546786926608) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466154191170060422) (lf 136350985486380) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117020816129425608) (lf 1130533258372415502) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3293529) (lf 9076861023945032040484) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1597575) (lf 98966985670686) (lf 1044943972181147718) (lf 1597575)) (node (lf 131403519221931) (lf 139646433361936) (lf 131403519221931) (lf 131403519221931)) (node (lf 62128917192781) (lf 1144013269855240244) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023543) (lf 1130531063778312272) (lf 2023543) (lf 2023543))) (node (node (lf 1138699) (lf 107214464221236) (lf 1138699) (lf 1138699)) (node (lf 135802505322663) (lf 1144026463994478622) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810635) (lf 139646433361984) (lf 1810635) (lf 1810635)) (node (lf 9445881521099734106334) (lf 6124994650483552600078) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14295408773) (lf 17046986878) (lf 14295408773) (lf 14295408773)) (node (lf 17114325175) (lf 16643915816) (lf 17114325175) (lf 17114325175)) (node (lf 13134568226422339960868) (lf 9371909876321398472788) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3309867) (lf 7305658333195195957270) (lf 3309867) (lf 3309867))) (node (node (lf 88858040197222780681601030) (lf 954858784151683088) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166948361) (lf 1135002771931004974) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129722466349) (lf 1130494776001740822) (lf 62129722466349) (lf 62129722466349)) (node (lf 3539301) (lf 7674728331454972461094) (lf 3539301) (lf 3539301)))) (node (node (node (lf 4630814725) (lf 10939662366) (lf 4630814725) (lf 4630814725)) (node (lf 11879694508) (lf 11543085086) (lf 11879694508) (lf 11879694508)) (node (lf 16309215443) (lf 9298077847537477845046) (lf 16309215443) (lf 16309215443)) (node (lf 136905775308983) (lf 1130534364192292972) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 13758472331) (lf 112155286855744) (lf 13758472331) (lf 13758472331)) (node (lf 136901614297269) (lf 136353803845662) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832804045) (lf 1135043458961997896) (lf 14832804045) (lf 14832804045)) (node (lf 3252619) (lf 7674593210272011567118) (lf 3252619) (lf 3252619))) (node (node (lf 963870385950048390) (lf 136353803845699) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1728707) (lf 11543248940) (lf 1728707) (lf 1728707)) (node (lf 7986864231) (lf 138555109113968) (lf 7986864231) (lf 7986864231)) (node (lf 3350935) (lf 7674737329858134196246) (lf 3350935) (lf 3350935))) (node (node (lf 57728185999399) (lf 12214255632) (lf 57728185999399) (lf 57728185999399)) (node (lf 1044949476249747652) (lf 7896161322331974303790) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1957999) (lf 1130517866820010022) (lf 1957999) (lf 1957999)) (node (lf 3252619) (lf 9076734924254977064998) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4764803079) (lf 116561319460904) (lf 4764803079) (lf 4764803079)) (node (lf 31339638464533) (lf 1144009971319816222) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 1144014369366868022) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130745) (lf 1044931879700856840) (lf 16712130745) (lf 16712130745))) (node (node (lf 11678113930) (lf 963880282359513160) (lf 11678113930) (lf 11678113930)) (node (lf 2056381) (lf 95663954444328) (lf 2056381) (lf 2056381)) (node (lf 12986944728738600517712) (lf 1117010369022967884) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195149) (lf 891790797451083790) (lf 3195149) (lf 3195149))) (node (node (lf 12684796045) (lf 112155286552592) (lf 12684796045) (lf 12684796045)) (node (lf 7822338331541218279556) (lf 16644407340) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1908841) (lf 1130484879725854732) (lf 1908841) (lf 1908841)) (node (lf 3260743) (lf 936845490522816548) (lf 3260743) (lf 3260743))) (node (node (lf 15772016811) (lf 13422362640) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162629) (lf 819754094670823476) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129856946257) (lf 1130511270958104632) (lf 62129856946257) (lf 62129856946257)) (node (lf 3539327) (lf 1044943977013116998) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 155655) (lf 13087014928) (lf 9076861034940148318264) (lf 155655)) (node (lf 130303739076749) (lf 116554675683344) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793800333) (lf 16644472884) (lf 121509793800333) (lf 121509793800333)) (node (lf 16711983317) (lf 1130538759554515012) (lf 16711983317) (lf 16711983317))) (node (node (lf 40133315338247) (lf 95668451278894) (lf 40133315338247) (lf 40133315338247)) (node (lf 30239992635415) (lf 16643522590) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348809) (lf 136353669611584) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249050813) (lf 7674584201973245181964) (lf 17249050813) (lf 17249050813))) (node (node (lf 1243039680132456452) (lf 1335392) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 2072765) (lf 136353132675112) (lf 2072765) (lf 2072765)) (node (lf 1990891) (lf 138552827412566) (lf 1990891) (lf 1990891)) (node (lf 3195173) (lf 891809493175287828) (lf 3195173) (lf 3195173))) (node (node (lf 88253503491431971867082756) (lf 94562295316496) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 48933166964805) (lf 9372080991117006307372) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449960523) (lf 1130494775867523092) (lf 7449960523) (lf 7449960523)) (node (lf 3539291) (lf 936845490657034278) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1335443) (lf 4496818206) (lf 1107999865461997648) (lf 1335443)) (node (lf 105015240155279) (lf 100059182333982) (lf 105015240155279) (lf 105015240155279)) (node (lf 53331750363153) (lf 12214337590) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826975031351) (lf 140754334384208) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 11476770955) (lf 900819991971561526) (lf 11476770955) (lf 11476770955)) (node (lf 9076653869361651925142) (lf 917534) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056415) (lf 7822338331533634011208) (lf 2056415) (lf 2056415)) (node (lf 9408965512754617893054) (lf 7674521152677973508110) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 47830836371475) (lf 963886881576763476) (lf 47830836371475) (lf 47830836371475)) (node (lf 1441187619047702584) (lf 7895990184446622285868) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241445) (lf 1135023662652325972) (lf 15638241445) (lf 15638241445)) (node (lf 3522861) (lf 8707610882799672016918) (lf 3522861) (lf 3522861))) (node (node (lf 100617059360903) (lf 1144009971319816208) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874249) (lf 7822338317239982850094) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104127639725) (lf 1130512368188047382) (lf 139104127639725) (lf 139104127639725)) (node (lf 3309929) (lf 8781532975879558823974) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13221568645) (lf 16643547166) (lf 13221568645) (lf 13221568645)) (node (lf 1450156) (lf 94565516541982) (lf 1450156) (lf 1450156)) (node (lf 48933972254741) (lf 12214599734) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204310323415) (lf 140754334629998) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 13758734477) (lf 1597504) (lf 13758734477) (lf 13758734477)) (node (lf 516157) (lf 16643784734) (lf 516157) (lf 516157)) (node (lf 1810637) (lf 117661435084876) (lf 1810637) (lf 1810637)) (node (lf 3326211) (lf 8781397854696597929998) (lf 3326211) (lf 3326211))) (node (node (lf 1237129) (lf 16644333664) (lf 1237129) (lf 1237129)) (node (lf 46734412128261) (lf 136350985093164) (lf 46734412128261) (lf 46734412128261)) (node (lf 7986798631) (lf 1130494775062216712) (lf 7986798631) (lf 7986798631)) (node (lf 3473729) (lf 9076861016248450646038) (lf 3473729) (lf 3473729))) (node (node (lf 57727112224777) (lf 1135007169977434128) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044949476249747592) (lf 1117010367009701934) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 69826438324271) (lf 1130538757541249062) (lf 69826438324271) (lf 69826438324271)) (node (lf 3219847) (lf 140748629147686) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617434119) (lf 13087146024) (lf 2617434119) (lf 2617434119)) (node (lf 101716973740197) (lf 98962489376798) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215151174) (lf 109957605818432) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17249018041) (lf 7674728314962298044424) (lf 17249018041) (lf 17249018041))) (node (node (lf 44531361898505) (lf 13690830915) (lf 44531361898505) (lf 44531361898505)) (node (lf 1466539) (lf 963870381587218472) (lf 1466539) (lf 1466539)) (node (lf 1585320401323098192) (lf 1144026463994642508) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3244303) (lf 9076689875064563744782) (lf 3244303) (lf 3244303))) (node (node (lf 10551960982613777399822) (lf 7516438544) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1630279) (lf 954857686519414828) (lf 1630279) (lf 1630279)) (node (lf 62129453998121) (lf 1130512367516958732) (lf 62129453998121) (lf 62129453998121)) (node (lf 3391821) (lf 140749300858916) (lf 3391821) (lf 3391821))) (node (node (lf 59926403915789) (lf 1135017065582231568) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947140) (lf 918833285130879028) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1657386792527921232) (lf 1130531062167699512) (lf 1657386792527921232) (lf 1657386792527921232)) (node (lf 13086556176) (lf 114361021169744) (lf 13086556176) (lf 13086556176))))) (node (node (node (node (lf 1106053) (lf 16644333584) (lf 1153030369411907652) (lf 1106053)) (node (lf 8707709976289488486540) (lf 1144030862041055248) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707800064226900869260) (lf 9298113875234985246772) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980418741) (lf 1130517868967493702) (lf 16980418741) (lf 16980418741))) (node (node (lf 9740205138888510980100) (lf 819754091852234787) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 101717107957927) (lf 136352864206878) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549291054346960968) (lf 136353803845696) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 14093884496544902398014) (lf 936825694213242892) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12147925139) (lf 917571) (lf 12147925139) (lf 12147925139)) (node (lf 4362592287) (lf 786472) (lf 4362592287) (lf 4362592287)) (node (lf 1990819) (lf 16912449632) (lf 1990819) (lf 1990819)) (node (lf 3162407) (lf 936830092259754004) (lf 3162407) (lf 3162407))) (node (node (lf 99517413499013) (lf 94564442800144) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453641) (lf 819750796135940142) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943787) (lf 1130512368053829652) (lf 16040943787) (lf 16040943787)) (node (lf 3473761) (lf 140749300875302) (lf 3473761) (lf 3473761)))) (node (node (node (lf 872488965) (lf 548894) (lf 1153051260938453072) (lf 872488965)) (node (lf 105015105872015) (lf 7516520478) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027423944) (lf 136351656181814) (lf 14027423944) (lf 14027423944)) (node (lf 140204444672243) (lf 138005219033176) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1155085) (lf 100062001020963) (lf 1155085) (lf 1155085)) (node (lf 1515577) (lf 963886874261880862) (lf 1515577) (lf 1515577)) (node (lf 1126021967398977738) (lf 13422690376) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 141304291885304) (lf 8781325797102559870990) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 10256777031044682629126) (lf 116561319690324) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 175926223011896) (lf 98967589650476) (lf 175926223011896) (lf 175926223011896)) (node (lf 1876165) (lf 1135024762163822678) (lf 1876165) (lf 1876165)) (node (lf 3424565) (lf 882802294054748182) (lf 3424565) (lf 3424565))) (node (node (lf 1035927981531652258) (lf 12080021520) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 110514274869385) (lf 1117004869451481134) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307497500845) (lf 1130538756467507222) (lf 130307497500845) (lf 130307497500845)) (node (lf 3260781) (lf 8560181054193896308774) (lf 3260781) (lf 3260781)))) (node (node (node (lf 11074183301) (lf 139646432993310) (lf 11074183301) (lf 11074183301)) (node (lf 7717953587) (lf 819750793317302302) (lf 7717953587) (lf 7717953587)) (node (lf 117112149942421) (lf 954863183003811894) (lf 117112149942421) (lf 117112149942421)) (node (lf 9372063017957968363734) (lf 792723703497785352) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 17043571204103) (lf 7516741696) (lf 17043571204103) (lf 17043571204103)) (node (lf 516139) (lf 138546787516446) (lf 516139) (lf 516139)) (node (lf 8523620447) (lf 138552156323916) (lf 8523620447) (lf 8523620447)) (node (lf 3547567) (lf 936845489046421518) (lf 3547567) (lf 3547567))) (node (node (lf 1515669) (lf 139646433361987) (lf 1515669) (lf 1515669)) (node (lf 97926681079912863791333380) (lf 7822338316140471222316) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257863) (lf 1130512367248523272) (lf 15638257863) (lf 15638257863)) (node (lf 3178821) (lf 7305658340891777351716) (lf 3178821) (lf 3178821))) (node (node (lf 3154485291) (lf 524304) (lf 3154485291) (lf 3154485291)) (node (lf 5167996939) (lf 1144009971320225838) (lf 5167996939) (lf 5167996939)) (node (lf 140203773452463) (lf 138001998282822) (lf 140203773452463) (lf 140203773452463)) (node (lf 3441021) (lf 891813893100847160) (lf 3441021) (lf 3441021)))) (node (node (node (lf 10134560903) (lf 878300894926897196) (lf 10134560903) (lf 10134560903)) (node (lf 12148170901) (lf 1144013269854748702) (lf 12148170901) (lf 12148170901)) (node (lf 135804116164759) (lf 112156629106752) (lf 135804116164759) (lf 135804116164759)) (node (lf 1024123) (lf 7674737322161552801800) (lf 1024123) (lf 1024123))) (node (node (lf 1204243) (lf 954875284275494988) (lf 1204243) (lf 1204243)) (node (lf 1548349) (lf 524328) (lf 1548349) (lf 1548349)) (node (lf 827427) (lf 1135043459230433356) (lf 827427) (lf 827427)) (node (lf 3195157) (lf 6124994653782087483412) (lf 3195157) (lf 3195157))) (node (node (lf 417827) (lf 98959536488464) (lf 417827) (lf 417827)) (node (lf 98531217821732469624815622) (lf 963864884700430380) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282128667113555558440) (lf 1130533258238197772) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3391829) (lf 7674737337554715590692) (lf 3391829) (lf 3391829))) (node (node (lf 11068532865973856059404) (lf 112156629106704) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100344827939109294114897932) (lf 1144013269854847028) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1990835) (lf 140754334187576) (lf 1990835) (lf 1990835)) (node (lf 107214463729680) (lf 140751448440912) (lf 107214463729680) (lf 107214463729680))))) (node (node (node (node (lf 1597573) (lf 10939072542) (lf 1153035866970128452) (lf 1597573)) (node (lf 61026049777679) (lf 138546787385360) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712209) (lf 136351522226228) (lf 1712209) (lf 1712209)) (node (lf 1135043461781291188) (lf 1130534361642156102) (lf 1135043461781291188) (lf 1135043461781291188))) (node (node (lf 9740205152083120300036) (lf 954862082686738484) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 135802102669463) (lf 112156629106718) (lf 135802102669463) (lf 135802102669463)) (node (lf 778315) (lf 16643784768) (lf 778315) (lf 778315)) (node (lf 141304358887615) (lf 5534689832924518449166) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1745045) (lf 16912449571) (lf 1745045) (lf 1745045)) (node (lf 4228243487) (lf 136353803845672) (lf 4228243487) (lf 4228243487)) (node (lf 7047258181) (lf 17046683760) (lf 7047258181) (lf 7047258181)) (node (lf 3309863) (lf 792723704437309462) (lf 3309863) (lf 3309863))) (node (node (lf 1026915284114751620) (lf 1144008871808172048) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852101) (lf 963865983540789294) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129722662989) (lf 1130533258775068692) (lf 62129722662989) (lf 62129722662989)) (node (lf 3162467) (lf 8560118003799113007142) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1409392645) (lf 117653516083230) (lf 9076870070726705397868) (lf 1409392645)) (node (lf 8781442908838841073806) (lf 783720896249823262) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027423944) (lf 1117002670965063734) (lf 14027423944) (lf 14027423944)) (node (lf 140204444672215) (lf 1130533264412213352) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 81000834017446539126980612) (lf 136351656206390) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737953542185) (lf 1135023662652096542) (lf 35737953542185) (lf 35737953542185)) (node (lf 8389402717) (lf 7896161336625625464904) (lf 8389402717) (lf 8389402717)) (node (lf 3162371) (lf 7674584203072756809742) (lf 3162371) (lf 3162371))) (node (node (lf 12282159239) (lf 1144030862041055299) (lf 12282159239) (lf 12282159239)) (node (lf 680003) (lf 9371756731943835041836) (lf 680003) (lf 680003)) (node (lf 7449944167) (lf 138546787516512) (lf 7449944167) (lf 7449944167)) (node (lf 3277113) (lf 1044931880640380950) (lf 3277113) (lf 3277113))) (node (node (lf 31338833174565) (lf 136351521865744) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107132035269) (lf 11677728814) (lf 128107132035269) (lf 128107132035269)) (node (lf 1067481769849749676) (lf 138000521805862) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3375473) (lf 936839987864404006) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1105927) (lf 109964249595944) (lf 1105927) (lf 1105927)) (node (lf 12282388627) (lf 963865983540641822) (lf 12282388627) (lf 12282388627)) (node (lf 990909030104334484) (lf 100063075106870) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9372063017957162926262) (lf 1153012773199069192) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 9961448974183116652550) (lf 139648916504640) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 94905178124558540946620442) (lf 1144052852273938462) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523603999) (lf 1117009269511323724) (lf 8523603999) (lf 8523603999)) (node (lf 3227913) (lf 140749300678670) (lf 3227913) (lf 3227913))) (node (node (lf 253979) (lf 98959536406544) (lf 253979) (lf 253979)) (node (lf 112713432342661) (lf 116559775957036) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040911015) (lf 1130533257969762312) (lf 16040911015) (lf 16040911015)) (node (lf 3342661) (lf 8781397866791225835556) (lf 3342661) (lf 3342661))) (node (node (lf 11745468587) (lf 16643522576) (lf 11745468587) (lf 11745468587)) (node (lf 1053954476615417994) (lf 819754092523339828) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139654017663150) (lf 138004548419692) (lf 139654017663150) (lf 139654017663150)) (node (lf 3359103) (lf 891820490170613828) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11208351879) (lf 1135014320024813612) (lf 11208351879) (lf 11208351879)) (node (lf 12416622757) (lf 136351656099870) (lf 12416622757) (lf 12416622757)) (node (lf 135804116066455) (lf 14362001472) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056435) (lf 936823495189987336) (lf 2056435) (lf 2056435))) (node (node (lf 945853788350218387) (lf 112163273048140) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 4094074925) (lf 13422362664) (lf 4094074925) (lf 4094074925)) (node (lf 1925349) (lf 14227865684) (lf 1925349) (lf 1925349)) (node (lf 3277079) (lf 8560027921910960783380) (lf 3277079) (lf 3277079))) (node (node (lf 1466531) (lf 327696) (lf 1466531) (lf 1466531)) (node (lf 127008023044231) (lf 94565516967980) (lf 127008023044231) (lf 127008023044231)) (node (lf 136904835899593) (lf 138000521609230) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359063) (lf 8781587017975575740452) (lf 3359063) (lf 3359063))) (node (node (lf 95119232770189) (lf 1144026463994478608) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 918833287546896436) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980582643) (lf 936856482887630916) (lf 16980582643) (lf 16980582643)) (node (lf 112161125400592) (lf 1108015262517346412) (lf 112161125400592) (lf 112161125400592)))))) (node (node (node (node (node (lf 155653) (lf 116561319460880) (lf 1153035866164822072) (lf 155653)) (node (lf 130304812916909) (lf 2031632) (lf 130304812916909) (lf 130304812916909)) (node (lf 121510062301325) (lf 117659824472116) (lf 121510062301325) (lf 121510062301325)) (node (lf 16980582629) (lf 1130531062973005892) (lf 16980582629) (lf 16980582629))) (node (node (lf 7305658333200028598407) (lf 11678277678) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339772698647) (lf 116553870213150) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108007568553853078) (lf 17046683712) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1711436586065559612) (lf 1153049057083326472) (lf 1711436586065559612) (lf 1711436586065559612))) (node (node (lf 1243039678052057092) (lf 14228676692) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 16980091061) (lf 1144024264971190312) (lf 16980091061) (lf 16980091061)) (node (lf 1990887) (lf 14362083414) (lf 1990887) (lf 1990887)) (node (lf 3490079) (lf 8560036929110215540756) (lf 3490079) (lf 3490079))) (node (node (lf 29140078338053) (lf 139646432772112) (lf 29140078338053) (lf 29140078338053)) (node (lf 1035945575395639430) (lf 1135001672419770412) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136355080093896) (lf 1130534357884059662) (lf 136355080093896) (lf 136355080093896)) (node (lf 3342681) (lf 828759099599945766) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1204363) (lf 107214463729694) (lf 140750776631366) (lf 1204363)) (node (lf 105015240155303) (lf 138555109113872) (lf 105015240155303) (lf 105015240155303)) (node (lf 53331750395921) (lf 1135043457619820596) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826975260759) (lf 1130533262801600592) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1006739467) (lf 1135014320561684532) (lf 1006739467) (lf 1006739467)) (node (lf 135801968320663) (lf 14227767326) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056413) (lf 138555109113920) (lf 2056413) (lf 2056413)) (node (lf 9445881521099734106302) (lf 792716007318929422) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14295670933) (lf 17046683715) (lf 14295670933) (lf 14295670933)) (node (lf 17114325167) (lf 138555109113896) (lf 17114325167) (lf 17114325167)) (node (lf 15906709733) (lf 116555749523540) (lf 15906709733) (lf 15906709733)) (node (lf 3326251) (lf 7674593214670058078230) (lf 3326251) (lf 3326251))) (node (node (lf 88859811084653856798556166) (lf 95663954444304) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259970569) (lf 1144009971319963694) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792233005) (lf 138000521674774) (lf 68726792233005) (lf 68726792233005)) (node (lf 3178857) (lf 882796792335859750) (lf 3178857) (lf 3178857)))) (node (node (node (lf 9463472261) (lf 7516741662) (lf 9463472261) (lf 9463472261)) (node (lf 11879694508) (lf 954857684640038942) (lf 11879694508) (lf 11879694508)) (node (lf 14430134419) (lf 9371864823832450269238) (lf 14430134419) (lf 14430134419)) (node (lf 140204310421719) (lf 1130538762238869612) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 112711552835723) (lf 524323) (lf 112711552835723) (lf 112711552835723)) (node (lf 16711622839) (lf 1135024762163740702) (lf 16711622839) (lf 16711622839)) (node (lf 16980353237) (lf 1144050658216755272) (lf 16980353237) (lf 16980353237)) (node (lf 3260675) (lf 747675609374965774) (lf 3260675) (lf 3260675))) (node (node (lf 1237141) (lf 1135024766928781398) (lf 1237141) (lf 1237141)) (node (lf 1613893) (lf 954857684640202796) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 1144052852273938544) (lf 7449927751) (lf 7449927751)) (node (lf 3375425) (lf 936831191771381782) (lf 3375425) (lf 3375425))) (node (node (lf 57727112241161) (lf 954863182198259728) (lf 57727112241161) (lf 57727112241161)) (node (lf 936859236700815496) (lf 954858786031042606) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 69826572574827) (lf 1130531060959739942) (lf 69826572574827) (lf 69826572574827)) (node (lf 3342711) (lf 1153035864956862502) (lf 3342711) (lf 3342711)))) (node (node (node (lf 1543626759) (lf 117653515862051) (lf 1543626759) (lf 1543626759)) (node (lf 93089501971846011145191444) (lf 819754091852234782) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426915254295) (lf 1135043457754038326) (lf 65426915254295) (lf 65426915254295)) (node (lf 141303956300009) (lf 140749300629512) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 11678113926) (lf 109964249792584) (lf 11678113926) (lf 11678113926)) (node (lf 1564851) (lf 900818886352863272) (lf 1564851) (lf 1564851)) (node (lf 1585320401457348696) (lf 9371909871923351961676) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3244301) (lf 8560181040999756775438) (lf 3244301) (lf 3244301))) (node (node (lf 120958896734348) (lf 245776) (lf 120958896734348) (lf 120958896734348)) (node (lf 8412634141899923931268) (lf 138550008840236) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454227529) (lf 138000521592844) (lf 62129454227529) (lf 62129454227529)) (node (lf 3293511) (lf 96768029818916) (lf 3293511) (lf 3293511))) (node (node (lf 8633859947400709554314) (lf 109957605818384) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388872717) (lf 1116992775226048564) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856913489) (lf 1130512370469748792) (lf 62129856913489) (lf 62129856913489)) (node (lf 10938990608) (lf 1062958375522631750) (lf 10938990608) (lf 10938990608))))) (node (node (node (node (lf 286727) (lf 7516479504) (lf 7674737355146901635140) (lf 286727)) (node (lf 6936768500368374268044) (lf 116555749425168) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886822541) (lf 138550545711156) (lf 130305886822541) (lf 130305886822541)) (node (lf 16711983285) (lf 140750642249755) (lf 16711983285) (lf 16711983285))) (node (node (lf 22541129293829) (lf 136351120121902) (lf 22541129293829) (lf 22541129293829)) (node (lf 65424633258007) (lf 138546787123230) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332287332425) (lf 1135023662652096576) (lf 53332287332425) (lf 53332287332425)) (node (lf 141304224522429) (lf 828759097855115276) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1220755) (lf 786499) (lf 1220755) (lf 1220755)) (node (lf 1564735) (lf 1135019264605519912) (lf 1564735) (lf 1564735)) (node (lf 1925315) (lf 139652339056726) (lf 1925315) (lf 1925315)) (node (lf 3260709) (lf 936845489449074708) (lf 3260709) (lf 3260709))) (node (node (lf 88255274378863047984037892) (lf 918828887084204048) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259987013) (lf 98967723868206) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449960491) (lf 138000521658388) (lf 7449960491) (lf 7449960491)) (node (lf 3318163) (lf 96768164036646) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 109964249595934) (lf 140751447720016) (lf 1597587)) (node (lf 131404458762415) (lf 327710) (lf 131404458762415) (lf 131404458762415)) (node (lf 62127843385361) (lf 954863182198341686) (lf 62127843385361) (lf 62127843385361)) (node (lf 13798732086116386390102) (lf 138004279394392) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 11476787339) (lf 954863182198366262) (lf 11476787339) (lf 11476787339)) (node (lf 9076626847213796245654) (lf 2031646) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728715) (lf 918844282663174216) (lf 1728715) (lf 1728715)) (node (lf 141304359002361) (lf 675618015336906766) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 30238650327047) (lf 116554675683395) (lf 30238650327047) (lf 30238650327047)) (node (lf 1441187619047702584) (lf 783720899605282860) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1941733) (lf 1144030862041284692) (lf 1941733) (lf 1941733)) (node (lf 3359023) (lf 8781397859094644441110) (lf 3359023) (lf 3359023))) (node (node (lf 127005875364007) (lf 819754091852234768) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745161) (lf 7896125293534955274286) (lf 57730333745161) (lf 57730333745161)) (node (lf 130307900154029) (lf 1130531059885998102) (lf 130307900154029) (lf 130307900154029)) (node (lf 3342697) (lf 9076680881059448520742) (lf 3342697) (lf 3342697)))) (node (node (node (lf 10000375941) (lf 138546787147806) (lf 10000375941) (lf 10000375941)) (node (lf 1466419) (lf 136350984929310) (lf 1466419) (lf 1466419)) (node (lf 12544200349672429731908) (lf 12214730806) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 140204310323383) (lf 140754334695542) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 918828891447050372) (lf 116553870237760) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 499755) (lf 138546787385374) (lf 499755) (lf 499755)) (node (lf 2072797) (lf 13690994764) (lf 2072797) (lf 2072797)) (node (lf 3350935) (lf 9076545759876487626766) (lf 3350935) (lf 3350935))) (node (node (lf 1515671) (lf 138551552344160) (lf 1515671) (lf 1515671)) (node (lf 55530505150469) (lf 7527172396562072010796) (lf 55530505150469) (lf 55530505150469)) (node (lf 6912794663) (lf 138000521560072) (lf 6912794663) (lf 6912794663)) (node (lf 3506497) (lf 792724804888477732) (lf 3506497) (lf 3506497))) (node (node (lf 57728185999369) (lf 1144014369366392848) (lf 57728185999369) (lf 57728185999369)) (node (lf 1044949476249731208) (lf 9371909855430677545006) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 110621361578709332567834670) (lf 140754334040102) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3375485) (lf 1153049059096592422) (lf 3375485) (lf 3375485)))) (node (node (node (lf 4764917767) (lf 16644333608) (lf 4764917767) (lf 4764917767)) (node (lf 12416622771) (lf 98963563118622) (lf 12416622771) (lf 12416622771)) (node (lf 103366625961301253300994070) (lf 136352864206912) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16712016057) (lf 882780299661443080) (lf 16712016057) (lf 16712016057))) (node (node (lf 44531361882121) (lf 13691805772) (lf 44531361882121) (lf 44531361882121)) (node (lf 2056371) (lf 100062001020968) (lf 2056371) (lf 2056371)) (node (lf 843877) (lf 136353132970060) (lf 843877) (lf 843877)) (node (lf 3293455) (lf 936826793724870670) (lf 3293455) (lf 3293455))) (node (node (lf 303139) (lf 16643244048) (lf 303139) (lf 303139)) (node (lf 12027736550504451858498) (lf 1117009267363840044) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 13282160193960349040712) (lf 1130517865075179532) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3457357) (lf 7674674287159932289060) (lf 3457357) (lf 3457357))) (node (node (lf 11068316684945203691532) (lf 1144024264971190288) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 100344237589254090412032012) (lf 12080119860) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1990771) (lf 1130533261190987832) (lf 1990771) (lf 1990771)) (node (lf 107213926793232) (lf 1044949474571255888) (lf 107213926793232) (lf 107213926793232))))) (node (node (node (node (lf 1138821) (lf 16643547152) (lf 936856480538820676) (lf 1138821)) (node (lf 8707709974640019669132) (lf 136353803845648) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132620) (lf 963869283820683316) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980287669) (lf 138001997561926) (lf 16980287669) (lf 16980287669))) (node (node (lf 79791760605864921497911300) (lf 819754099167117364) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 105015777091751) (lf 13690830878) (lf 105015777091751) (lf 105015777091751)) (node (lf 778333) (lf 1135024762163740736) (lf 778333) (lf 778333)) (node (lf 14093884496544365527102) (lf 1153035863212032012) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14295408787) (lf 1597552) (lf 14295408787) (lf 14295408787)) (node (lf 8523358271) (lf 917544) (lf 8523358271) (lf 8523358271)) (node (lf 8929278100447367282850) (lf 17046683744) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211559) (lf 1153035863748902932) (lf 3211559) (lf 3211559))) (node (node (lf 125906229502117) (lf 94565516541968) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745223) (lf 918829986595995694) (lf 57730333745223) (lf 57730333745223)) (node (lf 9224444023324234301610) (lf 1130517865612050452) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490145) (lf 7231952430489609371686) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1409359877) (lf 1597470) (lf 1108015258624950360) (lf 1409359877)) (node (lf 131403384938639) (lf 16643325982) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027423944) (lf 1135007169977516086) (lf 14027423944) (lf 14027423944)) (node (lf 136905775538391) (lf 17180590107) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 42332338626565) (lf 100062001127478) (lf 42332338626565) (lf 42332338626565)) (node (lf 35737953558581) (lf 116554675683358) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810525) (lf 16644636744) (lf 1810525) (lf 1810525)) (node (lf 17249059068) (lf 9076473702282449567758) (lf 17249059068) (lf 17249059068))) (node (node (lf 10256777044238822162438) (lf 136353669611587) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 565315) (lf 7896017206044386557996) (lf 565315) (lf 565315)) (node (lf 1876133) (lf 136353804058710) (lf 1876133) (lf 1876133)) (node (lf 3424567) (lf 891809493309505558) (lf 3424567) (lf 3424567))) (node (node (lf 1035923583015338118) (lf 954862082686615568) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107132035271) (lf 9371864819434403758126) (lf 128107132035271) (lf 128107132035271)) (node (lf 139104127393965) (lf 140754333909014) (lf 139104127393965) (lf 139104127393965)) (node (lf 3162479) (lf 8707755006783841157158) (lf 3162479) (lf 3162479)))) (node (node (node (lf 13221666949) (lf 139651063988254) (lf 13221666949) (lf 13221666949)) (node (lf 12282405043) (lf 95661806960670) (lf 12282405043) (lf 12282405043)) (node (lf 14832804037) (lf 1117009268034928694) (lf 14832804037) (lf 14832804037)) (node (lf 9372063017957968363702) (lf 7674584199774221926408) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 25840603766799) (lf 16643547200) (lf 25840603766799) (lf 25840603766799)) (node (lf 516123) (lf 139646433361950) (lf 516123) (lf 516123)) (node (lf 6510338079) (lf 139651667968076) (lf 6510338079) (lf 6510338079)) (node (lf 3383707) (lf 96766553423886) (lf 3383707) (lf 3383707))) (node (node (lf 12416360585) (lf 2684600336) (lf 12416360585) (lf 12416360585)) (node (lf 97926681115941660810297348) (lf 918828888426643500) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 1130517864806744072) (lf 15638257831) (lf 15638257831)) (node (lf 3195205) (lf 7674593222366639472676) (lf 3195205) (lf 3195205))) (node (node (lf 3020251147) (lf 116553870213136) (lf 3020251147) (lf 3020251147)) (node (lf 12175328511995280900106) (lf 1135002771931398190) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 139654017663206) (lf 138002669371472) (lf 139654017663206) (lf 139654017663206)) (node (lf 3473789) (lf 101166881636408) (lf 3473789) (lf 3473789)))) (node (node (node (lf 11208302727) (lf 11544059948) (lf 11208302727) (lf 11208302727)) (node (lf 103916265447589) (lf 918834384642424862) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804653068487) (lf 136353132675136) (lf 135804653068487) (lf 135804653068487)) (node (lf 1040507) (lf 891787498916200456) (lf 1040507) (lf 1040507))) (node (node (lf 1543675923) (lf 963882476215304259) (lf 1543675923) (lf 1543675923)) (node (lf 4362575925) (lf 6442975272) (lf 4362575925) (lf 4362575925)) (node (lf 843843) (lf 1144050658485190732) (lf 843843) (lf 843843)) (node (lf 3227925) (lf 792716007721582612) (lf 3227925) (lf 3227925))) (node (node (lf 1351843) (lf 100059182333968) (lf 1351843) (lf 1351843)) (node (lf 12027736550504384708614) (lf 963864885774172204) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282160193960348811304) (lf 1130534357749841932) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3424597) (lf 936838888352776228) (lf 3424597) (lf 3424597))) (node (node (lf 11068532865973856010252) (lf 112157702848528) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912724082885) (lf 112162266251316) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577880275) (lf 891820486613844036) (lf 16577880275) (lf 16577880275)) (node (lf 10939269136) (lf 127555160834136) (lf 10939269136) (lf 10939269136))))) (node (node (node (node (lf 1138823) (lf 107213926793246) (lf 1044942872669519940) (lf 1138823)) (node (lf 11142112669538808283150) (lf 139646433230864) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 53331750395977) (lf 1135006070466150452) (lf 53331750395977) (lf 53331750395977)) (node (lf 1117025763797401780) (lf 1130538759688732742) (lf 1117025763797401780) (lf 1117025763797401780))) (node (node (lf 13490004103) (lf 954870335466537012) (lf 13490004103) (lf 13490004103)) (node (lf 100617327796375) (lf 112157702848542) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608356753915930) (lf 139646433230912) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204310388959) (lf 6124985643284297842702) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12147925125) (lf 16912769148) (lf 12147925125) (lf 12147925125)) (node (lf 8523341871) (lf 16643784744) (lf 8523341871) (lf 8523341871)) (node (lf 7047258149) (lf 16913465468) (lf 7047258149) (lf 7047258149)) (node (lf 3326247) (lf 7674584207470803320854) (lf 3326247) (lf 3326247))) (node (node (lf 1026919682161262724) (lf 95661806960656) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729796874309) (lf 95663954591790) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129722662957) (lf 1130534358286712852) (lf 62129722662957) (lf 62129722662957)) (node (lf 3195235) (lf 8781478932684030279718) (lf 3195235) (lf 3195235)))) (node (node (node (lf 4630618117) (lf 117660831105054) (lf 1153056760375722092) (lf 4630618117)) (node (lf 8781505959783715651726) (lf 810742494416699422) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5839167571) (lf 7822338321638029361206) (lf 5839167571) (lf 5839167571)) (node (lf 140204444672183) (lf 1130534363923857512) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 9887797121270329483274) (lf 1135007169977434147) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1405154423445291048) (lf 1144030862041055262) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 6241820749) (lf 1117010368754532424) (lf 6241820749) (lf 6241820749)) (node (lf 3187075) (lf 792724803412082702) (lf 3187075) (lf 3187075))) (node (node (lf 14429642887) (lf 117654187327555) (lf 14429642887) (lf 14429642887)) (node (lf 1614019) (lf 7822239236948668891180) (lf 1614019) (lf 1614019)) (node (lf 7986815079) (lf 139646433362016) (lf 7986815079) (lf 7986815079)) (node (lf 3309881) (lf 1062946279149895702) (lf 3309881) (lf 3309881))) (node (node (lf 22542605918217) (lf 1135006070465789968) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455598217) (lf 11677859886) (lf 114912455598217) (lf 114912455598217)) (node (lf 1135037413930401964) (lf 1130504672680280102) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3408241) (lf 8560226090190170095654) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1006706695) (lf 112155286634531) (lf 1006706695) (lf 1006706695)) (node (lf 16308953267) (lf 95663954444318) (lf 16308953267) (lf 16308953267)) (node (lf 1761367) (lf 136351656443958) (lf 1761367) (lf 1761367)) (node (lf 9372058511608756486326) (lf 828759097586679816) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 95667109314694) (lf 139646432993344) (lf 95667109314694) (lf 95667109314694)) (node (lf 1564861) (lf 94564442800168) (lf 1564861) (lf 1564861)) (node (lf 17114587351) (lf 9298113888429124780108) (lf 17114587351) (lf 17114587351)) (node (lf 3260681) (lf 7305739393590442262542) (lf 3260681) (lf 3260681))) (node (node (lf 1220749) (lf 100059182252048) (lf 1220749) (lf 1220749)) (node (lf 125908377215173) (lf 117659287601196) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577781959) (lf 1130534357481406472) (lf 16577781959) (lf 16577781959)) (node (lf 3162439) (lf 1153012775078117412) (lf 3162439) (lf 3162439))) (node (node (lf 11611234443) (lf 138546787123216) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 7527091336166825705524) (lf 1679437) (lf 1679437)) (node (lf 139654017630382) (lf 138004682637422) (lf 139654017630382) (lf 139654017630382)) (node (lf 3383707) (lf 140750643134532) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355835527) (lf 810743601377476654) (lf 13355835527) (lf 13355835527)) (node (lf 12416622741) (lf 1135007169977434142) (lf 12416622741) (lf 12416622741)) (node (lf 1108007568553951430) (lf 786496) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056427) (lf 8560226073697495678984) (lf 2056427) (lf 2056427))) (node (node (lf 1220629) (lf 112161125695564) (lf 1220629) (lf 1220629)) (node (lf 8389107765) (lf 954873077803057192) (lf 8389107765) (lf 8389107765)) (node (lf 1990885) (lf 14227996756) (lf 1990885) (lf 1990885)) (node (lf 3326231) (lf 792724803814735892) (lf 3326231) (lf 3326231))) (node (node (lf 1351717) (lf 6442778640) (lf 1351717) (lf 1351717)) (node (lf 1035945575462789314) (lf 136350985355308) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1117020816129425608) (lf 1130511268139532302) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3178841) (lf 9076734923155465437220) (lf 3178841) (lf 3178841))) (node (node (lf 103915728511141) (lf 14227767312) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301381) (lf 1117004869854134324) (lf 121510062301381) (lf 121510062301381)) (node (lf 16712098005) (lf 1130517868833275972) (lf 16712098005) (lf 16712098005)) (node (lf 112163272884240) (lf 140753327489132) (lf 112163272884240) (lf 112163272884240)))))) (node (node (node (node (node (lf 548869) (lf 117660831105040) (lf 140749837107256) (lf 548869)) (node (lf 130304007577741) (lf 16912449552) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323533) (lf 12080382004) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980582613) (lf 1130533261996294212) (lf 16980582613) (lf 16980582613))) (node (node (lf 1122313) (lf 95668451147822) (lf 1122313) (lf 1122313)) (node (lf 65424767508519) (lf 6442975262) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798001593970114710) (lf 963886874261880896) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020088513050138345532) (lf 9076861008551869251592) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1243039680132456466) (lf 14362001475) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 1548461) (lf 13690830888) (lf 1548461) (lf 1548461)) (node (lf 1892547) (lf 14362214486) (lf 1892547) (lf 1892547)) (node (lf 3522847) (lf 8781397857995132813332) (lf 3522847) (lf 3522847))) (node (node (lf 55528894341157) (lf 810742494416699408) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 1144008871808729132) (lf 1646665) (lf 1646665)) (node (lf 136355080077512) (lf 140754333843470) (lf 136355080077512) (lf 136355080077512)) (node (lf 3359067) (lf 882802295128490022) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335435) (lf 107214597963806) (lf 9076861042636729712710) (lf 1335435)) (node (lf 97318524477583) (lf 139654620758032) (lf 97318524477583) (lf 97318524477583)) (node (lf 62127843418129) (lf 9372080995515052818484) (lf 62127843418129) (lf 62127843418129)) (node (lf 69826975260727) (lf 1130534362313244752) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 2885804043) (lf 1144013272338382900) (lf 2885804043) (lf 2885804043)) (node (lf 7010591510958326464662) (lf 14362001438) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827027) (lf 1144052852273938496) (lf 1827027) (lf 1827027)) (node (lf 9445881521099733975230) (lf 7231799294908138962958) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1237015) (lf 17047249022) (lf 1237015) (lf 1237015)) (node (lf 139650796011694) (lf 139654620758056) (lf 139650796011694) (lf 139650796011694)) (node (lf 1908965) (lf 1144030862041153620) (lf 1908965) (lf 1908965)) (node (lf 3391789) (lf 747680007421476886) (lf 3391789) (lf 3391789))) (node (node (lf 88859811120682653817520134) (lf 95665028186128) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57730333810761) (lf 109962840309806) (lf 57730333810761) (lf 57730333810761)) (node (lf 110016382146554406048989228) (lf 1130504671606538262) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3211625) (lf 8560172046994641551398) (lf 3211625) (lf 3211625)))) (node (node (node (lf 10000343173) (lf 13087146014) (lf 10000343173) (lf 10000343173)) (node (lf 11879694508) (lf 963864884028997662) (lf 11879694508) (lf 11879694508)) (node (lf 8929188018558074372242) (lf 116560447045686) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140204310421687) (lf 140754334613612) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 11610988677) (lf 1335360) (lf 11610988677) (lf 11610988677)) (node (lf 16711622837) (lf 1144031961552699422) (lf 16711622837) (lf 16711622837)) (node (lf 1810645) (lf 9372081006510169096264) (lf 1810645) (lf 1810645)) (node (lf 3285391) (lf 8560036925811680657422) (lf 3285391) (lf 3285391))) (node (node (lf 10134659209) (lf 10939662432) (lf 10134659209) (lf 10134659209)) (node (lf 46734412161093) (lf 963864884029161516) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927719) (lf 1130480481410842632) (lf 7449927719) (lf 7449927719)) (node (lf 3408193) (lf 1153035863883120662) (lf 3408193) (lf 3408193))) (node (node (lf 31338833158153) (lf 100062001020944) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560226109437932765320) (lf 9371900848231422787630) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 69826572574823) (lf 1130533259983028262) (lf 69826572574823) (lf 69826572574823)) (node (lf 3449251) (lf 1044926379995103270) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617368583) (lf 117660831105064) (lf 2617368583) (lf 2617368583)) (node (lf 11363464596172608782372) (lf 918833285130780702) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 65426781003799) (lf 9372080996614564446262) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775456441) (lf 1153022668803866632) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 9346855575561) (lf 1135017070347386952) (lf 9346855575561) (lf 9346855575561)) (node (lf 1564843) (lf 98962489376808) (lf 1564843) (lf 1564843)) (node (lf 1585320401457348688) (lf 112157703012428) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162383) (lf 8707754993589701623822) (lf 3162383) (lf 3162383))) (node (node (lf 10551816850382935736334) (lf 116553869934608) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8412670170696942895236) (lf 7896161321232462676012) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129454227497) (lf 1130504670935449612) (lf 62129454227497) (lf 62129454227497)) (node (lf 3342663) (lf 1044931881579905060) (lf 3342663) (lf 3342663))) (node (node (lf 1417261) (lf 109958679560208) (lf 1417261) (lf 1417261)) (node (lf 59928820162573) (lf 9297978767246163886132) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722695761) (lf 1130517868027969592) (lf 62129722695761) (lf 62129722695761)) (node (lf 4496539664) (lf 1071965574777389126) (lf 4496539664) (lf 4496539664))))) (node (node (node (node (lf 548871) (lf 10939662352) (lf 891820484265033796) (lf 548871)) (node (lf 8707709976289488486564) (lf 136353669611536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898132676) (lf 139650057355316) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16711852213) (lf 140750642700356) (lf 16711852213) (lf 16711852213))) (node (node (lf 40134926016521) (lf 1135014320159031342) (lf 40134926016521) (lf 40134926016521)) (node (lf 65424633159703) (lf 139646432968734) (lf 65424633159703) (lf 65424633159703)) (node (lf 1549287205854937160) (lf 1144030862041055296) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 9445872513899808129212) (lf 936845488912203788) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12147925139) (lf 1597536) (lf 12147925139) (lf 12147925139)) (node (lf 4362592311) (lf 1144026463994478632) (lf 4362592311) (lf 4362592311)) (node (lf 1925283) (lf 917600) (lf 1925283) (lf 1925283)) (node (lf 3309861) (lf 1044931880506163220) (lf 3309861) (lf 3309861))) (node (node (lf 88255274414891845003001860) (lf 11543085072) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 40136939708425) (lf 7896017207143898185774) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 1130504671472320532) (lf 16040960235) (lf 16040960235)) (node (lf 3375457) (lf 1044931881714122790) (lf 3375457) (lf 3375457)))) (node (node (node (lf 7158066364012550996100) (lf 112161125400606) (lf 1153049061915164752) (lf 7158066364012550996100)) (node (lf 131403519221903) (lf 116553870016542) (lf 131403519221903) (lf 131403519221903)) (node (lf 62128917192721) (lf 100062001102902) (lf 62128917192721) (lf 62128917192721)) (node (lf 13798732086116386390070) (lf 138004547862616) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 13624270987) (lf 954870335600754742) (lf 13624270987) (lf 13624270987)) (node (lf 9076653869361651826838) (lf 16912449566) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056403) (lf 117661166649416) (lf 2056403) (lf 2056403)) (node (lf 141304291885304) (lf 8559964868217642598414) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 47830836371463) (lf 116561319559252) (lf 47830836371463) (lf 47830836371463)) (node (lf 175926223028284) (lf 6715425585324827770924) (lf 175926223028284) (lf 175926223028284)) (node (lf 15906676933) (lf 1135043459767304276) (lf 15906676933) (lf 15906676933)) (node (lf 3457327) (lf 9076545764274534137878) (lf 3457327) (lf 3457327))) (node (node (lf 127005338427527) (lf 98960341893136) (lf 127005338427527) (lf 127005338427527)) (node (lf 114912455614661) (lf 918829987938271278) (lf 114912455614661) (lf 114912455614661)) (node (lf 139104127590605) (lf 1130533258909286422) (lf 139104127590605) (lf 139104127590605)) (node (lf 3195245) (lf 7674737338654227218470) (lf 3195245) (lf 3195245)))) (node (node (node (lf 11074117765) (lf 138551552344094) (lf 11074117765) (lf 11074117765)) (node (lf 3691421747) (lf 1135001672419213342) (lf 3691421747) (lf 3691421747)) (node (lf 102762089264516544363790356) (lf 16644489270) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140204310192311) (lf 792710509358055432) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1171471) (lf 13087014976) (lf 1171471) (lf 1171471)) (node (lf 499739) (lf 139646433230878) (lf 499739) (lf 499739)) (node (lf 1826911) (lf 13691125836) (lf 1826911) (lf 1826911)) (node (lf 3416479) (lf 828759097989333006) (lf 3416479) (lf 3416479))) (node (node (lf 12416376969) (lf 139648916504672) (lf 12416376969) (lf 12416376969)) (node (lf 55531042021381) (lf 109962706092076) (lf 55531042021381) (lf 55531042021381)) (node (lf 16040927463) (lf 1130504670667014152) (lf 16040927463) (lf 16040927463)) (node (lf 3522881) (lf 6789149506826970382372) (lf 3522881) (lf 3522881))) (node (node (lf 10920724715757726105608) (lf 109955995140112) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1663051) (lf 95665028595758) (lf 1663051) (lf 1663051)) (node (lf 13503521126143666995246) (lf 138001058758712) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3391869) (lf 9076861025044543668262) (lf 3391869) (lf 3391869)))) (node (node (node (lf 4765048839) (lf 138551552344104) (lf 4765048839) (lf 4765048839)) (node (lf 99517816152213) (lf 136351521865758) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116164807) (lf 13690830912) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956185273) (lf 8560172030501967134728) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1225023080250851340) (lf 954875282128011340) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 2056363) (lf 100063074762792) (lf 2056363) (lf 2056363)) (node (lf 942181) (lf 1135019264605814860) (lf 942181) (lf 942181)) (node (lf 3457297) (lf 1153035863346249742) (lf 3457297) (lf 3457297))) (node (node (lf 319523) (lf 138546786844688) (lf 319523) (lf 319523)) (node (lf 12027664485213765386246) (lf 9298113870836938735660) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 13282160193960349040680) (lf 137998105247756) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3539277) (lf 1153022670682914852) (lf 3539277) (lf 3539277))) (node (node (lf 11068532865973856059428) (lf 13690830864) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 100344827885064449117683724) (lf 98962489475124) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2023667) (lf 1130534360702631992) (lf 2023667) (lf 2023667)) (node (lf 95660598910992) (lf 1062963873080770640) (lf 95660598910992) (lf 95660598910992))))) (node (node (node (node (lf 1204357) (lf 138551552344080) (lf 8560226106682844512324) (lf 1204357)) (node (lf 8707709976289488437388) (lf 7516979216) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854107422429315212) (lf 9298122882434240004148) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135043461781422292) (lf 1130531063107223622) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 9740205152082650513412) (lf 900827139937992756) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 101717107859607) (lf 954875276826345502) (lf 101717107859607) (lf 101717107859607)) (node (lf 761931) (lf 1144031961552699456) (lf 761931) (lf 761931)) (node (lf 141304358953199) (lf 140746884317196) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1220741) (lf 2031683) (lf 1220741) (lf 1220741)) (node (lf 4228309023) (lf 2031656) (lf 4228309023) (lf 4228309023)) (node (lf 1876069) (lf 2031728) (lf 1876069) (lf 1876069)) (node (lf 3227943) (lf 9076861015148939018260) (lf 3227943) (lf 3227943))) (node (node (lf 810742502000967812) (lf 136350984929296) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933166964745) (lf 11677466670) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941613) (lf 137998642118676) (lf 1941613) (lf 1941613)) (node (lf 3514795) (lf 7305739406784581795878) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483101701) (lf 116553870237726) (lf 140753326932056) (lf 2483101701)) (node (lf 7010555477762724118670) (lf 138546786926622) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1712332) (lf 109963377180726) (lf 1712332) (lf 1712332)) (node (lf 136905775538359) (lf 17180876888) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 42334217707533) (lf 107214598307894) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339772813353) (lf 116555749425182) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510321749) (lf 138551887888456) (lf 6510321749) (lf 6510321749)) (node (lf 17249059064) (lf 792723703900438542) (lf 17249059064) (lf 17249059064))) (node (node (lf 12282159251) (lf 1135023667417153620) (lf 12282159251) (lf 12282159251)) (node (lf 581699) (lf 810742497369554988) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 1144031961552912470) (lf 15369543845) (lf 15369543845)) (node (lf 3178809) (lf 936845489583292438) (lf 3178809) (lf 3178809))) (node (node (lf 1035927981061849222) (lf 98962489376784) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912455614601) (lf 116559910174766) (lf 114912455614601) (lf 114912455614601)) (node (lf 1135037413930598604) (lf 1130517866685792292) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3285391) (lf 8781541983078813581350) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221798021) (lf 100066497314856) (lf 13221798021) (lf 13221798021)) (node (lf 12148170899) (lf 918829986595848222) (lf 12148170899) (lf 12148170899)) (node (lf 121510330671253) (lf 9298113876334496874550) (lf 121510330671253) (lf 121510330671253)) (node (lf 9372063017957968232630) (lf 1153011673687425032) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 25840603750411) (lf 138546787123235) (lf 25840603750411) (lf 25840603750411)) (node (lf 1007679) (lf 138555109113886) (lf 1007679) (lf 1007679)) (node (lf 8523604055) (lf 954875277631717452) (lf 8523604055) (lf 8523604055)) (node (lf 3178761) (lf 1044931880103510030) (lf 3178761) (lf 3178761))) (node (node (lf 1515657) (lf 94560953024528) (lf 1515657) (lf 1515657)) (node (lf 117111747322053) (lf 918828889500385324) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577847527) (lf 137997836812296) (lf 16577847527) (lf 16577847527)) (node (lf 3227973) (lf 747687704002871332) (lf 3227973) (lf 3227973))) (node (node (lf 7181017131) (lf 6442975248) (lf 7181017131) (lf 7181017131)) (node (lf 15772262603) (lf 1144009971320356910) (lf 15772262603) (lf 15772262603)) (node (lf 1144045712696983726) (lf 16845766744) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3506557) (lf 1044936280431722552) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13355786375) (lf 963864884029186092) (lf 13355786375) (lf 13355786375)) (node (lf 12685090997) (lf 100062001020958) (lf 12685090997) (lf 12685090997)) (node (lf 122609976533143) (lf 1135019264605519936) (lf 122609976533143) (lf 122609976533143)) (node (lf 2072827) (lf 8560181037701221892104) (lf 2072827) (lf 2072827))) (node (node (lf 10134659219) (lf 112161125564492) (lf 10134659219) (lf 10134659219)) (node (lf 4362575917) (lf 16643522600) (lf 4362575917) (lf 4362575917)) (node (lf 106994141370981130044981282) (lf 9372081008709192351820) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277077) (lf 6125057704176870785044) (lf 3277077) (lf 3277077))) (node (node (lf 1368227) (lf 109955994943504) (lf 1368227) (lf 1368227)) (node (lf 127008023060679) (lf 1117010366875484204) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282160193960214593576) (lf 140754333827084) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3473749) (lf 8560226089090658467876) (lf 3473749) (lf 3473749))) (node (node (lf 97318390292645) (lf 136353132675088) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323595) (lf 7822338320538517733428) (lf 130306155323595) (lf 130306155323595)) (node (lf 16577880243) (lf 1130512371275055172) (lf 16577880243) (lf 16577880243)) (node (lf 4496818192) (lf 17181311064) (lf 4496818192) (lf 4496818192))))) (node (node (node (node (lf 1204359) (lf 95668450738206) (lf 140750642413636) (lf 1204359)) (node (lf 97318524510375) (lf 16643915792) (lf 97318524510375) (lf 97318524510375)) (node (lf 62127843418185) (lf 1144013269855109172) (lf 62127843418185) (lf 62127843418185)) (node (lf 1135040162306883764) (lf 140754334302278) (lf 1135040162306883764) (lf 1135040162306883764))) (node (node (lf 13490004101) (lf 963877534721294388) (lf 13490004101) (lf 13490004101)) (node (lf 135801968418983) (lf 136353132675102) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827037) (lf 16643915840) (lf 1827037) (lf 1827037)) (node (lf 140204310388927) (lf 7305577264003856629774) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14295408773) (lf 16912449603) (lf 14295408773) (lf 14295408773)) (node (lf 8523341855) (lf 138546787385384) (lf 8523341855) (lf 8523341855)) (node (lf 7315693637) (lf 17047683198) (lf 7315693637) (lf 7315693637)) (node (lf 3457321) (lf 792724803948953622) (lf 3457321) (lf 3457321))) (node (node (lf 8412526040113556504708) (lf 918829986595848208) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120437257) (lf 95665028333614) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727060930637) (lf 1130538756333289492) (lf 68727060930637) (lf 68727060930637)) (node (lf 3309923) (lf 1153022670817132582) (lf 3309923) (lf 3309923)))) (node (node (node (lf 2483200005) (lf 10939531294) (lf 2483200005) (lf 2483200005)) (node (lf 8781505959783715618958) (lf 819749693805658142) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430150867) (lf 918834385984782390) (lf 14430150867) (lf 14430150867)) (node (lf 136905775440087) (lf 1130538761970434152) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 9887797121270128132100) (lf 1135014320695902262) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1405158271937331240) (lf 117654187327518) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 8389369941) (lf 109958679756872) (lf 8389369941) (lf 8389369941)) (node (lf 3195139) (lf 7231871352502177021966) (lf 3195139) (lf 3195139))) (node (node (lf 14429905047) (lf 117660831187030) (lf 14429905047) (lf 14429905047)) (node (lf 1630403) (lf 819749696624312364) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 139654620758112) (lf 7047274567) (lf 7047274567)) (node (lf 3359035) (lf 1071953478404653078) (lf 3359035) (lf 3359035))) (node (node (lf 57727112241189) (lf 1144013269854748688) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595131529) (lf 16644423726) (lf 128106595131529) (lf 128106595131529)) (node (lf 9298226494919463764140) (lf 1130511269750145062) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3457393) (lf 8707800042780114944038) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1543577607) (lf 112163272884264) (lf 1543577607) (lf 1543577607)) (node (lf 8929043885775664726162) (lf 95665028186142) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48934106587159) (lf 1135007169977778230) (lf 48934106587159) (lf 48934106587159)) (node (lf 17249018103) (lf 936845488643768328) (lf 17249018103) (lf 17249018103))) (node (node (lf 9597698182) (lf 139651063988288) (lf 9597698182) (lf 9597698182)) (node (lf 1548467) (lf 136350984929320) (lf 1548467) (lf 1548467)) (node (lf 17047478486) (lf 9371900864724097204300) (lf 17047478486) (lf 17047478486)) (node (lf 3293449) (lf 7305793436785970806798) (lf 3293449) (lf 3293449))) (node (node (lf 1548429) (lf 4295213072) (lf 1548429) (lf 1548429)) (node (lf 117111747289221) (lf 11543511084) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781927) (lf 1130538755527983112) (lf 16577781927) (lf 16577781927)) (node (lf 3211591) (lf 828759099465728036) (lf 3211591) (lf 3211591))) (node (node (lf 15772000427) (lf 139646432968720) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162635) (lf 100067638165556) (lf 59928820162635) (lf 59928820162635)) (node (lf 1144045712696983726) (lf 138005219508342) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3408255) (lf 936857585956028486) (lf 3408255) (lf 3408255)))) (node (node (node (lf 11208417415) (lf 95661806960675) (lf 11208417415) (lf 11208417415)) (node (lf 12148056213) (lf 1144014369366392862) (lf 12148056213) (lf 12148056213)) (node (lf 999917328870719638) (lf 917568) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2072701) (lf 1153035862943596552) (lf 2072701) (lf 2072701))) (node (node (lf 46732801122323) (lf 112163273179212) (lf 46732801122323) (lf 46732801122323)) (node (lf 8389107757) (lf 963880277192015912) (lf 8389107757) (lf 8389107757)) (node (lf 1876163) (lf 16644735060) (lf 1876163) (lf 1876163)) (node (lf 3359007) (lf 7231871355800711905300) (lf 3359007) (lf 3359007))) (node (node (lf 29140078370853) (lf 7516520464) (lf 29140078370853) (lf 29140078370853)) (node (lf 963880284776317062) (lf 1135001672419639340) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 136355080093924) (lf 1130512367651176462) (lf 136355080093924) (lf 136355080093924)) (node (lf 3211609) (lf 1153035864822644772) (lf 3211609) (lf 3211609))) (node (node (lf 97318390243469) (lf 14362001424) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323589) (lf 9298077846437966217268) (lf 130306155323589) (lf 130306155323589)) (node (lf 16712097973) (lf 107758045659163) (lf 16712097973) (lf 16712097973)) (node (lf 548880) (lf 140753461706862) (lf 548880) (lf 548880)))))))
set_option maxRecDepth 524288 in
private def p29070 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10da765cecb09653ea619e8473087e3fa43cd8fe51d9b14bc1ff83689d9705dc25090a108f9100e004828301da018402e805b0806424476580e31d853b2e141909101c63afc6bc83f5875e0cfc361837f09f2140c23b84711d9212cc1fa83db002a0d92764c3fd0865100e8668219001203b4044808b00c201742018fa31f163b0c1178fc11b860cfc141805b01be02bc00a8025028611dc23d84711f8612cc22a84091f7e1e6c6e5cfbd076242ea204c52f08120da2201c2190112022c030805d00b63e1c2018ebf075e0224045806100ba016c85e86c31d8e15642ae8ecb1d9a1e6c764843587fe10d2201c219067e0a0c02d822f01be02bc85e8015004a050c23b847b08e2100c1d786c309f20d941ff83fd096637246e28dcb0f36371a201cfab1b7e3e9c7d684b30f363ea420184369f0f0cfc7c38ebd1b760ebc06f80af0d860dfc00a84f908ee11c41b28367098612ca866c2831feb016c7fa50798016000483c50cb8f961bca6c2cd85096543262b9818f0e161e9a863c3af0d85430e29b805706c91e6e2a1800f001a14642f085890ae61e9435e879b0f6a13dc31385cca183018402f805b01da3c9485e8f29067e0224045844b211a3c3c22e8f2d1e8715641c2400980120a0c076805f00c2018c02d90c121863d0c8488f24a18703b4030806300b6051486190c51f5d430e076808b00c2017402d90911d863eec78180dd004a050c22e908ca1830024141805f00c2018c02d90c121863c8c862c1770361430e14180092182017c030805d00b642440718ea2a183051486080e321854236225800b0002423283cc10920f2123a385c7cb0e15430e044808b00c2018c02e805b1d823b8c74f81770372112c2ad85551dd23c3c77250c180b6424419f80890116018402e805b001e000485e80e31d8a3a74763844b0a363c3c1aa8ecb0eaa156436083850efe117424750bf8112022c02f806121121c441f48f191e5605d40298531040209fc0cf50bd876a42ee2a986c28e2314ec28d800d000242242b980b70f5a0634366c6cd0e2142e6044808b00c6017402d81770452089c7748e9f1dc6112c787907d1dc942de100824aa16b3b2c856c44b1e1d4296112821f05e11d663ac83549e1f003c000851b0a7642b2004c283001203b4044808b00be0184031805d1e1e0b740a290a5216a3b841138faea16b016c00780010d8614e42b085531e063eec7de844b2167146c856c57320ea0d52852c34501da022c030808700b6002c00083cd078a154c19f838508ba42b47818fbb08964236247877f0f961bcc0824f0f80c2018c02d8fdf1fea3e2a004c009086d3c363db8780815f02bc06f4ed989660b8c0b24b4f867e0dfa16eceab044e3c92004c0ed016600240f382830112022c12582dc8dcb05dc0db42dd87ba017c78682dd08711b0e19f838085bb0f7402f806100c6017416e8f351e3e3a941da82351e76422479f42dd89960d14030806300ba021c02d814502ca0b7417082e3215a3e2411c855909960f7402d833f076a0e1423b847b08e212cc1ec80df1db102fe79a833f214900261ee8345050603b404580b300be0184031808700b6003c0048001099602fc84686e50d861d5c1a9851b0a422d3c1838165028a3c3c859841904023c72859c439215a3c8c1da8f28a15b05dc8594f0f80be0184031805b1e1a3cd478f8f0f21470cfc8514b4f87ba017c1258f0d169e3c3e02f90ad1e1e0ed40a28f3a9feb05dc8414f0fa15a0ed4787844b1fe942ce0db85550ac20f22858c4d516bd427601281428dff427437f50af8b8608f236ac6d50dfd42b61a2806100c6021c02d8f8902ee0f2483ec555036d1a0633986809e1b003c00580011e6e0514786907d1fd53b6676b90a91db142ae2c785d4a15314f483b50a7844e3a9a852cf351e3e428e2b08380a143157c0db509f898e046c0b2509d8fba1e3a84dc111023e00ba846c00f0012000405f908d06a14266261845aa12f0cfc1c25095a0fe139a849c33f0ac20e12848c1770ac206e2847c7550f961ce2846c75721171f0c37250898a7641da3acc1090eb21bde3db86f68f631f0c3d85079a0f21bca843c6770d1d42163e58754a10715840db50818f621f0c3ab477b8fba1dea393c7d10e4d1b5636a878f09cd41fe8278790a0fb112c1a887590d8e1bdc082507b891e1d5483cc7cb0efd1a9633c86a4a0ef003c000851b06a615cc83ac7550f961e9a3ddc58f0b711cce3dd85e88b0f1ccc3e387d28b0b161427c8586a0e7141428585d48fb713e427d85d48f7f155c32a47bb8fb61f743dd46d18da21efa838c2b120df0bac120506d82f205ec178506b83b6084a148c30f052141a636886ef01dd419e82d832aa0cb1d1c398c7d10e61418e1a0834309651ef63de85eaa0c316840f9505f84aa41760ed830105e1416e8278746a0b309241094291849e0a4282bc53306cd415638485dd8f921c4a2edc5db0a061772071c0e3003a03923f1c7e30e9f0cac369c6d30e9d414e35e879b09ed1cbe3e0872e8e5b1f7439650518bd21a1c3dec7bd209f1f443e7504d82b60c4c197816b20971d14824c7dd0dfd411e3f087058f2e1c12822c7dd0fb5410e3d287c90f35410619783338fb61f743a2433189aa2ab2165c33305960cc281fc15b09aa0c4c0b444eba07e345a274c4eb092a13a281fc42319a1) (ReplayFast.packedGroup 6 0x42a23c0c6ab0016003402d805d00be039439cc22704523aca355c00d0016017c79f800b00be0174752805b046708d4072400d80b605dc2b0800d036902fe1da8584801b0034113800b0112022c02f805d1fea02fc756829902a60b1475a8e9b1606150c1da83af1d5e3a9c007c44b001d02fe0068227001615840bb80890116017c02e808700b642f43618eaf075e056475387111d42014c29a827f033900362b0833f0016017c030806300b602fc85e8385075e3cec22e8f391e66002c02f8089011614ec0bb90770e2242341f48f1b1dea3cf4029827f0a5a0672005c0ed00c2018c02e805b001a002c7708fdf0e763eba005c00d00c2018c02e82331f123b040058fb7044308bc071400b801a0184031805d04663b0402d80e5001a01840318233001605347cb400b80c2018c00682331f121ce4004808901160184031805d1d82016c06f8027002a0c8403180611b8205147808fb104423ecc0058f530a5635e2005c029002a018403186ab04c6002c7d04221804e00540308063215a3ea47d08f530a6e0674030806300ba3b0411083211b8209543c082f08e7300340308063046605347cb800d00c2018c02e82331d823e2400480890116016c06f8015004a009c0a281431e023ec422e908d1f422ba41dd8fb31f523d4c29b819b04022bbc2f08fb484670034031805d00b605dc1198ed10e723ba4114855b03691ce6006806300ba08cc768817700b62b942388ee5036a06c427c829705420a7476e806300ba35fc044808b028a3a7c77190ad0e723ea476f82f11d723f0c0fb819a95cb018c006805d046635fc7688177001208946e58297053a3b74852806300ba35fc044808b028a3a7c77187391dca092c82f81fd1d721aac1318ae51dbd1ce6044808b00c601748568fa91dbe3ae47e185370e71372e006806300ba08cc76880090112022c031805d028a42e476f8ae907763b947d68aef0bc23b9a119c05b0e7608ca238c1770aaa06d2119c063001a11c40048089011608ca005c00b077614a4224836684673f840a68fd3028a3c2c6e9805b046205dc07180df046a08cc00a80251fce050c14e82f11b963f8c1818307032e3d8435582631fb62b961dd8ae49b97374c8568fa91fb63d8429b8d798336417c0ce447180b611c439dc22701c908c6056823101b911c622e800d0112022c0318145029a04fc7858fe1211a3f6c0718233046a05dc02d80df002a41f40318fe71fa63c2c6e981771fc63ea47b0853703360674138905c881318c4277857287eb009406f400f801e0004859400d8e7603b4044808b00c2017476483f51d8605340a28f03001a102222ac25d05e110267cc833f00b6038c1c280df045608bc27c85090aba154c00a80251f823ef40a18fa905523d5412a819c801b3eec0a68f99028a3c0c22e908d1f4611c423b8dc3067e016c07180df015e08841178015004e12cc7e0845508123efc2ca8dcb067e3ea40068f550bda14dc28a837706cd0fd639d805d00c23b3476281451d3a3b6402e80611af20cfc044808b00b642f41fa83851d8e3afc2ac90b49db31cec02e80611d9a3b140a28e9d1af2022c02d845d211a0fd475f4ecd80b6037c0138025002a3b24071822f045642f40a681450e760cfc004808901160184766838506fe050c27c855d075e0aa412a819d1db23e547cd8f9d0e223d3a76ccef71db23e9c7e38f050d563d6277bcfab1f923c1c3558f5a9db33bdc76c8fa50e223d5a77bceff0e223bda76ccfa9215a3d42766c13f1d96016c06f8025015e0514059814308ee11c476c4ecb899610da764c1450e760cfc07680890116018402e805b1f163bf47c68f87089642f47c78f0f211a3e4422e8f428f370be419747818a66015c39cc1fd0335003629d800f001a16242f0851909ee410c2ba46c78d8e1e04247400b8016000439c82bc8e77016c7fa8561067e04fc1c246ab8a42003c000844b04c60d5484782bc88f319e43554403844e038a1fec7b70e75002614180ed00be0184031805d00b600241fe84031d523cd42398f2288070a0c02f806100ba016c2018f371e4a0b7484844038506017c030805d00b6100c7908ea3075e1b0c2ac855d1e5a3cbc21a8f2b01ca018402f805b217a3ca4044808b04321e6a201c05f00ba016c2b09091218e429c79943fd850603b4030806300ba016c20183fd1dc23f7c7d78473844e43121fec40300c2018c02e8ecb1d82038c030806308063b2c7c480091f420184031805d1d8208bc7db821905060224045805b01be00940a183fd08f23ee47d68fb50f363ecc1dd843887fb0a0c02d806100c6017476080df004a050c00a80af045e3edc10c833d1b8202240458ec91f660ff4239843f1f721e6c7668fb487fb0cf425983fd098e14cc1b44ec9867a0eec2948ec906ce3bae21f84b29d970a0c02d81770362100c004806300ba3b2c76f8ed10432017403182291dd63ba27e1c0890116018c02e805700aa3ae47d48e9e9dd705dc14180890116018c02e805b028a053474f8edd036e13e4281855f0aaa3bac772879b1dce0ffc2dd82011d723ea61318fa89d97089c11a82191d951ce608490cb0e713ea600680010a7614748644ecb80c6100c0048fdb1fce05dc14180890116016c06f80af002a00940a1907d00c6374c141805b1fc63ea476584791fd21e6c7f28fad87fe)) (q (ReplayFast.packedGroup 6 0xa8407b90519ee23afe1d8838081ef00e407b809b02c73afc3aa40f79b6e0cd401c835506a6112c1f48ef91d1603dc026802f0156058c178504380be026436c87cb0eaa3fb47fac6691efd3fb67ba8fed1ee20cd401c835506a6112c1f48ef91fe305747454fed876227a232dc03906aa1124293865a9fd3149c30e4fab9f563dda7f3c5550afd3f960b7854d034d3f8e2aa800a9fa705bc14281a71fa61c4a7e3c5511f8d3f8619b816f0a9a069c1b982831fbf117432c4edf9dbe0dca7e3c54d02de0cdc36c86e10dbe1f2c3a1878d0f3a1d9c38d8373034a117410c8fc70cb13f6e7b98f7500c63df476f8f9c9fa71f2436b80989f931d947d481a49f573dcc7d58fc29f8f142c2f685d909ee16247bd4fc39eaa018c04c8fc18dc21d0c3b38ed09f630b1458d4fab9ee6018c7ba80990dc21d0c3b38f9d1efa15540bb8fab1e3a0a940db4fab866e118c1b985451ef63e6c7b14f9d866e152423083729f3708a423846658cca3dfa77bc2610579023e02d808f1caa01dc03980751ee63c747aa8ef71f360e547ba4f9b9f563dd419b84631f3a0dca047cf791f6207140478f631eaa3f040418f730a7e0cdc03f8f1d00b63dd42318f9b06e53f062f0824904523dea7d8cfb11f7b0eb47ba4fb19ef2016c7d8808301023d5478e85411f7a3be401a8fbf812e1b843a187ad0ae53ef67db8fb982a63db27dbc541050a3cec75c8fa29f633ec47b9853f00b6025c7dac6e10e861d9c7664fb38dae025a7d8cf73006a3be47ba853f066e016c78587a50f921d741b984631f5f051478e41f9840607e41784fad866a054c7ba8ef908c6112c1b98355210a1d7a7d5c1c302ae3db27d4c78d0e353e6e3b28f9b0ad93e9e10380cd07ba10347b8803906a53e96009801d0a323de428d82071ee210340664fa38a3215ca7cecf990ae53e6e3c687aa9f333a9c3d24eaf806a051477c436f866e1d8c1b74485867e0ecc75744838906129c2424f978106428a7cac43f09013e462f785330a293e360a88ef89f17112c1aa4f899ea63d5e7ab81349f0f0cf482b4f6180be04d400280969eb70a3c79d4f59806e00cc7454f579e4e1d8a7a9c54908d20dca7a8cf0b00c63d3e3d580971e871e3436f42af8aba01dc1c142ad855a0b941574f3f8a4e19b42c14f3d80ca02940084ea182da3a8279dc16f1e613ce60b782870386069c75c85749e6f1f0c3754f3582de07040d28f339d82025a798c54100d6069a797c5ef0cc61962796c33f06f93cae0b780f5050a069c09a8f298e323c9e3db86fa9e4b01f41c04f238106420a59cc2f905ea0bdc59c4f21894a127c19186a69e3f18f4006462182ea013c0cb461b8626135474e45c18c4213f430d45bd8b8213ec2de4f198ce6130405b8d790b4a07cc787c7d50e531f04394472b8ea21caa785c53f0ae53c1e32f8f7e9e0b114c2594f038bde1862089c33d0a6e067c0898125005e030c1b44f0186420a9a77fc52f081a170277ec42f084e333277bc53f0a823eba77ac0a901b93bce05480cc9dd319e433b86b28cb717bc30e46578cae141432d47c79fde3fc42f08fec83bb03840ee80a904291cd63e387349dcf195432982a508fd3b9614d847e9dc702a406f4ee182f207740174edf9d66026275ac0631d693b7614381a69db3008428a4ed18a9a3b3619b83709d93028c0704ec7866e01bc1b94ec584aa0bc2761c1770ab61452760c5dd0dad3afe3e586d89d7317743d24eb5866e0dc404a8eb38eba1f2436b43f5803e0fd2758c42f12f51dd63e387749d5f012c1b345f58a2a19ec2fa84b29d5b153c2bf47cf86220caa367c7cf0d9e1e442724eab85f21a0a340c4bb0d013aa619a835286db0cdc1b64ea78f921d72752c28715d106360b6818c8d0719cc34145f18cf617c2751c3350a360e741a945f18be212ca750c2630a3a00fc0c74e9f8a360e842b94737857a1c4c3e48736815b076c05680dc9d3b125c2724e9b8cf2137432786a68f370c443cd4dcb8c22180428a4d7985fe16943434ae585f212ec26887b589ce125e19783f38f2a1e5c3a643ef87de125c1f947818982167c828468f89921a3a39cc6770d1e17bc29685148d8305d4024853504f6067235ec0110d821afa355c59107b517362738695086b41143c742dd864a11e2045c52b0b01003e28e818c801705dc14b81b68013002c02f800900c601847918f3500ba100c754400d86461a92004c00b01da017c030805d00b6002479b8eab05ba0392004c00b0112022c02f806100ba016c0068f1f1d4642f479480091e5a156411785db0d8617641d7858f1e423cac1f490a91e5e1a5c798400980c20034005805f00b6017475180e500c20034005805f00b6017475190bd1e5214ec78f8089011608641158009001e1aac79083af086a3cac2c485e10a3215dc3d286bd0f6a17343488f310e2319ac35b46ab80be018478f80890116422438883e91e3242dc795400f80c2017c02d90bd1e523c7c157855d0d860ebc7938f21217e4304779400980c20034005805f00b642f4794853b001202240458f270d562ba40a983af1de6003c79046ab80c2002c006805f00b642f47948f1f00120224045808715d205641d790bf1e4100360068561067e002c044808b00be017402d86ab0e72424423887811d663abc2ed83850d86176432783af0b1e3ad47538eb107d2) (ReplayFast.packedGroup 6 0x124a121d0cd04850a7e2c485a684873eb47458f63053e43647aa81c11eda05bc04680891ee615347ab828304863df412482190352420c38e424383823db486a875904853d5e19b82c904c2054c0a68f751df23c7423180f506e61d7c3e586f302051d6610c854d066e05bc141829b03523c7438e87430ece0dcc2318f74848715441218f5705921d641808f71042a0cf40bc81df1f213d5e2a6833705060a6c78e81531eea3be423180f51eae0dca3acc335059209840a9814d1eea3be478e80f508961d627d6d0cd053e3fa404680891ee63d542a6833703823db40a9814d1eea3be478e80f508c63eb41b98f710ec614a43db86fb026a0a3c8698f7ca1a303d409a4fe9853e02346db81770aaa06d40db83211ec6087c79990c71ee23dd48688fe9053a437a7f4cdb71fd20a4c86fd0b305e13fa678e8f7d08ca0aac12a825d21be1d543e5877f1fd2123a86fc33506aa3fa62248fe8a1a315540bb81b5043e06dc6db82a32167080c1254f338aaa021c821429f853e01740048ebb1dc63a2a14fd0d11eaa42cc7b9829f1efa41447b18f330a96436e0b790d7034943468598f7321a241462a9833f20a1434686c90d11d1543660738f63217e3aea868d0b31ee6025c8638f71066a1b643e58f750eaa0d5422590b4a17f089c23850b3a16600d47ac90b582ba3be2859c29f00c642cc04b4fa99f521d92859cf7d0dc2420e3a187671f563dd2821c57f0b0a14a41e2429f8aa242fc14f4fe180c2025a7e3c7550f961b6404b4f53881a0d9227ac05f012d0a7e14f8f551f8e3dcc27a833f0aa236dc01880391eb23dc429483b107060d9423784750cb7102c1fd84b289eb3dd403084f51fc23db227ac061012e1b6436f87cb0f1a1d5438d873d208601840b78551034e0af427a82610cb63d4c7b85051807241427f0d0b3012d3f1e14f8f5500c23de47ba8fc700c23f847b68fed82a6025c01a8ef89fc3018404b800506de3abc78e436f80c20a1423181350df61edc1b74fc78dbe3f1c3c6828321693e6e01a90829dbf0864070429f8aa236dc0bb8edf1ee606d40db90c7053e0a947b88f1d066a00e402f80970db21f2c3aa865b06aa11247b185270bde185c18290a49dbf05dc2a88063036e0a0c1528f1d1f36025c0028f7508c604d437d87b70ec63b7a7cdc0630dc21d0c3b38edf9ec60dc67cd8f7b04fb151476640f79eee03dc7fa851721b609f41b88edf1eaa3d8c0e08f6d1ee63df403084f309da3dd47ce87650eba1e343e4871b0dae43647be8061051e3c7404980351fb7052477c427d86e23b7c7aa81c11eda018428b84f109da154486a85831ef2147c7b883b11eea3dcc8688f2f08ba0dcc164875d04fa1f2477c86d7006a024a7e1c6330a290dc67fa83709f57018c7ce437186e23afe2a98ebe85470a7c15182f086e33eac1b84ebf8a2e15fa1b8cf7306e23f0c0bb8f751ee6018c7f643719ef2147c7b8833d06e2154c75f43719ee60dc47d5c5511fb50dc60318f7500021b843a187671f3a3df42f784f109da1b8436f87430f1a1d9c38d83731fc211742318fab1ea903de7bb837101ed43761d88580a183152486050db8aa615fa86cc1a921af0864124479d8f961e7427b50d58a4a434e2a8857e86e33fd41b850cf8aa60cfc3338f6d03823d540bb81b70c860e121b8c371219b154c293857ea18f154c7a9c3b10a52160a76fc5271fcd0dc67b98edf06e215547aa81c120ed0dc683b8063066e07047aa8f6302ee0dc276fcf731dbe3db47a9850509f215447be80631eea3e743ae87c90dae024c01c80351ee23be47efc45904fa18727a9cf7500c6433c7a98f550a9a434403190cd066e1b843a18767218e3f7c1b950d18506018c8608f1d0536433e7be8f9d0eba1f2436b90cd812600e47b885290afd4306031833708c643041b950c99dea3aea863c4fd0afd3d4e031833702ee155400581b71e3a0a0c14c8f7d1ea611a4860c75d0ec61f243db86d70df6024c00281349dbf3dcc031833703823d547b181770aaa0dc60da8f9b044e08647bd8ebb0a8a0dc43ae87610f921f0c36b86eb01b6000c04940f79eee03dc8608edea0ef41dc7b650c19fea154c85fc5250afd42e60b780611dbb152c76e409b850606da04cc58f0b75000604c80010135429e14c81b69dbf429c76f8f54a16b1c6c7f24edf9ee61534031833721723db485a80351df23dd476f8463216d42e67b9854d00c63f4c78e8eaf216b153475a50a79eee42d47b980631eea026437087430ece3e7485350b59eee15540bb8f7300c603dc7ba8fed81321b843a18767036e3e747be83370a4a0a9478e846306e615147568f7a9f5719641528f1c81ef3ddc7bc8fab1eea03dc7aa80611fda3db404c907721671b643e58755216a42ec1d88f71066a00e41aa844b21663be47be828f216f052478e50b3866a42ca85ac06102de1b6436f87cb0f1a1d5438d81a709ea152c7be90bb07623dc4859c03906aa112c32d827d1df13fb603080990dbe1e3438d8fed215b42b414390a6a15b05bc0d390a98a96429e3328f7c9fdb018404c86d90f961d547f6504385060a14821908f88f63c72846c16f034e068c2a382191ef61a5c2ed5089826a03d4841c1531df141de3378f7e81ef05dc7bc80f71e45415e0f182f0a087154c150c5ef0cb103de7ba81770aa60cfc8218f1d053a))) (q (q (ReplayFast.packedGroup 6 0x1e343b3871b1e760a0c797855d1ee63bde19b8ff49d5f157c14c8f2e8c333bdc0a286188e3300e47a78e9e8c33395438c8f5500c200642a08eaf1eda3be482186df0f1a1c6c76e8f7d0aba1862317c1770452163c0dc85d705061a443174eff840e3bfa77bce551eda00647b18f1d00be1c647aa8f331f6e1c4c7bc87c90dae025c7ac820704951cf62328f608e331c6475746198dbe1e3439e86e10e861eb400c85731f46145c7bc85ef1efe197c34486591dee1862782c4571e093c1e02a80190ae63e8c28b8f790bde11647c883690b523c1c30b4eaf9caa3dcc03190931e3a3abc7dac0190a7e3ed2152c07f02ee0a9485050939ee60064847c56307963dd42318cae9ec30a247b084098a7a10221aac33506a942360b781a69e6705bc2a08f329f93023c06a90c89f4f05bc13e821b1f913e960738094811f3d8c72a8019003a3e947d3808e9def0a0c77b44098f5a1f14204508980320eb40bb8f231fbe0a0c8448f1d1ec31d0c37086fd1ec142263e287ad00320a0c14c8f7d0a7a10227efc1771fbd3ec60bb8f2305323df42328fb0a08700d404b4eaf9d5e025a7fac46306e53fc60308ff102ee3d527f8c06100be3d5478e8fdf852e3c8a7d6c5ef0a663f7a7bbc55f214d1c660419092803300647bb866d0e310e0619f908886fb0cfc040847b07050d9e0358f2a80333eb47bb855300320e1c19f836700ee0e021b3cff11eaa3db47d6833f00320e1c7bb8e5500c207047fa801301023c741be8f7d0a963dd423283a31e563dc477c852908b20d9a1becff50042004c8218e551eee3eb42a9833f00320e1c6db8f7507463dc4294836706ca130c1be846f08ea18d425983d70a290df67d6833f1eee00641c3837ca1130e1c1c050779d760d9c07380511d15410e72a80191eee410c2948f7107463dd2821cfad1eee154c00c83870b053fd67d68019070e42ec7bb4ff19eee3eb42a9833f00320e1c04183808b9b134c2e64fad9eee1c647d690769fa7153c2c04fad9ee63f4c7f88e5500ea3d542a6816f00e23aec0398f1d00b60cdc7bb82851fea153c2a88f7b1efa086c2348fac9feb3dcc00c83871eee3dd41c58f710a5216027f8cf7300320e5c7ba47af8f961eba7e9cf7300320e1c7ba8397071639547ab8f709f5b06a47d483749eaf012c050473f83820a1c39b8edc8dcf1f24373471980320e1c2c28f768ccb3cac7c642a18fba1cfc16d40199eee006415086650cda4332332c0831eaa01f475d80771caa020478e805b00463db433290a90e310df62a9837c8e330a140e0816f0aa6069c38987190f921edc36b86fb012e3d8401c845d1ee20ec41be46659eaa3db40e08f1d050a19942a58f7d218e3dc401c80970dbe1e3438d908d1efd19960e0828502de3f4c0d380e70e263a2c3e486d71f590a8600c8f770542055c332410981ea112c02081088ccb3ddc33280189ea70c0c17846f38bde194a332c2a10cda0a840a686651eaa0a8402d8f1d1caa3dcc2a683371eea118c1b987630f6e1bec3af87cb0de6054c77c803501ea04d414182c904c2040a332c2a10cda410a150cf73054201d47aa854d1eda01cc78e8285066e016c7a9436f88c60dba150ce551eda3dcc7ab807f027a04ec7aa81c11eea3f9c7be86651eda39540e08f751fce3df42a882a09eaf39547b68f7300b63c747ab8f7502b2118c1b78ff11ea90dbe19b836e9fe3395403d8ebb01ce3fc27c4c46905123e227abcf731e3a39547b6805b1eea3fd47be86651ee639547ab8f5520871554821436f83820dba7fac28921813d5e0e0854d1fa50dbe2a6836f01130a147f240199eee022472a90830031090e3448f7e8033022472a8f7702ae052c7b68f7300323c741218f7508c601b41df8fc11ee1090e14182851fe90066121806d0142006402580471ee23be47ab8f751eaa118c2aa81b705063e6a841c33f0aa60ee41c0507d82ee3c8a828c64305593fd67aa817720f93f9e037908e9f833e347cdc0f5089604d424786fd0e861e127abcf6d050a153403683371ea73dd423183730ec61edc37d813501ea3e3275fc643090513ce19e836686df3ea41b9429d85d608da121c14b1e3903de020844b01ea0d5409a87530f921be2044cf7701ee02243368ebe81130dbc828824309e613b47b680891d16002407390d91d763d540e08f35012e086436f878d0e363d4c0d38f1d05061d64112d09d01b902267b68ebf06de090c6db829d011207047aa8f6302ee433c2388f23044a3dd484182831efa13bc27684650c621f143a186fd026a03d485a429d9d7e0dbc828829d1eaa018404b86df0f1a1c6c856429d9d7e0dbc12184ef09da3d5c78e81770aa636dc7b18471036e089414e4f57a0a2017c04b86e10e861f143308f7d051218c42328f749d7f090c75f836e9ea713cc2768f33850a069a1b7cff506dd0dc619e80511ea50dbe1b78f331eaa07047b68f731eea0234031824309e213b40a68f1d08c60dcc3b187b70df63d5c141908886df3dcc7b1836f1eda3e6c1b84faf8432038a1b7c2430a2e0dc400280351df23dd47f38f5506de3eba1b8c063012e3f043708f550e861d9c1b8508f9f3a3ea476e4fc180c63f0404b4edd82de3b72121cff50485420e78e829d853a07e41254fe99d76039c7454fad812e00d485a4759850e0a148478f7c89271d5422587cb0efe) (ReplayFast.packedGroup 6 0x42365c6cb002109f6034827c8df701bc7f246f9872e3eaa375c33f1e491b7e0378ed08d570d04355468f8cee1a3a35fc1c91d41002e03f800a8d631554045423180f608c20f2c17903c91a8e33c86a28d4f19e435346a98cf21aa20dac177036906ce0bb81b287b70d041ed419f82ea067a0cec175033906660ba8198833705d40cd4363867a0d8a1b4c33d06d1165633e859487070cfc1c1425f82f6097a223c343088d065e0ba819686cb0cf41b24361867a0d821bec55d06f91a4603f8fe28d1b01ec85f438186463a6a1b8c08321210a5e19e90c2842f10041b2401985d60b9c1544007800e052c00c41b187420a5a0d3c6b70c0e1ad2047c54102de06c40d340199e3a023c0368f73000e00640328ebb0ac23d8c102c07502ee089c0da408f86e2001c00c8075011e08142b083808423084417082168d170ecc361401986e20062332c5e10ad91026035816f21a23ca4798437f87421022157c55d0d850a8e19f845d06fd00660038f1d1eaa01ac04780190a823db410281c3070e3dd4332833f0546001a102cf751e3a023c19f800700323db41028f5502de15040e182851e621c743a187850f5a3a7c2b98f710a2e0ecc2428449091e0a8e22e8465055e3df2102c007011e01dc2b086c31ec605dc04780071e460a0c7ba8f1d07663dc434680190a3605dc0478561000e01dc0da82291ef614ec10f8f231eea36dc15182050ada1a2c3d34205803217847bc820504951a367be84651f811a2e3e587550c5e3e32318c0770d8518be02084088c5b1564361461980ee428a2f6c32120bd090e03a82428b271d0c38e44ef83863cca047c00702a2023a23bc29305e10d4e01e80b706a50e1675c8570811f023c1b8c157000d026e26e82dc811f3be400c8f730a7e3db47ba808f1eaa070c1c28370811f3dcc00c8f6d1eea0e5477c853f066e001c0bb8075070a3c7407a8463011e0dcc7be87630abe1edc37d809b21a10e160a5800686e33c742318f2a852f010474f9075081109de0e18edd03633ae42b9408f866e3e22003c0191caa001c0e68f6d011e018c7f88f72811f0e140038e55003207347b681c51eaa023c04182431efa3dd47ef8f1d08ca0eb47b181770ac214f479182831b6e06dc8688f9b0dfa3dc43a187850f8a123c31884490bda14cc13b861f0d163dfa047c1b11df200647b9853f066e39541cc837108ba0dcc3b087c30dd61d743e486d70ebe1f2c3aa8007038a3d540e68f6d052e01fc03d808f09063aec0498477000611ee10c80da852f006472a8007038a3d540e68f6d0486052424141b180323dcc29f83371caa0e641b8845d06e61d743e4877d0dae1d7c3e58755000e07147aa8177039a3db47b18563006a3dd41e5840901263dc419e808f0486120c14b800b091e06c427c8449044e41da047c0191caa001c0e28f55002601ec0478fe886e3006472a8007039a3db40a6837088ef05dc14c855f03650dc61b88f1c870b3be400c8e55000e07347dc41b782ee06dc0da829321490dc600c8e551ee60e64847424382ee3dda003ce5500323ef400341b9889a04ce3c880a38fa21dca003ce5508ee3d5403081b901463be485b80a31df239547ba81b908ee3d5400c85411ec61c647b880071f463de41218f59012e1b7c3c6871b1eb63df43318fac800f028c77c80191caa3dd41c284771eaa150438c8f7100aa05bc22e87a70f4a1eac3e587c90f1a1d5437c87130dbe069404b80010432001c0028f591f9204ca051ce55070a06e41b884771eaa00642a0845d20861b843a187ad0f8a15cc27780a31e3a11ec7be862d0d221c447bf40a39ec639547ba837108ee3d5400c85410e323dc482186e10e861eb42b98fa31ef2090c745816f0dbe1e3438d81a5043213c436c87cb0d7e00d407a80111e7a028c75d807d01b911de1b881b9070a11747ba90891ca9102619a851b1f1506e61c2845d1ec6395400c837108ee016c030805f00ba3d5478e8ebb02ee158423d82271efa06e414184090e861b8400080091dea3a2a23bc477028a3db41b880191eea0e1472a8f1d0e7a3df42c9837901063d543ac8b030c862ba22c9c38500323dd47b683711caa3c7439e8f7d0c321574237847508ee0cfc7b18db70c5e21b429d85411ef63d5411481b90c86193c2eb85930b220a8c2598f7f0d1a1ac2436c0190e323c1c7b8462f9caa1eac3c686df012e05747ac46199eda05dc7aa875910da190c42b44779eda0dc472a8019070a11747b18ef920861b8436f87430f1a1eb43e2871b02b211ec23b80811efa14f476e84090ae63e8c7aa828309de3de40bb8561037218bc16e8f7f0d121ad21b8cf751caa00641c2845d0ac63dcc1e583370a7e018c1b987190eca1d747b8878d0f921eac36b85731f46025c28b8f7906e23d621c2c6191d5e05247978f7d1d5e18647ba8e551df23cec7b98fdf1eaa01847578e551eea3cbc7be8ef91e763dcc040833f003214f430c90430e321b847b887430f5a15cc7d185171ef20e141bf85050a063dfc344866b0b6e0d5c30b424384863bfa79dc0631f3a3acc8214f2f9d5e18647ed86191d5e0a6c72a8f3b1ee615747974f3b80c63ed48214eaf9e3a186479d8f551caa3dd402f8fed00321b7c3c6871b1eb63abc7be4f3b9eea186400c85631f623dcc1e5846315fd3abe00c8eaf1eaa150437086df0e86)) (q (ReplayFast.packedGroup 6 0x41f43c080bf027e0b147a5900b00ca098c0844135a06240d4008816f1f9e01d41d3839b20722194810401182de3f3c3c2903b00ea08147788011204e01a413e87611e6e186474c80a50f9240c407480db0432431414181348f9340d40b78fcf00ea1e0c81081511e2e186474c803b040a3bc43c2903b0022409c13e875f210a112c1bf83552072145c2aa83c10b011e0e02583bd014118661028ef102de3f3c3c2903b0022409c13e875f210a01d40a88f17008a028430c83c1077a40e481a862f204118660b78fcf00ea1e1481d8011204e40c430c8865207240d42f2814b1e96120c77f470d8a6e066a30cc619026b3cbc1028ef102de3f3c3c2903b0022409c13e87631e4e054478b80f5026918660b78fcf00ea0114050801105061b942aa83c2826b01a409a8463206900460b78fcf0f0a40ec03a81511e2e004474c804501420ecc1dc83b7204240d481c90310a76179428d8eae802305bc7e7907d050601d40a88f17040a3bc4052803b0c320edc3c080a108ba012c024813f20423e0c7a5833502da019407a8011026918660b78fcf0f0a40ec0a88f17040a3bc481880e90c320ecc1dc9021206a40e431783e50bca1f22278c1ff033505be0a584f120723d2c0b7902700ee420a0b7c1511e2e40d40b782051de2019c2a68ef708c61d8c79390d1050a3c8a278c4f1038606fc386900a8def3bdc23186c78d8e1d8a278c541206a05bc1028ef100ce054478b86f71f0601243c1900b0362408429b819b03fe3a64052803b02963d2c07a84f08f07081477881511e2e1bdc386c6c11f051bde033803f0dee1c2600781e704951bde2a087090bba436a239c049032d05be1c3903502de40e41ca83a1204e408403b8f5682df40d41c3816f20420e2c81385530807149c2c0410980820cd407a8783021105be2019031070e0814778806702de054478b804b0a52219410b858100ee01cc74c8539204e3d2c052803b066e03d423186cb0ece0dd2201c387206a0e9c1c89039204e01dc85d436780ee0ee405042059e5201c41b384032042219481c804b01420ecc8139035040a0e1c0a58f4b00da118c77b87631e4e434414181572016070c2398fce88073c8c1b386f71f061c3481c81c308063f3a386c0490e1a0e1c34683b9078214ac7e79035204e40c40cd854d03fe3a641f28ec91e53054478b4ec99d163cc43a9470d86ce01c405080491f06055c80586f7839206ec81c868d1f9d0d9e038903502a23c5c1b3903910ca40840208ec900923e0c29081572016098c0c7870d0dee04247974ec980e202841c38f2890cb012c1df80a086cf052c102903502a23c5c0d8902100e2012c05083b3204e0cdc1c38f331d3200ec7a5848301ea3bdc036846306ce1d7c4328fcf0d7a089c7644f2980e23ca481c868d1f9e02841dc9027206a0d9e2a68157029605448058f4b06ce3c5a794c2051e5240d2102c5390a8208147e74f299e663cac79490309e573cac8138071076e0282795c53f1e553cd611380dc9e6702a403880de9e573cac798cea71dee3cbe0a58f4a9e57146c3d28f0a9e533a643cf85e520763c961108ffa9e47055c8054f1d8a8207140d2441980c2071482144138826128c20c4e8b80823a2a78ccedf0349285650a8a190912283a3cfc79f0f113bde0368ef69e0f17ec28a4eff88c6341a77cc4e51dcf1c443c84edd84aa0a02768c0d517713aee0f185149d731e9c2b6445988b20da2757c62f1d4741d42b64ea1885e341a74dc3e31d451f263e484309d17112c1a84e558a4e1544330857e9b6f0c8c1784d798a660da25a7c5190bce15b2436c06b09dd124e249862e8f1300f43c447dd9eca11947b445838aa2199c2c147d1808a02821b3c46306cd1f2e142878c8de7154433086f28f0f1e1c7af478580ea1e123e4c71d0ead1f1629983648f8701d405045778aee13b42ba44f182de0a1427781c3011e1c5427886bc8f8311647c347b780ee2d3a3bec0770ef91eb61ec80b080233c9c00847a3864241c23d0c3e51d511e7e83a87948f2f14fc76647958a3615c23c6c6df0f173ea437d478987ca3a8a3c3cf6703863d323c2c2290ab606d23c1c6f700211e062b083828efb154c1c147738abe3b9a072c07901c91dc62a08f388edb018479a476b87323d42089c17502251da6339878086a70cd41a942778a8209da3b2c5451f4d1cfe030873e86df01bc1b7475d83863eda3acc2ff1e311d5617f9060842f0cf410b4751867a3e42044c06f0111003e0b6800e8e8719cc6bc416782b6059a0b5c15b02d506460b68190831705b40c5418f82da063a1a8c33506a10a4615a829082d3056c0b441a982de06a20d1c16f03450dce19b8372834b05bc0d246938cea1a4a342c6730d090dd619b83748d0f19cc34346958cea1a52317c3a10c5d1c1e3a887068e831e5c3ca46c58e861b12365c7430d951b863a186e087ab1e341ea46c98f1a1b2239ec78d0f051c963c687648ddb1e3437647238f821db238fc7c10e3d1bbe3e086ee8e231f4438842db8fa20b6a390c7d10ed51c4e3ee87128dfb1f0c37e471d8f861dc2371c7cb0dc51aee3e486ba8a471e8c29144f78f4213da38cc79f09ed12763c5849c8e271e1c24e47118f1212721eac76907a90b6e3a082da83b31c8c0ec46fd8e420762362c72503b1004636280108d771aec00846c98d92) (ReplayFast.packedGroup 6 0xcc38b80e1207602fc8108529048a14e42a98555204e3f3c3b285931de102fe0088e8700063a64019871701c23f1c0ee8f830a420f5c0088e8700063a64019871701c202fc36c85270e1616040c6855306a6081481343d783ba3e0c1eb854520610f5e1c380111d0e000c74c80330e2e038481d80ed012a1b6484287a107ae40823d0c5210f4115161c3854483bb004474380031d3200cc38b80e120763d540ee85390aa615548138fcf0eca3bc438b80110b263a1a0eec52b0b0207748188f550a8b004474380031d3200cc38b80e120760ed48138545040a039c778868d1f9e164e7d984038bba3ebc0d24205a07615140088e8700063a6401980e11d690776102902100223a1c0018e9901c2106c0ee42059eaa14ac0018e9901c240ec0088e87040a091481880ed12ee0f5e1d8902704131514104424587761602102c52b00ae06747aa80031d3203840088e870a72154c813820920620eec10284f2841300cc0768eb4840b183c2c2420387ae16520eec41301da0f944bc40bf80223a1c019809701220e1c1c780e7204e3a2c778400380223a1c0018031006e08247c1400380061c5c070903b00223a1c2018fcf0a8e02fc36b8097070e081481385530dd61604778852b04363e0c2c981a4817f40ec2a380bf20161c5c07085dd1d9206947a582190436091477881ff040601e40ee440380061c5c070903b00223a1c2aa868d1de21f2c04b86d71d4e09f481383b508051f2e2aa838708051c5e0088e8700c201747e7868d1de11b9e0088e8708e33d441d18470817f054c78b86e700223a1c01a90350cda0044743805f0006038481d80bf0b0a409c1c38545012e3acc77b459380223a1c01b871b1e86025c1c3816fa06a0e8c810805102dd08160088e87040a0e3c0289020836f08643b64003a06206dc0018fcf0aaa149c2bf86692079000e070903b00223a1c03085470b263bc4075821b034a1c5c38d8f371e86036c00180908b2740ec2a380111d0e402c07080a91c8a2ba42c9902700fa0ec481080391dbe1db22c9d03b0a8e0044743806101c23b343e587671e96164c03c8f1895d32ba403c8ee29d1701f485d4ae98342402c7a582ad050a2ba2722c0111d0e11ee1d49034836f40c423d903b00223a1c722824b03fe080c7c180371d163f3c2aa868d036e3bc481380eb1e513a2e0088e87206211ec12581ff1f0600dc0f380e1207601842a3809700223a1c03080370db21b5c38585dd0316423413082830cda0b220dbc083036d11ee0088e87073e3d44238c529204107f62a3806101d6064610d80951d820692070d03b00223a1c7228191002607f481c8f5701c23a640278f83037a071c7e78ffb2016155485981b6835340840088e87074640d2070cffb03fa40e40188013002a004474384711f9e06f40e08f832016015c02990211e2e3a2c2388fcf08f6409c2a380111d0e018479580931de21b5c2ee866d04f6038410c81a905060b22745c0111d0e004c00a80e701be3bc2373c14d1e9511ee0088e870aa611ec07680e720623bc41da86ea88f70044743806101261b6484290bd20620f94745903488e30044743868d08e23bc410c805d014a039c04986d70dce036a0fec013002a004474381c503963f3c7fd8f8300ae013c8108e99074a07f481380111d0e3cac79a8ef083fb004474381cb1f063fec0e6900b038a3f3c7228561036e07f413a81f78a6a06620c8d03b00223a1c72281911d3207dc23d8f831eae40e40e281cd07323f3c8058ffb1e7a409a7abc47b1f063d562958f51a06a0e1c0088e87072e3cbe81385530b0111ee0088e87070e072c0de90391f9e11ec8138083217511ee0088e87072e40d20fbc0111d0e00cc72281f7204e3cbc778805d01ce024c36c86d70dc61b9c23d9039038a07340e58fcf20163fec7c18f3d810615840db81fd04ea065a23dc0111d0e039c052805d1e7a3e0c0de8fcf010611ec2384f3d8aa6004474380330a56066c0f380bb07ba3cc481083e520620ed42c04f3187620d92797c0111d0e3cc479790389e7709ec0ce4f398cde40f2798c07d00223a1c0e28fcf1ff6089c149c561036907de0088e871c8a3cac7788f31207207140e681cb1f9e402c7fd8f8300f6089c86281b505260a5427c819d033609d40fb82f09e6300447438f2f9c8a3fec3468fcf037a07047c1900b0a5606740cd81fd03ee09ac178822b04913cae01980e71e5107962a28063006603b47918ecc832340ec0088e871c8a07947c181cb037a071c01b90391f9e3fec805868d0aaa3bc479581e7040606dc0419027040a09f43af870b049206ac336857f0592145c1308190840b0044743838707260e3c1024f2980ba3ca2795c24b1ff507960088e871e5e402c0f28fcf038a3caa797c0111d0e0734795cffb207208260ff86cc83cb39147fd820903fe066c31084f909f609ac0db90a5003a06cc0f2829505e13ca613e8f239d66024a104c27504113bfe1f28af89d9301ac142908c9d5f14d40ce486584aa0c8415547c9893e12023b0c13901f51b36295819a831f1d6c366818e8c33112c1aa401180223fea104c209032d0816818902102df14a410b41358dca06d40ce85ed0335042629b819c8023081477881511e2e05bc7e7807500220e1c09a87830142408402480451f063a640b680a5206a0e841c59039204e)))) (q (q (q (ReplayFast.packedGroup 6 0x2ba617e868492f30aec19549778b921a523ead05b0d091f2e29784f28f83419c34247a18c46049c156477d86561cee82d86868e67093c238c2fd08e21a1238bc55b03651c3e82286948e13096c373c44101f51b8e0de8f8e8db3413c34245938a6206722c3c43f08fd13ee2e484fa8aef1f5c3a084e089f71ccc34a44ef863e1a4c823816a88f718ac69a44718b0e09a222bc62b0d25114e2ae863087730f6c25943b58faa1c8c1f8437f824e188c15542798a560662119c061072e153404b8eb306e50896225804120f60d52102c52b0092066a0d4c3b90ef9062e2a681a4817303e412f4009843201e4112400180023c94004405d806a410c0b1837e802301ec119400980223a1c0048fcf017201740de818b00a63e0a02ec0b902a601720d1c2190bb502fe2a08e9e80bb402c0d480111d0e3bc402e80bf204200e410280950dae17740048fcf04f23d2c14281a3043209247fd4279828a02e2102d03500223a1c77880eb206202e40d480bf204200e40048fcf00ba025c36b85dd02a605148058f4b06de13bc8139039076a10e20d4c0bf0351062e05c80091f9e004474381bd038207147c1900b04f240e205fc0bf1d32057405c40bf817201543e080091f9e0044743818b2072150477881c5070e02fc36b85dd00ba423422982052015114e0048fcf01720a140a28f4a840b054c05c418ba06a0044743818b204e0e5c77880e7006600247e7805d1e461b7a0c5c529017200042a78055076213cc229818b095242ec79680810901062e05c852900aa0ec427984571e6202cc21c841482df013c0cd40b982de13b478b80111d0e13ec80580091f9e070401a8ef100ba3fec10280970eda1b6410c86e30e16091c0f3818b01723e0a1ebc745065d062e131818a840b05bc28b8001070e11c47e9903882df3c5c0088e8709f6402c0048fcf038200d4778805d02de40e410283d7012d08160048fcf02de40e47fd8f1700223a1c27d900b006a3bc402e86d90dae1b8c38585dd0d7e3c747c18219048e079c05cc1ff1d32029407380b882df11ec8188ffb1e2e004474384fb201600247e781c1006a3bc40b786d70bba092410c857682df0044743805d040a025c073838702de3a622bbc0091f9e004474381c11de201740d281a30a9a0a148138f4b076a077223dc0111d0e11ec27d900b00123f3c0088e8703823c5c01a8ef100ba03ac04886d70db215dc81c80010a9e3a9c84286df204e40d430c90210a5243722bbc0111d0e3c5c01a80091f9e13ec80581c11de2017407580911e861eac2a083ab0ae513ee0088e871e2e00247e78ef100ba13ec81c8ffb206a0eb420c86d70bba435c78e457580ae3cea2a3c5370e1d13ee0048fcf00223a1c27d8f83037a00d4778805d0a8e15d404b45478a8e15d637390348a8f1b64842903500223a1c01a85750a2e14a42a34575800219b475644fb800214ac27d45478c32408227dcf391d59100e2f9825e8547014c29a827f033900260048ffa81c314dc02b836880631eac2bb4009800208a412440038a1613ec30e4001800640e481d80e10a8e00247c1851d0a7615cc2a380311d3203840088e870f563d0c00080111d0e03840188e990a8e1c2205fc03300ba3e92004d03500223a1c81d80e105463f3c030854700623a6405f8ef100121b5c2ee800320723ebc78e42a380121b5c75384031e96151c0019039207601fc2ba85e52062164c1518ef104fa409a2bac0091e861eac2a3903b000640e429d80e10ae9164e2018f4b00fe1cec7fd40098a8e00c474c80e100223a1c2c98001801200022c9c54700223a1c0188e990066038404b44038a8e004474380311d3200cc070805f012e151c81d8003207214ec0708f430f56100c81885e50ae9100e36b8ea70bba164c7c180111d0e017c2a3903b000640e429d90351dee409c20182a38e2e40841d782a28e2f3d0c3d5903b000640e429d80e11d3d0a8e36e8f0d0a6e015c27984490a8e0a8c247470f80ae13ca384c0331e9d164e00190390a3a0044743805f0a8e00c474c8033207614ec0708fbe8afb41d47544547800640e4238c01107ae3a1a201c003207240ec0088e87010601f47e785451de100c6001903900223a1c01883d7875a40d2018cffb00223a1c018805d1de201847e7805b044e3bd2018c003207200c47c1851d07ae40ec29d80e100223efc743403187ae03840088e8700623bc402e809708e23fea018c0310806409a238c04f1e861eac238454584363c721ebc01107ae3a1a201c07d1dc502a61d78216806302a4018804f009a3e0c78b80e100223a1c03184031e86410a201c00320723fec070870f0e1102a60088e8700c640ec07080a91de209f43b386e10806025a238d03b000640e429d80e103fe066c28b857288073bc407080111d0e100c81880eb12f5100e0088e87006e00e401a8f8320423c5c29b840108b10f5e01a815d1e2d02a605480111d0e018c81d8003207214ec070815d1e2e410c36b84031f9e01ec06f400380063fea1a9c0550f81085e028821684f314ac13c819c848b149c334857c840b00440488e8683bb020485d41918a423aa205fc5470066039c0c8400381c2000c74c80111d0e02fc81883d7206a0ea40ee85292076079479741dda0623a640088e872042104c1cf8efe817f40d40088e8708e2004474380031d32) (ReplayFast.packedGroup 6 0x1a7c34e819084b30c0433c82550646176417841918c76155c180867920da0be430781910a2a2224831879b096a1f520c8c3010cf2163c0ef859105e240e412b8271088e0854259840b080a3f220c7d00b180e327482f819104b21ae429285270a2e0e1c29685350a66092c7ff8ff91ffa063c2f085a516f5149635c905f1e461374267890f064a1a9417c85250c9a409c19787450e8e41248278d0f0d06168459f8b7320622922292c3250d4a17bc79184dd0c8e196212cc191193a301c805905f0a4a197c12c42e185d60b8475d494987923f0c1e54525864a0be433c890f0a4a409c1978747209e343c3b4c60f16d1149612a82a9035a18342ff83031d75096682f860d064a1a9431c8f1f121e19e44a48f8703c6092c81a4191993a301c805905f070e1da41ee81910d72096428b83591a7214941258b7c84b31ae42e885d320be0c9433c85b916aa096469c8b7d04463d4a5becb7d1ff9149629885250496063a5b4c6830d0a168425f8b688323327483d8c06831f3dac7ec8fdd1ff2064402181c9031d41ee2ff85d10ba618345aa4949860641b24a3c947129214525aac90f121614523b4c5c320be0be42de843720f63bf43b48b550b42092c7f7508f8b422d5283dcce70eb22dea82fd07b20be165c17c86790bda409c844c32f0e8e413c34150838d0e3eae7d587d8a0f719e42f6902705f2343c1978747209e41de7598ccc813718ec04d50759d66416c7c65039886e3f2481c8368a0e32b247598a9aa0cf132c8315061916e0ae4434505f864a19e40ed83010996032c82e821504de059282ac5d10ba60c9433c830120ba41b412c8514a07b132c0b2503b816605927dec64d1f7940e67e480130096425c1e5503584723fd411e4647860609543235031826205a2323c3250cf219343238ebba0da3aec178502786260c3c53b46cd809e1b32810c0e31fc63b6a75ec0e31fc63af27f8c3111fe1402e7f28c069ff71a1425f8cfa9feb01ec3724ff1861e2e4a7f6c25905e13fa606a816a9fcb0b1c6884fe3977603545544fdb80a20da27e7c407086d3f261e683c300ee425a7e3c4371dfa3fca7e1c359086d2df62d08b7c8bb3077c2ec426b84d60bc27e0c12502c93efe2e985149f7b191c28a4fb9894e11e27dbc1df04053ed626c816a9f670c4c0b54fad89963eb27d8c3070196084a7d7c5d104053eb618380cb02a6059264ecc9d183d1d6617c87430eb21f641698fab8da60cba69fc1df0b29327664e8d3e9f530acc16544f1809e13c27d3c13109b205a23dec59f084e1ef47594f578602049406581649d67167c7594c9d993a3502693c5151eae06b41544c9d993a0be469387d90da60cbc7d2c313159d0846108821503b60922693c60f1a4e1a127abc6370c821452693c4bf1a4d13ee18e84fa8b9b19d42e64ec98a9a3b2279ec5411ead3cde0308f368f3f0e5c79e405d87420172249c39d0f3d044e1d0849280ab015408943618a660d824bbc31d12ed199629d86649e030c8c78044ef887e3c9220cc4db09dd02fe0e180be87270eb420c41e5872607922a2c0610a891866020861883b305c40ec46c582e21b1237ec1710df90f5619c83d489e7136c27944578632115a0c8c0430321062e037818a93d314d44f44273897e2ba207cc27301f1116629984588e1b015c386478181061e027cdc4b90846139a091c12302c91a4e3ec86d30f3513ce18f869288af135c22b436186c2132c2794f9189b64124822816905121a4a6b7cd6f09653e3615c82ca9f171394782c4350d251f2e02a8f050f953e262da868e9f0f18e47e14f83864a038a76bc0370a3a1daa07cc0f90805116602a84588ccb14643324ec99dee3ea47644ebd9ca23b5c0e28ebc9d6f3adc75e81bd1ca13dfe2ac85d4870b0e140d24f7d850a023a7bdc3ff0b6d1d9603787649db3008c76c4f798a363aa27b8c3af1ee13dde2c78f758ab217627b9d0950d0d3dc61ff82969ed3013c7b44f6d8cde15fa778c0571de13d562aa8f549ed314c4105819a9ecb0f0c0504f638cce434a7b0c5570bb13bc61008ef09e7714d479d46dba1161b6a0c6d05503193d6626d816a9eaf14640e285708527020c14947298e521d2a104c39304113d5629285809ea318ec23e436f872e0dba1b2c52f00960ef41b24f4f80361452403c54f0ba9201640384891009142e28585be9e9714f42b9436587fe0d9279ec0631e73071c04b4f378382025a79ac4610465024e03180ed0125024602f80909e6313547954f2f86260cb2363c4610d8e3e724f4c27b03311d2624689e88e6b0cb439a87488c2719f42c884b28c07180c309851489e714cc1a984f31e5b03240b244a9895a12a42404f2b82d607d637f84e483e307d416681f09e53134c26a8a8e882710e42094e99899a3a6211fc63b09ba1a9a11dc23f05ce08ea780c64f1e013c9608d845a9e470c943544f1d86661a4a396c72d04393c662af81b28fa7111407d47758eea1f4a78bc5c91dfd3c0609f82aa9dff0c7c26d86949deb02cc0f64ef18a62066a76fc5f701713b0606790ae9d6b14c40cc42d98c7a1a9a0f7c17f03de0b641334eb389821a1a74cc30b210d1d0e26087429d1712fc34240998a5a02623bac77508a13a1e0d58f008bd312f42f483f107de17142e383d306960d2436487189c8b0c5434947cf85761f3a69ac4270bd1)) (q (ReplayFast.packedGroup 6 0x99a7dfc04f043f14ac0ce4019843e0062111c6790c7a3c7c11182f104ba3bb4293867086ff4124822837f05d6063a39ac643027e4144149848285231cd4148418f863e063a7d3c3171f4d042602b8108985f0ca4832826697c73f6415bc2b717c60aec61742b7856e0ae45f74ecf9ea63062305c60b0a29083e109820f1d1b013c757404d809e0134140427f9d1a09fc7674eed8ba23efa749ceed1d26039c73d50a1921e00ba84ec15d02dd425600e80130199424e26d831f02d1424618f8f90a11301143e14f59863e3d62840cd0f085a32c283dd03900920a0272dc1c31cb5339e2d28ce6a0d3078406187aca0bf0c3c194468383d21a0a756c5271d5941767d38d04a0af170c067823aa08f10fc81ec357213140ee35a8fd88fc71f8c34a412586063304092816e80f708f411c807b1dc540e61408f8f03353fb629885b89a4f095430685ff1a4d0c6633e9056851b0c6426d84f3051a05a2775c67b1fd93a3e11e82370ab61b92728c4c31dd5393e7278e5101ce03ac747412189960c0c0904e63888a12ca47dc2f7065d23de47b88fb005d05be7c7816f050135067318d4086ff136c18f9049208a0dfa16cc32305b13e3e29a82809f0f049c7c34f67862a0cba0f6c1d303d93d3631e82aa9d83157432a4d419a823b0456641c983923e3a731c31b063a2b3a729c4af094a116a2bec3e90af91b8e7298f670dc6398a729ce53038a072c7a647a98f621ea2743c07100ea08da72ec13b1d0d09fe0738e5c84170c0413f820b02c939667328f93037a3daa729ce53037e3962818c5070a1a1752805c31d1a4a28c27fdc55b0bad059e0b38c7c9fe303040584fe981c602c20e8c30103a13a265c98e649ca3394474480ed1da5397e6a68dcf039a3762727ce511c9e03a472f4fe59b9e36ec0e08d4c9f933f8c0718ece997f32fc72d4f57898e3d5a7e1cdf31c8207246dc4fc19be639047dac1cd1ac13ab62bf8ead0aa21a927d8c5510ca93e1e04381588f7b136418f845702621ef27a9c31b1a493cb66b081c11b993c667cf8e5b038e3d7277ac2550c7a0aa2760cd251a751c5e38b8f190d493a2e11e82370ab634e603a86e49a4b172459690471dfd33ae26b89769983131c7e043719e320dc4862807f090532fe72b81bf1d092e0630685ed0cf62e0264ec64f08f13186311841897a7188c2794b939d22039c76d4b8184aa17b4190867d1a4d059e0b386091a212df62d18ce882cf059c6894b7380f201c40ac4b559dfa343a59fd0630e712c862aa8ff882cf3f940b34a5da07603c20b3cb2104aa0c0c08c82810a6a059c52e819b0626013c52481650eb2132c54d4b2182ce0be4813832f0e8e413c5af8d0f0b421a0a52ec2f903360cbc027874702ca413c25a8684821741f42414107827a0de42414005a196042c00281068f7b411c0b4437f89e60dfc0b4456b894212b420b416782ce0c5417c832f060204645b48747209e0be412ccccd1d66343a0c8c31516a9063e77f8ec11eb1059e18082f90cfe09840c78167198234f408c8b6919d61ef42b58b2082cf19e40b385ed05f20644813832e832319fc0b3830102322da433c85ed04c2063c17c8747209e064483b82f904b1064621d86b9032240143b4cccd1dfa108465f44958b4242220e8c11916d1059e0e881670ed2095417c8a5d062a0cbc3a29049092a0be418a832f0e8e413c393874520920954596830302320a04524817d0d0a074c0f684b52075297617c8bd317021e6c3ac81d30e8e33ac393830302322cfa138c67d04e1059e7f881d105f20cbc3a2904902ce2f4c24aca5d1fc63d620b3c49503a23f8c7f882f9065e1d1482481671eb22aa20b3c2f9065e1d14824867318c22e040b38ace965b136c7f444959fe2074417c849517a62e4c52e8b2d16ab1f343ec874f9f221d3a596c11906022da45d7872d8982149617c8684892b0c0417c879b0e8e413c08c8b69092a0354838449585f21e6c3a3904f02320c043a290491fe21cb2145c071014107463b48b5504aa0c8c33c82f9036a0cbc3a2874720921c9c827830302320bc414081d102fa1a1425a849502ca02cc14581ed02d60354596428b95921d54524416782b6059c0e9828b0a491da67f181b50ed12da6065903c96ab038c7f18c4b04922c4c15c8ece967f0a04265817d11133bd40b247d5a0d21c0a145c28b05411eee194904b02d11da617c832f0e8e413c3a2904906020464396c685096a1254260816502d6032c54d4659863605aa326c25720b9191e7e28f47050a4012090c1211e59176606a831b1f69164603b81588a4b0c443cd81d30e5a1d12205d0810b4d101682483d6831f063c68841b586220c4c52e419198ba0ae458e418f831e301c64e8191080a197c17c8d0f08163fc41978747209e3acc0da847905ce1da417c8ff1065e1d1c827824905f2183c34186850b2e12fc7d88cd688170be419181b508f1101617c8f1f080906d62678fe3209a2aa20c8cc9d180e402c0c781910d361a5c17c81b5080b3fc41978747209e183c7fd41b584aa0aac154855b00fe06d2138c1df05e109663078685097e34920c8c60d05f2064412387bb1a1e3ff42d08b2d14920354858904c832306442bc824904e2092417c8fd9200209647f88717065e3e4c3a382870c1e413c7458c5284e318f47ec8c4b05722c4a0c8c5ff0ce2) (ReplayFast.packedGroup 6 0x1bfe22286fe916b12e425b89f091670adc165426d860a19dc13682f090f312ec25b8c8c8fbb18ac6494761862a104a390cab909122b0a38bc4d31f151c26264840e8a1713f428546ff84ae1d8237ec313065d1bd625d84b913f1037600a801301b91b1661a8fa719291a762978fda856f2a2c15b8a348c67047402c460b80ee17f602480a084eb1bfc0b441f589aa07d40b4426b84ea09aa2f7c67904aa36da128c2511925144625d84b91541129e25d84b918ed127e3a084e6892b416c165446b8e92283a209c2f91f561492179c4d506260b8627386ff02d50b66645848d18d90ade15c8a7a85230c6c798427986221e6c47d8a4e84e312ec25c84b719b909462448c8a847f13541898f2a844717bc0fbcf8f0c2d06663a084e8832f0bdc17c899883071344235415f8bfa182a089c3151f49026604c8e98807f14b42dd402982ce00fc014832504924082014c15f0226343c0cb815f162600a45f1415f962600a415b8113060e00fc33c824903b60bc40c1815f047e34420c1c0f90d89057e6258c7d180e0bd416590270e8a1d1c8248731209e417469988f720e100a658981131a1e057c01481831fb2065e7d68fc680530b1401f8f1f0c7a057c33c8113060e41b481081db04ce0bc412d825d032e14b47768029003642820cbc1db041d057e0af8d108307094460d415f807e044c124863d1e3e08a40af86c502a60514156415f858a092401f8f1f04520b64253863d1e4219e4089830703b60bc412e906d055a088c0a2833d09fe060a089c11306160bcc687803f052207dc17082c9047e0c2c12582f305220b84138815f02ae125438681991d6a09e40cb841309f20f240099096892b092c72c8e651ed62e4c0e58b211fe90b8615b824b1fb107de68882c50496343c08982f3061607dc148caf514622b7458f83130929099e09d81ab0559044e12586fd16260adc089824b0dfa00fc133867920da343c11f870905c20a44353849f04962c4c15b8153029a05943108c7d204e312c85482f506521d148248b5f20ba05fc55f87dd1e350a4601f85d30ba2092c33c86230d3a1bd43198667052209c477684cb0a210b86384803f047e092c37e82670cf21a9479186230c7218cc333849f052240d4170851184962c4c0a9815702ca1884134851120fa2522384c24b0dfa2f8c589426796260adc0718fe30e2e3f240ab8eb704f2099a37ecd111626092c16281f783ee31f46038b5f0be70aec0b6402d805a17ca37ac4cd167d13be26384ee8523210443c88cf116e24fc450831302620bec14846c5860e133483b8e988bef10dc77745e9856e2bb457382b515e9159e263845a84e316f45bd843716aa3fba134c1570dc5099e38b8ebc84a709c47b042518576326a0c7cf3b0a6a3d3a0c1c45b0c3d05b60bf8f5e82270b247ec41058bee097a01fc03f1a2902d61838b68807f059c60390c903ce19d418387090cee3e242668e990b2e16ac2d88113043231f418a82f5065e1d143a3874b2092411439887210dde1b44687818f150e056c26d81691eb213cc77f80d301a217142e38b13057602d41278c2f0252189c150826902da00fc0c186c50dfa13dc37a8339067623e408284bd0e2502d674c8597099a22cc45a8c3f084e17ac62e856704ce181c128825318a613dc2f480b50d952a1e53b824f150d063e18a82f5065e1d2c36886ef0e8e1cc43a281db0b2e0c1c19082f120da093412e8a87214e063c0d682070a2a059443480fd057609a2543c2f514622a6c15d84270bd6099e133826901fa072c52e411384922f3c5718a87062a0bd419782bb0e8e1d2c7ec87210da2054c60c8ff702ca3c445d780b3084e0fbc08985ea8e1343245ce8d0f18fa0c5417a832f0e8e1cc4827870916fa23de17a830716d2046c62f824f056a34ea384cc991a260c5417a832f0e8e413c3a29049060e09cc759907119ae136c0b490a70236131c091812703560594060870911ed326618a82f5065e1d1c827830716d2046c8588d12973b09246a082fd179e2b8c5438315065e0aec3a3903b209e3eb4759900b20e12a1e5438f5317392f3e5e78c988247131c18380c70245402e7a98bae95c7402c5714b2d863a2cb2864c167180e092c0b381f71ed62c4c0bf8b5e86ff0c841bf50c5886e001a83bc20702c92dfe10d8f9296fb41dc6894b7b96f62df45bf50b184e633ea59bc2f505ee2cda69ac207048d306669285c91a6a2a6a5e7c31502ce30645e78ac905ea42c2861c2f5065d423e17c86869a8335045e84d3b860e2da407e826899d318d4221847c8beb15742fa4ce796f633a45bf85a31a752dee5bd859f211d2dee6738b7a9f130c247c445f38be63bb2860d04b20bd42fe18482f085230ad414850bd8a6216da85dc0270042037285bc63b1f2942d63278f948bf317e4222825ea16709741545081849e099a699cacd1f4e34ca3f1c3150fc53a467328e9101da3fca288c43921023fca016c511005a097a0c7d049208a063a62fcc5f04e6314a858c405165930be12782b5185d42be68a8bbb0b92343a856c25b05553c1e82490451eb23bfc0678f068edb0e5c2a6876ca153059c60350a7862a136c826832f019e1d14824904502d213cc77f81270c46170c3d14f078b86090264ec32319391a3e34785a90b5e3c1a851c5530a290b7e16f82aaa0cb412c7d341e983d2))) (q (q (ReplayFast.packedGroup 6 0x14d45708eaf04c2089428d853f0c5e42143d3856d0ea63a9c77b844b033612c42528daf09da377c78581ff082e10da276c1c310b6197c6e642259c0a3664225814b1b5a118c37b84ed044936be23090790d8d368e6d181c31b4d216e152885b1b4a17843c28db090b736947858dae8cab3a9c33e867b10b614542af86df1b7d159625884ab094a12bc7858564853319ec33c855f053219522b2ce2f09e215927d1ce391f1719dc33c86b49ee30aa40e08ea495df371431182e905da37ac15481c1050e2bba7b3c67d0cf23c861148ffa9e333c646ad4e03829e3582495cded039a356a358ce3b1e16376211cc2390a561ac47018ae109560dac257862308fa14ac33e867b02ea15e428a801b043e183c6e88dd708c224ac22582a31b19380e3588e030cc2377a701c52b15c12c160e090b895c319ec33b82a31ca6185a358c40f086d15961f48d6e847315947908e030a563f4c043821705de0ba433c85850d6208e45708fe50cde3782570cb05160217245704f218a563f4c6ee8e03881e10ea2b2ce030aca3c667858d4c8acb380c2b28d5a9c070f0421c45659aa2147c2b24d338af214522b2cd510a56085c33d8677054635247298d570c2e19846af84610449103e25884a51e1634cc20b4389896212942088f69081d085e10b83870aca380c1c48f058f660a5a701c5651c0637541c88dd69c07085c6e94565870e10e21c4c5651c0638541c48e209c070e6c1c58e128acb37dc6fe83911c05085e1c385650c16085a719cf7b1bb11ece25884a51de234ec20a45658aca3dec7828e0509560cfc0ba84a50cfa12c429b85f51c7e2df46e2810904c209ec39f8dea8acb3c141c383ab075a15943d981cd038a38cc7cb8dbe9c6705d402b853716fa3cec6de47b39c063afc2ac8e311d7e14e429b87b30ade3d9c7788e2e8f670a5c1ee870d03ce1e9c3d787b30b4f16242f085a68f671ecc7128ef11ba91ece7b88e2e8ecb381c2b4cf0b1ba11596782833f06d60e1c33e84b1095612940ba85170ad214645be85f51e42380c17482ed0212151c13d860f055237a471982bd850e2bc210bcf051ef60e1c6ac8d510212151c10b85690aca183c591421782ea3c146a8853716fa352c255833f094a19f425885f51abe0424130838700ae3dec6ac87651aaa085c3d983fd1e76353c0e182870579085e75f85591aba0a5c1ee870d03ce14dc7bd8d5905de0b8c7b882170426356c78c829e9e0b3c141d283870742182c6ab4f059ef63c146ac83870c153dee0ba852b1ec13a6e01c8e9a9ee714c46ed4b7d8cfa19ec19f8b7c9ecf19f433b8ddb1ef63752760c5e51bb91db633d86791d811d961d38d5680633d0c01840099c5a1d946c08d99006a00243b640798cf619e4329865508ba0a0c3c5405588ba38b41cb82330eca00e401980351b0238146b88d9900f201523c5c78b19b93d8633e867b067e428a7afc04f03fe3bca7a7c67d096212ac2528e0b1bee0cfc2fa4f1b8a3614647858e068ed714643b54345806600d46b140019b8e00047178061075a1dc202ac1ff00a902a675f8537067a19f425884ab094a05d42fa8559015239242f0800081533afc2ac83450152390c6e4851900c209dc1d68f1a815314dc1a285e10bca3c8471290b901521c6c6b98f43006638bc1d68f36834714e433c8f0b1bda17846f78fa30f4a17740d181a49e5719e48184f2587d23aa2790cdc31b7e37047b88dc69e1719f433b8f0a9e3b19f433c8f7e9e3738547018e310ab23afa78cc67d0cee17846ad8f0b84023fb2782c3a31c5915be28c85e10add3bd66f2806f1b793b5e6e1806f1c253b1e2ac8ddc9d7f19f433d8175067a14dc28a4ebd8a7e15046e045fd80ea17f25f1c4230b3e2f8a75bceb7144216944fa4eb78b4616844fc438d8a360e34785426f84de02e275ac5410ae50e162a083849d1b17242e64e71885e03547384e79862613543da4e7585fe16845f14e7189aa12ec1704db784f63a321c7c38f1b6e39e239bc7370df5395e78c81c10376395a6dbd013074640921c7cdb71d060e3c80f4db787160e5c7384d4183763e4a69dc1ff0e1934ce0ff86cc99bb1534763418b8432062a66bc4bf0825330618a84d71e3a233a64dc0470f85127e269849f1c8910d626a84e7086a13ca598c3e903d62cc24f3cc9b13ce10744fa4c9b885610946564b6989a62da264cc429085e278264ac7810c8641f239dc2f90b421cec47d46a5864a1a92649c5790785080e2d482028eeb1dd41394c6d863a1c5a62fc2c31de931762638f2498a7072c76b479f806e1e7a60cc1e31f5d07be17d81ee81ef0cd407b4be389763dca5e7c489152d1c3e269870f09c90e76736839d1d012ebe17f868491df12e425b88ee975704fc75f4633832618ca37fc10f0dfd2e7626984d509a22b1a148c0d505212e4e26984d512e1196606a865884eb09d42734b7d8ac214525bdcc8d09123252562cac509122aea34ec40d0d39127e24f87e096d33c14273470f8e1e1e3a59fc4d31c892c8626983150f692c7e27483f305952bb60128017019909ae371826b1bb235340e28dba95cf0c542e64ae3897612e45864add8606330202cc19300b12afe1d2901487330e6480e838f20452a1e1cc8e6d071a39d21ccc399074a403a4a4c4b9096e31c249fc4b9096e2eaa47bc4bb096e24da467c2f91ecd) (ReplayFast.packedGroup 6 0x2df46c540938022024c70c8f0b1ba503964038e1a81273dec358867d0cf23dfc0498f0b1c8614ec0728e071c5e0a8c0d88d9a81cb3c2c05f8d5b0cfa19ec0ba892b038a371c2b0818e812705d404980e51ee62df2072cdbb038a3c6405fc3b70c15024e6e880930a36085c6ee853b0ae5024e10b87a7210a376c7b48d65007a3de41ee859880d300447098f7b1c460cfc6fe867d0cf619dc0ba853505462df428a8d950a7215f46e18de7038606c4710401181ca0e2405f80690022024c1128e22846f102c3c642258a36085c33e86790a6a375410084f11c4a35b41f4878d0eae1ec411b81e70b4e389c7908dc3038a070c11242378a6a066c4f480491bce07346aa42259aaa1b046f3409381ca0e24295885b0a56004403480e506d6085c33e867b02ea389404985150aa215547148ed7044a35b436681ff1ba9089628f878d0ea63a9c7ce8e20812700440728e2500d214ac1c4809309e235b41f488ec812713b4008c67d0cf2024c403809300d20f1c1f183e501ca0e2433c85991c7635cc00887db09e10046008867d05de0ba433c85d50bb6156c11b4011802235946dd804f017e03941b581c5044a3532049c35101ca01a41c4836d1c7a377429585991c860f8c28f821709e235d401e878d0ea61d5c3ad8ea721161b8432a80931ab9195629584f11aea12c425584a5095e08140f386551b0a03a405280ba8cab085c33c868d1b9201bc66e845d1c623e743798e4886db01a41a880e50712166472183e306d6085c2b185e7078632b21a8c0e500d20e241a8836d0b3238ec2f28ccf01ca0e24034836d0b320f946b98ddb0b7f07fc12545998cfa19dc85e443187ca35921e3c0e507120dac10b83c319510d4633e867b02ea14ac1a8851511da0f8c1f2867d0cee16dc32a43518a56085c33e867b0cee15542db836d1b8e1b7c3af8ddb210a13c46b9803d07ca0d4465485790892185a1b6c3e304fb178c667406981ca0e2433e867700d23814295827d0b6e381a13ec0691c0a03946fe867d0cf209f42f188071c1109f60348e050a5603946fe838904fa333a034c0e51bfa0e2410b853f06da35f403487250f5637441008b4f1c0d0e361f380e90861080633e86770a6208042df436d9ba214fc2b180bf01ca0dac10b867906da35441e38063038a1e5c6df87250022089c3d58e09174e32e42e48f1b0ad90db6024822580e23d92034c0690f2d02fe07280bf071219f433b82251c0e14c42df82011ba1089607280bf1bfa085c1128e050bce2c041b68225842e2bec29580e5017e37f433e867b02ea08942f18e090a9e3cac28a427d87ce35a42788dd0844b21ac6998b22817f03941c482170cfa19ec0ba8225071a14ac05f83e304fa2be205fc38d0a5602fc07e80e5042e394c33d86770c2e187c33082611c4238a42258dae871b14d4112851f017e01040728389066e085c33e867b0cee19e40ba838d1c460f8c586885f10ba2c3c7548b090b3214543a985e30a72177471e90531d86155c6e28e3f0c4e1bea1c6c22501ca0e241c683e30bce2c221c6c2250a3e039410b84ed09e235b43c690850f4e0e32276c0e51ba9089605f80fd01ca0e241b582170cfa19ec0ba8e530a6a13b4649844b15fa218c1124c938cfa19dc2db8e2e95c338bc7b48d6e817f0a8c05f485b8cfa19dc2db427d90be09f23c6c03d1e4919566b984f11bb50db6072836b078509f628a8579161502fe072838906d6085c6ca827d15f202fc36083c484fb0f8c1f282399b363da46b140bf9b2e363c072821702ea14d41b5867d0cf612ac25780bf08fa367c230886715fe2c6c112cc930a2902fe05f8463044a36242a682a51b1502fe1b5867d0cf612ac257823908fe0a946c5827d19ba366439287ab017d09f62a8866100f108e64338aff0a2a15441e142258cf619e422e84631b120a946c5806f1d9a1e3439282830f56197405f85511b31039610b8fa301ca089429f82a309da08e474f81b10f4a3a9c13e8d9f0cbe368213ec53f06d908e629a867b0cee3e8c1518e530c3e09ec112853f01ca0dac10b867d095612bc0ba8d911bc608e423f8da900da118c77b8ec910ce1d8c6df85151e4e157c86882891c1508e629a8fa3054605d410b823901ca36440a5836b0792354403190430dae3a9c32a86f91c15089611c8e0501ca3e8c1b582170546394c6cc844b15fa08941e440e59f4608e410b867b0cee039413e8e051ab2018c29a82a31ca6366430f844b04f605643638deb1c7e07041528dc489db14d4570427d8a7e03947d1821704fa35440e28dbf1ba23d9c7858e091c0e19943d28ea70df23bdc70582a51b5109f627682391f460dac07283c90cf619dc13e87658a6a0a8c2bec27b1ca6187a13ece5f1e1624ac10b84b1094a14d415184f11ca6363c20b827d1acd13b611c8fa306d603941e482170962129415981cd1cbe354478c8f0b0a6a0a8c2788e531a92105c6a3827d88960fa465540e59f4608e410b80490a6a0a8c360819b044a039428d84ed1b1e070c6c58d8d1e161e140ff8d9b1b3a358c332803d0af9039610b82391f460a8c36082250a7e378c3b281c31b7e37443c28e090cca1e947538ef704fa36a46be822701c913b610b82391f460a8c29a8ae10d82089429f862f0ea63a9c276885b0cbe37ca42dcdf106db11841b644ed842e08e47d180490546)) (q (ReplayFast.packedGroup 6 0x35ec074c0d51555039600883b30c1502ee008807100723afc02b821709560ba433c82ed0aa215546a683bf0a8e02840398f95056232bc65c8c370f7a2a42038c0390836004475f8f051a761ecc03883bf0a9e351c6ae83e704f901c6008810908361ecc070860f0cee19e435780711a2d024e25582e90cf20bb4257814b054e11fc32b406983863f9a01cc0870b2e106c0088ebf00d200e471980bb01ca0f2c04940e5895612bc2a8847d017f375c6e98ddf08c2341a05dc5e31bb2153c6ee4039810e106c008810904c23afc782808b0072178c05d83cb0ab200f205dc54f0aa215547248def0e7e372201cc01108361ecc0458d3b1e0a01a475f8537067a05d405d8579007102ee043867d096212ac25283cb16fa17d45778e3e80d3021c2cb841b0ac6179c03480938022085c25884a5052e3c1458084151b6e397a034c5e70ac6021c20d8011021214dc0ba83cb16fa01a469d8049162901a600884a50962021c20d85630bce165c08486770cf21054070808b0c1e1abc7e080688117004429b857480e3179c720406996120f9c6bb4049810e0bbc174826b1cbd00f62f385e31c7900e633c86770d5e35dc1f38cce80230a2c01c8f7b0022021c034841b079a3e5a01cc0391ba201a401e821700220a2c7bd80391bb2179c74d90850f4e0d4201cc03d05163dec0088069042e01247028dc50072147c1f180611d521d6c3708071012a07041b68dea80e30a2c7bd801100d2106c1c480eb01da36047af8d70809300f4008806908360e2410b867d0cf2179c28c80491b7e071479e83850f4a08642ee807107ce35a42788f5f09f235f42a285df1c1101c61458f7b0022021c034841b0712085c049404980d200f42f38011042e3a6c84287a71e7a01240e6836d1b79012601e80690bce0f8c20d8389161100f6145833f0cfa19ec0ba8049047201241458175007a08946e3403d809201a401e8e0707ca35cc1458f7b1c76004401c841b0712085c0e281fd1b063d7c6ed4049807a01a420d83891ed208042188568807b0044043828b1ef601a420d83cd05163dec008806908360e2410b8af9007a080471d81c51f2e371a01ec28b1ef600440ba8dd91bb607142988b7d1b750046008803d1ef6374c01e80111ef6354c10281e71bee14ac034841b0712085c33e867902ea08042788e191ad6147c1f1878d0eae1ec402485e301c9012633e867b053e386c2a788ff0a2900f6034841b0022022c6a98e17009202ec6b58f650022063c70c804900e200f46bf40bb836e0124034841b071207fc84a8f64807b01a40088df707c6085c33c803d0f1203a4052875721161c7405d80bf03ce386c3ed819a836f00446e9418f802201a420d83890402374a045c08b031e06dc11b81750cf619f419f82398482390a11bc33f00d2106c1c4867d0cf605d429882011d8e14520dbc06908360e240db8e07040237420dbc53b00d2179410b851b0ada1e9c8428789036e18bc1518238836f12c425584a5095e2b820c7c08b00d2106c1c48e3b04023762045c33f0cfa19ec0ba808b031e06dc1208e3c836f05d40db82258a6a2df20dbc217036e37240a581571b621d746f741b7867e19f433d81750481063e045833f0cfa19ec0ba82411ab9024e1e68af8811701a410b808b1ab2354429d8d4d0b7e351c0498788817f178c1c6408b8a6a022a049d0850125022e045804900d2178c20d8389033602fc0ff8dd107c6333a05fc0490336079c28c8069042e02fc6b483e70cca1ea42d340bf8092066c0f3853b0a3201a410b83e30b4e1ebc049c7a7169d022e02480690bc6162410b8e050a3e0f8c6ec8535033613c40f382371ae101a60088069031e022c0498e17017e3562049c52b1ef6354c1e08fd3044a386a045c18f00d200440db8e1706da004417482ed1bca022c04985510aaa15e470e8dc10552070415e40938022379429580930cfa19ec0ba8515076e374c29580111bee103c278885f07d235aa1dbc1750cf619f42958515002237dc0e08dd31b82103c34684f11afe35ac1f480e70ff9022e10b808b04ef379417482ed0aa2155470e8f711b8106de0c78f7b0cee19e435a8e40831f00440c781b71bee3c7470441b7831e01a40db8277051700447c58e1e84ef19f433c80bf1efe35720dbc18f00d200441458e1b0072024c28c8011042e19f433c8dd31ece370475e806106da379413b8e1d0aae06dc2eb4385838a01841c2428b831e3c7433b86790d6a392a120c5590a6a14520c7c069012614642b182170bc214ec120828b06da0edc6e88d4d1b9e397c01c83c70ae242143d58f43031e375a1dbc06906da0a2c120853b012617841db83c7210a024c28c8011042e05d420581cd0ae21e943d585dd1e8613b429a8b7d1e9e2c146df44ed842e00e47bc84ed0a6a1592276c2170072063e3178f3702ea14d4151818e8817378c6f4862f0546363a1e3c53b0bc2146410b8eb8876f024c28c82171d7235440498519042e42143c685bf1a8d0db633d86770ec90d4679e8dba8517090429d80930bc2146400882171bee374c6a9828b1d46085c3c68db71ad50a2e29d85e10a32085c17182ed1bca07343ca87a7210a1e346b581ff213a1882120c0930022085c05f8df71c2a19943d390850c5e0a8c6c942258092170c10b82ef05d217f41458dc11afe090410d8ba6831f) (ReplayFast.packedGroup 6 0x63e19f8bab01521f343ec86d3031e068c15c8871061e3e4441a41a3a08a412419f8bab015223042698e450c46209c2418127207d063e82f832d062a2302031c01b00460e1c05083870a0e13fc19f833d00c616041cc8397075a0e8c808418b89ba12ca031c3870a0e0cfc19e8063150e062c740406389fe141c1c3833f00c60e2c1d085811ced062e122838e815313740544063870e0cf4736843900c503b626a831704e9018e031833f067a03b473483911cd503b61cd838b1ce5018e1d1806281cb05c40b982da817f0c6c73840bb8f36237a054c33f06863d4204acf8d115d024e39183ea8117202c0b388a080e3022c0388940811712244998071885e2012034c8ed08462452031c33f067a0ea41cb900c80af0f042c24049852a11da021c4f90a0616ea01cc05f007100f628e8570807300dc79c40318d3a11640b2401185fe168425d86868013010c1aa40058aba1d42000c0110002002400284490071001600480011c42004475f8217000a388c7bd85510aaa00c2002c009000238840088ebf042e001471385590ab6155c018ce131dae1b1c7144005800200246ea800100120a8c6ca80110212098410b8ef11c4a199400287a68013004403183af00c6015c00480310092004408482a300023afc3868217007a098433b86790892183c1ab8069163a2c9c5928ae309a6139c3c8904f0a4a2bda034c1cd038635246a98d4b1b5e157c6af406380ae002401880110212085c2a3860f16063ba47da405780120044084827b00ae085c25582e905da0ef42fe860b0142151c30780731606161c1538da3197a30ec0988a9280130124008810900ae085c2558009077a039405085470c1e01cc2c38ee9197a387c02ac4631b6900260188011021209ec1308ebf0a6e0cf410b867d096212ac2528175001201547bd8b7d0bea35646e2873f1c7d01566a98e17077609da004c03100920044084827b0546098475f82170cf60b8c33b867905da01542a381f7077600246e2855f0d6a19c2004cd991ab200d41b781c10e7e1cdc6d682331c7e0a0c22e8557001238f202ac0310092004408482a31d7e14e413082170892183c37b8063077636646ac8dad1b5e38fc2ab855f1c7a37140e087371bb20154141800880c700c40088ebf042e2c0c7748e410aaa3cb2018c0490022042413d8ebf042e018c6a780311bd63dec2a88555077609dc6f88ef50a8e1124363406380920044084827b1d7e14e402b8217077a182c05085471bca01cc22486f71b4d00c6008810904f614dc10b81751a9e00c46f28b7d075e36f42a381c50c1e2c0a018c2a30022042413d8d8f1a9e00d40248537067a085c33e867b00c600c46f886f90d8e1d9c39284490dc21eac0708393012e0ffc6de892b1d8619946f7403180c60a8c008810904f6363c0248ebf042e157c6de8393038a00c40d18dce8093004408480490c1e3ba471c40498022042413d8de90546151c07083bd07760ebc20083ff1aae38b470a8e2f068a07343b5403d816a038201cc0e10f663752000c0490072004475f803d00e2157c000808b1de20252000c0690022042433c80a900e200043078656800300f40088ebf00e2157c320855d01260002054c0111d7e01c431f8b1680e301a40088ebf0212085c25584af0c1e01c40548b1b16060ddc23e40a980e201a40088109009200f4307800108363afc25584af01763c141d980a8817712ac25780950ac202a623e8d08812b36ec0e18dce8117371c0e18dec80e3025422e808b00e1025600880391c5e3bc46eb408b800200441d987b680e30004038846308c2052c6d940719c3a11940a58daa80d3012400885370002121420d80e10f663afc034855f0cfa0cf433d8ec3095612bc23e8ec1017d01a620d801101c21ecc000804900d23b0458a8dbb03861b046e740698836004407087b31bae004429b8001090a3afc2ab841b01c21ecc02482170d82374c6e78dbb00d2377a024c0010072004402483bf1c763bc46ec40498836004408485471e0a183c2c28dd8807b1b04000c011021209ec0008d4d000200f40088ebf009215846e94049800200f40248e331ba50126000803d1ba6004475f8537067a085c33e84b1095612940ba85f50ab23b046e78dbb00c21dc46ef4001807a00e40088537067a19f425884ab094a05d47788e191ab637b47bd8b7d0bea38ec00081cd015100f601c841b00223afc1b5803d1e0a34ec7788d5b1ae6022c6f680491c86082449581c11c7615546e340498a9e0f2a01ec36b0836004475f81090a6e0cf433e867b007a15547618049079601c413d8e5e80e3085c0388ec1160101c601c8e3b1c7a3da41048d7080930dac20d867d00220cf433d8537007a3b0c75f8555042e356476083cb196500f66a6807100c600f401c80111d7e042410b86791bb636ec7b48d65006602ec6ec8ec10092025436b85dd0316176a05dc6770cf2153c6ee82091fca378433786ae807b00e40088ebf007a35346ed8dd91ed2153c6b281e51bb900f66a68563002200e4084821700c601240188071012a00cc01e4071807203b401ecddb1ed2359201cc0710072353403880e51ba6004475f803d0aae156c03880e5029612ac257848705d20bb41588dd71b76377c6d28461051e312201ec0110e1a165c17782e300e2084c05d82e9007a3ccc11e8bbd1406))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe60008db91be6012c6b081c70072051c720851d0376081470f876d06fa38e46da83ad00be3df464a8dcc840b00046298db8837700046dc81471c82012c6b081bb1f2e314c70f41bb828e39347208df3000236e40258d61038e373458282050e2a0e943858e110d7e068e1a98da0828f006c0a38e4d009635846f98e39000236e40e380370cfa19ec29381a30a2a3d842aa8e1f1e6a37320d1c1471c9a012c6b08df31c7200e40008db902ee3734143873f1156098c1d18da106a638420a3c0390cc2028201cc04b1ac206ec720814702ee068c70f8b7d000236e46f981c7050614cc70883a50f02117417486770cf20bb409f8db5055600e432186dd1c72331466183fd1e1a0afc24881eb89761d820ddc14702ee068c70f852716f9068e00d814702ee19f433d81a31c82155414a41a3800236e40258c531ac1051e1418df3000236e40258d61038e0ba41768dcd05520a9c1be8e1f0df61c6c7a1879f1c71012e0258de0814319ec33c8fb08113006c0bb867d0cf60e541c58e411c221554294851480e7155c33d86790f7e197422e8373072a1984720404b834637340258df30142016c03b80731c3e36d42a680890e361c941ba84631c71028617184a50fa2051c05041a385c6129484487c3028f011c0b2404b809637cc0008db905de12c417184a505da05547e181bb1b420a046e68263211201d47aa8d770f06391c10a841716623842025cdf30002012c0f58fc31c82051c726853d067d051e00d8e2b0cfa19ec0a38dcd02ee42243c2855f0a2a35dc0d18e4b0a5e14ec2f284931c21051e0008db90a3a15042b987a70f4a1c2c2ee86bf10da36840a38db4867f00046dc851d0ae61e9c38586bf02a236820f5c01b009637cc0008db90cfa19ec0f58dcd037621641028e4d0aa20a562938514840b0ba4176862305523a920f5d0891eaa068a025ce2b009638441cd8e38809738ac0f5804b1c720e441b38e1e83d739041d38e3882ab00046dc81551be6071c0dd8d61193637320aac0011b7205546b081cb037a39046e685551e7d068e7238e2b000236e417784b105c6129420a8d77042a0f9c0f58b4c81531e6c8258b2c812b10bc3da406382fe07c200dc90f0036018c48c40238582219200dc91900361d14487833f004612dc10288f7034602545d584de812b232c04a88628047006c3c7890f052a02a4273401b867e232c4878927208a2cfc3119049004640fc09384830036137c0d1892086a30bd474e4023a08a232c4938315121e0a5400d884f0cee181c41c84b706aa008c41e879908ae1b4c413884711f60d4440e85ed065e0bd441243559196243c493904520920a541aa438985ea25e21c2c42f163d08ce18a84d3097608ca1b7c42f09d1022e8249045207e022c722436d88d239321b5c2f90c350d5619f8e450c46120c093903f10690d4642a897710410d162698976868710bc18ec31d1d190d0676d8b7f1ffd0cf626981b6853f32fc0de81cb1f9907263c3829f0376072216dce7f037a3f1215ec6cf0d0d0a7e7c281bf1fad0a5e18988fa852b134c26a885485171f540b5427d85f23aca119c2f91d3907de15a82f521823e9a054c915085e2002034c4bb0479018e00d8679040a01a483384cf122a018c356893703ee2362031c2050996018c4824069922a081400d80a90cf201a43568945126e236426881f680d3081400d80a90a1a13fc19e80690b6e08cc4a2893712021344244843d1c6a38dc80f903707c23be2034c8cb040a068c266860900c6227403488f3107209ee17a84b91cf109de4f38423193109d63568f8883fb0b140fe426b89c6091639187928483109473c423d85f239e211cc3f3065908de188832e846712ec25c8900840b046c10242258d261a1210bd04b0595082608d80b4840b0cf41a1856684030c2c0b241fd84aa0c8c7a641ef85f21f020d1c677099a418a0c7c31d0e1d018e465801b00c6063c47288e7096e068c30482f5112d063e46584cf0956006c0fb830b1d32165c30481fd03de21a40c787ea83df3a642cb830b05760b2c3a3874d0e4e1cc43a081ef0402202c3f68f9b1f121ff2100c18f005107f6450818f0fe507de4a68817109e21bc25b842f05e6139c73c80d50f320bd417b888f0da6229443d85ed1f1a22fa0d1c7f9105a10bc73c418f896e10bc19f833d09ce1e4c37786d10bd6158c1e4808702a22972045c1270c46120a00dc8cb00360be41a0833d0686022c45084bb031e227c62e84d100461e4482786870b2e228c5f185a1113221cc26580cb082d02ee3c8904f04e5022e17c801b011602ec25d818f067a0d0c62e813510ce218c268827320fe008a09ac2bb059502ee450886905763cbc420408b80360cf41a18747209e022c4508c5d04e624ba045c747209e01c625d85248047139403884e68037183c00d82610115006e0c782f9097614943eb87d90e821b4c00d905f0572219c43184d10912139200dc2c70346233c12a850709fe008c00d8303023240e41408001026a17b40e180bb1121070e1918c5e8347063c17c833d068622dc45884bb18ba22bc244861b104d063e17c833f01522eac0c788c1062a0cbc19f8bab116e068c3a2418f867e2eac0c781c283cb417c3a3904f0a49070e17c833d06863174830892f20be1d1c82782730115063e25d82f9031e14920dbc42509cd) (ReplayFast.packedGroup 6 0x3ddc1aa84b2857b049c0a682ef103603b442b424182f205ec17883250a1e140428982bd0c3a046c1f38240857b143c2848501023209041c680b31a6a15fc15e839910350fa6440839710510f96010830904d205e433b817b05e20c9435683e507cf02cc4a5839910910f960108179061205d41f1c249041909a6184817902ea16d4065821480431424280817702ea092c010886104d20f84356857e87c305dc0ba8e5902ae0bba010c3e10496009c287850902ee008406f85d504750f8648588c71246134c4188885040a0bdc43a43c785ee08121e1c4b709cd0f0626a904c877f0bdc25b8b20877b0544100426984d207221ddc8810fea23444148d2511b50ede17a81c687330e6440983a5884a10bc47e4399902622341cbc1b101aa1f521cac4bb03510e4e1628734872312240fa438d82f605d41808280865b0ae419642b1858a0ac21c5c14509050e0e15a81e585f207921bec4891d390dd636988ce86e73d6482b8efe86db12ec272436789a61a521b2c42f15c90d562418446867f12ec2094201899a0802177c17702ea3dac6a08fd885db1a542f184e685c70ad416542bf86260c5442842bd82ee05d413442b1827e4142157c4dd216d0aa633b830b20d90a9e35b90868537135426d8d14801b01cc00642998c96018214ac9e3050f10ac2148a02850710bc5b042439d6e26344ca859f1331090605a8165099a16da114c42f1555086e02b81550a9e0f0a102c313080a1962101c1e304050776266810d02c9071e25c8240837f12e418985a5035106ee26881488367192c32280568363135432c41a985f2420a0d2c4d3096e1b3c139418d891210f4271813308a1018626e86a2807f133474c815f007d00de01b81bd00c2063484641a3805220220b1c09f013a00ba0afc3090bf6181484385ab00ad003e2ab90870b1e017a004c521001e058c00441558b1e156402b414f85f21bf20a4c4b709c9051e1ad80c9082103de176867705c60004140861e8093156c1148049036501460288d788037006c34740a18036349a04bc01b1dd9023e00d90548113006c75d407980362e02039c01b1f7901be00d860280db006c84d406b80363b82033c01b1b95017e00d873880af006c28a402f803600ba02ac4dd0c761a8a025c0770d1500f625d84d3057900e621e84bf0ee9003e01b84f480173e2c0008db90072002c70f800f1c8201540aa8da1007a38442908e39071618643a98ea7009637340378cdd1f3a117402f80671c99012e01c800b1c3e003c72080551c7205546d080011b7200f47088521071618643a98ea700ae358422584af094a116c348804b048636d41b68cba80af00046dc81bd0df237347268661053100f600d800b1c3e003c7208055007214a42c18e4d0a9205546d080011b7219f433d84ab095e38e423e846100ae00f447187630a2a3c9c2aa8dcd037a01bc6b0814f1b6a0a3c86840579c72003c720800b1c3e00e41cb83911ac238ac336805680ab003c720800b1c3e00e425584af15f60154333805f08fa38e403583971c0501560078e41001600e425584af00aa0284772806680ab002c25584af08fa0152035cdb51c9a0ba417680891b9a0ac41478aea80ab2c6c0078e410016387c22e805500cf19ec33c85510ca5017e33380559c9a118471c404b895612bc348847e807b33741b98dcd00da1a446da400f8016387c25584af1c720e540078e4d08fa118457f80011b720b8c2528155037e072c6e68d6121120592007c039000236e400781bf039637341218d60801f002c70f8e39072a00e433c86630532373403c84f9001e195c141829b00aa1e2a007c00b1c3e00f47258e39072a00046dc853f007212ac257845d08fe33740a7800f006e358201ec00b1c3e38e401c867b095619e4257803d1b9a012c33187728097006c33d867d0016387c71c803d1b9a3b0c2ad8177072a12ac2578e4d08fa118465e815f0a6632ec708844b1b42055457f403d872a00046dc851d037e01bc01e8e4d1e963e647ce403d80de00046dc81bf072a14fc28e8eb5011e1e941418ea700e5003e0008db90cfa19dc3af87250e161eac007803d03ce17842dc8e46801700046dc800b00be39040df804a80bf00e42a98f3e801738e402f8e4d09560ba417684af001638440338db5090211943c08dcd05620a3c61c83a1074639040d48d6080cf002c02f8e4d00ce077472040679c2200e429e81b102923682005c05f001615842a98e4100ce01ac1d6814b1ac101ae02f800b0ac2154c0338dcd01ee025c6b040679c9a39046e68db508ca0a3c20481a28017017c72680011b7212ac257806b1c8214740338f4b0f4a17740058db509023d6c3c08dcc8017017c03580670072025c6b080f70016373207bc0011b723934720851d1e9600dc3d58f431fc1025e0a7803880cf017c726806b1c8214f401c84ab095e0eb41d38d611c5601dc31683650dd60e0c7258e471b0e12042b78fdf0f4a37342ee821b00ce0692035c67d0cf614a476c86c280bf00e433d86790aba0df46da805f1c82198414c80a10ca6373422e806b012e431c1418e39007200046dc8e110a4203dc0a98da0812f017c7208e390aba0abc33e867b00ee3b646b085290746384202fc55d00be18c46b0405f9c720df46da80011b7200dc1d681cb00be025c7a187ab0a3a3ad4025cf971b99)) (q (ReplayFast.packedGroup 6 0x235442584d506260fac09384830c9e192c1c58d3902ae3e84801828511750e2e21b83c486ab1374222813908fd0b46168863b05fe120a168c4dd05aa0bfc23f82d109050bfe09e80c905df051410042d188860b4416b84011caa0f2216bc201023218742d785330ad50b5604e80c907790b4672a83ca8193030c064802a801f1a5c00742cf922e053c303891e84d7168417f414f9066135433984bb02b60ce419d87130e8a053c46441839286122449a415582b620ca018c031121a055411988c882ab2324486803102aa247c16b890282ab0c54269867506760ce425b84291df21f9c1678095108900c60188916826719dc1aa82ee812713544194031830600c448f890d04d620ca018c0310d5a024c4a988530266254418984d5096e10a41688095103100c619a833b0c0e00c44a8893b096e11344a980a30f2225441b788188063181c0188335067623240aa893d125223d441d84b7089a3e243bc83fd10ed05562fd8e990a5a181c16a863b00aa1a740aa838b0401024e35688dc806300c4356895112a6108c04981338c0e24ea049c4b9066a0cec226813309d100c61ee830b099a3a6430385970062114404982d5107624f426a842681270f74228833506760ce44a8893b12a6113421180930eed0b562fd852d066a0cdc02a8155201d09ae26a8430830724340c188eb03061ffc26882d5084a12e4135811b00a20cd419d833909c638046ff8ee684d712e419a833904d6080216ac91f08b22434268844705aa1f9a223c4d108b219cc22388c3084a0cec19c84e310561e3c0ad8712888f1344339833b0672111a22cc4bb098223e2228c449125a12f447c4449896e12e447842d58ce610a20c1c183121a134416a8431123d0b56426890d09a220ac17c84bb0ce60cec19c82d4888f0be416acef905aa3a72218c15b06720cec33984bb0e221e441b6418383062432216c2c506ff092c1bf418383061fdc21688cd0c0e2352216c4b709a20cd419d88d3085e06e4270418383060b5c2688335067610c449842d78c0e245a0c1c4d10616132c19d83370306046c303816501662054217838509d20acc3c787930ef61bbc2368f8701e1060e268818306760ce416a82d706263be425b8836830710b426883350676060c4018431896e06e40a4418389a20cec19b8339085e0e14274878f0f321dec369818308da0cbc093828905a20b3c17a8713096e24d4456893b03fa226a216c4d106760ce433a8315122e1ffc3038903096e02541678ef888530cec19c815b1df1109e19a833b0672383c7068ef8881f10bc48943ed8d6a00a2028c05108b20802135c0b304d60fb2204c7ff0812244a16fc12705bd019e033802b06be116a205c46509e5102621688e0880b09541608f0087fb1b4c14b43eb82b60cec19c849d0e0e05a21f4c2f91e5d0f9e2328cc083f723ac48984270ffd03a60748bbc8097157402540cd83f603321f2c16714350f868048e8503823f321ddc33906761c42186c3110f690bb625c833c84370bdc59041c99cca07047c941b385ca41ba0d4c74d0e821d14822831509a612ec176839482ef167c0d4402180420c32006c0210019058e010816282ab00840aa4175804206ca0afc0210435003e010800e814300840af403f804200fa002c0210009006e010801a812f008405040798042025a039c02100f101be010807280db00840374067804201b202fc02100cd015e010805e805f008402b402b805e00861dd802102ee21840ba802b039219a4010817502ee218401581c90a1214042bf402b877621840ba81770042055c01586e28777218401083e0857f0bd4590429f9cae3e7c7b781bd1ccd06a626081a883470a7c65f8f5d038a3e02010c021123a231c0d18249057e19e41dd42bf857e0cfa0d1c1a300421ad433c824907770c94125830720d90e9626a8204873310bc73a4329a092411484987a109e5008601087e910121f9426a87f506260e6430487f105760bd4194874d0e820084125880f05463e6c3fd43998042204a1c6c25b0fa5097631b825d05550d5626e843f0cb613ba17fc2ff092a1a1a1a0c4dd06a90b0e17a834081430b0c05040f78cf603da0a3c4cb028d0d5609f90b482f716b47db402d82f600b21a0c30f185d0c9e181909c81430c840504079858601e2186c4dd03661a9a177c11b04010a8e18585b5019602d41518210857b12dc5888b170c0e0aa625d8b18847308e427242698cee42fa120c32505e100ae28485011ed9008601082a8804f134c27d4021861a00ac190890b118e008413483a5004e09044218851105e134c25c87b51f360bd43cc82ef104509060108269074a009c26a82bd09ce09043cc82ef82320e343698fa8857b12e4010826911d1090626a84e70f321b4c3c787b505960bd44538f91112900ae1868027064e009c28785090a02144c1dd802b110e253c41f8d25128d00ae0108269004e0e940158201023604644778241057a035417942bd90863a34428402b874a02cc0ae802b04820e5c4218851105e12e47464241903e220c445887d09aa12e40bcc2f5012900ae160838c804f0084184867702f205ec0ba82f1099a0c9413483e51d32068c12086090c0e0f8c0d188ef074a0c9485d8323061a05dc0598d3507d20af40138341103e21f426a82f50f69009e192802b0a26009c350869f0d56) (ReplayFast.packedGroup 6 0x134c17a8095155510c625c8c6e885312dc63c40fb81f632021c5c145034f05940d2c0c1034d03fe18381db06420ef435b8e990b62187207dc0fb0412181c1d884a709a6139c5f68417190503ee21880fb08522a0c5f68c7908620c7c0fa81270e2e1c3c79880d501a2034c06781a50c4612a42a183b118de23146418b9700a2076c21b8c7f202a17141a58349068e31a4083842702ba0304789826501fe30ac1aa8627071510c625d84b712920a8c64640fb81f610a65f684d318f231fc21784e70f220a8c8278273190503ee5f68a8309a60ec463c84e7091a1e3c3c88c692092411482781b11eb2424c2798273172e033c09386231906076c08384830952109c0ae80c1018e0994015844501f60b9483e8f06884f02c40c144178f220bf436c4359896e0d62203c25b04d10fde1768cd087e33d4c10282f518110fbe5e0807318a10f0661585ed172d0efe63b8c7104e62faa1bac3750f310eee17c8b208763109463743a5896e12e454b43598972337a19cc42519a10b4609c802a804318ec0108482851b0ad44ba40f9899a03e2122c24507dd001617a8315065e1d1482284f32092424c3a38731000a061c161410182023412132c321058a099c16841a7818e00aa080cd071a1227fc21383c1034e31ec21781010c0e0a3413284b719f10a365bc8d2305ee10a2132c21b16420bd43048b34820327fc21383c1034e31ec2178607158e291c1df8ab2800b411477f85430c4e04a41328359020200120f8c59d030e07c2132c2fb208a3bfc2a190490c4e4244146812904ca0a260c2818707fd069e0d383c1084e19dc4ff82a3051234dc5608ce105da1e3c82284f3067217b43048430867311546484289884e0a8c1e08c7b074a0a2425c8ce2851327fc21383c1034e0a8c63d8ea1074a1adc5618e9907762e7433b84e706721e3c3cc81190bda412436982010cae05a4165820720020a2462443a593fe109c304833909722fe417a8416867327fc1dd8b9d012a0bd460242d183060aac063825b005507ee313812907fd069e1e0842713fe069c2208247074a069c266842f03f60fc416886b71d323fcc29683f7080e080408d81190c3a137c2f842d1973a10bc19c82d10c0e12dc17b83b11785110668389ff084e3a841e081a703f60fc40e88449177107ee0d384b903f60ce422043f199ca2a647a98bac86732e7419c809509ce0bd43c7904903f606c43048b8e83f707ec56343c193fe3a841e040f988b603e21e0c42707e20f0468480f9864a0c2c33b86090d5a0fac74c85fb0c0a010c03c80891e3e03e412f8aed04010fae18586ad0c0a116400d43c193fe0fc463d8b5d07d62a9c17b83c0874b2dd45608bc905ee0e921f8c42707e21334684845b8d5a181405084598bf601e431c86a487e331ec1f889ff07d62a9c26a845905e6413466584b705ea08240e88c1088b312e4220c2f301aa2f2a1f8c42713fe1ab47c483eb01c617da168c2d1096e181c5b341158882045219bc2f7085e12e405b85a308b23e6c24d83f10ede1b4c395833688b30bdc3c887990e4e1b4c19bc45905a623ea0d3cc91192e10bc5cd8337004e12dc2cb8c87034e3a6222cc0b70b4607ca22acac119c20edc60a44518b6216ac01744499a1a3014269844785ea0552218cd3708f631620dbc1b120921e3c26a84b9036d10a625b8e78884f342c6828c7b084e0c4c5534427867e31ea19cc3150671105e55381c71995103e78787548813135455343ff86aa0e2a1fdc4bb09ce41fc3a143f98212105a1f5ced1154d07360e68e5a878b135436a81b0877b19ec22a426f864a19e40ed80b501960c1c137821509fa3bac029819c84df0c1c06580b505e209bc10a43bb862a0c4c56343b1840a2aca002c0050d950ebe00286ba8717001438c435b800a1e721acc00509ed0d5600286c88677001435e433986222f3219bcc9717360d0c648433585fa2f8a168cb7916560c745ba42cf89760c4c209428585f20e920fdca5b06862b020d4d0690055057e8228bd282ab0c548208976829f0c7c33a815b2092411414682a0825b0c7c19f4115822a40f2053c1a9119d024e26d86750626056c17a824f0fc63cbc3dd85c50e8a04b482482a11eb2029c06d86ed03b100fe302802e800b0014486403186f20322002c2cf000a12dc4814005800a1ffc20784d30cea0cec19c84e70f1e05543894005924a00c40a782cf123e00140af40218d5a015474c8559007d001600289070912240a002c00505a2024c1bb803f1096056c26a81fb0b5e16a43448020807f0c2c35680550036163c01f4093850a10cc002833504ee37e404981fa850b0b442d785a9050a00860ba802100c20c947ba42d19d320a16356891683f70cd4224843703f637ec27383bb0f21060e185820103ba045c015400586160144168835b075e001474c86ad030613741bc828507b20fec0ee802a850b133433b84150966111406440058d121a7410080510b520fe41688359099a001414284dd06ee17c4017428585a20ec40c181530ce1057e185815f03061ab474c828500a20ffc1b0801b0af218e4338815707950a1619a83372025057e0af828505a30c2c1b0428585a2057c19a833705090b460af8438850b1024806415f86aa13741688051050a1ab46748e9900aa18142c7843702bd0a1619b833506aa0b440288df50892))) (q (q (ReplayFast.packedGroup 6 0x14d410841ff9f06038c23c85d304421144835417b827a04e40d282ee806f012400e80030016133426e867903ce07fc06080cb086e0ee401283db034a12cc2218f45205a08fc241902b00ee0dec0418e7b005e3eec7f585170a960a3c01b817a847f19e426e84cd0966110c327869904be07e47f541ff89ba08040a881ff0122120422182d7086e0ee47494091800605d429a809083ff080426e8f8301c6076c1518269086e0ee47f58221193a3b7c23c41958a4e3d8a00ec049099a01f409e81190016137400e84810952120c221837b00ee114403681591d32077c136869b0b290076266807d027a007437f811909ba0c1c322864b001e11440368e9903be1a642ca826d095a056423f816308a505ee0ff800681230c1c322864b08a20842024c00b09ba0c1c02484c702460824277811b017a0d740b280c105a23e542c38f0306f201f2030c3310672139a024c5c10016137435c838100c2024419286a71e4617440ba81db04e2320433c8307032a012419c82b700d23472024c2cb0e9a1d041dc84370d72001c8028ff309ce055c02484d505b628b2048c43719021ae404880fb84923fca030c38109ba0c1c26580cb016a074408b810d028a01841928f230ba209bc35385b302e901861c084dd0cf2038c10380fb05ce018434f810709520fc2030c061053219141e4905881f71a9c3548edf04a50246217842519de2ec41428a9c801703ec005809113f612e44ef823f144e18244df8a2312e20bd4049c4231cf1024607d800b09a627bc20880fb02f608fc048841d0c120c54269830703ce1e3c8228695083208640ed8093027e0b145d582b106420994254856104ba03040588451044e084a20ec4cd0c7e197c05044119f36280a049c41112ca26cc4e182b501251046626896b082226e220cca030b922682208c2f5082110565d58f970561104618a878f0e9e1e621fcc4e707ef1b643c8429f942227e44f58347091a0a7a1c7c9f1091a27821a9c961091a259a14fc41d202908fe11f80fb141108fe07d800b140e1bd43b089d2838325741c1895a834f058c0ac417b81f6274a084c9d513ba09cc4d740bd8f8a13ba048c0fb140901f618381190dfe069a019c4a10f91002e15186b503ce03ec1ee80cb1f5a082405a8151028a002c03e8117021a081c041837900660dec265809109520d4c052c4390821024623a846f0c6a05ec0178535053d00ce359846b047e3a0c8038f491d2e3f2c01981c10122029436d80bc8017032c03e80b5022e0434103814502a2074424180850abe0e3c5d586351dbe0f24084800b06e20c1c852906a821302d40a284830abe18d41e48bab02a2045c065830706e2076c0848214879316cc2d6802e871f074410485c0840f081c01540ad897612dc508407d8546074405a80fb071e01f47d6811702a2043435a802b07b201f405680cb09960c1c1e4859307f10f26071820d044e0a7e14f897a871f02d40a280cf01f60fdc10481510906188c35a83c90a8e0e3c4f6841912c10f261e480e2847f11ac4ed8a2512da12ec11f43f7816a074408b815101c61ad408483c983b602d40a88145019e032c18383f70419042610f810907910fde11380fb1f5a0a7c241895518c226120e6c1cd07c10fc621c83c188221f2c20a43b9885e1094667437580fa120a1b0c30706c10ba62128cd481cf39fc77780e71d2905ee309817a840f01ac3d641af885610946544047808e0802012c025088a0ee207dc1af190a03ec0e881af1562081c3048cd51a42109403442079a3e06be07d81d1035e12ec25c82070c2a334a103c0fb03a2116c0d7c0fb03a206bc541820706ea41240d88b96840f03ec1038609035e2a0c0e882e906eb1e3c1768c6e85d301cc0ed8219058e4124822909309e6049c311848320fa3c1c17486b5086e0f041d88646840f32040d7c0fb03a20dd40d78609040e0fc4176845505f2334a1f8c78f0f22412482781b100e22f02103c609040e0bb41f7c2cf19a5081e10c878f0f221e6482786d300e20b2c84883ee835f06bc1ba80fb03a20fdc3c7904903622efa0d7c0fb03a206bc1fb8791209e01c468e41af86ea03ec0e881af0f1e0fda0d7c1190402030437f80c7005606bc35b8e98835f411482485ab040e01b40d7837286eb03ec0e88aad0c120fc41ba8aae88c30bb454f40fb81f6118425d84b908ee082467b860719e911de25b84bb06b20a8c698446181f61184642446d98461124613446188c203ec607831309aa11a617a80951a35118607d8ab0847b0aec51c40fb847a03ec25c846104123342230c0fb096e08f467f43b7897212dc66d40ff896e2a9207dc23d01f603fc1048aad18160edc66843f185da2a5207fc23d01f603fc1f88aac81ff2ab41fb878f0f221e64824904f0da606c403884611a3a03fc5df446198160b8c627423d88c20824303823d0976118e25c8cd285a304f41684461847a12ec25b845b0546340222dc4b9088312dc664423d81f6110411e83f185460c54269812d181a05e468c423d87e2116c11e433d885e2fea11ec1db17ea109419e82f3047a1e3c3cc80cf181a412482286d3207e13cc093862309520b2c8488bdf1fe2099222dc2f5062a134c04a81c7199d116604a8d1887e3134c22a82f507e22e3222ac31509a6081404a8bbc8883110407d444985f20252220ca69062a) (ReplayFast.packedGroup 6 0x1361608255060a046410085ef0502013405580cc86bb25642178a5e86ab04c4076435389760daa19ec42506790d2e2178c08869310dc1158ff28683274c63f8c8307322d0a198c42b09c507b617b81ec863b10bc5de428d85f20a3210fc577043d0c6607e80b483cb12ec0f242ff849e0bec3a382ff0e624202033c4c300cd0bfe33987450e8e0a84827868285e30c8c31e82c505df04dc856425b858a0562088c0c50221005e00b80130285031612d80c505d1096e1cd83a7075239ba088c39d1cf5017e12d81110dcd003602f85a90b5e180403c800c84070c1430482a680bf306402f86110ba60032037c5d10ba6017a007c4c9001e080c037415f864a13740af847902c3174c2e8806c82bf0c2c266864b001e080c036411d8a6a0582085c15f021500fe356803e821f043c08e802a807f3c7c2e985d10bf600fa0b9d065052d05c60b881730541064e0c9802a85d3405c81483a31cf90b860ed8321080d0b761838036818f031c4cf42dba09e2eba16cc0e9134d07860f0828e85af0bdc17a8b3a85931f74619409786420c0c12a8319012d0ae617b82f5130d0aae17c8be2853f05fc862429985ee071a085d0452092424c1b9812702150a4e2128964851f0c84762428d85ee2e2a143c423084a269a0fcc4b903f109be56d874314a109b62698ab081632b4c3a18a4a80d701ac058418d89a2063202cc0590529015e1dc8056837712240dd426582720bfa047c313011d09760018100831b12dc0c6425386261eea045c4d30115090618883150626298a11fc3110626297a117c2e9141108ae63f842318dd087e2cf908e84270bd43f1421186960d241ff420d8da60772103c12703f90156356805483ff135454141f987f61d0c2d2849b0769077e2d2839483bb0c4447d41cd89760eea0cfca03134217245044161833e014e029804f0401011e022804681bf037c0b041c983923f620e5c39306e107160e58f6a817312e405c41c18b92063a0dec1a502ba1f4a0d7ca2112de3c5c51441a39446108c4fd418b9daa03ac730417581a603441aa4141835a05020b0c6790315050632882ac82130bac0ef82ab0c9200ba042c379010904160d2815d02820e32073c3e1039a399c0e28f9e81c3084c298820c81bf12bc2fc82f0816300ac0d280b0818f10bc2128bb0818b0eb41d08e6a817b2e7c0d88a888173108c18e4091885e31fa03ec07d1505020621f847d01023e52047c315061e29fa013c42f004d01f606a8b9680c3120423e813d0c590176256870880b30a1c2178cb2809741ac11582688017081c062802a80070c1c00584dd000610fc2638123041213bc08d8341017a059406082d1055e3e5423f804b06f2056403e82c880af280c21189ee80930bd4186400989d6139a001c0090006281201bc67903b6090200ec3070056069408b81648013002c0048bab027e0ac400e81ab05250026005863b006e002421c8437020e02d40a2801c806f18ec26e83070bfe046437f81d10c1a015c09e814b00fa069425084a308fa01241bb802f03be00dc04782dc806f038c01b80b100b20b42024c05706c2012202bc2c7023218ec24185910039012637f813d029601f40d2863300910026005863b0012041c00e800302f6049c4e980ad00ae0b2c3a28a07209240fc0e0405780ae0a344b9405785760ae44d6403781c20f8a004c00b0c76137433c80090996032c05a814509520f02004c00b060e00dc1b18049001204f409c838a8013000c14a800b0c760084241829f1f2e00248158f451f760a3c4e140498c76137425084a302c200cc23e813d02720b44316806b01363fa201bc63b09ba0c1c00a8013022e031c0c18165094211f4361850509f2187a004c277015a0d4c1c784d509ce1e443cc904f0da6042484783e90b3e313415a89b88007002c18380030012131c09182af02360b440608164804b135417040098006002c004817b0041002600580030c7613741838025001204f409c8145034a02d40b284330942052c23e862d0136038c016c2491c9d00260128003001618ec1838483006600747cb801300b601dc01680b502ca05640d7843306c60b1c01b866f1f7e40b47a3901b1e2a39fc7e2800708960e8c0de8008806f3cec335902d20363c548178e7f03460172016c00b000618ec26e848108860464183815d0c3e14b410840258006002c31d84dd0cf20c1c083801d027e04e40d28145016a05940a58ecb004a14cc1b4801501be393c12481db064a0b74047802d05e1009600580030c76041c00e8139034a0c1c0a281651d96128c0a580b5079a15ec1dc8025002a037c33480e6804b04e426e82d100d602c47c180e308f2023c117821f0419007631d84dd0cf20c1c0198481095201f42218445034a059408b802b00d602c47c180e308f20bc411a82b10171000e00584dd009205ec001843f0246185410484ef02360d0423f80bd07660b240ac400380920074001817b0016133426e8679006e02440658025034a015c241810700ee0b64030815d02b1018615982cb0e9a1d0422d806080af19e426e84cd0006030406583db0966110c01283b9086e0c1c327864b001e05d4082845100ae149c34c81f904d2076c07187c701d23b4a048c00302f61374183820103ba045c04884810952120c22181ff047e01ac213423f860e0dec228802f0423)) (q (ReplayFast.packedGroup 6 0x30e7d38c50811f000476e406d861e29f2021c4251529004606e8043002e18240ca8097021601b408084d1002206ec1b484e680231e443cc904f0da623ec187801114f901b60218017012e182406e810b032a0b1c03680c300ae023c3a3874d209e1d0427384d304dd042e5278957147e292c217830f014e2b94528806d148d037602180170c122904546895f01ba2a22081c4b7157101fe18b87bd02620e446474043802e025c08581030c120404021807f097612dc0b98c5680ff0c4c26a80f50912013c0b98c4c809f0bdc39d80951421010e00b86090206025c085810100860c4c26a8149009e122403f8b6f08922daa027c31303ea04c402740438242010c18980f509120e3439d8c4d0f7a34b2090c31309aa05240cd87bd0286013a085c103002e1824163810b018609c40e240c38dfe04641818121099640e40b2824b0185071617b818980ae39e2085c103002e182408c806d012e1bfc18982c709aa0c0c0a4824b0336042c3c784e70312015a0cdc28d133602545c341038206005a0c4c121099640e40b280c385ca0bac06180c905a23a1c0ac417585ee0c4c26a8095038e33b20b7cfa7185505861db80f482bf327c652839913b5055e25d84b71a61052625d84b716dd050e24487bd167904965b8848916f1043e5a28489168d039682284f300ca053c094862703aa036c374833b06b60d3c0c4852280ff26444cb848900da27fa03cc67501c901b62ff809b0c1a01e200bc01700da19dc182807f023208040ab816f1e660b94175824b1d1503de07b8b7680ff0954160807e81ef12245b6406d80da320203fc0e720f501ee0ba81d880db2ab4189807e809f0d4c5a040318eb225b200bcc8100da005c160814d02a601ec07b86ff009e2ab410082b31a3e00c430a8cfe8063135425b848d05961d143a6808b0e82139c5028cb500620ce2036cc81002e0b040a6815300f603dc0278aad09aa185415982cb0e8a1d343a081491a06092c085404f8402057c84a804f1dc6092c19283a90476078c2e9806c81ef005c03d82c10566185407b8c810566040408782171f4d043e165874d0e8206ec62340f7820203dc3cc86d305962a2a07bc1bb154901fe19f8d1c80f7005c16082b3190234740f28c4e808712ec25b838c803304c41294017823201ec00c815900fe005c10084cd04ca1adc12583270406026417282eb008640d200bc3030496005a03fc30304aa05bc100404fa0fa089c372401980320c0c03d86b3023205641258017027a2c5c0e486e509f215540e2819b009e058200bc01720720b9412b807e80330954190830300f61acc08c8327024a3e3c81c80f70c2e088c090828f2166142c00c82311d12090c7fe40e784aa39740f0810e80f7039c192811904020c9c175824b00f501fe00b814320722dcc03f829c81cf0e9c19286b902320564756812704d6039c152807f0dca156c352426b872e0aa413582b701da2bc21d3c3030cf2095472e81e1021e05bc10082551cba0c0c33c81e1021e05bc81c86b902c304841d3407b82c201ea1d4c24b1d1d09ae5928af7164609ac56f43a78b7a015c21b824b20663a4412143a3874604020dcc4b7037610f40dc43a39e823fdc2329000874310bc503408f811e23ea1cec4d10811089e2af84828353089c0d581a8873712ec36786808317062c7f541c59ff2071473243979d622c521c7c42f1411087e211821e871b34c43de8c56802329e40088a3e871732246758c8e81d32a2454280e9151d0e06569896f06862b6a0e9c1d3081e00420e0ca29037e266a07ac2f70c350106020810081d312dc0e040418662010407a8c7f15561824074436b897612dc69540e989aa0c4400180e902d641243a281dd0f362e12074c0e9140503d6020833106d603d2137c26f15450dce7cd8a9486e3108c54a436b86d60c44307860900b60b5412e805b131e1cec503436b8c1e18240ca825d06222abc39d8a42832b12ec25b8aba81eb01040ca80f485ab10bc1e241958006040e30484d5068103d6001895f1482182454680dd83fe0e6202dc4bb096e3402020c3310202000c1238aad0082016c2de86b91ffa090c06a8edb01ba3bcc56e827106e60f1202dc1190c2a08040598057063613540018397116a0dac4e9404182320c0c08086ff099604840b280c301920b4416a86b9008213bc823840100b23fca020c6b91e823c4402d81010006010420d837313a602b40cb861b08d6041c04e8194808303d4059831b072e3fcc0568401004a3f7406b804102061bc440883ae85ab000c30a837106e6274c4fe841b063612dc1c0812106060464265816501860b4437f80c90e920b54083819586f205640ca83ca870313540018e9d05ee263a1b9c4d50cb210bc8248745193e0a5c5c143718c2a0c0c08c84cb02ca02cc18d84d500060e5c4e9836b096e283a1b5c7b505ee265a114c22912c90da655b842f12cd0cc60668b8c850f123419840c7850e031a140c211089903365df8281019a0dac5cb860f176e0da412e436b94be295417c800314b613445f181d114ad0da617c84bb06b9033614080cd059e2e5a066c281019a2954120833f14a90d76244861a819b03341678b2909aa26741cc8b9e819b28ec52a84bb06ba297c73a873b09a20c3c0668a5a86c30c4c24b4281977e18245e040cd880a294a055c3f3052d) (ReplayFast.packedGroup 6 0x3626a831302d6003468e811b061604cc30881011f4e122c6278bbf196a0c8c037800f1f7240f2006c36f09d23464099800d020207dc604400d8836046c16c8059189a0d5c006868900b902960a18313067e00d40a184cb0116029405d8d1d061605f415340bb8116050c26a831305ee00d467f84b7012a345a052c2970e8a41243a68741208a040468f80a506de345a046c1a102fe0aec0e7408b940a00d60a1831305ee00d404582970e8a4124046833f008b1354189816b019e40fc093820501760abc0808fa71782314483482c500be18f4022802a81771354189805b08b102360a18313067e0234080808b0286135418982970e8a41240b580d301a240fc822803505ee004405d811b208e3484606891b082a2cfc1b38c510586150c0a781290c4e075c14440bb811a04040a1808b006a004426a8313052e1d14824816b01a60344067903f024e1d343a0904505ee08146908c0d00b6340448d8bc1167e086c14390690c46106c65b84a9028e00ac0ec8c50811b050c26a808b052e1d143a687410e8e413c17b8205006a023405d84bb0d0902ee8248fa709aa0c4c0b580cf207e049c82280bb06de35145ea842d189902ee08d8fa7091602946638c6717b204541629069034d02360a182970e9a1d040dd8745209240fc01a8d0106a60f9c681408b828600d41678a0680f300644e54065817606ea01ac143002204740b880e509aa0c4c14b8745209205ac06880cf207e01943a687410e961bbc3a38727208a0bdc10286070616056c0cf81010206300c03c8d03176e33f459f8367011641a4217836f0b8e17140c3838706f20ddc24781830192006c3bf873d016603cc086866906761eac0f880f1030a023401a8f4b1df5061e21c8415000e311c0c2818703f5040e26a8313052e1d14824816b01a2033c81f8065024e1d343a0904505ee081425b82871cf20254659841b063a0d2c4888d1b20d22cfc31184a9028e00ac08181d9829e075c002419f8376340c67e80a506dd05c6185814306260fac3568247003623ec31c8745209240fc09380210745039630389fd03b204041328143096e0c4c26a815b05ee23ec73c87450da6106c14a9049208a40fc0b580cf03c619d459f836702e2188c0cf8543140612a410c90690bc617142f2814701ca00ac4e141e3871e288a0ecc6070286135417b82970e8a1d3482487411f4e06ec4e28a0d14260b140aa837f1345075624480f483a70c5411c41c584362b620a1c143155905f608d84ef081a08020b9c7990da60b2c15d8a3482872594114814302e605f455781cd038a19e426e8aa5039313bc1578e5106be0f6416841c584da0e6456a417d85ee050c114839d02fa066e25d83f882fb2abc0b9c6071549050e008814314d22abc139815f8fb21b4c09a8a2c82930aec51b41438452004417b84b71642132c534814304ca00845584143861612dc17b839d0202139c3da87910f320b4c39386d30596063407e8263111104de18f831b1749017e09b805e827729b45398345066104963ef87010f220294272403f861e00fc11f403d8b4a1f34085803c823f0b1409d8158821f18f4015410ba0924114052c40b2125006615a801880f301e449c403f95a22b4c01f8a78813f00fc53a402b858a099c19082ef0055017602e909880cf013c620404589860054009811f06be019c0ac84ad008a027c052410389ce10bc62640dd869626ca027c45706660b8a01ccca7192e122401c4017885e263a008c0110976005c06e8609155d00461308011002e013c06e8041019a048408181bb0c1e2a1455d83110825040e3c88799209e1b4c0ee8baf1519013e00b80dd04c2004402084d1019a29041888609149e0be474e84890c1e291200bc0dd04c2004402084d1019a048400b860f0205005e085801702420374008860f04c2010424480cd0636134408782f7009e0814506410f891211744ea8b7b0bb20b6c38040a9994e1ef461a4017802e098400880410912048406e845d019a183c0878b6f050a264200bc0a904c20044066831b01ba01040fa812703fa005a054c261002201040a1848901ba117406681490c1e049408780a91321052613080110082050c244812101ba183c5b741438242004406682911336262c1198998802f0c6c00b41218c12037207bccd912ee337a03fc07f1859037600880cd01ba048407b8add0166293456b81d315a104861308011008203dc06e84d1019a2b7405981210286074c0af8285143d050e65283c7144904865c48b4b050a265a07bc61501bb0984008804109a2117406680dd01ee1c840ca84e50f321b4c13c8a8a81ef037413080110082134422e80cd020603dc50a848904a20a146974103829221e41e380ac81ef098400880cd0082134427282910f32276c36981dd132d037606e810301ee098400880dd0082117439084d1019a13943cc86d303ba2a0a07bca4301bb0984008804109a2117406680dd01ee28541e3825081bb0c1413080110082033406e82c1021612dc090811904023b74059817d1916077439481ec8243042c25b8b5a8217098400880cd0082134427282910f321b4c4c781dd13a5037626880dd096e2db408589c5078e30b2085c1731915037618d84d103ea139414880dd02621e6410689c081bb0c6c22e80f7002f0a440fa813113110046008860f002d)))) (q (q (q (ReplayFast.packedGroup 6 0x22e189813681130cc45c8404184c2010203dc2e7021100fe824815b063e3d6403d82a0807b097c0444031813e305a006c031190200c45a18031001a00f401f822b07f607e426a80b712bd00fe01f80311905018e2688c7a802f005c644405d82a6080201fc011001a00c401e805d15063ca425c89d3084a139c3c787910e62018c2d18bf1194600fc17d824f029e42440f440638062003402e8f29007a12e4045801113a6109427387910e4e2fb40318af2811702dc4e94071884609147cd405d81f21ab41238348807f412401889d91862328c21680bc807b00346378031807e00f4018800d16b100f601e84d5006200345a884b90116004402e8b3900e1017602e803f807e0bd401e831309aa00c424b84b901173e6c2738425132901c61b0803c80bb181c0068031131a00fc17a803d062613545a984b7012a2d5a01fc03100222cca01eca43006300fc018829909720bdc0498a02806300fc01e8031007e25942128011007a29bc08e800d053e022a01ec03f00ba00f4038813512aa1d6451b40718e8e413c3a18aae807b00f40388021007e017404c82cb0e9a1d044b282ed1561026615d808b92aa0cdc519407180220474006803d00ba04fc0388145029a181c028824b1faa05b47e88f09089628ba038c2bb056a28aa02ec01114d1016626981d2807f003401f83ef152900fe0388607001a00fc02e405580aa1ab404c403f85ee11040c4403d807a022c02c803f053206fc512403f807a022c02c803180622b5a01ec08b0972016417b803d01260a6450f403d8202022c02c803d0cfe02943cc86d3007d02962688f9b15a1022e02c8071801a334202cc0710116016430380a480f301e44de40a5853212e417b8093037e2882045c07100b2181c00683ee80e3016402e8607155e1d644b2405d801a2a5202cc07100b2017400684b9011605d450a408b897203d2038c05d00b20034671800d02c2122466d405d80b200f402e8101011601c425c82f7012634ac3ac8a0c813f1224609408b89720bdc04984d501f201c45068205178901c625c81d480bb016401e8101001a017413881d51991017618984d505ee003407c832f0e8a412402e816b116a035449f405d80ae1ed202cc101001a00f402c8a9f0e420e9426884e50f221e6482786d300e200fe4b688fb066e00fa02cc00d007a004402c8101001a0e9400884d100ba022c212895b011b259c032896e8117139c1fd879112de413c19b80b080df2b4c55b806514d90176268800d074a1ab474c859701f20a4c17b84e70f6a1e4416983110e4e07cc05b895880b3299c54c8a9700b206ec3cc86d303ba0b8c04f8a56807b0bdc0068011173a00f4080805d01160c4c14b8205038e1d143a5874d2092411438f8741207e05ac7d38127019e01bc052810b1dfe2cfc27485c30c462ff45d98c4101d61e8c0468b0a814b003404582f7038e3352037c03d001a2e74080805d01160a5c3a2874d0e820bdc0e3806f02160db43038cd280df00f4008800d173a040402e808b052e1d14824903f024e0bdc0e3811b180201bc162825b08e62c1c15d824b02d9022e04580a5062a23ec3a6874108c1029655184b90149022e045831511f61d343a082ed0c0e14442098aa081172a8c3ac860715b5017601e810105ee003402e8297038e1d343a081bb199101760808b9d01160172052c4250389022e1d282f7062a086c74e8425179d0176551833715a900f65ce800d0022040402e808b007a02ac51389f70972139408589bb0e8a04d44c0403d81160bdc00680110c0e1bd405280bb007a0bdc4de861b02161d1409a89828177003409689f8814b00340e089fa811700344b18971062a25b430381df12dd01760808b9d05ee022c00688b500ba024c1ae8a0c80bb22d402e408b801a22d44b88967062a0df2037cc450032300201ec03d0e85017605584e50376337c14b810b0e8901665338a9700ca2a82007c4d113ba273c25d848b09c90036006800f03fe0d02022c8790d09005e0328ca0801f003400b800f19020fac356824701c601f476d4017801a005c5a140358b16173c1ea87b8802f005c0068c80802f005c0068f29001a0d0200bc00f001a3ca400b8c7f0c0e10bc21484e6802f003463f878f2092005c007800d002232147ac80d101a601f43c7904509e63bfc2e285432092424c3c88731085a2fb44628c2b05f604a484886270512420200bc00d1505003e4e9800d801a2d8c008800f002e181c59c803500b21354189800d00de1d148248045097602545b04059801a290a00bc00d16c6003400780350c0e005c02c8747209e01c4006800f0c0e2d9202cc31300dd005e0088b3914a2293c26983150976005a01ac00d131d003e006800f006a290c02e80110f321b4c045831300b1022e3cc86d30f22413c0088a3d148a0bd41398237149e28ec07c8a4c806b003400780351486017626a828307862d6a01ac00f001a1e3c3cc86d3006a003402e8b6280df004459c832e80bb0034008805d05c62cec84882ca80bb41240d8800d00221bf417a82d7165e10b41984059a1862cca01ac011147a291452882f5096e134c18a8017812a292a007c00d12ae264425b84d5001e139c00b8994801f0c4c00882b9092d003600882f7028613541898035014a022c14b82050e8a1d3482487410176003425d873b1a2d) (ReplayFast.packedGroup 6 0x2e64045c211013d01f600d8bb517ae12e403cc33109aa006c0458179174901c609481b1036e1c048278071097602fc5748bfa80e306c438287e120921e3c0db84d5003601247a98cef19c206ec676860701ed01260d887030dde03540db801b19ee33c416a842f001a0d64077830900f900ee26a803b00920cc44d38335133d01a600d89fb137e0cd4511403b825227fc26a815b003601244d587ef1352269c4cf80c70cea0c7c00683091f3612e40128b690b9a1e3c3c886250c521714824810b0146424c097812b08ce3be41e980db0dd20cec1ad859b069a01c4059803b089e427c4d14049808a135400d804913f626c422389f4809304a44ff84d50972012405c89b905ea186c0858745016e25fa024c01b137e068c024404d8036289c50f80b913ed011600d89df13b2274405c899c80630c1c0d2906a803701e400d86790062011400883250c9a013412e84d1189a01a40e8805709ce12e425d8cee80f301140088609003619e401883250c9a013412e8c4d00d2074400484b919d901a63cc86d30f1e41247d38a891f1a28ca00dc079012200c4022801b0cf20044192864d009a097426881d100ae01a4273860f04e101a63c787910f32412482786d300d20c3c7d38f8d15ca28da034c06914ea09f453e406980d23142048c079003619e4018804500220c94326804d04ba0744268805701223e6c04a800881231e3c3cc90490da60b2c15b8069018501e602280110c12006c33c8031064a1934026801104ba13440e880791f36334203cc01104ba1e3c3cc90490da6313c7d388b2809b0c0416081e1014a095476e8e5d0325006e022801104ba1344018867903a217b400d81090456139c3c7904902de2a0a022c04d008a29a2026c079009a011406e8069181901e601880f9008a302a026c04517d900c602280790062003412e804d01220744022807900620cc4006825d009a02f4188804315ca2aba05ec4d1062225bc25d82f904521ed2026c045006201343048a6880630134022833100f20c4426a800d017a00c40658285040a06c406a81b7059a1c0c824872f0e8a08740d081c303a2310c7c68b068197003401881d1006202f412e804d008a0cc403c86f501ca27d4510867309aa056c18880cb0f360e541a987450da60f7c824849d08be05a2072c6f50622032c211833f13f1032e26a806909ce1e3c8248fa702d2081c4e54031817a000c03c8045066226cc14281b701ea2ffc1048030817b013402283310d5a09d40718057086e3bbc30480f281230cc4188895b14e20d94536404d955a01141988079001a013404881d113760a146124091801a097404880090972025625d8cf281230cc4006825d0f1e1e6482486d30bb21e6c512404d809a01140368c0a809b01e4022804d097233b4198800d06120c440488615076d024625c84d5136203ac06a842f051601f6059909e809b003412e8009008a0cc43c79049001a09742ec807d0f1e412412e8fa70bb201344e4407d808a26ca03cc01b001a0424541810308ba3204022833113a60b541488bf10c1e039a00dc01b190101b60e8812080b7010c4b24045801a016c02282f50006082408084d100ae066c02d830700060404268820902460454303804505ea01e4569851112de02f404a909f14c201b4060810e80f33464231809080b704a4080805b00ca2a940328cfd008a0c4c03284bb09a20bd404a89fc80b70454080807900fa1344022805b15a625bc56281490709016e68c805b01230e84065407989a2011417a809104e203ec03280e5062601e467e40fb80ae34642688271155e032e27387990da60bd418980950712260a048c43700ae045435680f901f501e617a8095066a27c2031c07912dd0116094809100c6040402284c7022a181c006811b04120c1c084812302ca08ac27380c10f1e4124065810f15123e9c62640cb801a042409a409180c6011426381150c0e003408d8209060e04240918165012208ac06080cb09ce1e3c3c89049209e043c5748136826b27645448b9f07620f12065c135066a2a0416a8b948123277419a89d0808b04a408a801b0202050c0ff804510f2003418380b501963eb408b810d028a051c04884e70f1e1e44824904f029e323454282fd0d0e3e9c2cb8c2d20d618f40d482ac829f03f40c641478202050c00b8879026a019454282d51731050e4ee806513a9011643c812900c6050c3c8904f19060bf40224143825204040dd84e713aa109463841378d8a2a3209aca8d05aa2e8a00dc01b00fb09d4006401b81f2038c356822b13a601f400d8eee822b04540998c81026a12e4668413589d604a408082f5001239e40b94115826a0454151800c826b04a42758c8105ea0edc73c8721076e186c556413384120032094c003001901b6189806c822b003468e82fd000604040328115025212ec1fb80088253134425d8209141e2ae4694831301290456001810100ca1344645820918ea0cd464f4109894e082443c400989a20022081c25d001903d60d88291209212ec3c7836f184103ce06a89b281d712e425b8bf680373a64185843708723f3c00d805d0c7215e433840e79912122464840e5952e2f8c55b40bd86e20c3205dcc9f066a329205bc2f50f9d02c62cf82b50ef902ae33c84dd0391029616080e6813f12240dc40998982087a049c4bf0e65)) (q (ReplayFast.packedGroup 6 0x134400d803b0012313421780a7008210d457382f309ce18a431285c501a603443c79049212604ac00a88bd18ca310c5f3860f01160e3200ac103002a18245ee88930116181c5f040158206310445c8be50c2a022c62a40098076012400680110012005427580730679005600a80110206134424f84e70c461e3c824810b21260d4c093802318190026024803b002a004418f810309a208640bc800900560afc212803519b1002600484171a850056008800d03b60c8418383bd099a01c4170826900ae2b9c17985c3019e06cc0d581ad003a069422880151d5e085201dc10300921ef418f84d1001a000c00d803b189a10bc21a84e7004a173416486290c4a22a4614878f01a603442e290490216424c09580590152167c1cd40598206006c045860700fd00ee0248103063e134400883b109ce2da43c786232092424c093802317da00440068049063e0ec401280cf03b60c8408184d109ce1e3c78381ab02b619d45b490492126119c38983cf00b217342c58623024e008c09586250c520344069803b209e016c0158017077e0cd446b808b1919016e05d8c7480b31334170804d803a0054035404980920c4c08184d100b2018c02d805f00d204c40fa80ed091210bc212804c80d3006c6338c450556318a031c05900920c4c008800d060e006c0318069023217b4160808e80d3308c6008177184d018e00d83130206134417a8179038e33c202cc0490626040c268801b00b2016c02f86091a3d017e00d833d06aa2fa202dc31309a2006c17a81790032318a02cc01b00e211a4607404980363212007ca0500220034081800f0092016402f831500c6256c4b781d100e612ec4ae862b00b62da2031c05900220034081800f00be0c5402487bd00c604cc37a802b0c1e26b2031c10300b21ef4008800d001e017c02480ad00d201cc4e58063138901a605689bd136a018e17c835c80bf26bc4af80730f7a270202cc049002200340078103003626fc514897103a201cc25d89cd026208bc0764049801e18244d9400f80d20124081800f062a013c02c81330dea00ac4ae8103001e0bd4268804904c201a418a805902661bd4015812d00c500ae0068307213e0304091811b0266131c008805f00560074311811f16d2027413b4059820602340968103015a0bd4508898309120aec02c400f80d2012400681030286003c4af40698092098408184d1003628a40328a13026601a2024c9d30c0e003415188b500920bd402b8b208093006c4ef8971034609ec4fd4045856a024a020c4d3062a05e201dc4d50249003e3de8307213e030408d89c1058a017c0d2811f02c601d400783290f1d004601d80111555009e006825d03a201ba008c0110266009a008c103004e010401d804500220124066801b157a06ec3cc86d300da01f456d4045807601040138045001a0126217804914b20c640c6404981fe0d0a022c4d10036298c55e8a73096e122402480e8804f011400d8129173a010401d80271546298c03c84b91f361e6436986150121009e04a8343004e144204ac33114ae12e40248a54804f131400d80270b2e0c2c30382a680f3006c5398aa3097201245474045803604a45ce804100760e941b9878f0f3241143698045019a0d0c03c8091870201f63cd8a8e80f300ec00d8041074a04a45ce83730f1e41143cc86d3008a03341a1806d8036182456c4045803604ec1d28049008a25dc52a4049803609040bc40458036298c54782f5046d0106081803b00362e4c4b5895912e225dc3f087410376259c05c813312c500ee26a803b002203340208045009206c40db90490e0a1e3c3f081bb00da3d5c0d887050fc241243c781bb003634a43048d2b050a0e2a036c01b01ee183c676404d8022006c6788f571a590126022803b019a01040088049009a3d5c506404d803606ec3c78799143e41143698609035e1e6c4ec40498082006c511880d019a0c6c4fa84b9009a183c50681bb091210f43c88c6d031e3cc40fa80a30c4a18a42e580d901ae04ac1404045807603340228f5305aa02fc25b807d00910116066804100221354036804512ee1f843a08f570c2a1bd43078008808b01b400884d5003618545148f57003627ec5f182f9008901b602080cd09aa01e405c89770fc21d040dd89f100da284405389d480f30334020801b142606ec3cc86d300f201b4514879b13bd01e600d8041091213544fd80791452026402240798036010425b80cd063612240fa8131139a01c616080110602006c08c84cd1dba082c101403b807601c40488079012a040c1ee803502662f1201ac31f0cea13540ad84b7091210f438b8f310e1e3be431480d10069025601d813300f201c40488095096e2eda04ac31f066213540bc8b9680f3024400d803b00e22f5c03c8133178d01e625b8078812301c4048803b026606c47a990490f1e003412e81bb19f90246048801b1a350246038803b05aa12dc03ec1330036340a038c9a1020601c401d8a0309aa25dc3f087410376003410489fc80e3006c504403b89aa00ec0388331018e01f425d82fd07f101f603e8ba902520404176878f2092424c063831f097200942e68b690a86189423382ed0f1e042c06880d3066202540488ba2812b12e418f84d506a102465d0860702b612e426a82ed0f1e042c33a8ef907a24124849812b10fe) (ReplayFast.packedGroup 6 0xbe000800b0202041c013801d060e12a4019802f02ca02d4082803787da00ae00089b713ae286c50e8969138e27cc17a81910e59009e013800b0202005c183803709ba18ec083801f027e04e420140278002002c080803d027e005c183801d004e00ac0a28139034a05942f484b5000600e400089b70076286a01ec0010016040400b8027007a190c00485e9000600e6006829b007100f6000800b02020c1c00b802b003e12a401984cf005e059408285e90012000c01cc2cb001a1d14824800e802b00044db8015143500be08b810d00d500ae09e809d03960212013c0010016040400b84dd0c76041c1c9801f029a052c09c81a50bd2092413f8008803f12042548033088a013200ec00b0202005c0bd841d0042120c254801d082a009c0ed801f0c5a3e5c0d981bd084d007e2668605003e0dec050802503b6181433b830720e642ac01e822d041d009e00090af0012000c00681b50536003c38287e10d2a345200ec0010016040400b817b083a12a42418021099a18143038677020e0ddc050801d0cd200942e182a300a210dc1e68087008e054403582010bd2398c05984cf004e000c08982cb0e8a1d2c82286ef0d2a03c477e8d3c804f00044db89d704262872012c5fb0d1234fc017401d801604040bd841d09060ddc08384a90c0a0b14082807b084d006e0008028801f000432c8bba8017000400781670002003c4b4800b003a025c4e3813109b2275c81380250036065c0b490490e8a0cb44be40258002003c0b38001001e002c4eb801d012e271c0128119016a27cc17c8a1720ea25f2012c01b004e003a00dc00f003a19fc00d401d803a003e0008c070072000c0158001204e003c0128a771492006615a803e801f00040078209016a03f40128a77008a2ad2007c00105fa409c00c8ac914ee003c54d401980020bf426c801918b605dc61f40398002005c162800b0642000c015867f007201241f682f10c7a099c064804300822b2452485a102be3aaa020c4d90626014c14b8745209201040b482df213d014e0008b5e8087000433f83ed041202d416e8043156a03f412684bf08e20aec51840498002285c0248993000216844b48eab07fa1f62024c00112d20c4c1048cd7141500e60008017058a002c001802b0cfe00e41f682f10c7a099c0248ce7001a013c84784c11999013e00087d90da60a5c5af404980020c1c0d2909f1552010e17e8313065e01060008747209e42c201cc001142e27cc4b4827d062600e43ec403f85fa0cac0f7849905fd00ee1c189c6805700d4000803b000600ac01f804f14ed00fe0018025007700ac00182f5002e002c162803b001a0c541bf83d680770004005802b0006005c30282a3086e0024554800103b60c84134824d03ce086401d8d0f0002056c18a82f509ae19d48268efd065e0344003890916261d1415d81810542094c3f1858d025600fa01dc053033900e6369838912f900ae00b802b006b0004689402b801603e40008d14804b000417a84d90032312a00bc0011a21002e000800b002e009200dc609004d005e000801b0016005c3078609004e059c00089d714160be425f8224804f00041f24017800226dc5358bef0bb241243a2879b000229ac4db8017183e00047674017800230743568016804b02240b389a4804700040b3401b8016006c00ec00102ce286200dc0011835005e0008029136d00561398a0a8023000418882fd142e27cc4e3800f898202c2005c00100162aa2006c0011551002e0008bbb0006002c00082fd09b20814500400b8002002c5e8800300160bd40008a1b159a1364102400b801600045dd400b8002000c17a800b09ae00340aa8ac8801b000426b82f5040a055450b400b8002000c0058acf12d200a43568aca80170bd426c820500130004500400398fa0006007800d000600245418001026607441518195004e10bc02081cd14e100065418103002a1444000800b084a07ac550400b862a2da431581eb14f900060058a830022003400a81db060e00040f58a70802b00540058a83062a010c00b84b9074a1854533401782062da43158a7b0c12299200ac00b0cee004400685ed14d1002e5418043057e12e454a400182320b0476e8001051d0026001800d0206006c0048aa3026607441518abd14e6019456d40098006040c268800f003612e421284e70f22413c54780090a4a2b6a004c01b0006040c25c84d1001e10942738a8f0f321b4c03682cb047a29ca001c00d0206003c0048fad0266074405a82a301fa045c0868003063e005400584b709760dac609842f05ea008c197400b820604cc00681d1054602d407e80030f7a043408b8fad00163134053804117cd002e1ee8103002208640058035025a34aa00ac1030f7a003400d8109002a002c5ed807f00ca02a200ac01717e1002e18f800d002210bc21a80250c46033c133800a80070034001810300360054189815709a2006c23684d1003605e46a280651a59005600d8c8f00722fca004c103001e002425c84b7097600543de801d187a310c61486070c2a019c5ee401d801e00740048015001a004415e831f097612e4081802b19de10bc0118cf3071201cc5ff402b8012005415e831f0972040c038805700460e245fa40238e8a1d340858198803b003c2188008802b002425c801b19a9002608180490f7a))) (q (q (ReplayFast.packedGroup 4 0x1d2c3778b5501e100760008003005210dc1e6866f0496014c60385f31625006e14d8fb2802b0444062801505d20e7c80e401587562afa009c001166d001e0008b4913ae2fbc57a8c7302fe108400340118002002c0808017002218ec20e802a8023000400b8011002a002c08080130036007406783ed136e275c50e896902263d64824897d0e8a0e2200ec1db060e002c080832501360fd477180af0ba2088411a803101c20ac42db84cb01bd006e0058101002e0044009801503b60c1c266817b0c0e0a8c24184a9086e01441fa8ee302ca01740a880090036007400f86eb0a0a097c344804a803f006c33483cc803b18140bd82b1028208d4012401581c60042009c13d06e900460008011004e00740058101002e105400a4011804e00740058101002e0c1c26e863b005e004c00f814b028a04e405a81a502ca128400880610135004621d802d000226dc4d289d70022286a009c00b0202005c017863b09ba020409e8483090217e416e800900ee004c0138439006605740164033800200a421c80b502b20d8c337824903160314658402f8c76137409f82b11756020c00f40278002007400b800b0202009c017802b8c8600561f68001136e275c50e8969138e00ac17a819104120052017c001004e00740058101005e04fc0a280b5006d) (ReplayFast.packedGroup 3 0xcbc3a2904520920a6c007801b00a624246878d15180e33ec06880d31dfe1714002842d1895001e00080170022001c3038a01000231f459c8015006a00040278258802b00045248acd0eb22a6a003c0070022000c000800d801a013c68990b1180d001e000801100a200740038a0b000227944f98347132610ec50b841f0b46406c3449018800f0004028801d0022047421d8015000e31aa00ac0110016040400b8051003a00540008151040202cc043801300aa044c197874b0dde1da407840158876000401480510cd20054658401d8002004408e800b0202005c02a80090006004c089801d010e054410080b3065e)) (q (ReplayFast.packedGroup 1 0x4089800116be00046898c070032312a006c001000a004400640058002280400080170016040400382650042181c0088c7d0002044c55480010026) (ReplayFast.packedGroup 0 0x401180088003000c0028007002e00440058101001a046c0559047082a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29070 : (runProg 6 (evenMask 217) (s29070,get4 s29070 0) p29070).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h60 h64 h76 h78 h80 h84 h103 h108 h120 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u78 (R u76 Z804 76) 78) 80)
  have u72 := (R u80 (R u78 (R u76 Z814 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u58 := (R u122 Z2946 122)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s29070 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4020 u39 39) u72 72) u103 103),(R (R Z7687 u24 24) u64 64),(R u1 Z3 1)⟩,⟨Z1134,(R (R (R (R Z4878 u39 39) u72 72) u103 103) u112 112),Z1134,Z1134⟩,⟨Z1963,Z5624,Z1963,Z1963⟩,⟨(R u122 Z2978 122),(R Z6543 u108 108),(R u122 Z2978 122),(R u122 Z2978 122)⟩⟩,⟨⟨(R u65 Z129 65),(R Z4378 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1354,(R (R Z5259 u79 79) u96 96),Z1354,Z1354⟩,⟨(R Z2238 u108 108),(R (R (R (R Z5729 u39 39) u60 60) u96 96) u103 103),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3179 u58 58) u64 64),(R Z6863 u108 108),(R (R Z3179 u58 58) u64 64),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨Z479,Z4616,Z479,Z479⟩,⟨(R u93 Z1531 93),(R (R Z5378 u84 84) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2510 113),(R (R Z5821 u39 39) u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3462,Z7218,Z3462,Z3462⟩⟩,⟨⟨Z897,(R (R (R Z4796 u60 60) u72 72) u84 84),Z897,Z897⟩,⟨(R Z1814 u103 103),(R Z5502 u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6148,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,⟨Z3729,(R Z7556 u64 64),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4200 u79 79),Z7761,(R u65 Z26 65)⟩,⟨Z1177,(R (R Z4899 u72 72) u120 120),Z1177,Z1177⟩,⟨Z2043,(R Z5648 u120 120),Z2043,Z2043⟩,⟨(R u122 Z2998 122),(R Z6604 u108 108),(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z4452 u112 112),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1403,(R Z5283 u79 79),Z1403,Z1403⟩,⟨(R u109 Z2314 109),(R (R Z5748 u96 96) u120 120),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3257,Z7054,Z3257,Z3257⟩⟩,⟨⟨(R u78 Z502 78),(R (R Z4644 u39 39) u103 103),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u93 Z1590 93),(R (R Z5411 u84 84) u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2532 49),(R (R Z5837 u39 39) u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3521,Z7322,Z3521,Z3521⟩⟩,⟨⟨Z936,(R (R (R Z4818 u39 39) u72 72) u103 103),Z936,Z936⟩,⟨Z1832,(R (R Z5539 u60 60) u96 96),Z1832,Z1832⟩,⟨Z2749,(R Z6232 u64 64),Z2749,Z2749⟩,⟨Z3774,Z7588,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4236 u79 79) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1200,(R (R Z5211 u79 79) u96 96),Z1200,Z1200⟩,⟨(R u109 Z2116 109),(R Z5677 u60 60),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3034,(R Z6672 u64 64),Z3034,Z3034⟩⟩,⟨⟨(R u78 Z281 78),Z4512,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u76 Z1442 76),(R (R Z5299 u79 79) u120 120),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2337 45),(R Z5782 u112 112),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3320,Z7098,Z3320,Z3320⟩⟩,⟨⟨Z554,(R Z4680 u120 120),Z554,Z554⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5452,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2579 49),(R Z5868 u112 112),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3591,(R (R Z7342 u24 24) u64 64),Z3591,Z3591⟩⟩,⟨⟨Z997,(R (R Z4838 u72 72) u96 96),Z997,Z997⟩,⟨Z1863,(R (R Z5564 u39 39) u103 103),Z1863,Z1863⟩,⟨(R Z2786 u120 120),Z6416,(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨Z3830,Z7608,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4282 u39 39) u84 84) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1307,(R Z5233 u79 79),Z1307,Z1307⟩,⟨Z2197,(R Z5701 u112 112),Z2197,Z2197⟩,⟨(R u122 Z3080 122),(R (R Z6822 u24 24) u108 108),(R u122 Z3080 122),(R u122 Z3080 122)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4559 u39 39) u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1486 93),(R Z5330 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2456 u64 64),(R Z5803 u120 120),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3359,Z7137,Z3359,Z3359⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (R Z4774 u72 72) u79 79),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1759,(R (R (R Z5484 u39 39) u103 103) u120 120),Z1759,Z1759⟩,⟨(R u113 Z2617 113),(R Z6028 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3645,(R Z7503 u24 24),Z3645,Z3645⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4859 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1930,Z5591,Z1930,Z1930⟩,⟨Z2841,(R (R Z6492 u24 24) u64 64),Z2841,Z2841⟩,⟨Z3885,(R (R Z7653 u24 24) u108 108),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4030 u72 72) u112 112),(R Z7722 u64 64),(R u1 Z8 1)⟩,⟨Z1138,(R (R (R Z4882 u39 39) u72 72) u103 103),Z1138,Z1138⟩,⟨Z1967,(R (R (R Z5628 u39 39) u103 103) u120 120),Z1967,Z1967⟩,⟨(R u122 Z2985 122),Z6556,(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z147,(R Z4404 u112 112),Z147,Z147⟩,⟨Z1370,(R (R (R Z5264 u79 79) u96 96) u120 120),Z1370,Z1370⟩,⟨Z2243,(R (R Z5734 u96 96) u120 120),Z2243,Z2243⟩,⟨(R u122 Z3195 122),(R Z6889 u24 24),(R u122 Z3195 122),(R u122 Z3195 122)⟩⟩,⟨⟨(R Z483 u12 12),(R (R (R Z4629 u39 39) u103 103) u112 112),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1535 93),(R (R Z5386 u84 84) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2514 113),(R (R (R Z5825 u39 39) u60 60) u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3488,(R Z7227 u24 24),Z3488,Z3488⟩⟩,⟨⟨Z902,(R Z4801 u72 72),Z902,Z902⟩,⟨Z1819,(R Z5506 u60 60),Z1819,Z1819⟩,⟨(R u49 Z2682 49),Z6172,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3735,(R Z7569 u24 24),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4210 u79 79) u96 96),(R Z7797 u108 108),(R u65 Z30 65)⟩,⟨Z1181,(R Z4903 u72 72),Z1181,Z1181⟩,⟨Z2047,(R Z5654 u96 96),Z2047,Z2047⟩,⟨Z3016,Z6624,Z3016,Z3016⟩⟩,⟨⟨(R u65 Z221 65),(R Z4469 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1408,(R (R (R (R Z5287 u39 39) u79 79) u103 103) u112 112),Z1408,Z1408⟩,⟨(R u109 Z2319 109),(R (R Z5753 u39 39) u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3261,Z7059,Z3261,Z3261⟩⟩,⟨⟨Z524,Z4651,Z524,Z524⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5420 u96 96),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2551 113),(R (R Z5847 u60 60) u120 120),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3531,Z7326,Z3531,Z3531⟩⟩,⟨⟨Z962,(R Z4824 u72 72),Z962,Z962⟩,⟨Z1836,(R (R Z5551 u39 39) u103 103),Z1836,Z1836⟩,⟨Z2768,Z6256,Z2768,Z2768⟩,⟨Z3795,Z7592,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4242 u60 60) u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R (R Z1252 u72 72) u84 84) u96 96) u120 120),(R (R Z5217 u79 79) u112 112),(R (R (R (R Z1252 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1252 u72 72) u84 84) u96 96) u120 120)⟩,⟨Z2136,(R (R Z5681 u39 39) u103 103),Z2136,Z2136⟩,⟨Z3041,Z6696,Z3041,Z3041⟩⟩,⟨⟨(R u78 Z291 78),(R (R (R Z4523 u39 39) u96 96) u103 103),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R (R Z1461 u84 84) u96 96),(R (R (R Z5303 u79 79) u112 112) u120 120),(R (R Z1461 u84 84) u96 96),(R (R Z1461 u84 84) u96 96)⟩,⟨(R u109 Z2363 109),(R (R Z5789 u39 39) u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3325,Z7102,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4696 u112 112) u120 120),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1729,(R (R Z5459 u96 96) u112 112),Z1729,Z1729⟩,⟨(R u49 Z2589 49),Z5964,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3616,(R (R Z7382 u64 64) u108 108),Z3616,Z3616⟩⟩,⟨⟨Z1004,(R (R Z4846 u60 60) u72 72),Z1004,Z1004⟩,⟨(R Z1868 u108 108),(R Z5573 u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2796,Z6436,Z2796,Z2796⟩,⟨Z3866,(R Z7614 u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4296 u84 84) u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1330 u58 58),(R (R (R Z5239 u39 39) u79 79) u103 103),(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨Z2209,(R (R (R Z5709 u39 39) u96 96) u103 103),Z2209,Z2209⟩,⟨(R u122 Z3089 122),Z6839,(R u122 Z3089 122),(R u122 Z3089 122)⟩⟩,⟨⟨Z357,(R (R Z4590 u39 39) u103 103),Z357,Z357⟩,⟨(R u93 Z1492 93),(R Z5353 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5809 u112 112),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3384,Z7141,Z3384,Z3384⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4779 u72 72) u79 79) u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1763,(R Z5489 u112 112),Z1763,Z1763⟩,⟨Z2644,Z6064,Z2644,Z2644⟩,⟨Z3668,(R Z7510 u24 24),Z3668,Z3668⟩⟩,⟨⟨Z1102,(R (R Z4865 u60 60) u72 72),Z1102,Z1102⟩,⟨Z1943,Z5597,Z1943,Z1943⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6508 u108 108),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,⟨(R (R Z3986 u72 72) u84 84),(R Z7658 u24 24),(R (R Z3986 u72 72) u84 84),(R (R Z3986 u72 72) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4037 u60 60) u72 72),Z7735,(R u1 Z18 1)⟩,⟨Z1144,(R Z4887 u72 72),Z1144,Z1144⟩,⟨Z1972,Z5632,Z1972,Z1972⟩,⟨(R u122 Z2989 122),(R Z6568 u64 64),(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨(R Z162 u12 12),Z4420,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1383,(R (R (R Z5269 u39 39) u79 79) u103 103),Z1383,Z1383⟩,⟨(R (R Z2267 u12 12) u60 60),(R (R Z5739 u96 96) u120 120),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3211,(R (R Z6981 u24 24) u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u76 Z489 76),(R (R (R Z4633 u39 39) u103 103) u120 120),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1555 29),(R (R (R Z5390 u39 39) u84 84) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2518 113),(R (R (R (R Z5829 u39 39) u60 60) u103 103) u112 112),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3496,(R (R Z7237 u24 24) u64 64),Z3496,Z3496⟩⟩,⟨⟨Z908,(R Z4806 u72 72),Z908,Z908⟩,⟨Z1823,(R Z5516 u112 112),Z1823,Z1823⟩,⟨(R u113 Z2719 113),Z6196,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3759,(R Z7574 u24 24),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4222 u39 39) u79 79) u103 103),Z7810,Z35⟩,⟨Z1186,(R (R (R Z5203 u79 79) u84 84) u112 112),Z1186,Z1186⟩,⟨(R Z2053 u39 39),(R (R Z5659 u96 96) u120 120),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z3023 u60 60),(R Z6640 u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z244 u77 77),Z4492,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1412,(R (R (R Z5291 u39 39) u79 79) u103 103),Z1412,Z1412⟩,⟨(R u109 Z2325 109),(R (R (R Z5763 u39 39) u103 103) u112 112),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3312 u96 96) u120 120),Z7063,(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨Z531,(R Z4659 u120 120),Z531,Z531⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5434,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2555 113),Z5852,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3564,(R Z7331 u64 64),Z3564,Z3564⟩⟩,⟨⟨(R Z983 u84 84),(R Z4829 u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1847,(R Z5555 u120 120),Z1847,Z1847⟩,⟨Z2778,Z6280,Z2778,Z2778⟩,⟨Z3813,(R Z7598 u108 108),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4250 u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1260 29),(R Z5221 u79 79),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2159 u58 58),(R (R Z5685 u39 39) u103 103),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3045,(R Z6736 u24 24),Z3045,Z3045⟩⟩,⟨⟨Z302,(R (R Z4538 u96 96) u120 120),Z302,Z302⟩,⟨(R u29 Z1472 29),(R (R (R Z5307 u60 60) u79 79) u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2383 45),(R (R (R Z5793 u39 39) u60 60) u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3335,(R Z7109 u24 24),Z3335,Z3335⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4707 u112 112),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1734,(R (R Z5473 u39 39) u103 103),Z1734,Z1734⟩,⟨(R u113 Z2603 113),Z5992,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3620,Z7491,Z3620,Z3620⟩⟩,⟨⟨Z1042,(R (R Z4850 u72 72) u96 96),Z1042,Z1042⟩,⟨(R u45 Z1879 45),(R Z5579 u112 112),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2828,(R Z6456 u24 24),Z2828,Z2828⟩,⟨Z3875,(R Z7633 u24 24),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4312 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u122 Z1342 122),(R Z5245 u79 79),(R u122 Z1342 122),(R u122 Z1342 122)⟩,⟨Z2230,(R Z5718 u96 96),Z2230,Z2230⟩,⟨(R Z3103 u108 108),(R Z6847 u64 64),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4595,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5360 u60 60) u84 84),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u49 Z2493 49),(R Z5813 u120 120),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3412,Z7165,Z3412,Z3412⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4783 u72 72) u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1788 u39 39),Z5493,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2651,Z6080,Z2651,Z2651⟩,⟨Z3691,Z7523,Z3691,Z3691⟩⟩,⟨⟨(R Z1118 u24 24),(R Z4869 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1948,(R (R Z5604 u96 96) u120 120),Z1948,Z1948⟩,⟨(R u122 (R u113 Z2927 113) 122),Z6528,(R u122 (R u113 Z2927 113) 122),(R u122 (R u113 Z2927 113) 122)⟩,⟨(R Z3998 u72 72),(R Z7663 u24 24),(R Z3998 u72 72),(R Z3998 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4047 u72 72),Z7743,(R u65 Z22 65)⟩,⟨Z1148,(R (R (R Z4895 u60 60) u72 72) u112 112),Z1148,Z1148⟩,⟨Z1976,(R (R Z5643 u112 112) u120 120),Z1976,Z1976⟩,⟨(R u122 Z2994 122),Z6584,(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R Z166 u12 12),Z4436,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1395,(R Z5279 u79 79),Z1395,Z1395⟩,⟨(R u45 Z2301 45),(R (R (R Z5743 u96 96) u112 112) u120 120),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3244,Z7029,Z3244,Z3244⟩⟩,⟨⟨(R u78 (R u76 Z497 76) 78),(R (R (R Z4640 u39 39) u60 60) u103 103),(R u78 (R u76 Z497 76) 78),(R u78 (R u76 Z497 76) 78)⟩,⟨(R u29 Z1566 29),(R (R (R Z5395 u39 39) u84 84) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2523 49),(R (R (R Z5833 u39 39) u103 103) u120 120),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3503,Z7307,Z3503,Z3503⟩⟩,⟨⟨(R Z931 u84 84),(R Z4811 u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1828,(R Z5535 u96 96),Z1828,Z1828⟩,⟨Z2736,Z6212,Z2736,Z2736⟩,⟨Z3764,Z7580,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4228 u79 79),Z7835,(R u1 Z39 1)⟩,⟨Z1196,(R (R Z5207 u79 79) u84 84),Z1196,Z1196⟩,⟨(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120),Z5666,(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120)⟩,⟨Z3030,(R (R Z6652 u64 64) u108 108),Z3030,Z3030⟩⟩,⟨⟨(R Z268 u14 14),(R Z4501 u60 60),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1418,(R (R Z5295 u60 60) u79 79),Z1418,Z1418⟩,⟨(R u45 Z2331 45),(R (R Z5767 u39 39) u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),Z7086,(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u76 Z542 76),Z4669,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5441,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2575,(R (R (R Z5863 u60 60) u112 112) u120 120),Z2575,Z2575⟩,⟨Z3582,(R (R Z7336 u24 24) u108 108),Z3582,Z3582⟩⟩,⟨⟨Z988,(R (R Z4834 u72 72) u120 120),Z988,Z988⟩,⟨Z1854,(R (R Z5560 u39 39) u103 103),Z1854,Z1854⟩,⟨(R Z2782 u120 120),(R Z6400 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3824,Z7603,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z87,(R Z4274 u84 84),Z87,Z87⟩,⟨(R u93 Z1287 93),(R Z5228 u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u122 Z2182 122),(R Z5694 u120 120),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨Z3049,(R Z6806 u24 24),Z3049,Z3049⟩⟩,⟨⟨Z317,(R Z4548 u96 96),Z317,Z317⟩,⟨(R u29 Z1477 29),(R (R Z5311 u60 60) u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2395 45),(R Z5798 u120 120),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3352,(R Z7116 u24 24),Z3352,Z3352⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z4770 u72 72) u79 79),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1750,(R Z5478 u60 60),Z1750,Z1750⟩,⟨(R u113 Z2613 113),Z6008,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3637,Z7495,Z3637,Z3637⟩⟩,⟨⟨Z1065,(R (R (R Z4855 u72 72) u96 96) u120 120),Z1065,Z1065⟩,⟨(R u109 Z1906 109),Z5586,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6472 u24 24),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,⟨Z3879,(R (R Z7642 u24 24) u64 64),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4352 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1347,(R (R Z5254 u79 79) u120 120),Z1347,Z1347⟩,⟨Z2234,(R (R (R Z5725 u39 39) u96 96) u103 103),Z2234,Z2234⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6855 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4603 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1504 29),(R Z5373 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2506 113),(R (R Z5817 u39 39) u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3422,Z7207,Z3422,Z3422⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4790 u72 72) u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1800,Z5498,Z1800,Z1800⟩,⟨Z2662,Z6120,Z2662,Z2662⟩,⟨Z3715,Z7541,Z3715,Z3715⟩⟩,⟨⟨Z1124,(R Z4874 u72 72),Z1124,Z1124⟩,⟨Z1956,Z5619,Z1956,Z1956⟩,⟨(R u113 Z2939 113),Z6537,(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨(R Z4012 u72 72),(R (R Z7677 u24 24) u64 64),(R Z4012 u72 72),(R Z4012 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4023 u72 72),Z7688,(R u1 Z4 1)⟩,⟨Z1135,(R (R (R (R Z4879 u39 39) u72 72) u103 103) u120 120),Z1135,Z1135⟩,⟨Z1964,(R (R Z5625 u39 39) u103 103),Z1964,Z1964⟩,⟨(R u122 Z2979 122),(R Z6544 u108 108),(R u122 Z2979 122),(R u122 Z2979 122)⟩⟩,⟨⟨(R u65 Z130 65),Z4386,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1360,(R (R (R (R Z5260 u39 39) u79 79) u96 96) u103 103),Z1360,Z1360⟩,⟨(R Z2239 u108 108),(R (R (R Z5730 u39 39) u96 96) u103 103),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R Z3180 u58 58) u64 64),(R (R Z6868 u64 64) u108 108),(R (R Z3180 u58 58) u64 64),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R (R Z4623 u39 39) u103 103),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R (R Z5379 u60 60) u84 84),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2511 113),(R (R Z5822 u39 39) u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3464,Z7219,Z3464,Z3464⟩⟩,⟨⟨Z898,(R (R Z4797 u72 72) u84 84),Z898,Z898⟩,⟨Z1815,(R (R Z5503 u60 60) u120 120),Z1815,Z1815⟩,⟨(R Z2678 u84 84),Z6152,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3730,Z7559,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4202 u79 79),(R Z7776 u108 108),(R u65 Z27 65)⟩,⟨Z1178,(R (R Z4900 u72 72) u120 120),Z1178,Z1178⟩,⟨Z2044,(R Z5649 u120 120),Z2044,Z2044⟩,⟨Z2999,Z6608,Z2999,Z2999⟩⟩,⟨⟨Z194,(R Z4456 u120 120),Z194,Z194⟩,⟨Z1404,(R Z5284 u79 79),Z1404,Z1404⟩,⟨(R u109 Z2315 109),(R (R Z5749 u96 96) u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3258,Z7055,Z3258,Z3258⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4646 u39 39) u103 103),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u93 Z1592 93),(R (R (R Z5412 u60 60) u84 84) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2548 u58 58),Z5842,(R Z2548 u58 58),(R Z2548 u58 58)⟩,⟨Z3524,Z7323,Z3524,Z3524⟩⟩,⟨⟨Z957,(R Z4819 u72 72),Z957,Z957⟩,⟨Z1833,(R Z5540 u96 96),Z1833,Z1833⟩,⟨Z2750,Z6244,Z2750,Z2750⟩,⟨Z3783,Z7589,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4238 u79 79) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z5214 u39 39) u79 79) u103 103),(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨(R u109 Z2121 109),Z5678,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3035,Z6676,Z3035,Z3035⟩⟩,⟨⟨(R u78 Z282 78),(R Z4519 u96 96),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1443,(R (R Z5300 u60 60) u79 79),Z1443,Z1443⟩,⟨(R u109 Z2360 109),(R Z5786 u60 60),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3322,Z7099,Z3322,Z3322⟩⟩,⟨⟨(R Z564 u79 79),(R Z4683 u60 60),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5456 u39 39) u96 96) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2586 49),(R (R Z5869 u60 60) u120 120),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3613,Z7362,Z3613,Z3613⟩⟩,⟨⟨Z998,(R (R (R Z4841 u39 39) u72 72) u103 103),Z998,Z998⟩,⟨(R Z1865 u108 108),Z5566,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2787,Z6420,Z2787,Z2787⟩,⟨Z3854,Z7610,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4288 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1321,(R Z5234 u79 79),Z1321,Z1321⟩,⟨Z2198,(R Z5704 u120 120),Z2198,Z2198⟩,⟨(R u122 Z3082 122),(R Z6823 u24 24),(R u122 Z3082 122),(R u122 Z3082 122)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4566,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1488 93),(R (R Z5335 u84 84) u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2457 u16 16),(R Z5804 u60 60),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3373,(R Z7138 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z714 78),(R (R Z4775 u72 72) u79 79),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1760,(R (R (R Z5485 u39 39) u60 60) u103 103),Z1760,Z1760⟩,⟨Z2628,Z6036,Z2628,Z2628⟩,⟨Z3647,(R Z7504 u24 24),Z3647,Z3647⟩⟩,⟨⟨(R u93 Z1083 93),(R (R (R Z4860 u39 39) u72 72) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1936,(R Z5593 u112 112),Z1936,Z1936⟩,⟨Z2843,Z6496,Z2843,Z2843⟩,⟨Z3886,(R Z7654 u24 24),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4032 u72 72) u112 112),Z7725,(R u1 Z9 1)⟩,⟨Z1140,(R (R Z4884 u72 72) u112 112),Z1140,Z1140⟩,⟨Z1968,(R (R (R Z5629 u39 39) u60 60) u103 103),Z1968,Z1968⟩,⟨(R u122 Z2986 122),Z6564,(R u122 Z2986 122),(R u122 Z2986 122)⟩⟩,⟨⟨Z148,(R Z4406 u120 120),Z148,Z148⟩,⟨Z1374,(R (R (R Z5265 u60 60) u79 79) u96 96),Z1374,Z1374⟩,⟨Z2247,(R (R Z5735 u60 60) u96 96),Z2247,Z2247⟩,⟨(R u122 Z3197 122),Z6951,(R u122 Z3197 122),(R u122 Z3197 122)⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R (R (R Z4630 u39 39) u103 103) u112 112),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R (R Z5387 u60 60) u84 84),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2515 113),(R (R Z5826 u39 39) u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3489,(R Z7229 u24 24),Z3489,Z3489⟩⟩,⟨⟨Z904,(R (R Z4802 u72 72) u96 96),Z904,Z904⟩,⟨Z1820,Z5508,Z1820,Z1820⟩,⟨(R u49 Z2693 49),Z6184,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3741,(R Z7570 u24 24),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4211 u79 79) u96 96),(R Z7801 u108 108),(R u65 Z31 65)⟩,⟨Z1182,(R (R Z5196 u79 79) u84 84),Z1182,Z1182⟩,⟨Z2048,(R (R (R Z5655 u39 39) u96 96) u103 103),Z2048,Z2048⟩,⟨Z3018,(R Z6628 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z226 65),Z4474,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1409,(R (R (R (R Z5288 u39 39) u79 79) u103 103) u120 120),Z1409,Z1409⟩,⟨(R u109 Z2320 109),Z5754,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3263,Z7060,Z3263,Z3263⟩⟩,⟨⟨Z525,Z4652,Z525,Z525⟩,⟨(R (R Z1628 u24 24) u64 64),Z5425,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2552 113),(R Z5848 u120 120),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3534,Z7327,Z3534,Z3534⟩⟩,⟨⟨Z979,(R Z4825 u72 72),Z979,Z979⟩,⟨Z1837,Z5552,Z1837,Z1837⟩,⟨Z2769,Z6260,Z2769,Z2769⟩,⟨Z3799,Z7593,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4243 u60 60) u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R (R Z1253 u72 72) u84 84) u96 96) u120 120),(R (R Z5218 u79 79) u120 120),(R (R (R (R Z1253 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1253 u72 72) u84 84) u96 96) u120 120)⟩,⟨Z2151,(R (R (R Z5682 u39 39) u103 103) u112 112),Z2151,Z2151⟩,⟨Z3042,(R Z6700 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R u78 Z293 78),(R (R (R Z4524 u39 39) u96 96) u103 103),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u29 Z1468 29),(R (R (R Z5304 u60 60) u79 79) u112 112),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z5790 u39 39) u103 103),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3327,Z7103,Z3327,Z3327⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4698 u60 60) u112 112),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1730,(R (R Z5461 u60 60) u96 96),Z1730,Z1730⟩,⟨(R u49 Z2590 49),Z5980,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3617,Z7390,Z3617,Z3617⟩⟩,⟨⟨Z1005,(R Z4847 u72 72),Z1005,Z1005⟩,⟨(R Z1869 u108 108),(R Z5574 u60 60),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2802,Z6444,Z2802,Z2802⟩,⟨Z3868,(R (R Z7617 u64 64) u108 108),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4300 u84 84) u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1335,(R (R Z5242 u79 79) u112 112),Z1335,Z1335⟩,⟨Z2210,(R (R Z5712 u96 96) u112 112),Z2210,Z2210⟩,⟨(R u122 Z3091 122),Z6840,(R u122 Z3091 122),(R u122 Z3091 122)⟩⟩,⟨⟨Z360,(R (R Z4591 u39 39) u103 103),Z360,Z360⟩,⟨(R u93 Z1493 93),(R Z5357 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z5810 u112 112),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3385,Z7143,Z3385,Z3385⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4780 u72 72) u79 79) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1765,(R Z5490 u120 120),Z1765,Z1765⟩,⟨Z2647,Z6068,Z2647,Z2647⟩,⟨Z3672,(R (R Z7511 u24 24) u64 64),Z3672,Z3672⟩⟩,⟨⟨Z1114,(R Z4866 u72 72),Z1114,Z1114⟩,⟨Z1945,(R Z5599 u96 96),Z1945,Z1945⟩,⟨(R (R Z2866 u24 24) u64 64),Z6512,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,⟨(R (R Z3988 u72 72) u84 84),(R (R Z7660 u24 24) u108 108),(R (R Z3988 u72 72) u84 84),(R (R Z3988 u72 72) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4038 u60 60) u72 72),(R Z7740 u64 64),(R u65 Z19 65)⟩,⟨Z1145,(R Z4888 u72 72),Z1145,Z1145⟩,⟨Z1973,Z5636,Z1973,Z1973⟩,⟨(R u122 Z2990 122),Z6572,(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨(R Z163 u12 12),Z4421,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1388,(R (R Z5274 u60 60) u79 79),Z1388,Z1388⟩,⟨(R (R Z2268 u12 12) u60 60),(R (R Z5740 u60 60) u96 96),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R Z3234 u64 64),(R Z7009 u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z491 78),(R (R (R Z4635 u39 39) u103 103) u120 120),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u29 Z1556 29),(R (R (R (R Z5392 u39 39) u84 84) u103 103) u112 112),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2519 113),(R (R (R Z5830 u39 39) u103 103) u112 112),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3498,(R Z7265 u108 108),Z3498,Z3498⟩⟩,⟨⟨Z926,(R (R Z4808 u72 72) u112 112),Z926,Z926⟩,⟨Z1825,(R Z5527 u112 112),Z1825,Z1825⟩,⟨(R u113 Z2720 113),Z6200,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3761,(R (R Z7577 u24 24) u64 64),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4223 u39 39) u79 79) u103 103),(R Z7811 u64 64),(R u1 Z36 1)⟩,⟨Z1191,(R (R (R Z5204 u79 79) u84 84) u120 120),Z1191,Z1191⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R Z5660 u60 60) u96 96),(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨Z3026,(R Z6648 u108 108),Z3026,Z3026⟩⟩,⟨⟨Z247,(R Z4493 u112 112),Z247,Z247⟩,⟨Z1413,(R Z5292 u79 79),Z1413,Z1413⟩,⟨(R u109 (R Z2328 u77 77) 109),(R (R (R Z5764 u39 39) u103 103) u120 120),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R (R Z3313 u96 96) u112 112),Z7064,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨(R Z534 u12 12),(R Z4660 u120 120),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5435 u39 39) u103 103),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u122 (R u113 Z2556 113) 122),(R Z5855 u112 112),(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩,⟨Z3566,(R Z7333 u24 24),Z3566,Z3566⟩⟩,⟨⟨(R Z984 u84 84),(R (R (R Z4830 u39 39) u72 72) u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1848,(R Z5556 u60 60),Z1848,Z1848⟩,⟨Z2779,Z6288,Z2779,Z2779⟩,⟨Z3814,Z7599,Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4251 u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1261 29),(R Z5223 u79 79),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2171,(R Z5688 u112 112),Z2171,Z2171⟩,⟨Z3046,(R Z6794 u24 24),Z3046,Z3046⟩⟩,⟨⟨Z305,(R (R Z4539 u96 96) u120 120),Z305,Z305⟩,⟨(R u29 Z1474 29),(R (R Z5308 u79 79) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2385 45),(R (R Z5794 u39 39) u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3339,(R Z7110 u24 24),Z3339,Z3339⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4719 u120 120),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1735,Z5474,Z1735,Z1735⟩,⟨(R u113 Z2604 113),Z5996,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3632,Z7492,Z3632,Z3632⟩⟩,⟨⟨(R u29 Z1044 29),(R (R (R (R Z4851 u39 39) u72 72) u96 96) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z1880 45),(R Z5580 u112 112),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2831,(R Z6460 u24 24),Z2831,Z2831⟩,⟨Z3876,(R Z7634 u24 24),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4320,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u122 Z1343 122),(R Z5246 u79 79),(R u122 Z1343 122),(R u122 Z1343 122)⟩,⟨Z2231,(R (R Z5720 u96 96) u112 112),Z2231,Z2231⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6848,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z406,Z4596,Z406,Z406⟩,⟨Z1500,(R (R (R (R Z5365 u39 39) u84 84) u96 96) u103 103),Z1500,Z1500⟩,⟨(R u49 Z2494 49),(R Z5814 u60 60),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3413,Z7175,Z3413,Z3413⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4786 u72 72) u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1789,(R Z5494 u112 112),Z1789,Z1789⟩,⟨(R Z2652 u60 60),Z6084,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3708,Z7531,Z3708,Z3708⟩⟩,⟨⟨(R Z1119 u24 24),(R (R Z4871 u72 72) u112 112),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1950,(R Z5607 u96 96),Z1950,Z1950⟩,⟨(R u122 (R u113 Z2928 113) 122),(R Z6532 u64 64),(R u122 (R u113 Z2928 113) 122),(R u122 (R u113 Z2928 113) 122)⟩,⟨(R Z4000 u72 72),(R (R Z7666 u24 24) u64 64),(R Z4000 u72 72),(R Z4000 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4190 u79 79) u84 84),(R Z7747 u64 64),(R u65 Z23 65)⟩,⟨Z1167,(R (R Z4896 u72 72) u112 112),Z1167,Z1167⟩,⟨Z2030,(R (R Z5644 u60 60) u112 112),Z2030,Z2030⟩,⟨(R u122 Z2995 122),Z6588,(R u122 Z2995 122),(R u122 Z2995 122)⟩⟩,⟨⟨(R Z167 u12 12),Z4443,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1396,(R (R Z5280 u79 79) u112 112),Z1396,Z1396⟩,⟨(R u45 Z2303 45),(R (R (R Z5744 u60 60) u96 96) u112 112),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3246,Z7037,Z3246,Z3246⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),(R (R Z4641 u39 39) u103 103),(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨(R u29 Z1567 29),(R (R Z5405 u60 60) u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2525 49),(R (R (R Z5834 u39 39) u103 103) u120 120),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3505,(R Z7308 u24 24),Z3505,Z3505⟩⟩,⟨⟨(R Z932 u84 84),(R Z4812 u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1829,(R Z5536 u96 96),Z1829,Z1829⟩,⟨Z2746,Z6216,Z2746,Z2746⟩,⟨Z3765,Z7582,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4231 u79 79),Z7844,(R u1 Z40 1)⟩,⟨Z1197,(R Z5208 u79 79),Z1197,Z1197⟩,⟨(R (R (R Z2082 u72 72) u112 112) u120 120),(R Z5669 u60 60),(R (R (R Z2082 u72 72) u112 112) u120 120),(R (R (R Z2082 u72 72) u112 112) u120 120)⟩,⟨Z3031,Z6656,Z3031,Z3031⟩⟩,⟨⟨Z270,(R Z4503 u60 60),Z270,Z270⟩,⟨Z1424,(R Z5296 u79 79),Z1424,Z1424⟩,⟨(R u45 Z2332 45),Z5768,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3317,Z7087,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z546 76),Z4671,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5442,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2576 49),(R (R Z5864 u112 112) u120 120),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3585,(R Z7337 u24 24),Z3585,Z3585⟩⟩,⟨⟨Z991,(R (R Z4835 u60 60) u72 72),Z991,Z991⟩,⟨Z1856,(R (R (R Z5561 u39 39) u103 103) u112 112),Z1856,Z1856⟩,⟨(R Z2783 u120 120),(R Z6404 u24 24),(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z3826,(R Z7605 u108 108),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z88,(R Z4276 u84 84),Z88,Z88⟩,⟨(R u93 Z1292 93),(R Z5229 u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2184 u108 108),(R (R Z5698 u112 112) u120 120),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3050,(R Z6817 u64 64),Z3050,Z3050⟩⟩,⟨⟨(R Z323 u39 39),(R Z4550 u96 96),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1483 29),(R Z5312 u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2398 45),(R Z5799 u60 60),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3353,(R (R Z7117 u24 24) u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4771 u72 72) u79 79),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1751,(R (R Z5481 u39 39) u103 103),Z1751,Z1751⟩,⟨(R u113 Z2614 113),Z6012,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3641,Z7497,Z3641,Z3641⟩⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z4856 u60 60) u72 72) u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1920 u103 103),(R Z5587 u96 96),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6476 u24 24),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,⟨Z3880,(R Z7643 u24 24),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4364,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u122 Z1348 122),(R (R Z5255 u60 60) u79 79),(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨Z2235,(R (R (R Z5726 u39 39) u96 96) u103 103),Z2235,Z2235⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6856 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z455 u77 77),(R Z4604 u112 112),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1505 29),(R (R (R Z5374 u39 39) u84 84) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2507 113),(R (R (R Z5818 u39 39) u103 103) u112 112),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3427,Z7209,Z3427,Z3427⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R (R Z4791 u39 39) u72 72) u84 84) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1811,(R (R Z5499 u112 112) u120 120),Z1811,Z1811⟩,⟨Z2668,(R Z6124 u24 24),Z2668,Z2668⟩,⟨Z3716,Z7542,Z3716,Z3716⟩⟩,⟨⟨Z1127,(R Z4875 u72 72),Z1127,Z1127⟩,⟨Z1957,(R Z5621 u120 120),Z1957,Z1957⟩,⟨(R u122 Z2973 122),Z6539,(R u122 Z2973 122),(R u122 Z2973 122)⟩,⟨(R Z4014 u72 72),(R Z7680 u24 24),(R Z4014 u72 72),(R Z4014 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4024 u72 72),(R Z7711 u64 64),(R u1 Z5 1)⟩,⟨Z1136,(R (R (R (R Z4880 u39 39) u60 60) u72 72) u103 103),Z1136,Z1136⟩,⟨Z1965,(R (R Z5626 u39 39) u103 103),Z1965,Z1965⟩,⟨(R u122 Z2983 122),Z6548,(R u122 Z2983 122),(R u122 Z2983 122)⟩⟩,⟨⟨Z139,(R (R Z4390 u39 39) u103 103),Z139,Z139⟩,⟨Z1368,(R (R Z5261 u79 79) u96 96),Z1368,Z1368⟩,⟨(R Z2240 u108 108),(R (R (R Z5731 u39 39) u96 96) u103 103),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3181 u58 58) u64 64),(R Z6873 u64 64),(R (R Z3181 u58 58) u64 64),(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R Z4624 u39 39) u103 103),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u93 Z1533 93),(R Z5381 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2512 113),(R (R (R Z5823 u39 39) u103 103) u112 112),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3465,Z7221,Z3465,Z3465⟩⟩,⟨⟨Z900,(R (R Z4798 u72 72) u84 84),Z900,Z900⟩,⟨(R Z1817 u103 103),(R Z5504 u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2679 u84 84) u120 120),Z6156,(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩,⟨Z3732,(R Z7567 u24 24),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4204 u79 79),(R (R Z7781 u64 64) u108 108),(R u65 Z28 65)⟩,⟨Z1179,(R (R Z4901 u60 60) u72 72),Z1179,Z1179⟩,⟨Z2045,(R Z5650 u60 60),Z2045,Z2045⟩,⟨Z3011,Z6612,Z3011,Z3011⟩⟩,⟨⟨(R u1 Z195 1),Z4464,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1406,(R (R (R Z5285 u39 39) u79 79) u103 103),Z1406,Z1406⟩,⟨(R u109 Z2316 109),(R (R Z5750 u60 60) u96 96),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3259,(R Z7056 u24 24),Z3259,Z3259⟩⟩,⟨⟨(R u78 Z504 78),(R (R Z4647 u39 39) u103 103),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u93 Z1594 93),(R (R Z5415 u60 60) u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2549 113),(R (R Z5843 u112 112) u120 120),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3525,Z7324,Z3525,Z3525⟩⟩,⟨⟨Z959,(R (R Z4821 u72 72) u112 112),Z959,Z959⟩,⟨Z1834,(R Z5541 u96 96),Z1834,Z1834⟩,⟨Z2754,(R Z6248 u24 24),Z2754,Z2754⟩,⟨Z3793,(R Z7590 u108 108),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4239 u79 79) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R Z5215 u79 79),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨(R u109 Z2122 109),Z5679,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3037,Z6684,Z3037,Z3037⟩⟩,⟨⟨Z283,(R (R (R Z4521 u39 39) u96 96) u103 103),Z283,Z283⟩,⟨(R u76 Z1449 76),(R Z5301 u79 79),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2361 109),(R Z5787 u60 60),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3323,(R Z7100 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4688,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1712,(R Z5457 u96 96),Z1712,Z1712⟩,⟨(R u49 Z2587 49),(R Z5871 u120 120),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3614,(R Z7370 u108 108),Z3614,Z3614⟩⟩,⟨⟨Z999,(R Z4842 u72 72),Z999,Z999⟩,⟨(R Z1866 u108 108),(R Z5568 u120 120),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2789,Z6428,Z2789,Z2789⟩,⟨Z3857,(R Z7611 u64 64),Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4289 u84 84),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1328,(R Z5235 u79 79),Z1328,Z1328⟩,⟨Z2199,(R Z5705 u60 60),Z2199,Z2199⟩,⟨Z3083,(R (R Z6828 u24 24) u64 64),Z3083,Z3083⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R Z4572 u112 112),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1489 93),(R Z5342 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5806,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3375,Z7139,Z3375,Z3375⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R (R (R Z4776 u39 39) u72 72) u79 79) u103 103),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1761,(R (R Z5486 u39 39) u103 103),Z1761,Z1761⟩,⟨Z2640,(R Z6056 u24 24),Z2640,Z2640⟩,⟨Z3649,(R (R Z7505 u24 24) u108 108),Z3649,Z3649⟩⟩,⟨⟨Z1091,(R (R Z4863 u72 72) u112 112),Z1091,Z1091⟩,⟨Z1937,(R Z5595 u60 60),Z1937,Z1937⟩,⟨Z2846,Z6500,Z2846,Z2846⟩,⟨(R (R Z3982 u72 72) u79 79),(R Z7655 u24 24),(R (R Z3982 u72 72) u79 79),(R (R Z3982 u72 72) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4033 u72 72) u120 120),Z7733,(R u1 Z10 1)⟩,⟨Z1142,(R (R Z4885 u72 72) u120 120),Z1142,Z1142⟩,⟨Z1969,(R (R Z5630 u39 39) u103 103),Z1969,Z1969⟩,⟨(R u122 Z2987 122),(R Z6565 u64 64),(R u122 Z2987 122),(R u122 Z2987 122)⟩⟩,⟨⟨Z153,(R Z4410 u60 60),Z153,Z153⟩,⟨Z1376,(R (R Z5266 u79 79) u96 96),Z1376,Z1376⟩,⟨Z2253,(R Z5736 u96 96),Z2253,Z2253⟩,⟨Z3200,(R Z6971 u24 24),Z3200,Z3200⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),(R (R (R Z4631 u39 39) u103 103) u112 112),(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨Z1553,(R Z5388 u84 84),Z1553,Z1553⟩,⟨(R u113 Z2516 113),(R (R Z5827 u39 39) u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3493,(R Z7230 u24 24),Z3493,Z3493⟩⟩,⟨⟨Z906,(R Z4804 u72 72),Z906,Z906⟩,⟨Z1821,(R (R Z5513 u39 39) u103 103),Z1821,Z1821⟩,⟨(R u49 Z2694 49),(R Z6188 u24 24),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3756,(R (R Z7571 u24 24) u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4216 u79 79),(R (R Z7802 u64 64) u108 108),(R u65 Z32 65)⟩,⟨Z1183,(R (R (R (R Z5200 u39 39) u79 79) u84 84) u103 103),Z1183,Z1183⟩,⟨Z2049,(R Z5656 u96 96),Z2049,Z2049⟩,⟨(R Z3020 u60 60),(R Z6632 u108 108),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u65 Z232 65),Z4487,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1410,(R (R (R (R Z5289 u39 39) u60 60) u79 79) u103 103),Z1410,Z1410⟩,⟨(R u109 Z2322 109),(R Z5757 u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3291,(R Z7061 u108 108),Z3291,Z3291⟩⟩,⟨⟨Z529,(R Z4655 u112 112),Z529,Z529⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5426 u112 112),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u122 (R u113 Z2553 113) 122),(R Z5849 u120 120),(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩,⟨Z3536,Z7328,Z3536,Z3536⟩⟩,⟨⟨Z980,(R Z4826 u72 72),Z980,Z980⟩,⟨Z1838,Z5553,Z1838,Z1838⟩,⟨Z2770,Z6272,Z2770,Z2770⟩,⟨Z3800,Z7595,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4247 u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1254,(R (R Z5219 u60 60) u79 79),Z1254,Z1254⟩,⟨(R Z2157 u58 58),(R (R (R Z5683 u39 39) u103 103) u120 120),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3043,(R Z6712 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R Z296 u72 72),(R Z4527 u96 96),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1470 29),(R (R Z5305 u79 79) u112 112),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (R (R Z5791 u39 39) u103 103) u112 112),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3328,Z7105,Z3328,Z3328⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4704 u112 112),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1731,Z5464,Z1731,Z1731⟩,⟨(R u49 Z2591 49),(R Z5984 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3618,(R Z7489 u24 24),Z3618,Z3618⟩⟩,⟨⟨Z1009,(R Z4848 u72 72),Z1009,Z1009⟩,⟨(R Z1870 u108 108),Z5576,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2809,(R Z6448 u64 64),Z2809,Z2809⟩,⟨Z3873,(R Z7622 u64 64),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4302 u60 60) u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u122 Z1337 122),(R (R Z5243 u79 79) u120 120),(R u122 Z1337 122),(R u122 Z1337 122)⟩,⟨Z2211,(R (R Z5714 u60 60) u96 96),Z2211,Z2211⟩,⟨(R u122 Z3093 122),(R Z6841 u108 108),(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨Z366,(R (R Z4592 u39 39) u103 103),Z366,Z366⟩,⟨(R u93 Z1495 93),(R (R Z5358 u84 84) u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2490 49),(R (R Z5811 u60 60) u120 120),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3388,(R Z7145 u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4781 u60 60) u72 72) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1786 u39 39),(R Z5491 u60 60),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R Z2649 u60 60),Z6072,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3675,Z7514,Z3675,Z3675⟩⟩,⟨⟨(R Z1116 u24 24),(R Z4867 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1946,(R (R (R Z5600 u39 39) u96 96) u103 103),Z1946,Z1946⟩,⟨Z2893,Z6516,Z2893,Z2893⟩,⟨(R Z3992 u72 72),(R Z7661 u24 24),(R Z3992 u72 72),(R Z3992 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4039 u60 60) u72 72),(R Z7741 u108 108),(R u65 Z20 65)⟩,⟨Z1146,(R (R Z4891 u60 60) u72 72),Z1146,Z1146⟩,⟨Z1974,(R Z5639 u120 120),Z1974,Z1974⟩,⟨(R u122 Z2991 122),(R Z6576 u108 108),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z164,Z4422,Z164,Z164⟩,⟨Z1391,(R (R (R Z5277 u39 39) u79 79) u103 103),Z1391,Z1391⟩,⟨(R u45 Z2297 45),(R Z5741 u96 96),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3235 u64 64),(R Z7015 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z492 78),(R (R (R Z4636 u39 39) u103 103) u120 120),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u29 Z1557 29),(R (R (R (R Z5393 u39 39) u84 84) u103 103) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2521 113),(R (R (R Z5831 u39 39) u103 103) u112 112),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3500,(R Z7271 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z927,(R (R Z4809 u72 72) u120 120),Z927,Z927⟩,⟨Z1826,(R Z5533 u96 96),Z1826,Z1826⟩,⟨Z2731,Z6204,Z2731,Z2731⟩,⟨Z3762,Z7578,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4224 u39 39) u79 79) u103 103),(R Z7825 u108 108),(R u1 Z37 1)⟩,⟨Z1193,(R (R (R Z5205 u60 60) u79 79) u84 84),Z1193,Z1193⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z5661 u96 96),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z3028,(R (R Z6649 u64 64) u108 108),Z3028,Z3028⟩⟩,⟨⟨Z260,(R Z4495 u112 112),Z260,Z260⟩,⟨Z1414,(R (R Z5293 u79 79) u112 112),Z1414,Z1414⟩,⟨Z2329,(R (R (R Z5765 u39 39) u60 60) u103 103),Z2329,Z2329⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z7066,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4663 u60 60),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5437,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u122 (R u113 Z2557 113) 122),(R (R Z5857 u60 60) u120 120),(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,⟨Z3575,(R Z7334 u24 24),Z3575,Z3575⟩⟩,⟨⟨(R Z985 u84 84),(R Z4831 u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1850,Z5558,Z1850,Z1850⟩,⟨Z2780,(R Z6292 u64 64),Z2780,Z2780⟩,⟨Z3818,Z7600,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4252 u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1281 93),(R (R Z5224 u79 79) u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u122 Z2179 122),(R Z5690 u60 60),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨Z3047,Z6798,Z3047,Z3047⟩⟩,⟨⟨Z308,(R (R Z4543 u60 60) u96 96),Z308,Z308⟩,⟨(R u29 Z1475 29),(R (R Z5309 u79 79) u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2386 45),(R (R Z5795 u39 39) u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3341,(R (R Z7111 u24 24) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z605 76),(R (R (R Z4768 u72 72) u79 79) u84 84),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1736,(R Z5476 u112 112),Z1736,Z1736⟩,⟨(R u113 Z2605 113),Z6000,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3633,Z7493,Z3633,Z3633⟩⟩,⟨⟨(R u29 Z1050 29),(R (R Z4852 u72 72) u96 96),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1894 u39 39),(R Z5582 u120 120),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6464 u24 24),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,⟨Z3877,(R (R Z7636 u24 24) u108 108),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4338 u39 39) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1344,(R Z5249 u79 79),Z1344,Z1344⟩,⟨Z2232,(R (R Z5722 u60 60) u96 96),Z2232,Z2232⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6849 u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u1 Z408 1),Z4599,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1501 29),(R (R (R Z5368 u84 84) u96 96) u112 112),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2497 49),(R Z5815 u60 60),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3415,(R Z7176 u24 24),Z3415,Z3415⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4787 u72 72) u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1791 u39 39),(R Z5495 u120 120),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2653 u60 60),Z6088,(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3710,(R Z7539 u108 108),Z3710,Z3710⟩⟩,⟨⟨(R Z1121 u24 24),(R (R Z4872 u72 72) u120 120),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1951,(R (R Z5617 u39 39) u103 103),Z1951,Z1951⟩,⟨(R u113 Z2933 113),Z6535,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨(R (R Z4006 u72 72) u96 96),(R (R Z7667 u24 24) u108 108),(R (R Z4006 u72 72) u96 96),(R (R Z4006 u72 72) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4196 u79 79),(R Z7748 u108 108),(R u65 Z24 65)⟩,⟨(R Z1169 u24 24),(R (R Z4897 u72 72) u112 112),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2041,(R Z5645 u112 112),Z2041,Z2041⟩,⟨(R u122 Z2996 122),Z6596,(R u122 Z2996 122),(R u122 Z2996 122)⟩⟩,⟨⟨(R u76 Z176 76),Z4444,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1400,(R (R Z5281 u79 79) u120 120),Z1400,Z1400⟩,⟨(R u45 Z2312 45),(R (R Z5746 u96 96) u112 112),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3254,Z7040,Z3254,Z3254⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4642 u39 39) u103 103),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1568 29),(R (R (R Z5409 u60 60) u84 84) u112 112),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2526 49),(R (R (R Z5835 u39 39) u60 60) u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3506,Z7312,Z3506,Z3506⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4815 u72 72) u96 96),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1830,(R (R Z5537 u96 96) u112 112),Z1830,Z1830⟩,⟨Z2747,Z6220,Z2747,Z2747⟩,⟨Z3767,Z7584,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4232 u79 79),(R Z7848 u64 64),(R u1 Z42 1)⟩,⟨Z1198,(R Z5209 u79 79),Z1198,Z1198⟩,⟨(R u45 Z2084 45),Z5673,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3032,Z6660,Z3032,Z3032⟩⟩,⟨⟨(R Z271 u14 14),Z4505,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R (R Z1437 u12 12) u60 60),(R Z5297 u79 79),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u45 Z2334 45),(R Z5776 u60 60),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3318,(R Z7095 u24 24),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z547 76),(R Z4675 u112 112),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5447,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2577 49),(R (R Z5865 u112 112) u120 120),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3586,(R Z7338 u24 24),Z3586,Z3586⟩⟩,⟨⟨Z992,(R Z4836 u72 72),Z992,Z992⟩,⟨Z1857,(R (R (R Z5562 u39 39) u103 103) u120 120),Z1857,Z1857⟩,⟨(R Z2784 u120 120),Z6408,(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z3827,Z7606,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4277 u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1293 93),(R (R Z5230 u79 79) u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2189,(R (R Z5699 u60 60) u112 112),Z2189,Z2189⟩,⟨Z3051,(R Z6818 u24 24),Z3051,Z3051⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4551 u96 96),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u93 Z1484 93),(R (R Z5322 u84 84) u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2420 109),Z5800,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3355,Z7119,Z3355,Z3355⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R Z4772 u72 72) u79 79),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1752,(R (R Z5482 u39 39) u103 103),Z1752,Z1752⟩,⟨(R u113 Z2615 113),Z6016,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3642,(R Z7500 u64 64),Z3642,Z3642⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4857 u72 72) u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1924,Z5589,Z1924,Z1924⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6480 u24 24),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,⟨Z3881,(R (R Z7651 u24 24) u64 64),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4370,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u122 Z1349 122),(R Z5256 u79 79),(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨(R Z2236 u108 108),(R (R (R (R Z5727 u39 39) u96 96) u103 103) u112 112),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6857,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z459,(R Z4606 u120 120),Z459,Z459⟩,⟨(R u29 Z1507 29),(R Z5375 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2508 113),(R (R (R Z5819 u39 39) u103 103) u120 120),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3430,(R Z7215 u24 24),Z3430,Z3430⟩⟩,⟨⟨Z883,(R (R (R Z4794 u72 72) u84 84) u112 112),Z883,Z883⟩,⟨(R Z1812 u103 103),(R (R Z5500 u60 60) u112 112),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2675 u120 120),Z6132,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3725,Z7544,Z3725,Z3725⟩⟩,⟨⟨Z1132,(R (R (R Z4876 u39 39) u72 72) u103 103),Z1132,Z1132⟩,⟨Z1961,(R Z5622 u60 60),Z1961,Z1961⟩,⟨(R u122 Z2975 122),Z6540,(R u122 Z2975 122),(R u122 Z2975 122)⟩,⟨(R Z4016 u72 72),(R (R Z7681 u24 24) u64 64),(R Z4016 u72 72),(R Z4016 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4028 u72 72),(R (R Z7717 u64 64) u108 108),(R u1 Z7 1)⟩,⟨Z1137,(R (R (R Z4881 u39 39) u72 72) u103 103),Z1137,Z1137⟩,⟨Z1966,(R (R (R Z5627 u39 39) u103 103) u112 112),Z1966,Z1966⟩,⟨(R u122 Z2984 122),Z6552,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z141,(R Z4402 u112 112),Z141,Z141⟩,⟨Z1369,(R (R (R Z5263 u79 79) u96 96) u112 112),Z1369,Z1369⟩,⟨Z2241,(R Z5732 u96 96),Z2241,Z2241⟩,⟨(R Z3182 u64 64),Z6876,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R (R Z4627 u39 39) u103 103),(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R (R (R Z5382 u39 39) u84 84) u103 103),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2513 113),(R (R (R Z5824 u39 39) u103 103) u120 120),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3467,Z7223,Z3467,Z3467⟩⟩,⟨⟨Z901,(R Z4800 u72 72),Z901,Z901⟩,⟨Z1818,(R Z5505 u120 120),Z1818,Z1818⟩,⟨(R (R Z2680 u84 84) u120 120),(R Z6168 u64 64),(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩,⟨Z3733,(R Z7568 u24 24),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4208 u79 79),Z7789,(R u65 Z29 65)⟩,⟨Z1180,(R (R Z4902 u60 60) u72 72),Z1180,Z1180⟩,⟨Z2046,Z5652,Z2046,Z2046⟩,⟨Z3012,Z6616,Z3012,Z3012⟩⟩,⟨⟨(R u1 Z206 1),Z4466,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1407,(R (R (R Z5286 u39 39) u79 79) u103 103),Z1407,Z1407⟩,⟨(R u109 Z2318 109),(R Z5752 u96 96),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3260,Z7058,Z3260,Z3260⟩⟩,⟨⟨Z512,(R (R Z4648 u39 39) u103 103),Z512,Z512⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R Z5416 u60 60) u84 84),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u122 (R u113 Z2550 113) 122),(R Z5846 u112 112),(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩,⟨Z3528,(R Z7325 u108 108),Z3528,Z3528⟩⟩,⟨⟨Z960,(R (R Z4822 u72 72) u120 120),Z960,Z960⟩,⟨Z1835,(R (R Z5543 u39 39) u103 103),Z1835,Z1835⟩,⟨Z2757,Z6252,Z2757,Z2757⟩,⟨Z3794,Z7591,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4240 u79 79) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1251 u72 72) u96 96) u120 120),(R Z5216 u79 79),(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R (R Z1251 u72 72) u96 96) u120 120)⟩,⟨Z2133,(R (R Z5680 u39 39) u103 103),Z2133,Z2133⟩,⟨Z3038,(R Z6688 u64 64),Z3038,Z3038⟩⟩,⟨⟨(R u78 Z290 78),(R (R (R Z4522 u39 39) u96 96) u103 103),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u76 Z1455 76),(R Z5302 u79 79),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5788,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3324,Z7101,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4694 u112 112) u120 120),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1723,(R Z5458 u96 96),Z1723,Z1723⟩,⟨(R u49 Z2588 49),Z5956,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3615,(R Z7376 u64 64),Z3615,Z3615⟩⟩,⟨⟨Z1003,(R (R Z4844 u72 72) u112 112),Z1003,Z1003⟩,⟨Z1867,Z5571,Z1867,Z1867⟩,⟨Z2792,Z6432,Z2792,Z2792⟩,⟨Z3861,(R Z7612 u108 108),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4292 u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1329 u58 58),(R Z5238 u79 79),(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨Z2205,Z5707,Z2205,Z2205⟩,⟨Z3087,(R Z6838 u64 64),Z3087,Z3087⟩⟩,⟨⟨Z354,Z4584,Z354,Z354⟩,⟨(R u93 Z1490 93),(R (R Z5347 u84 84) u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5807 u112 112) u120 120),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3382,Z7140,Z3382,Z3382⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4777 u72 72) u79 79),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1762,Z5488,Z1762,Z1762⟩,⟨Z2641,Z6060,Z2641,Z2641⟩,⟨Z3651,(R Z7506 u24 24),Z3651,Z3651⟩⟩,⟨⟨Z1095,(R (R Z4864 u72 72) u120 120),Z1095,Z1095⟩,⟨Z1940,Z5596,Z1940,Z1940⟩,⟨Z2852,Z6504,Z2852,Z2852⟩,⟨(R (R Z3983 u72 72) u79 79),(R Z7656 u24 24),(R (R Z3983 u72 72) u79 79),(R (R Z3983 u72 72) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4034 u72 72) u120 120),(R Z7734 u108 108),(R u1 Z11 1)⟩,⟨Z1143,(R (R Z4886 u60 60) u72 72),Z1143,Z1143⟩,⟨Z1971,(R (R Z5631 u39 39) u103 103),Z1971,Z1971⟩,⟨(R u122 Z2988 122),(R Z6567 u64 64),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z160,Z4416,Z160,Z160⟩,⟨Z1380,(R (R Z5267 u79 79) u96 96),Z1380,Z1380⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z5737 u96 96),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3208,(R Z6974 u24 24),Z3208,Z3208⟩⟩,⟨⟨(R u76 Z488 76),(R (R (R Z4632 u39 39) u103 103) u112 112),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1554 29),(R Z5389 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2517 113),(R (R (R (R Z5828 u39 39) u103 103) u112 112) u120 120),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3495,(R Z7232 u24 24),Z3495,Z3495⟩⟩,⟨⟨Z907,(R (R (R Z4805 u39 39) u72 72) u103 103),Z907,Z907⟩,⟨Z1822,Z5515,Z1822,Z1822⟩,⟨(R u113 Z2708 113),Z6192,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3758,(R Z7572 u24 24),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4218 u79 79),(R Z7807 u64 64),(R u65 Z34 65)⟩,⟨Z1184,(R (R Z5201 u79 79) u84 84),Z1184,Z1184⟩,⟨Z2050,(R (R Z5658 u96 96) u112 112),Z2050,Z2050⟩,⟨(R Z3021 u60 60),(R Z6636 u108 108),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u65 Z233 65),Z4488,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1411,(R (R (R Z5290 u39 39) u79 79) u103 103),Z1411,Z1411⟩,⟨(R u109 Z2323 109),(R (R Z5762 u39 39) u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3311 u112 112) u120 120),Z7062,(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨Z530,(R Z4656 u112 112),Z530,Z530⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5431,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2554 113),(R Z5850 u60 60),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3540,Z7330,Z3540,Z3540⟩⟩,⟨⟨Z981,(R (R Z4827 u72 72) u96 96),Z981,Z981⟩,⟨Z1845,(R Z5554 u112 112),Z1845,Z1845⟩,⟨Z2777,Z6276,Z2777,Z2777⟩,⟨Z3811,Z7597,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4248 u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1255 29),(R Z5220 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2158,(R (R (R Z5684 u39 39) u60 60) u103 103),Z2158,Z2158⟩,⟨Z3044,(R Z6719 u24 24),Z3044,Z3044⟩⟩,⟨⟨Z300,(R (R Z4536 u96 96) u112 112),Z300,Z300⟩,⟨(R u29 Z1471 29),(R (R Z5306 u79 79) u112 112),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2382,(R (R (R Z5792 u39 39) u103 103) u120 120),Z2382,Z2382⟩,⟨Z3331,(R Z7107 u24 24),Z3331,Z3331⟩⟩,⟨⟨(R u76 Z599 76),(R Z4706 u112 112),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1732,(R (R Z5465 u39 39) u103 103),Z1732,Z1732⟩,⟨(R u113 Z2602 113),Z5988,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3619,Z7490,Z3619,Z3619⟩⟩,⟨⟨(R Z1010 u24 24),(R (R Z4849 u72 72) u96 96),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1871,(R (R Z5577 u112 112) u120 120),Z1871,Z1871⟩,⟨(R Z2810 u39 39),(R Z6452 u24 24),(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3874,Z7625,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4308 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1341,(R (R Z5244 u60 60) u79 79),Z1341,Z1341⟩,⟨Z2229,(R (R (R Z5717 u39 39) u96 96) u103 103),Z2229,Z2229⟩,⟨Z3096,Z6842,Z3096,Z3096⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4594,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1497 93),(R (R Z5359 u84 84) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2492 49),(R Z5812 u120 120),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3395,(R Z7151 u64 64),Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4782 u72 72) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1787 u39 39),Z5492,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2650 u60 60),(R Z6076 u108 108),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3679,(R Z7521 u64 64),Z3679,Z3679⟩⟩,⟨⟨(R Z1117 u24 24),(R (R (R Z4868 u39 39) u72 72) u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1947,(R (R Z5603 u96 96) u112 112),Z1947,Z1947⟩,⟨(R u122 (R u113 Z2921 113) 122),Z6520,(R u122 (R u113 Z2921 113) 122),(R u122 (R u113 Z2921 113) 122)⟩,⟨(R Z3993 u72 72),(R Z7662 u24 24),(R Z3993 u72 72),(R Z3993 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4044 u72 72),Z7742,(R u65 Z21 65)⟩,⟨Z1147,(R (R (R Z4894 u72 72) u112 112) u120 120),Z1147,Z1147⟩,⟨Z1975,Z5641,Z1975,Z1975⟩,⟨(R u122 Z2993 122),Z6580,(R u122 Z2993 122),(R u122 Z2993 122)⟩⟩,⟨⟨(R Z165 u12 12),Z4432,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1394,(R Z5278 u79 79),Z1394,Z1394⟩,⟨(R u45 Z2299 45),(R Z5742 u96 96),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3242,(R (R Z7021 u64 64) u108 108),Z3242,Z3242⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),(R (R (R Z4639 u39 39) u60 60) u103 103),(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨(R u29 Z1565 29),(R (R (R (R Z5394 u39 39) u60 60) u84 84) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2522,(R (R (R (R Z5832 u39 39) u60 60) u103 103) u120 120),Z2522,Z2522⟩,⟨Z3501,Z7285,Z3501,Z3501⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4810 u60 60) u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1827,(R (R (R Z5534 u39 39) u96 96) u103 103),Z1827,Z1827⟩,⟨Z2734,(R Z6208 u108 108),Z2734,Z2734⟩,⟨Z3763,Z7579,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4227 u79 79),(R (R Z7826 u64 64) u108 108),(R u1 Z38 1)⟩,⟨Z1195,(R (R Z5206 u79 79) u84 84),Z1195,Z1195⟩,⟨(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120),(R (R Z5664 u39 39) u103 103),(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120)⟩,⟨Z3029,(R (R Z6651 u64 64) u108 108),Z3029,Z3029⟩⟩,⟨⟨Z263,(R Z4496 u112 112),Z263,Z263⟩,⟨Z1415,(R (R Z5294 u79 79) u120 120),Z1415,Z1415⟩,⟨(R u45 Z2330 45),(R (R Z5766 u39 39) u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),(R Z7083 u24 24),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u76 Z541 76),Z4668,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5438 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2558 113),(R Z5859 u120 120),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3581,(R Z7335 u24 24),Z3581,Z3581⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4833 u72 72) u112 112),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1851,(R (R Z5559 u39 39) u103 103),Z1851,Z1851⟩,⟨(R Z2781 u120 120),Z6372,(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3823,Z7601,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4266 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1286 93),(R Z5226 u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2180,Z5691,Z2180,Z2180⟩,⟨Z3048,(R Z6805 u64 64),Z3048,Z3048⟩⟩,⟨⟨Z314,(R Z4545 u96 96),Z314,Z314⟩,⟨(R u29 Z1476 29),(R (R Z5310 u60 60) u79 79),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2394 45),(R Z5797 u112 112),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3351,(R Z7112 u24 24),Z3351,Z3351⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z4769 u72 72) u79 79),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1749,(R Z5477 u120 120),Z1749,Z1749⟩,⟨(R u113 Z2612 113),(R Z6004 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3635,(R Z7494 u108 108),Z3635,Z3635⟩⟩,⟨⟨(R u29 Z1051 29),(R (R (R Z4854 u72 72) u96 96) u112 112),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u109 Z1905 109),(R Z5583 u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2835 u120 120),(R (R Z6468 u24 24) u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩,⟨Z3878,(R Z7637 u24 24),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4347,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u122 Z1346 122),(R (R Z5253 u79 79) u112 112),(R u122 Z1346 122),(R u122 Z1346 122)⟩,⟨Z2233,(R Z5723 u96 96),Z2233,Z2233⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6850,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4602 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1502 29),(R (R (R Z5370 u60 60) u84 84) u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2505 49),Z5816,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3417,Z7202,Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4789 u72 72) u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1799,(R Z5496 u60 60),Z1799,Z1799⟩,⟨(R Z2654 u60 60),(R Z6100 u64 64),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3712,Z7540,Z3712,Z3712⟩⟩,⟨⟨Z1122,(R (R Z4873 u60 60) u72 72),Z1122,Z1122⟩,⟨Z1953,Z5618,Z1953,Z1953⟩,⟨(R u113 Z2934 113),Z6536,(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨(R (R Z4007 u72 72) u96 96),(R (R (R Z7672 u24 24) u64 64) u108 108),(R (R Z4007 u72 72) u96 96),(R (R Z4007 u72 72) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4198 u79 79),(R (R Z7753 u64 64) u108 108),(R u65 Z25 65)⟩,⟨Z1175,(R (R (R Z4898 u60 60) u72 72) u120 120),Z1175,Z1175⟩,⟨Z2042,(R Z5646 u112 112),Z2042,Z2042⟩,⟨(R u122 Z2997 122),(R Z6600 u64 64),(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R u76 Z182 76),Z4448,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1401,(R (R Z5282 u60 60) u79 79),Z1401,Z1401⟩,⟨(R u109 Z2313 109),(R (R (R Z5747 u60 60) u96 96) u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3255,Z7044,Z3255,Z3255⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4643 u39 39) u103 103),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1569 29),(R (R Z5410 u84 84) u112 112),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2528 49),(R (R (R Z5836 u39 39) u60 60) u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3512,(R Z7320 u24 24),Z3512,Z3512⟩⟩,⟨⟨Z934,(R Z4817 u72 72),Z934,Z934⟩,⟨Z1831,(R (R Z5538 u96 96) u120 120),Z1831,Z1831⟩,⟨Z2748,Z6228,Z2748,Z2748⟩,⟨Z3773,(R Z7587 u64 64),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4234 u79 79) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1199,(R Z5210 u79 79),Z1199,Z1199⟩,⟨(R u109 Z2110 109),(R Z5675 u112 112),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3033,Z6668,Z3033,Z3033⟩⟩,⟨⟨(R Z272 u14 14),Z4508,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R (R Z1438 u12 12) u60 60),(R (R Z5298 u79 79) u112 112),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u45 Z2335 45),(R (R Z5779 u112 112) u120 120),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3319,Z7097,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z548 76),(R Z4676 u112 112),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5449 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2578 49),(R (R Z5867 u60 60) u112 112),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3589,(R Z7339 u24 24),Z3589,Z3589⟩⟩,⟨⟨Z993,(R Z4837 u72 72),Z993,Z993⟩,⟨Z1860,(R (R (R Z5563 u39 39) u60 60) u103 103),Z1860,Z1860⟩,⟨Z2785,Z6412,Z2785,Z2785⟩,⟨Z3829,Z7607,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4280 u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1304,(R (R Z5231 u79 79) u120 120),Z1304,Z1304⟩,⟨Z2193,(R Z5700 u112 112),Z2193,Z2193⟩,⟨(R u122 Z3079 122),(R Z6821 u24 24),(R u122 Z3079 122),(R u122 Z3079 122)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R Z4552 u96 96),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1485 93),(R (R Z5324 u60 60) u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),Z5801,(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,⟨Z3357,Z7128,Z3357,Z3357⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R (R (R Z4773 u72 72) u79 79) u96 96),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1756,(R (R (R Z5483 u39 39) u103 103) u112 112),Z1756,Z1756⟩,⟨(R u113 Z2616 113),Z6024,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3644,(R Z7501 u24 24),Z3644,Z3644⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4858 u72 72) u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1927,(R (R Z5590 u39 39) u103 103),Z1927,Z1927⟩,⟨(R Z2839 u103 103),(R Z6488 u24 24),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3882,(R Z7652 u24 24),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4377 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u122 Z1353 122),(R Z5257 u79 79),(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R Z2237 u108 108),(R (R (R (R Z5728 u39 39) u96 96) u103 103) u120 120),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3158,(R Z6862 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z469,(R Z4608 u120 120),Z469,Z469⟩,⟨(R u29 Z1509 29),(R Z5376 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2509 113),(R (R (R Z5820 u39 39) u60 60) u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3460,Z7217,Z3460,Z3460⟩⟩,⟨⟨Z894,(R (R (R Z4795 u72 72) u84 84) u120 120),Z894,Z894⟩,⟨(R Z1813 u103 103),(R Z5501 u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2676 u84 84) u120 120),Z6136,(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩,⟨Z3726,(R Z7545 u64 64),Z3726,Z3726⟩⟩,⟨⟨Z1133,(R (R (R Z4877 u39 39) u72 72) u103 103),Z1133,Z1133⟩,⟨Z1962,Z5623,Z1962,Z1962⟩,⟨(R u122 Z2976 122),(R Z6541 u108 108),(R u122 Z2976 122),(R u122 Z2976 122)⟩,⟨(R (R (R Z4019 u39 39) u72 72) u103 103),(R (R Z7684 u24 24) u64 64),(R (R (R Z4019 u39 39) u72 72) u103 103),(R (R (R Z4019 u39 39) u72 72) u103 103)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29070 ok29070)
