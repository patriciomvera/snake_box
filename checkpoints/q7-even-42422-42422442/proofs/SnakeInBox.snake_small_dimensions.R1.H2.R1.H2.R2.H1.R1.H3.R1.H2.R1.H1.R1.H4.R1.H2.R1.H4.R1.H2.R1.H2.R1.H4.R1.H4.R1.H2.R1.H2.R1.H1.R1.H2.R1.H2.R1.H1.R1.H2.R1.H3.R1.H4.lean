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
private def s16633 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 123157516910646) (lf 155653) (lf 155653)) (node (lf 12416491657) (lf 9003074054247129382960) (lf 12416491657) (lf 12416491657)) (lf 100344237589254090412032012) (lf 141304157438144)) (node (node (lf 9597722763) (lf 7305649318299359805448) (lf 9597722763) (lf 9597722763)) (lf 11879702701) (lf 712789) (lf 3473755)) (node (node (lf 117108257235091) (lf 7674728317161321299980) (lf 117108257235091) (lf 117108257235091)) (lf 864792845495992472) (lf 1990887) (lf 639043)) (node (node (lf 1269899) (lf 7231916400593078714404) (lf 1269899) (lf 1269899)) (lf 97926681115943859833552900) (lf 61030076637231) (lf 1008911876090232862))) (node (node (node (lf 4630618117) (lf 9298167925027583557696) (lf 4630618117) (lf 4630618117)) (node (lf 15772000427) (lf 9076843020541638803512) (lf 15772000427) (lf 15772000427)) (lf 61028197556295) (lf 3277079)) (node (node (lf 918820095354028164) (lf 7231952413996934955016) (lf 918820095354028164) (lf 918820095354028164)) (lf 93091568025198314593337380) (lf 1810635) (lf 3252619)) (node (node (lf 1237015) (lf 7305703364793423233038) (lf 1237015) (lf 1237015)) (lf 8389107757) (lf 16443580645) (lf 6715425574329711493144)) (node (node (lf 6509813789) (lf 8781587017975575740452) (lf 6509813789) (lf 6509813789)) (lf 963880284776317062) (lf 8389566517) (lf 95669054717996))) (node (node (node (lf 2617319431) (lf 936838887815544859) (lf 2617319431) (lf 2617319431)) (node (lf 130304007577741) (lf 9003074065242245660740) (lf 130304007577741) (lf 130304007577741)) (lf 14295916691) (lf 3424565)) (node (node (lf 3288457229) (lf 8707754990291166740488) (lf 3288457229) (lf 3288457229)) (lf 34638307581975) (lf 15101304989) (lf 954846689523949592)) (node (node (lf 963853893275631750) (lf 9003056021156922195982) (lf 963853893275631750) (lf 963853893275631750)) (lf 4228243487) (lf 6912794663) (lf 95667980976156)) (node (node (lf 1400995) (lf 8707800042780114944038) (lf 1400995) (lf 1400995)) (lf 7047028805) (lf 16577650871) (lf 7822230230848925761582))) (node (node (node (lf 7305658333200028598407) (lf 6789041405042750504968) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403519221927) (lf 1153052360450097232) (lf 131403519221927) (lf 131403519221927)) (lf 5839151127) (lf 3162439)) (node (node (lf 5436219401) (lf 6789041407241773760524) (lf 5436219401) (lf 5436219401)) (lf 35737953558581) (lf 141302345490641) (lf 11543273516)) (node (node (lf 204809) (lf 7674674279463350894614) (lf 204809) (lf 204809)) (lf 1153027620231119024) (lf 7449976939) (lf 11543085086)) (node (node (lf 10847144912192639614982) (lf 8781532981377116962864) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 1044949476249747652) (lf 1153060609204256988) (lf 105565196386356)))) (node (node (node (node (lf 1204357) (lf 9298059838636526469184) (lf 1204357) (lf 1204357)) (node (lf 15637881009) (lf 1153055656837546032) (lf 15637881009) (lf 15637881009)) (lf 130305886871693) (lf 3219847)) (node (node (lf 13624270987) (lf 7674593206973476683784) (lf 13624270987) (lf 13624270987)) (lf 105564995961004) (lf 712729) (lf 3162467)) (node (node (lf 86321931657349) (lf 8707800028486463782924) (lf 86321931657349) (lf 86321931657349)) (lf 1548459) (lf 1990819) (lf 14362001475)) (node (node (lf 6241361941) (lf 8707655926492527198244) (lf 6241361941) (lf 6241361941)) (lf 7822338331541218279556) (lf 131407344877742) (lf 954875276826345502))) (node (node (node (lf 9463472261) (lf 116561923440716) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 7674737355146901635140) (lf 1417261) (lf 1417261)) (lf 100948774286038799349235726) (lf 3227941)) (node (node (lf 1171471) (lf 9002839845076273135624) (lf 1171471) (lf 1171471)) (lf 134702591025301) (lf 1728715) (lf 3219847)) (node (node (lf 47832446984211) (lf 9002803819577788989454) (lf 47832446984211) (lf 47832446984211)) (lf 16980123837) (lf 15906676933) (lf 100065759117336)) (node (node (lf 794655) (lf 9076861023945032040484) (lf 794655) (lf 794655)) (lf 1646665) (lf 134705544077493) (lf 9297969755648862617644))) (node (node (node (lf 2617434119) (lf 1108015258624950299) (lf 2617434119) (lf 2617434119)) (node (lf 8707709976289488486564) (lf 8781587036667273412678) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7852433477) (lf 3359035)) (node (node (lf 5435940873) (lf 8560226073697495678984) (lf 5435940873) (lf 5435940873)) (lf 101717107859607) (lf 16980353229) (lf 1134990677303123992)) (node (node (lf 1677910037) (lf 1153003977911222292) (lf 1677910037) (lf 1677910037)) (lf 12819292335) (lf 15638257831) (lf 7822284264148849655836)) (node (node (lf 10773348927599370608674) (lf 1153035864956862502) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 5436416009) (lf 7986913337) (lf 9298023799943902789678))) (node (node (node (lf 10268778631) (lf 8707502788712033533960) (lf 10268778631) (lf 10268778631)) (node (lf 131403384938639) (lf 1153055660595642472) (lf 131403384938639) (lf 131403384938639)) (lf 7986667543) (lf 3342663)) (node (node (lf 10134659219) (lf 8707538819708075819020) (lf 10134659219) (lf 10134659219)) (lf 4362543157) (lf 1153045214564942032) (lf 918839882200670272)) (node (node (lf 101715094462613) (lf 1153030366324899862) (lf 101715094462613) (lf 101715094462613)) (lf 614467) (lf 1071986469458493610) (lf 918833285130780702)) (node (node (lf 12416508069) (lf 7674737344151785357360) (lf 12416508069) (lf 12416508069)) (lf 1044949476249731208) (lf 17249001711) (lf 8265096207105371308084)))) (node (node (node (node (lf 7158066364012550996100) (lf 1008911876090347584) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044936280432230564) (lf 7674737348549831868472) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 130306960629957) (lf 3211529)) (node (node (lf 5167620109) (lf 7305703361494888349704) (lf 5167620109) (lf 5167620109)) (lf 12148170899) (lf 794697) (lf 3211625)) (node (node (lf 99516339626117) (lf 1153055654421626892) (lf 99516339626117) (lf 99516339626117)) (lf 1400987) (lf 7047258181) (lf 16912449603)) (node (node (lf 990878240020267148) (lf 1153018272636338212) (lf 990878240020267148) (lf 990878240020267148)) (lf 1630279) (lf 16443662547) (lf 1008922871206674462))) (node (node (node (lf 10000375941) (lf 123159530176596) (lf 10000375941) (lf 10000375941)) (node (lf 33538393350181) (lf 9002902928456405270596) (lf 33538393350181) (lf 33538393350181)) (lf 12396644407632502292552) (lf 3162407)) (node (node (lf 95667109314694) (lf 8560172030501967134728) (lf 95667109314694) (lf 95667109314694)) (lf 9002857885867424759956) (lf 6241820749) (lf 3441021)) (node (node (lf 84023517546404981246148614) (lf 9002893891570336563214) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 12684992669) (lf 15369543845) (lf 774704900767727644)) (node (node (lf 794653) (lf 1153018272770555942) (lf 794653) (lf 794653)) (lf 5436416071) (lf 1103514964915290292) (lf 105564659515436))) (node (node (node (lf 10134560903) (lf 6493884492663606050824) (lf 10134560903) (lf 10134560903)) (node (lf 1433647) (lf 9003074066341757288518) (lf 1433647) (lf 1433647)) (lf 134705007206597) (lf 3375425)) (node (node (lf 106505) (lf 9076734907762302648328) (lf 106505) (lf 106505)) (lf 135801968320663) (lf 6376054815) (lf 10469531676)) (node (node (lf 31337759301641) (lf 9076897043945958047764) (lf 31337759301641) (lf 31337759301641)) (lf 4362543153) (lf 16577781959) (lf 112160655638556)) (node (node (lf 12148121765) (lf 7305739412282139934768) (lf 12148121765) (lf 12148121765)) (lf 110514274869385) (lf 958521) (lf 123156980039726))) (node (node (node (lf 110511187370117) (lf 6789068426640514777096) (lf 110511187370117) (lf 110511187370117)) (node (lf 8781442908838841073806) (lf 1153056760375722092) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 135804116164759) (lf 3408207)) (node (node (lf 7748434236364146507923) (lf 7674584201973245181964) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101717107974297) (lf 876645) (lf 13087801408)) (node (node (lf 101165338640532) (lf 9076861016248450646038) (lf 101165338640532) (lf 101165338640532)) (lf 1663171) (lf 139104127639725) (lf 12080021534)) (node (node (lf 11879637129) (lf 9076689893756261417008) (lf 11879637129) (lf 11879637129)) (lf 15772246155) (lf 140753999085790) (lf 9298167918430513791028)))) (node (node (node (node (lf 2483101701) (lf 116561118134336) (lf 2483101701) (lf 2483101701)) (node (lf 1044936280432214152) (lf 9002947957855609290808) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 8707800064226900869260) (lf 3457291)) (node (node (lf 95118293049477) (lf 8781442887394336833544) (lf 95118293049477) (lf 95118293049477)) (lf 31339638579237) (lf 761883) (lf 3244397)) (node (node (lf 7822230220957885309074) (lf 7231871352502177021966) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 4362575917) (lf 7852564549) (lf 83568118448152)) (node (node (lf 2080563215) (lf 7674737337554715590692) (lf 2080563215) (lf 2080563215)) (lf 98531217821732469624815622) (lf 2007157) (lf 15033171998))) (node (node (node (lf 13221666949) (lf 138553498501216) (lf 13221666949) (lf 13221666949)) (node (lf 59926403915789) (lf 8781587035567761784900) (lf 59926403915789) (lf 59926403915789)) (lf 15034097864) (lf 3326247)) (node (node (lf 11678113926) (lf 9076680864566774104072) (lf 11678113926) (lf 11678113926)) (lf 34638441930791) (lf 8389369885) (lf 83567380250648)) (node (node (lf 100615582834823) (lf 8781587005880947834894) (lf 100615582834823) (lf 100615582834823)) (lf 4362592311) (lf 7449927751) (lf 954848888546902044)) (node (node (lf 303139) (lf 7674728331454972461094) (lf 303139) (lf 303139)) (lf 57729259986953) (lf 7986667575) (lf 116559775957036))) (node (node (node (lf 13355835527) (lf 9002641686692668473352) (lf 13355835527) (lf 13355835527)) (node (lf 61026049777679) (lf 9003056057440805912656) (lf 61026049777679) (lf 61026049777679)) (lf 1098999269653364884) (lf 3195205)) (node (node (lf 663565) (lf 9003074032256896827400) (lf 663565) (lf 663565)) (lf 9076626847213796245654) (lf 1827031) (lf 116553870237726)) (node (node (lf 204821) (lf 1153011674626949142) (lf 204821) (lf 204821)) (lf 869299194305118384) (lf 1621353597059760200) (lf 138548935098396)) (node (node (lf 1368103) (lf 7305793455477668479024) (lf 1368103) (lf 1368103)) (lf 128107132035269) (lf 14020088513050675347516) (lf 7527136372163099492404))) (node (node (node (lf 1138699) (lf 8781325793804024987656) (lf 1138699) (lf 1138699)) (lf 1450033) (lf 999917328870719638) (lf 3211609)) (node (node (lf 83418980840614172431630340) (lf 7231952416195958210572) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 12953526453) (lf 1892581) (lf 112155421147203)) (node (node (lf 237595) (lf 1153056754604359702) (lf 237595) (lf 237595)) (lf 97926681115943860034904130) (lf 1067481769849749676) (lf 12214255646)) (node (node (lf 15637733513) (lf 9002947953457562779696) (lf 15637733513) (lf 15637733513)) (lf 44535388872717) (lf 17249050849) (lf 9298023804341949300790))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7896107289032050409536) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637880997) (lf 9076861030542101807152) (lf 15637880997) (lf 15637880997)) (lf 100344827939109294114947084) (lf 3162371)) (node (node (lf 11476770955) (lf 7674584199774221926408) (lf 11476770955) (lf 11476770955)) (lf 106114751783085) (lf 6510272585) (lf 3490139)) (node (node (lf 99516339626131) (lf 7674737324360576057356) (lf 99516339626131) (lf 99516339626131)) (lf 94905178124558540946620442) (lf 1892547) (lf 963886874261880899)) (node (node (lf 1286173) (lf 7305703376888051138596) (lf 1286173) (lf 1286173)) (lf 117111747322053) (lf 1648378493627318318) (lf 12885426206))) (node (node (node (lf 2483200005) (lf 138551351017536) (lf 2483200005) (lf 2483200005)) (node (lf 11745452171) (lf 9076861034940148318264) (lf 11745452171) (lf 11745452171)) (lf 61029271330887) (lf 3440927)) (node (node (lf 918828891447050372) (lf 7305739390291907379208) (lf 918828891447050372) (lf 918828891447050372)) (lf 93091568025198314593337364) (lf 1810587) (lf 3277175)) (node (node (lf 30238650343447) (lf 7674638246268285353998) (lf 30238650343447) (lf 30238650343447)) (lf 12953559221) (lf 15638241477) (lf 7084360455804573614104)) (node (node (lf 253977) (lf 9002947946860493013028) (lf 253977) (lf 253977)) (lf 1035937878814244998) (lf 7852564533) (lf 7084360466799689891884))) (node (node (node (lf 4764803079) (lf 936838892849070116) (lf 4764803079) (lf 4764803079)) (node (lf 103915460010125) (lf 9076861041537218084932) (lf 103915460010125) (lf 103915460010125)) (lf 16309215443) (lf 3359031)) (node (node (lf 5435940877) (lf 8781541966586139164680) (lf 5435940877) (lf 5435940877)) (lf 65424633159703) (lf 14832804045) (lf 963853888912908312)) (node (node (lf 7896026202252887867526) (lf 9076842997451894620174) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12953575607) (lf 16040927463) (lf 98966515908636)) (node (node (lf 1466531) (lf 8781587019075087368230) (lf 1466531) (lf 1466531)) (lf 4899512329) (lf 135805189939383) (lf 864786791201767470))) (node (node (node (lf 1122313) (lf 7231763262812585050120) (lf 1122313) (lf 1122313)) (node (lf 105015240155279) (lf 1153055658985029712) (lf 105015240155279) (lf 105015240155279)) (lf 6376054807) (lf 3211591)) (node (node (lf 663601) (lf 7674485122781442850828) (lf 663601) (lf 663601)) (lf 3825655861) (lf 1153045214564942032) (lf 954862082686738484)) (node (node (lf 466969) (lf 8781478923887937257494) (lf 466969) (lf 466969)) (lf 1153027620096901296) (lf 16040960235) (lf 864786790262095902)) (node (node (lf 12282355879) (lf 9002893910262034235440) (lf 12282355879) (lf 12282355879)) (lf 936859236700815496) (lf 1153060609204125884) (lf 9298023803242437673012)))) (node (node (node (node (lf 1138823) (lf 918839882334961728) (lf 1138823) (lf 1138823)) (node (lf 15637815433) (lf 7305793459875714990136) (lf 15637815433) (lf 15637815433)) (lf 130306155323589) (lf 3350935)) (node (node (lf 7453250302387237781643) (lf 9002758780282980319240) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1466419) (lf 794709) (lf 3195235)) (node (node (lf 99516339658901) (lf 1153049057351761932) (lf 99516339658901) (lf 99516339658901)) (lf 1564851) (lf 8929278100447367282850) (lf 1135024762163740739)) (node (node (lf 103914386137229) (lf 8781442902787499622436) (lf 103914386137229) (lf 103914386137229)) (lf 8412634141899923931268) (lf 1990771) (lf 13690830878))) (node (node (node (lf 10000343173) (lf 123158993305676) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131685) (lf 8560181070686570725444) (lf 26941055131685) (lf 26941055131685)) (lf 1712209) (lf 3260709)) (node (node (lf 3154370575) (lf 9076626821371245559816) (lf 3154370575) (lf 3154370575)) (lf 134702322458773) (lf 1728667) (lf 3375485)) (node (node (lf 47832447049751) (lf 7231952417295469838350) (lf 47832447049751) (lf 47832447049751)) (lf 12685058221) (lf 15906676901) (lf 105563317338136)) (node (node (lf 6510092319) (lf 7231916401692590342182) (lf 6510092319) (lf 6510092319)) (lf 44535120453701) (lf 1135041812513980628) (lf 7822239236948668891180))) (node (node (node (lf 4764917767) (lf 1108015261108060268) (lf 4764917767) (lf 4764917767)) (node (lf 8707655931444491223180) (lf 9002947965552190685254) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 5704818709) (lf 3473723)) (node (node (lf 401423) (lf 8707800026287440527368) (lf 401423) (lf 401423)) (lf 135802102669479) (lf 14832738461) (lf 918820090991370268)) (node (node (lf 1677910025) (lf 6493992585651732906004) (lf 1677910025) (lf 1677910025)) (lf 1564855) (lf 16577847527) (lf 8265006121918684200988)) (node (node (lf 10773348923200854310916) (lf 9076861025044543668262) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 7047028745) (lf 974953) (lf 11677581358))) (node (node (node (lf 110511187370119) (lf 9002650693891923230728) (lf 110511187370119) (lf 110511187370119)) (node (lf 131404458745999) (lf 1153056760107286632) (lf 131404458745999) (lf 131404458745999)) (lf 65426780905495) (lf 3375437)) (node (node (lf 12013707411) (lf 1153003977374351372) (lf 12013707411) (lf 12013707411)) (lf 3825639449) (lf 140752589668560) (lf 963875879145463872)) (node (node (lf 101715094462601) (lf 9076734915458884042774) (lf 101715094462601) (lf 101715094462601)) (lf 680003) (lf 68726792233005) (lf 98961281417246)) (node (node (lf 11208532105) (lf 8707755012281399296048) (lf 11208532105) (lf 11208532105)) (lf 5302231115) (lf 17249001663) (lf 116560312827956)))) (node (node (node (node (lf 1089541) (lf 12885540928) (lf 1089541) (lf 1089541)) (node (lf 1044931881714614408) (lf 8707755016679445807160) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 121509793800333) (lf 3260681)) (node (node (lf 5167751181) (lf 7674638242969750470664) (lf 5167751181) (lf 5167751181)) (lf 12282388627) (lf 794649) (lf 3228009)) (node (node (lf 117110136348821) (lf 7674521152677973508110) (lf 117110136348821) (lf 117110136348821)) (lf 855787295240175770) (lf 7047258149) (lf 702645106767003672)) (node (node (lf 990895282651873428) (lf 7674674287159932289060) (lf 990895282651873428) (lf 990895282651873428)) (lf 47834058006599) (lf 16577880275) (lf 14227767326))) (node (node (node (lf 11074117765) (lf 9298167936022699835476) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 1153030369411907652) (lf 26941055082509) (lf 26941055082509)) (lf 123709085556937) (lf 3211559)) (node (node (lf 9597698182) (lf 8707745983091911983112) (lf 9597698182) (lf 9597698182)) (lf 9002839869819446395028) (lf 8389369941) (lf 3473789)) (node (node (lf 84023517546408279848181766) (lf 7674737325460087685134) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 16980091053) (lf 7449944167) (lf 864776894657314844)) (node (node (lf 532505) (lf 7305739406784581795878) (lf 532505) (lf 532505)) (lf 44535120453641) (lf 1135041811574325428) (lf 9298023798844391161900))) (node (node (node (lf 13355786375) (lf 6789032397843495747592) (lf 13355786375) (lf 13355786375)) (node (lf 26941189316623) (lf 9076861042636729712710) (lf 26941189316623) (lf 26941189316623)) (lf 134704470204565) (lf 3408193)) (node (node (lf 3288440841) (lf 1153035862943596552) (lf 3288440841) (lf 3288440841)) (lf 7010591510958326464662) (lf 6375989279) (lf 13087506460)) (node (node (lf 1677910025) (lf 1153055654958497812) (lf 1677910025) (lf 1677910025)) (lf 11806208975238779568176) (lf 16577781927) (lf 116558702215196)) (node (node (lf 11611185285) (lf 7674674293757002055728) (lf 11611185285) (lf 11611185285)) (lf 128107132035271) (lf 860217) (lf 9298167915131978907694))) (node (node (node (lf 13490004101) (lf 7231790284410349322248) (lf 13490004101) (lf 13490004101)) (node (lf 8781505959783715651726) (lf 1153056760912593012) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 135804653068487) (lf 3457359)) (node (node (lf 1220629) (lf 7305703363693911605260) (lf 1220629) (lf 1220629)) (lf 12953526455) (lf 827427) (lf 954873077803057219)) (node (node (lf 828746454143238280) (lf 1153051257046138902) (lf 828746454143238280) (lf 828746454143238280)) (lf 1728707) (lf 139104127590605) (lf 1135006070465789982)) (node (node (lf 15637815463) (lf 1153030368069730352) (lf 15637815463) (lf 15637815463)) (lf 1053954476615417994) (lf 140753998954686) (lf 138550545711156)))) (node (node (node (node (lf 4630585349) (lf 9298113881832055013440) (lf 4630585349) (lf 4630585349)) (node (lf 3154485291) (lf 9076734934150581715000) (lf 3154485291) (lf 3154485291)) (lf 8707854107422429315212) (lf 3195157)) (node (node (lf 112710479093893) (lf 9002803816279254106120) (lf 112710479093893) (lf 112710479093893)) (lf 31339638464533) (lf 104576584825608356753915930) (lf 3285391)) (node (node (lf 7822230218758660702340) (lf 7674593210272011567118) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 8389140541) (lf 7852564517) (lf 10200793112)) (node (node (lf 86441664369572064459407374) (lf 8707755005684329529380) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 127008023060679) (lf 8389566579) (lf 1135030259721961502))) (node (node (node (lf 13221798021) (lf 828747552714588168) (lf 13221798021) (lf 13221798021)) (node (lf 90673421238059478307651596) (lf 9002947964452679057476) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 1728595) (lf 3457325)) (node (node (lf 95667109314694) (lf 1153029265873731592) (lf 95667109314694) (lf 95667109314694)) (lf 31339772698647) (lf 15101305045) (lf 810731500307120152)) (node (node (lf 118207768879239) (lf 9002947934765865107470) (lf 118207768879239) (lf 118207768879239)) (lf 4362592303) (lf 7449927719) (lf 1008892084880654364)) (node (node (lf 319523) (lf 7674737338654227218470) (lf 319523) (lf 319523)) (lf 5436416069) (lf 13798700558169410289718) (lf 9298113870836938735660))) (node (node (node (lf 11208417415) (lf 6051171642093026263048) (lf 11208417415) (lf 11208417415)) (node (lf 91277957943850287122169870) (lf 8781713142954398154832) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 1098995421161226388) (lf 3260741)) (node (node (lf 5436219405) (lf 9076861008551869251592) (lf 5436219405) (lf 5436219405)) (lf 9076653869361651826838) (lf 1843297) (lf 1335326)) (node (node (lf 1677893641) (lf 1153012774138593302) (lf 1677893641) (lf 1677893641)) (lf 9445602264933595545776) (lf 15638257865) (lf 810742494416699422)) (node (node (lf 10846928735012479320070) (lf 7674728336952530599984) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 114912455598217) (lf 14020088513050675216444) (lf 864790089736650804))) (node (node (node (lf 2885804043) (lf 1153003977105915912) (lf 2885804043) (lf 2885804043)) (lf 3288719405) (lf 1108007568553951382) (lf 3277145)) (node (node (lf 83418980840616371656237060) (lf 7674674273965792755724) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 106115288703129) (lf 1925349) (lf 954875276826345539)) (node (node (lf 253979) (lf 6494001601647080685604) (lf 253979) (lf 253979)) (lf 97926090784102505085681668) (lf 1135037413930401964) (lf 918839882200645662)) (node (node (lf 12416589989) (lf 9076734929752535203888) (lf 12416589989) (lf 12416589989)) (lf 59928820162573) (lf 17249050817) (lf 8265042165009354391606))))) (node (node (node (node (node (lf 1106053) (lf 8265042170506912530496) (lf 1106053) (lf 1106053)) (node (lf 15637717129) (lf 9003083061446384140336) (lf 15637717129) (lf 15637717129)) (lf 114912724082829) (lf 3187075)) (node (node (lf 13624254603) (lf 6494001586253917896712) (lf 13624254603) (lf 13624254603)) (lf 12953460911) (lf 794711) (lf 3318163)) (node (node (lf 117108525670547) (lf 8707754992490189996044) (lf 117108525670547) (lf 117108525670547)) (lf 1564861) (lf 1892515) (lf 14227767363)) (node (node (lf 1946329101) (lf 7674638258362913259556) (lf 1946329101) (lf 1946329101)) (lf 117111478853765) (lf 16040943791) (lf 1135012667535654942))) (node (node (node (lf 4630683653) (lf 8265096218100487585864) (lf 4630683653) (lf 4630683653)) (node (lf 15772016811) (lf 9076897063737167347768) (lf 15772016811) (lf 15772016811)) (lf 61028197523471) (lf 3178789)) (node (node (lf 918828892453707914) (lf 7674674271766769500168) (lf 918828892453707914) (lf 918828892453707914)) (lf 93091568025198314593222676) (lf 1827027) (lf 3449251)) (node (node (lf 47830836387863) (lf 8560081961807954444302) (lf 47830836387863) (lf 47830836387863)) (lf 12953559213) (lf 15638241445) (lf 98966247473176)) (node (node (lf 4362330137) (lf 9076734923155465437220) (lf 4362330137) (lf 4362330137)) (lf 8486466154191170060422) (lf 7852433461) (lf 8264952087519248678956))) (node (node (node (lf 1543626759) (lf 936838890701586468) (lf 1543626759) (lf 1543626759)) (node (lf 130303739076749) (lf 8560226107782356140102) (lf 130303739076749) (lf 130303739076749)) (lf 14430134419) (lf 3408183)) (node (node (lf 122889) (lf 9002902895471056437256) (lf 122889) (lf 122889)) (lf 93696104730989123407855654) (lf 16980353237) (lf 10201096216)) (node (node (lf 963870385950048390) (lf 9003074035555431710734) (lf 963870385950048390) (lf 963870385950048390)) (lf 12953575599) (lf 16577798375) (lf 100066027552796)) (node (node (lf 1351717) (lf 9002947947960004640806) (lf 1351717) (lf 1351717)) (lf 57729259970569) (lf 1112522164304265398) (lf 8265006131814288850990))) (node (node (node (lf 4899151881) (lf 7674485120582419595272) (lf 4899151881) (lf 4899151881)) (node (lf 131403519221903) (lf 9076861061328427384936) (lf 131403519221903) (lf 131403519221903)) (lf 7986667591) (lf 3260743)) (node (node (lf 1204243) (lf 8707502790911056789516) (lf 1204243) (lf 1204243)) (lf 4362543159) (lf 123709958095056) (lf 12080144436)) (node (node (lf 3825410057) (lf 1153022669743390742) (lf 3825410057) (lf 3825410057)) (lf 565315) (lf 16040943819) (lf 11677319198)) (node (node (lf 11745419399) (lf 9076680886557006659632) (lf 11745419399) (lf 11745419399)) (lf 1044945627757707400) (lf 1153060608667254972) (lf 8265042163909842763828)))) (node (node (node (node (lf 1204359) (lf 112163071557696) (lf 1204359) (lf 1204359)) (node (lf 15637880969) (lf 7674728341350577111096) (lf 15637880969) (lf 15637880969)) (lf 114912724033677) (lf 3482023)) (node (node (lf 1155085) (lf 1153012773199069192) (lf 1155085) (lf 1155085)) (lf 3691421747) (lf 696393) (lf 3342691)) (node (node (lf 117108525703317) (lf 9003074034455920082956) (lf 117108525703317) (lf 117108525703317)) (lf 1564843) (lf 1876069) (lf 15033172035)) (node (node (lf 121506572181645) (lf 9002803831672416895012) (lf 121506572181645) (lf 121506572181645)) (lf 8412670170696942895236) (lf 7986913395) (lf 639006))) (node (node (node (lf 11074084997) (lf 9298167931624653324364) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 8707755023276515573828) (lf 24741897609229) (lf 24741897609229)) (lf 5436465229) (lf 3309861)) (node (node (lf 5301854223) (lf 7305793433487435923464) (lf 5301854223) (lf 5301854223)) (lf 6936804533563976614036) (lf 999920077649821850) (lf 3391869)) (node (node (lf 84022336846697872777953286) (lf 7674674275065304383502) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12685058205) (lf 16443547845) (lf 109961363914776)) (node (node (lf 237593) (lf 7305703377987562766374) (lf 237593) (lf 237593)) (lf 4899528773) (lf 1135041812513980596) (lf 7822284272944942678060))) (node (node (node (lf 4765048839) (lf 1108015258960576620) (lf 4765048839) (lf 4765048839)) (node (lf 8707709974640019669132) (lf 9076734941847163109446) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 102762974726246480931749908) (lf 3506491)) (node (node (lf 663567) (lf 8781587002582412951560) (lf 663567) (lf 663567)) (lf 135802102669463) (lf 16980353181) (lf 85767142006812)) (node (node (lf 3825410071) (lf 7674584206371291693076) (lf 3825410071) (lf 3825410071)) (lf 1564847) (lf 16040911047) (lf 105563585773596)) (node (node (lf 10773348927598900822020) (lf 9076897053841562697766) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 114912455614661) (lf 974905) (lf 1135002771931119662))) (node (node (node (lf 13490004103) (lf 9076437670186895654920) (lf 13490004103) (lf 13490004103)) (node (lf 7010555477762724118670) (lf 9076870070726705397868) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 135804116164807) (lf 3457357)) (node (node (lf 12013723795) (lf 6493992581253686394892) (lf 12013723795) (lf 12013723795)) (lf 4362543129) (lf 140752589652176) (lf 12886237248)) (node (node (lf 101715094446217) (lf 1153035863883120662) (lf 101715094446217) (lf 101715094446217)) (lf 1614019) (lf 13429720636300764741676) (lf 954862082686615582)) (node (node (lf 15637733541) (lf 8781541988576371720240) (lf 15637733541) (lf 15637733541)) (lf 5302214667) (lf 17248936159) (lf 117659824472116)))) (node (node (node (node (lf 872488965) (lf 1135012667535769664) (lf 872488965) (lf 872488965)) (node (lf 1044936279761125512) (lf 8560226100085774745656) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 130305886822541) (lf 3293449)) (node (node (lf 95118293049483) (lf 8560081958509419560968) (lf 95118293049483) (lf 95118293049483)) (lf 8929043885775664726162) (lf 598041) (lf 3309929)) (node (node (lf 6641530511650192507012) (lf 6493992582353198022670) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1548349) (lf 7315693637) (lf 85772107743256)) (node (node (lf 990895282651873420) (lf 7674728330355460833316) (lf 990895282651873420) (lf 990895282651873420)) (lf 98530627489893313900199942) (lf 16577880243) (lf 1135023662652096542))) (node (node (node (lf 13221601413) (lf 138552693194836) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416805) (lf 8560226106682844512324) (lf 59926672416805) (lf 59926672416805)) (lf 14027423944) (lf 3260711)) (node (node (lf 95667109314694) (lf 8781532959386884407304) (lf 95667109314694) (lf 95667109314694)) (lf 9002857885867424645268) (lf 8389369933) (lf 3506557)) (node (node (lf 100615582834835) (lf 8560226076996030562318) (lf 100615582834835) (lf 100615582834835)) (lf 16980091037) (lf 7047274567) (lf 918820090991067164)) (node (node (lf 794649) (lf 7674674288259443916838) (lf 794649) (lf 794649)) (lf 7047028807) (lf 2023543) (lf 109962706092076))) (node (node (node (lf 10134610055) (lf 7674476113383164837896) (lf 10134610055) (lf 10134610055)) (node (lf 61026184060967) (lf 8707908152260916215888) (lf 61026184060967) (lf 61026184060967)) (lf 1098999269653364932) (lf 3440961)) (node (node (lf 5435924489) (lf 9003056017858387312648) (lf 5435924489) (lf 5435924489)) (lf 9076653869361651925158) (lf 15101321431) (lf 94562496643102)) (node (node (lf 3825410071) (lf 6493992586751244533782) (lf 3825410071) (lf 3825410071)) (lf 141300197728441) (lf 15503777959) (lf 117658213859356)) (node (node (lf 15369347237) (lf 8560118009296671146032) (lf 15369347237) (lf 15369347237)) (lf 114912455614601) (lf 1024123) (lf 7084369478396991160372))) (node (node (node (lf 13490135177) (lf 6124994647185017716744) (lf 13490135177) (lf 13490135177)) (lf 8781505959783715618958) (lf 135804116066455) (lf 3244369)) (node (node (lf 46732801155093) (lf 7674638245168773726220) (lf 46732801155093) (lf 46732801155093)) (lf 106115288719513) (lf 843843) (lf 13422362691)) (node (node (lf 101165338640520) (lf 1153052356557783062) (lf 101165338640520) (lf 101165338640520)) (lf 1613893) (lf 139104127590573) (lf 100060793061406)) (node (node (lf 12416508041) (lf 8707800048277673082928) (lf 12416508041) (lf 12416508041)) (lf 1679437) (lf 140753462083774) (lf 8265006136212335362102)))) (node (node (node (node (lf 1409392645) (lf 117660629778496) (lf 1409392645) (lf 1409392645)) (node (lf 11745468587) (lf 1153035866164822072) (lf 11745468587) (lf 11745468587)) (lf 8707854109071898083468) (lf 3277077)) (node (node (lf 112711552966797) (lf 9076590792574226530312) (lf 112711552966797) (lf 112711552966797)) (lf 64325255864357) (lf 1827037) (lf 3342703)) (node (node (lf 7822230220957683957892) (lf 1153012773601722382) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4094074925) (lf 6778560549) (lf 7527046284777389129752)) (node (node (lf 253981) (lf 8560226089090658467876) (lf 253981) (lf 253981)) (lf 118210990497927) (lf 7852679221) (lf 16912449566))) (node (node (node (lf 1105927) (lf 1098963530357309448) (lf 1105927) (lf 1105927)) (node (lf 95119232770189) (lf 9076734940747651481668) (lf 95119232770189) (lf 95119232770189)) (lf 5839167571) (lf 3457327)) (node (node (lf 1006739465) (lf 7674737322161552801800) (lf 1006739465) (lf 1006739465)) (lf 65424767508519) (lf 15101305037) (lf 864774695835664408)) (node (node (lf 118209782161559) (lf 9076734911060837531662) (lf 118209782161559) (lf 118209782161559)) (lf 4228309039) (lf 7986798663) (lf 10469228572)) (node (node (lf 1351843) (lf 9002902911963730853926) (lf 1351843) (lf 1351843)) (lf 57729796874309) (lf 16577880279) (lf 123156845821996))) (node (node (node (lf 13355901063) (lf 6124958618387998687240) (lf 13355901063) (lf 13355901063)) (node (lf 97318524510375) (lf 9003074071839315427408) (lf 97318524510375) (lf 97318524510375)) (lf 1098999269653250196) (lf 3293509)) (node (node (lf 401417) (lf 9076897037348888281096) (lf 401417) (lf 401417)) (lf 9076653868811560468630) (lf 794719) (lf 548894)) (node (node (lf 3825410069) (lf 8560081966206000955414) (lf 3825410069) (lf 3825410069)) (lf 1153027620231151800) (lf 15638241481) (lf 864785690750451742)) (node (node (lf 10847144912193109418018) (lf 8560172052492199690288) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 128106595131529) (lf 14020088513050138345532) (lf 7822284277342989189172))) (node (node (node (lf 5033287691) (lf 6493992579054663139336) (lf 5033287691) (lf 5033287691)) (lf 4362477615) (lf 1108003719927611542) (lf 3359067)) (node (node (lf 86321931657363) (lf 8707691942095406694412) (lf 86321931657363) (lf 86321931657363)) (lf 12416622745) (lf 1990885) (lf 13690830915)) (node (node (lf 1286299) (lf 7674593222366639472676) (lf 1286299) (lf 1286299)) (lf 97926681079912863791333380) (lf 1135037413527748780) (lf 105558351282206)) (node (node (lf 11879620745) (lf 9003056039848619868208) (lf 11879620745) (lf 11879620745)) (lf 59928551661581) (lf 17248821441) (lf 116560447045686))))) (node (node (node (node (node (lf 1138821) (lf 109964048269376) (lf 1138821) (lf 1138821)) (node (lf 12416589961) (lf 9076897059339120836656) (lf 12416589961) (lf 12416589961)) (lf 112713566560397) (lf 3195139)) (node (node (lf 11476787339) (lf 7231871349203642138632) (lf 11476787339) (lf 11476787339)) (lf 12953460909) (lf 712777) (lf 3514795)) (node (node (lf 117110136283283) (lf 8560226075896518934540) (lf 117110136283283) (lf 117110136283283)) (lf 1548467) (lf 1990891) (lf 14228676692)) (node (node (lf 4093878293) (lf 8560081973902582349860) (lf 4093878293) (lf 4093878293)) (lf 8412670172896167502018) (lf 16040911023) (lf 13422362654))) (node (node (node (lf 4630814725) (lf 123158724870216) (lf 4630814725) (lf 4630814725)) (node (lf 15771984011) (lf 1153055657374416952) (lf 15771984011) (lf 15771984011)) (lf 100949364644900102929465414) (lf 3195173)) (node (node (lf 918828892453707908) (lf 8781478916191355863048) (lf 918828892453707908) (lf 918828892453707908)) (lf 101716973625493) (lf 1827019) (lf 3187075)) (node (node (lf 47832447000599) (lf 8707655914397899292686) (lf 47832447000599) (lf 47832447000599)) (lf 12953559197) (lf 16443613413) (lf 7084369463003828371480)) (node (node (lf 532511) (lf 1153035864822644772) (lf 532511) (lf 532511)) (lf 1035945575395639430) (lf 68727329169461) (lf 98967589650476))) (node (node (node (lf 2617368583) (lf 882802294390292528) (lf 2617368583) (lf 2617368583)) (node (lf 130304812884109) (lf 8707800060372300988486) (lf 130304812884109) (lf 130304812884109)) (lf 1744981) (lf 3424567)) (node (node (lf 3288457225) (lf 1153030365385375752) (lf 3288457225) (lf 3288457225)) (lf 93696104730989123407855638) (lf 14832803997) (lf 13087473688)) (node (node (lf 1253401) (lf 9076861011850404134926) (lf 1253401) (lf 1253401)) (lf 1581247) (lf 15638257863) (lf 864776895597117468)) (node (node (lf 10773132750418740527108) (lf 9076734924254977064998) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 7047094345) (lf 974965) (lf 105564793733166))) (node (node (node (lf 9740205143286557491204) (lf 8559928836122088685576) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 131403384971431) (lf 9076897090125446414440) (lf 131403384971431) (lf 131403384971431)) (lf 5839052823) (lf 3293511)) (node (node (lf 1543675923) (lf 8707529812508821061644) (lf 1543675923) (lf 1543675923)) (lf 3825655833) (lf 140752589668572) (lf 900825483422752832)) (node (node (lf 84122774184073) (lf 1153029266813255702) (lf 84122774184073) (lf 84122774184073)) (lf 581699) (lf 16040943787) (lf 1135002771930857502)) (node (node (lf 8486322024707295297670) (lf 1153029268558086192) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1044949476249747592) (lf 1139544861982818492) (lf 112162266251316)))) (node (node (node (node (lf 1204363) (lf 9298077853035035983936) (lf 1204363) (lf 1204363)) (node (lf 828759099600830600) (lf 8707746009480191049784) (lf 828759099600830600) (lf 828759099600830600)) (lf 130306155323533) (lf 3178761)) (node (node (lf 3020136461) (lf 7231916385199915925512) (lf 3020136461) (lf 3020136461)) (lf 12282405043) (lf 696345) (lf 3178857)) (node (node (lf 117110136316053) (lf 9076861010750892507148) (lf 117110136316053) (lf 117110136316053)) (lf 1466539) (lf 7315726437) (lf 15033983072)) (node (node (lf 846763051944411276) (lf 9076590807967389319204) (lf 846763051944411276) (lf 846763051944411276)) (lf 8412670172895966150788) (lf 16577896691) (lf 138546787237918))) (node (node (node (lf 13221568645) (lf 1135030259721961550) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964965) (lf 8781541999571487998020) (lf 59926403964965) (lf 59926403964965)) (lf 5436448841) (lf 3326245)) (node (node (lf 5301985295) (lf 7674728314962298044424) (lf 5301985295) (lf 5301985295)) (lf 9002857885867424759972) (lf 8389402717) (lf 3416479)) (node (node (lf 84023517438318590189256710) (lf 7674728318260832927758) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 16980091061) (lf 16443547813) (lf 123155503644696)) (node (node (lf 532509) (lf 7674638259462424887334) (lf 532509) (lf 532509)) (lf 40136939708425) (lf 1135041812513849524) (lf 8265006130714777223212))) (node (node (node (lf 9597689991) (lf 5239505895649074839560) (lf 9597689991) (lf 9597689991)) (node (lf 8707709976289488437388) (lf 1153035867104346182) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 134704470319301) (lf 3350935)) (node (node (lf 5436219407) (lf 9002947931467330224136) (lf 5436219407) (lf 5436219407)) (lf 135801968418967) (lf 6510338079) (lf 10940022812)) (node (node (lf 204823) (lf 9076861015148939018260) (lf 204823) (lf 204823)) (lf 1581121) (lf 16040911015) (lf 109961632350236)) (node (node (lf 88255274414894044026257412) (lf 7231952435987167510576) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 128106595147973) (lf 958569) (lf 116559910174766))) (node (node (node (lf 10268778629) (lf 5534689829625983565832) (lf 10268778629) (lf 10268778629)) (node (lf 8781505959783715651750) (lf 9076897092324469669996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 118211661586583) (lf 3490125)) (node (node (lf 14161207443) (lf 7305649320498383061004) (lf 14161207443) (lf 14161207443)) (lf 106115288719541) (lf 843877) (lf 12885450816)) (node (node (lf 84122707067016) (lf 1153049058022850582) (lf 84122707067016) (lf 84122707067016)) (lf 1630403) (lf 139104127639757) (lf 1008905279020367902)) (node (node (lf 12416589991) (lf 9002902917461288992816) (lf 12416589991) (lf 12416589991)) (lf 13758980235) (lf 17248936127) (lf 123157382692916)))) (node (node (node (node (lf 1409359877) (lf 8265096213702441074752) (lf 1409359877) (lf 1409359877)) (node (lf 1044936280432230536) (lf 8707800052675719594040) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 8707854109071898132676) (lf 3326217)) (node (node (lf 112710479093899) (lf 8707655911099364409352) (lf 112710479093899) (lf 112710479093899)) (lf 1482805) (lf 12691792315561036808216) (lf 3342697)) (node (node (lf 7822122132367603810436) (lf 7674584203072756809742) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4362575925) (lf 7315693605) (lf 783709901133430808)) (node (node (lf 8117414155484147122316) (lf 8707745998485074772004) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 98531217785703672605851654) (lf 16309182643) (lf 14362001438))) (node (node (node (lf 11074183301) (lf 123159664394326) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416781) (lf 8707800059272789360708) (lf 59926672416781) (lf 59926672416781)) (lf 15034097868) (lf 3309863)) (node (node (lf 11678113930) (lf 9002893888271801679880) (lf 11678113930) (lf 11678113930)) (lf 1499191) (lf 6241755165) (lf 3383707)) (node (node (lf 118207768879251) (lf 8707800029585975410702) (lf 118207768879251) (lf 118207768879251)) (lf 1564735) (lf 7047274535) (lf 85767141703708)) (node (node (lf 794689) (lf 7305793449980110340134) (lf 794689) (lf 794689)) (lf 4899528713) (lf 7986896951) (lf 11543363628))) (node (node (node (lf 11208351879) (lf 8707493781512778776584) (lf 11208351879) (lf 11208351879)) (node (lf 61026184060943) (lf 8781695128555888640080) (lf 61026184060943) (lf 61026184060943)) (lf 990909030104334484) (lf 3178821)) (node (node (lf 401421) (lf 9076842994153359736840) (lf 401421) (lf 401421)) (lf 9076653869361651925142) (lf 1843423) (lf 105557613084702)) (node (node (lf 1677893641) (lf 7674584207470803320854) (lf 1677893641) (lf 1677893641)) (lf 141300197695665) (lf 1908841) (lf 123155772080156)) (node (node (lf 8412526040113556504708) (lf 9076626843361478115376) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 128106595147913) (lf 2072701) (lf 8264961099116549947444))) (node (node (node (lf 900803497552822404) (lf 7231799291609604079624) (lf 900803497552822404) (lf 900803497552822404)) (lf 8781505959233624260750) (lf 1108007568553951430) (lf 3424597)) (node (node (lf 83418980732527781374738436) (lf 8560081960708442816524) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12416639129) (lf 106994141370981130044981282) (lf 1135017065582231619)) (node (node (lf 101165338624136) (lf 1153055655092715542) (lf 101165338624136) (lf 101165338624136)) (lf 46734412161093) (lf 1135037413930598604) (lf 954863182198259742)) (node (node (lf 15637880999) (lf 8781587024572645507120) (lf 15637880999) (lf 15637880999)) (lf 59928820162629) (lf 135255903944894) (lf 105565330604086)))) (node (node (node (node (lf 2483134469) (lf 123158187999296) (lf 2483134469) (lf 2483134469)) (node (lf 11611234443) (lf 9003056044246666379320) (lf 11611234443) (lf 11611234443)) (lf 44535523106831) (lf 3162391)) (node (node (lf 774704907278172292) (lf 1153018270757289992) (lf 774704907278172292) (lf 774704907278172292)) (lf 64324987297813) (lf 1810643) (lf 3482023)) (node (node (lf 7822230220957885309060) (lf 7231916388498450808846) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 8389107765) (lf 15906709733) (lf 783709903281045528)) (node (node (lf 4362330141) (lf 8707800041680603316260) (lf 4362330141) (lf 4362330141)) (lf 1035945575462789314) (lf 8389566549) (lf 8264925065921484406828))) (node (node (node (lf 1543577607) (lf 1098956382659313678) (lf 1543577607) (lf 1543577607)) (node (lf 103915728511117) (lf 1153035866970128452) (lf 103915728511117) (lf 103915728511117)) (lf 14430150867) (lf 3391797)) (node (node (lf 122893) (lf 8560181037701221892104) (lf 122893) (lf 122893)) (lf 30239992635415) (lf 16980386013) (lf 918817891968114712)) (node (node (lf 819738705199775878) (lf 1153035863346249742) (lf 819738705199775878) (lf 819738705199775878)) (lf 4228309023) (lf 7986798631) (lf 94568469331996)) (node (node (lf 1368227) (lf 8560226090190170095654) (lf 1368227) (lf 1368227)) (lf 44535120437257) (lf 16577781975) (lf 9298167914032467279916))) (node (node (node (lf 13356032135) (lf 6493893499862860808200) (lf 13356032135) (lf 13356032135)) (node (lf 105015240155303) (lf 9076861048134287851600) (lf 105015240155303) (lf 105015240155303)) (lf 1761367) (lf 3342661)) (node (node (lf 663561) (lf 6493893502061884063756) (lf 663561) (lf 663561)) (lf 1515577) (lf 794705) (lf 1597470)) (node (node (lf 3825410057) (lf 1153018271696814102) (lf 3825410057) (lf 3825410057)) (lf 1153027620231151792) (lf 128108541542600) (lf 918828887084204062)) (node (node (lf 10847144907794593103878) (lf 8707746005082144538672) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 128107132035209) (lf 141304224719085) (lf 8265006135112823734324))) (node (node (node (lf 80396297311661228071944203) (lf 7231862342004387381256) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 4362477613) (lf 1108007568553853078) (lf 3391835)) (node (node (lf 99516071190675) (lf 1153022669072302092) (lf 99516071190675) (lf 99516071190675)) (lf 12953526425) (lf 1925351) (lf 116553870327875)) (node (node (lf 1269907) (lf 6789194542823244169252) (lf 1269907) (lf 1269907)) (lf 97926681115941660810297348) (lf 1957999) (lf 954868679756480542)) (node (node (lf 15637815461) (lf 9076843016143592292400) (lf 15637815461) (lf 15637815461)) (lf 100344827939109294114947140) (lf 141304224555201) (lf 117659958689846))))))
set_option maxRecDepth 524288 in
private def p16633 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x18e4233864f0cd20e625bac1f316e703744c24b7180862d4a5b7c6a90d1613da567cacf13292db622982a90b612dae12885470412261412a8ad313412da60dd8041161314fc5844b678b9a26925b1c5630af12d861a6831296b30f3c2af4b4986ca006c1bf4ad38ac616222c5c16915a516062a081bb03be09441b3854516b2141c2c584f70b022d82587cb490aed13d62c785df0b550df630886a90cb213d431783cf132a0d9400d837f06fa2d1c2258b0f088e0ff44d1894d134a23c415482c30062255c0b48b16961f0d9458744f5808206ec30886150d521a1432c863703c213d429f89a50c5e0f3c4ca8b0f80360dfc5a3844b161e268c154894c96b7184435486590c2a1a1431b80410b9a269c4d28b5b056e0aec5b1847512ad2d6e0dd81e10a762d6a5b1c54706de0e942e283cf0b1e26545b189a296cb26541e783a296072c0c32c4b6380362d1a587c01b06fe2d1c22389a30a422c3a5b0c58913412d7e0dd854103c12d7612981de96b717a44d04b5986ce06ec2a081e107320adc22f85c496af094405d4b558cce098c0ef4b5386ce14f42328398964b06ec5924b518a6e054c03386170c9e1a5c2ac4b4f8ce6198a5a6c2a902352c862e2854b15d1098e3428636847f005c4a680e9003626541b68b3f0026210c06e80c5130a245c04080110386070411f831304c62c5211fc23f03162c825a5c25503bd2d2628385aa968f0d9428c844906fd0e561b386650c260e5403380ad167e2d164ff891688ff0a5c2d8447d88fa129423f4ac380be2b0a5a1c43f08f52d06225837e950f0db45434b3f80320054478412f86ce0e640978b2d0cc911ae29e846b07310b6e342861485b30b6418582da967b00a45894b3b808a06640974b3983762cba59bc009000a04fa59ac00502812cce0dd81df16632c140334b2f8a6e01240f0439f86de0e7a596c69b0c410ad602c83a285670ad418382b2965712ec594c4d509c92a3e08684c708b116ce21985b28f530f64291855e8c770c6c18b83190f51045607481148b6712ec27245af8b6613f42d7457d801e025c547457b8afa13ec2bd423b8baa12d404985dd0ad608ec359869f0c752c9e2d085a510352c96318866103be02bc5834b238a62075a590c081013d2c7e2c785ac8e57163c29685ac8e372c6439581a70e352c762608b1b89ae139258cc1a303661e0a52cc34905a52856074814083972c6452c85d11429007e0dc801f0472072a58cc5d30b9e286258bc0e902352c5604080b0962702040514b1181020042587c58f0b612be61818af90d5506d60da87158e5e06a438d41b5834606d43cc41e78aa6079a389c713035a1c540ce871a961b17f427544ed86da12ec25e838e89d713b424e84ea8c8f1a94323410586da14c45688105071d06560be81949617020405049ff810202ca4ebc9d713fd2c2615e81e0960f15041cbc367072d28962e785d31449219e0668866960b02e43074b038d521842580c55903be2bfe05c868e95fb1984353860e95f702dc03046778d621a9433b45938a16164c25644c989921d5e3ab819d0f312be635b8648839f06e455481ce95ef0d941be4af58d4e1982579c1b90395182632c86090d2215622ecc5d50bb12bc606880df01ba23d2577c5430abd0ef61b28511077a0df2576c5910959029e0748116814b029400380a68bbb0c842b585dc95d70d1c26b85fd0be6152c19484bf0bca158c08f4ae989ae17f4573c3470be91c4e38a81a30e7913260da81b103521c4a1b1c4c90bc9047e2f185e50b1e149c28541198232002408f436186c60c141b04607800618243034ae58aca0fca54ec085080a028a1d3c05d074d0a0e1418a9c874f0dbc23a8551074d2b7e23a8ade93ff27542e689fe93af174c2e589d695c70d342fb4ae18a26072a56fc2d115952b762a88adb8b1e0b342e24ad9851e0b5256bc00f02812b56114828895a703a40a14ad186da06f401d8010959f0f3c31744118a5210441c74acd8d0a1972313c6a90c4d2b2e2c785c495930f4c317c547158d182e305862e81170604045425d84be0974189467b8d3619ea044c08901650e861b783a0958f0dbc1d14ac386de2b0a562c1e70a9e154c2fb4ac38aaa0e8a560c1bf03cd03b6076813e957f03a409f4abd8866139253cc4c114f12aee1988193898e064a261c4c308ad2ae62a88ab786de0e9a55ac36f0aaa0e9a559c1bf0aaa079a556c17d15592ac634d861c8d331a8434c4aaf8b1e16aa339c6a90cb118363068672954b05f45524aad864e0652555c28506b52aa632e86850c5919e632c86a90cf129ee2658a7a954b13345524aa78cb21aa43484aa5866a0652551c5a1063e176a54dc28515352a862a2855e953f14842d685010abd2a76192835895370bfc1ac4a998382070c18947b584fe1ed2549ca9306a52a5e329863f8d5e18fa1b9c37106e612b254ac21d06560c4a549c6ad0ca52a46196810b14ed201e40381a70f0d2a3e0ca8191065a046a546c28d058d2a2e17b8174951314842af4a878a5a0e32542c62501731a9c31840b7816e002c05c4689886617f434481a7100d1a2621987868c0b181434484f6950701a409cc13902e918f634f863c950303a40084a7f887e1162356c6af0d5929f617c832306b129ee0be809d14f30cc40ca419382fa04340c94a7782fa064a53ac07502ed) (q (ReplayFast.packedGroup 6 0x75a127c36d0711092e1b6838e847f0dbc1d2418983860a520c3c36d0715056e1b68386825b15445ae405f80be2aca07cc40d0715000e001899909e201340ad897c8007000c11f85d30b96173c4c989a5134603de23a8adc80fb03a45a6400380062d9203dc24b0612093a001c0f903ea000a03cc3d1158d000e4ab814f12ae25f402484f1047e14dc0dd80f9133e0ea41e889950a22000c27a8b2e8007255c4be8b650006245c11f8049133e0ea429b81bb05862694330898504a6077c31c864f0b05000e02484f1047e03e44cf83d1132a14441d4853700a6000c03c894d03761564348868f0d521a9c32c863103be094405a80f9005608fc2888365001e0204478802106fe2d1c2238b4d134501e602484f101f2267c1e88995047e0ea4441865d0d0a1a5428885370ab1000e11f804909e203e44cf83d1132a0d941d4805303762114420816d129a039c2258883004a195c32d86a70d36180c30f861d000603dc03c8189030e01ec059891680f701240cc8b3b00fa01ec096846308c20afc160849b060619343414615878218524cfc04909e203e40298ac7047e15445b64883804a1852421c0530e5b153456346978ac615da330c0f9047e174c10389928c9b1a1c326461b8c9e18e22bec2b708be050a278c23f13322d940ad897d076a172c4d289a701f208fc2f489a109e2081c4c244f1837614d412a855303be13c442145538376095458044f595fe15620adcb6503ea03e20a9c4cb0af903e6441823f0796220c0a9897d0082054c4be855316ca056c441823f0b96173c4d289a3134e11d44ab80f9129a26744ca851100362d420a9cb6516ce07bc4c240f982a608fc00b8b6b01ce184430b86a90c9e17a432c861b0d2e26842998615132a03e44cf850f0ab103e629684f50bbe111c395829701f118561b285111681154e5b2815b08be220c11f899906ce14d402183990cc6198435486a70cb2183c2e789a316d6253411f85cb134a26744ca85110036019c247837e82b72d94441823f0aae172c2e789a51346269c165897d0a6e01042a98957059a2b2c2f48551134226641f38b07122e01542c5894d02b62dac30b864f0d2e15642878511133e26542ef872d05fa1caa2a9c23f0b9626942e789a3059625f402081530aa62dac033894d003626744ca4553847e0b2c4be85370c2e185432786850cd218dc59c82b7159615444cc84f386ce13ca165c55305962b2a5bcc05f15692dde0dd825903bd2dd61b2837e83c306ec0f04b738a2215625aac32f06252c1e0dd8b0704b22d520f3c05b037e0b440f3469d8a4e13d22c1c69d0d2e08fc4d385e9134214cc2c184f10ab12db62e589a496d7005c0ad806696cf03744414b65847e174c4c94b4b83762d2a56bc537166126762c786218a5a2db22b6c5df0aed0e8e5818066847f26742b6854706de08fc1d48ad70746220a239c4730c412d8e1d48ac695af08fc4ce8ad70a460f0c4ca4b5d86de017423a83a496b7151c5acc36f0747014c1d14ad78ada26742a38ad7047d15b64ce8b59110608342b64b5993320edc11f4b45846e14541fe8412967f003c05d456d9332264c4ce856d047e0eb44ca899d0a462b5e1d4855e8c93135c274453d8d6e1924181423f847e14f4029888300b22b5a592c54716b114f611f899d0a7a08344ce8b25047d2cc60dd8b5c964b220c29e820916e5210e31c864f0d3a160a29ec9991086014429e89569087264c4cc803d1106210c4be826312ae015456b426388ce098a421c84311052c2628f8b62960f14e4212839695af031448b4acf8a0e1622131c3670a82098c22e484380ae07cc48b80c71309117615d8b5e847f08fc441899d0416261406b80cb168a23c222dc45b093e11721c6c36d0719098e13183988d17131c0c8466789f616222c0c4a9094e11da2b6c54516cd14f6025899306ce07e44be81bb0a820aec5bb81e08a330c2413644f388ce0e62235c0250896039c1bf81310cae0df6353861e847f26740b0851906fa08fc23584f309de07dc4be804100ce1854342863703be2dac4cf8515159d14664c9823f06fa11ac06e89850ada07cc033897d0c2a1a1431b83950a7a255c4d2846b0a8e0dbc27984ef08ea0e941e789950a32268c2c785c5056e0b444be8041166207821cac4f309de0aec0f0437d82c226645b9823f09de07cc104897d13260e5402180670c1e1a9c5928917108602041be456d808207cc4be453d83762c22209c5610ad908fe11f804116ea25f21bec0d111e108fe11f899908d6104c4d28b7512fa14fc0dd816100ce1854342863703be078415e899306fa2dac4cf446b8a8e0dbc00d8b64847f010c20989a516ea25f42358957047e104c4d2804316ea25f42358957037614f406280d1122e23c4040884300ce051c2c0868b0ccd210e0dd86150d171a1431b8b5703bd16061b3839908be2b5c059446b86ce0b0c2358b5f04c7098c333441396e607cc4be8209132616044cc841316b516065b98209132607cc4be80410b020e540208b788b03184430b86150d52193c342868b0cd218dc2c08b0688270dbc2a288430026006c59f89950a460f3c1d2838b08da11cc203c413080e12b25adc04102ca2d6c0334b598a462d62310c46d09590e560008395047e255a1cac1650a82010415d8467026204bc310869b07292de60af806696ef) (ReplayFast.packedGroup 6 0xb6022802114a6268c03e8a65135201443548a03005a13bc286851d0a36290c53783dd025e19bc03b81f9071a253c0a389cb088e008c02680e7038e189431580b915622cc407d8947030a1a84040890e81cf08cc48780f914be0fcc4ff8946805b01f453289a9005a0ef40738a4301d2009c4a7823f0cbe182c0e6829b133100b603e8a6513521aa45018297005a059c0b5894f0566008c29081cd0c4a18b405c8acd047e290c1ee81f915de272c5368321809a15045a5423f88962dd2016c0510d52280c03b81f907be0f744e58a5f148601342a083f3004e251c0e6802d0c49039e02883210c66198c1de8a43004e08fc32f860b039a039c0fc89cb009a15041c7857d0731039e0b3816b01cd0ef63548a0307ba148c07180d7132a297a190c0510ce6189c11f8a4307ba04bc03b81cd02ce008c4a7423f804e2dd4223844b129e059c08d412f80a20f7403b820d02ce039e511829b129d01f64d480e700fa1a9a073c6a91406004c017802b0052290c4a7890f089608cc097407d82d6144c1da853500a21aa4501807703ea272c02685cf14de01f452183db14be0fcc073855880fb04cc223844b00fa253a099c0270a2618245ba40e7928e1a3c016caf5077a117c1cc4021808a01443548a030042004c017802d005600a452189a9129e243c225823301ce08cc11f812f87822682073c3a913410086022812f128e0dbc02881331396039c1d483d107ae0f545218a6514be144429b855900421a4448786730102211430e89a9129e06f4540423f8c5e2992099c0510aaa2b1c0fa8a2307ae245a097c0450152039c1eb8a650642140a073c05100ee05ac511891700a218ba022c6a9140625c44cf890f0052039c4a38045025e294c029864314ca0f5c0fc823f00ee272c22f8147041a094c51182bb03b618d459681990265190e32185370a07140c4e54643825e294c02980e70c86117c4ab845f064219b2321c12f14a6014c4b880e7128e01144cf890f00521aa450185031396094c0ef86330c6a19cc596832100ee051c3218a430d0a05b447846438c3a2102190c3a90cb104be4b880e7128e267c487812f0642119c02280290d52280c12985410c86299432788028d0b1a144a7480388ce0e6428283ad0cbb297c521852301f1190e2a083b50c860e62097c97108ce251c02286a914060ea40978a650a6a0e64334861b0cba2cc44e5465d825e2994281c1f50d4d04be4a383df019a297a073c99f121e25c4073812f0643272c0fa81f912f904be1d489a3135204bc52983d107ae290c5328537108904be0248081009e119c2a083990cd2186c32e40e792e2267c48789a31352013c01486a9140601dc0a38503144607d410682ff02da272c532894f009214dc28980e70642294c23e83b508ce200c0d3812e864325341908992929b25341e38a4314be03e427c82b48a07013c0148077028e02044b885d30ba2299453781f90a42272c02482bb134a18d459685030abd141623383b10731140e28185050a8e004452980e5134f119c09849a596ae076a4d1c201040a25f24d0c51d15e62aa45ba499f8d52035c5014999841a288a32cc3d10cb1265607c890e93271cb453649858c4e07324bec6a714c9255e55a89ca908321044a7494d878229941dd83ad14be2b2452949178ba62992354c20b0d522992478c66f1449220e085832d099629da422c0270a26156434886730c4e2bdc57983f504522cf2420c5d302da288a35bca030d5f099458a46599486251c32c8a030d53081c353c5d31445196629b86588d4b173c53746a396e6290a20ec04116d5106620c84a108390ef605c86a1071e003c1de46a18a82013405c865d96ae077a279c2690a9e2b02010c65d0041012e02584f28d3f0a3c1564225844a142a34dc45304951a3627f85768d17150c56946878b9e2632342c0e716751a0e25f85e08cb712ec22b43f3808e0fca32cc65b0cb11a0625e8416877b0adc0a1402180420ef2234c469131d19fe1938a76804b112c012467d8996064233ac4a709c919be2298a868cdb014c1d043ef87de022a330c3f915ed19765538b728cb72bfc5b9402596e6144401286910ce62dd232cc04715ad195e29b81de877b0fe41de401d803a112c1fc837a87e70fcc2a0864f84a6190a326c5fd06c1192e26081908c8719a430d81de847f151c11f446b829211aa097c04b025d154e0208b32864314dc2a94263809a098a11dc3210475041601d81048c8306fc56240f986da03e21cac04907291176026845c8c7306e457045dd8baa1772318caeb15d107260dc81c8838f06e40e341cd837207321bcc36506f10dee1b2837a87030d941c0419b82f6066a0edc1bb03b50e661b3839883bf06ec0ef41dd8376077230fc5d51545176e2ea85da8c3b0f04441441f8d0e107a30cc6870cdd185e327861680ff1a7c03f46038d3e19b22c1c6a50c811046357841088c31adc23044f78d6e190a27ac69b0d4513c6350867489371a3427b44638d02126a230c67d0935107e341849a882319fc24d43038c960c0a03fc61900fd0fce2a0804d083e0e5a1d2c17d0d150e3e0268b5e87170edc5b842b586de0ad21c4c1bd1645007e28b801e86e30dc45724283868a0a0a1c3c36d08210dfe0be8a7881e305fc078429586e20fca0c7c17d031d06460be8190832f05f40cb41d7837a))) (q (q (ReplayFast.packedGroup 6 0x113c25685ed14e103962d885ab051e2d5205dc60f0172012c00e83d914be0f3c52981bf020a008446d81f30412272c511845d12e2015435784a4803b012c2ae83a9020a150c0df802111b6290c00d801d1406099410481ff144626a428e85890a0e02d430886730c4e2dd42be81cd088e11fc53740b5805a008446d829b00cd007601088db1486006c1d481bf003a294c05a805700aa272c4b8854107e60ea432140b58042236c069890f14860074529802111b6006c1d4802d037e041404085030c1e1a8432c4059856e117c30b401d8042236c00d804b075204142a181bf06de01641e9823d156e297c308860f08be19cc31380b906fa2d1c53780b51352080c511829b01ca25c405d890f07f200741bd894f088e00dc15580e90b5e2a9408e40bb809607b44e581bd0042236c00d802d037e00cc040801101d2253c05d823f04a213bc0ef40e58096080c51181ed139606f401088db00360d9401681bf072a0aec2358af70262253c1fc80e5006e2c4448740b58042236c00d83a9168e29bc025855d037e147424e81cd047e2dd44878297129e111c04085b1006214242c8801109b203a423d402d820a012c2a181bf0042236c01e803f0082010c20c89711396294c0c2826903da017c30483d3079e26a455b864f14be04f4040802c8097008446d8a650a2626a416d8a650096294c05a894f02ae04142a681bf00b22d8c304802111b60f3429940b594ca1a9c05a8513135229940258a5303d20a9c4e5853703f61a3c05c80fe847b008411e88da83f7299428989a903d2272c29b804b03f6294a11ec65d01a6243a0fdca65020a15340df805916c618245b98a43079a055e30a8a5e81ff195c0f08251056e0c04082854d1096162453885ef0a0e159c1aa831301d703ac0c440b594ca012c52981050a9a06fc02c8b63156e144c4d4802111b6051c05a8a430036144403386110ce62d1c5ba8a6f088e14bc15585d30b62288c538859102d217b423d40b58042236c4258105037e144c4d4803700b202d44878609079a035452f404b8a2626a4532802111b60e4402580130036005c00a8a43129e243c2988453071a108c20683e6816b0204298836d037a004407580ff03ae090c11e831304d602d2025c02111b629941dc85350a2626a40fd860f15ea012c0ab44f380ae13ca0abc1bf14ca14d401088db0772144c4d481fb0c1e2bd41cc845f12e202e40ab89cb071e0adc32b82510c2d14ce2998a428c2f015459f814482af144c0ab89a883f7008446d806703f618da289ca65037e02a4082857f0042236c424884d038a00643308a5300860ee431e80571396084c13c85130cbe019a289c513003218443078627017218e40e68657063a086c30b465f837e01540a789708c7b197c31e890e8cbf00840e281bf0cbe0412330c1c5037e041401080590c7a243c32fc0810d5e193c109465d837e020402c81050042236c28180410cb3272c327c2690175140e010850311b5190e01088db007e0ef231ec02101a2236a30bc5370082195c0f0828d067a096e12d863d060518560df8059020a008446d80d501c21adc487460980b21cb21d1c3a3168d14ce00b8b6b1606185221ec017078608fa0dfc1bf128d108e298803b0495108600d806687a3141c27d85b082af055c53241058042236c0828608877b052c0334105877a299401088db0796041216dc0411396055e2e982da820b041452981bf02ad0b6e0f48a22837f008406288da82af251c02c89fe820b29b41de8a650a66041401a8031148600944a741058042236c1e88a6d077a2994299802111b602043218a5f0c2e055c00c801b002e26a4521894f081a2c2c0828055009625c20abca6d0042236c02183bd14ca14cc30b8397084610841cc864314be0234424884d037e253c0ab80670c2219cc31382db148610345858b1304520cc431c8a771352131c298824a837f185c04081be85b7144421e41bf8042236c0218a6d077a299429981610096019c4b8860f05b6015407486950d42272c0df801106da1a8a30bc64314be008446d80430cd2185c28183bd14ca008446d80190036005c4d48a43129e14c4206824b08a7114c35246438042037c46d41fb83f60a6c51143bd8042236c1de863781ba280a07cc52307b203e2258c0390cdd03e601a80f8887b2dd457b84b1087a100c30184628c5f14ec5a5462b8042236c00c8203135115f614e857c8c17017431743bd8042236c1de860981a2243a0e3c547038d15f628d81cc8a07058403344a581aa243a24ec51d0cc1106601088db008207cc4e543f395fa012a1dec20914460a6c53681f3139614ec01088db008207fc4d4820914460fcc0ef80e704a209644b883bd128d0fce01088db003218dc16d8067075203ec1f98a5281f7008446d80fb075e00d452143f38042236c2a382b507a303144a343bd80aa2c5214dc02102ca236a0e3c3d305690076564801d14bd061601088db03ee0594511412f8042236c1d983af14be1ea452140fb8042236c1d483b3075e1972073c0490576078203ec49d08f5011625284e4805b10ac52181c51406243c03d841904660fe438e40218d52280c0108a53134626a40168013005e00ac0148a43129e243c1d6844b04662682016c0450042294c4d1807d14ca1aa4501802d07520ec41d68a5f1486148c07c80d7121d) (ReplayFast.packedGroup 6 0x229405e892c8b0f16142c346a5800a045a350c00b000a028a2ecc56b1055130e1cd83e6845f08bc2ec43838706130a133c5e904ce0b52159c03100660aca34dc69b0d4202f406488f485630ab429782b08caf195c3e2827d04f61eba351c5491581035606a8860850308741408248837b06f41ad46a190be237c06a89228d37217c42880c3112501de01480768d2b0a1c53e46898636176a342c5c10bed19be1b9811e8cdb04ec1ce847c8cd3127c254841a8ccf0ff4506422184420c4a331c43f151d0db60bf8291152902ee1bd80bb06d9198658a8005162504462d582b08207040c088801086db12d42b5836c862313e433341dd81720772112c30f06120c44112465f861e0c24157465d8522004232cc157102d195653b86550329089654c82250625195e13e827f0f3d195601880a28c9f065453b80311625192627e84f90b89190602d86408c8f00d41254643950a072231ec38308b5161e2c3850a86db024c216836c82af0cb40ab451b83a208620a9c00702a5056e296815a853f146c14f42d786960b5a23fc43f08fd080e1958202883b0f2c20e40e5809a03921f9c32907e500b6028802c82af131c0ab46238b9628922b9c3270325114e296862287d70ca41f54389899a114a01dc03b071115be0be83350bce15cc2b784ad0886142a31cc1950a26028a1c6c1e314b1056e0ad84cb071909ae198826a816b0d2405a4637861e0c1c0e88248831b0c6c0c6462b8082195a311c0390d3518661ee8b5a8c2f009c28e8b74828701440748167028518562938b0e853f0a7c0e6402587820092303c0270a3a2bca2f6c13d02e117765818b6a8b232a145794583876e113a132c265016d15e61e0844e8acf13fc2bc45658792113a2a6c3fd078a2bda299c5430f5114c6020862e8a0706dc281452b8c8e1952289caa50062103a284c43f08ad09ce11182728a0b140427c85b0871b14b4258838d0136065a281c1b103521cca229c3350bc5113e227880686fb13341be440f899a103a13ac4cd08a509c613a830d04e10e9608683a487db0cb41f644ef83c60b6216bc5c105ad13a62e889e289a3135c252c4c109cd127634484e688ff043422b446b827605d222ec4c11521114e085840f866a29da1b1c335154a103c1b1445184e607bc13b43eb897e0faa227c44f0f0d08ee10d827b0475113e227819d08461d3a227c1a9104d03c607e844501e110a61a28a9a88471304201c5fd0805106619182fb06b90b5e09e82d68807135c27343f3868e17ec1ae43ed8216063a1f5c5ff0bc90ef62ca80ea877315fc57443a18bfa19221cbc4bb02090e56297852b0bcd0df619a85e486f712d42ee436f866a064a1b6c3eb08050d7e17e817686ab135427443038a4e16c4283857885b70a3417182308583074415642bf8a520e3215cc41f0d690a9e54985da853312fc14c429b81760ffa135c4c104d50a6626b85f909cd09ae1bf8a770062025407e801084630c7c118419b867e134409585b903360b1c323862284c714b40c3424389ae03fa11fc5f909d508f622080f084630a8c2c186b10bb508b617f806902e908ae1a383250bf60d7c55284cd04821792101c1d1055d07ee21f847883db12cc30f41e9887e11520dfc359037b0c34124418d8966167c2ed41859642152c5674157822629da098c56b0eb104be1a3835c8253130433f410589aa139a07fc4bb09cd03ee2a88b588177186435a40b583c609b2054c60d085101fe2608aac80af13040ca405580ba0e82025c34305ea0d72016c16714290086018811d02fa0634256401d820a06fc025801d0c12294c0108541139607cc0fb8a0301fe015a010c131025e03ec05d8105037e00743048a53005a012c054802111b62124426805512e202d450180d300ae07dc4e583bd03720d9c308860f0c4e02e457a8af3071e0e5c1cc823104560b0415f81290606181c1f6807e80af06fc01088db01f625c405a8a0301a6243c04081c5020a083c02b864e816b04140df801d0c12294c02581f3041202d44e58a230c1e02e422e4055826203ec05d8105037e00743048a53005a012c054857f1092213402a81570c22183c31380b915e6073407f831d140607cc10486af1396288c487838f03be0a6411682b904b503fe08281bf003a182452981570c1e02e407f80550042236c0698b15121d055e05a8157140502d609780bb0096082405a8a2282af008406e88da82630074082804b0a8614342af412f820a06fc00e860914a6012c2a1812e81f726a4082801d0096149457740bb820a06fc00e860914a6012c01088db0026006400d8017002a18ac4d48a43129e243c51181bd03da0db404080fb1396098c4b8805980aa2a0200ec3a9005a0164281804b003a0f6452f802111b600644d481ff01c2280a02cc04b003a0f3c52981bf0042236c30780b900b2006400b80150c5626a44a7890f144607b404089cb08ba25c402a80e915a10166025801d079e294c30780b901fe2bd41ec8a5f075200b40df80bb144607dc4e58541071e141402c40ff805a06fc082825104d2272c072c54103bd02ee025801d0176183c57a80b9079e294c1d4802d020a150c0df85890a0e15942b380e5135207b44e5854108ba0e3c02cc39900b225c2072c0210096007416f86110c4e15740df8105109607142be820f14de13cc1a580e508a2)) (q (ReplayFast.packedGroup 6 0x100404686ef00fe0ee2306c4bd157912e62e0847c88c7134c380441f8baa0dac1b4841f0d6a1a2430f85990e121c3c37244278ae60ee61dc84b9096a1b2a1dcc5d502f60dac1b484630c1a0d9c0ce86cc86cf0d9c1b483b9084d02a62ea817b06d60d9c1b486fb0dfe12d426980ad0152118a31cc639015e02ac3c646398f9602b43b240538aa2014a173c2e505ce0b8c39142398c7208e230bc04d075a2d4c5a78616822f00c4342811681b30cd406c41c186620652014c029009e2c2c1358076819f0704067405983820162038c1c100e116fe0e085be838707040e145938382164a081c1c1020518ae0e0862a8b0f07042c3456f838215ba135c1c104d517760e085dc823f070408f450b8382142a008c1c100211b3e2608b28865f0cbc2d841c183821bb40d386da8383070436745f5869a17d20e0c32702fa0702140c2e9054d07560ea82808f5f151c02e8ab68bbf177c30a4371810a10141b8440782fa136421f840708fd1d1619a87ae8747006c1e183a28e0f13643834239847223d2399c3b710951c1e09e87328d8f0d0c38341e9897607a232ec521163d08961868224863712943a242e187aa210a0e1c32d0cb9033e26c8329068e17ec06786c6838307040e1831a85470b8414682a28beb135c2fa425784b2095c4d747f787c608341f04197899a065a3f8c21b15f11f9e0ac816102c621c23d3c15902c2053c4374637867218da367c6db033a1b3a3d2c90f11c91a6e21984e28ad310cc27540db861215a2069c06f03a6083a060c69b0182036c43280d311c51ca642588ac8b73002c00280a0825704ac17185b9067e2a32387c10f0fe110462ea84b3082112963bc84a5034e1fda2f9c521155d129625285730ffa108c3d244a58e521c3c2fe8779094a068c39444a58ae61ff42458481100212943ff40cf819e17ca3d2c48b10011c3e24988008b7f16fc2de850a8b23135c2fe83470be5129626a84a480330064020859103c101c6038806b00210166040803100b1033e2a585e50ac6047a066c0cd019d068601a8415049614b42f340598342016232ec1a10f4918c60d0865c8207068408145878342161a112c1a1044909ae0d0826a8adf06842b745dd834218c208fc1a1023d142e0d0850a80230684008407986ce2102029c05300f110f62ee843c8dbf00bc12745538fe61e9c2b587e682cb05942a9437380122cd2160c10b0581068647883730e1e06840d586de898b131430045f189ae17c21a5c34b0be9242626c81fa8de3136423b41a183421bc2383c2ef15b11b1e2fd8ae68343242438786c7034215cc48487070e1d068648481a10e1d1b4e0b5847c847308e411989f4868b0d14555451b850e146a1acc32706b1068636f81a10da5245e177835c86370d1c1894197866a065a153c31b054d18de18f8a9303d9080e31b820285a70a3c177834305a510661a38418921f02fc062885691cb21a406888e486e705f41b9490988061304478c6df033a1b4a46fc4d508f1236e4f58983047223ca436c2350c0d039e29d80e6816b0d2c05a484f876e0f2c1e18a2a909b1364256484b875a0ed445841cf804e073a422c3c1117d1c1e245870686e713041b946c789261b1a1b9c4d706e5067e3a8878b033e20322b3c4f90acd1cee29385df163d116622b826308b1178e28b88448a9b135c21c450f897e178a1e2c511078a2d2200ac0150a1e1532210c3c50841140e281873a90932a1430345e38652178a422c23515e5106608b84190239153e193818e8a87150c2a78212839f14740e748418a721812419c29d147520a625484a108a9209e3dc856b1051201e19182af06b5073e0e783809007000c531829d14391a9600686a4837b0c940de47f5804e15f455483808bc717fc2f147f1897629fa3f4c2e106a51ade2a3839e82a705f40a9429f85ee1ada011c023053d1f5e00c80028adf13342b741338a6e04ca070c00f022d033606f80cd10d9033e46880c51279030634d80c70182033c42a40db81c2036c4274647806a061a20ac4150c8d089e1138568855f0c2c18282ae8f8b003c00480a28f5f13342f347a5820629da159c2b3162518e611a8233121103662668aa5010218e2059c0b315e2036407188508e630244398478785fa043c53a46678cce285a323c5290c8d1cd602f8212811f024c04787348cbb2a6432e83128563133c2304111856204423b7c00d000a0472337c1a70edd0ef61de83128c5705f4315412f825e1e7a315c4cd0cdd04be09782ff036910763158b0508391d3e3c3874f0fe11e1e2d0878688ff131c23f412f8eae0c9c097479f903e1e060d387988e970264084818e81672bc442a80d71125001e0038005016502c6007800d0161164e1b985928b2b084410780750abd06262ca81888323132c08481908d6f04d435b473b8e9606bc0d3873a8e971d2c0ce87808f0f167c3f442a3862e0a8a0c8c09b03210c6618b83190f49176641c85d90f791d3e2d288328e6717045a145978b2e11140c442678e66099c3ef473385d20b8c3fa42a1851a0a8238ec00f00120282342c00f0141168e01480a08aa70edc2a085528b3b0d2c342449b86860bcc1ad430f8b3a168c24d426785ca1f5a05ac1e3016a09c41878266871b02d4187838c8d6f0a4c1c646b18a4a01ea2d6c4f90b591abe29085ac8d530f5423c46a791f6) (ReplayFast.packedGroup 6 0x6a60d481b08b13169441a454b815a205229ec56b1045140609e8a8a83f707ec277c3390fd112be52a8a3507fa241a080c13502010d7617f835c8883285c11a89d28707170417b84ee867b07b419e828d0fe1098e240881884ab10440348172811f0954047875e806b00d413141c388820e0a092c127024a1de20a9c4cb02a6070a24dc605109e1ccc422406183ca01b403043458ab61574285418f86460d12081c103031d092e191824a872b0af418d41b183621cf2129c05f04a50a86192849a84df14042d6422f8d46083a004c28d063a194c004863f05410896112826e8013175432886530a7a1ab41174005801200140a24293852612bc315429387760f1c1e488b0851f23241da88bc847b1d3c513415f8a96142a0a6c51b051e1c1c28283d10b11040614981010479052e0a5815f029a21e20a5c8a70296258a01bc335099a0e5401b41d383a60472326c48110610c0e2668a9106de0df418183888c7b1cbc31e871a883f135420f44b189621c7c05687168c8f218c065888e8c7b108c38945e78a9216720c4c1890bed15d618482230ca90cce19985750a42179a315ca3507862322302c84f0e51180e44a83c313b9176e0be833105d9126e143849a8a130c241ad443d85de1a7a1a2c2f90689095e3b0856b0f3909560498730844f089c12b892304aa246a129c50908ed089e4fb89c304a624e2014c0291679065e0cb822685830bf416040cf826e033a099c3c1026509f61e1843c84f70cd431542278f8e09ec3d841d787e2089a0cbc27d04fe1e8201bc1d7006e00cc0cb421f843e2132125c343122d00be017824a8b3b02342af459788e2213205ec925112a02f447b45718b4a1e5225cc13d0971153e28f86b08a870e6c2a2847c8a3713642ce4457805e00ac22b450983ce11e210bcac3042d13961ce806089bf0f8c1f380350aba092a10bc48b0a8e085a245c2170916083a26ec2130a862b0225bc0ab096d0c4e189821f031211ea26dc17708a60f92269c4f90d1912ae255821e899f19a423b44b7815a1f32258c0ab015e1c6210fc5970625070610f81c0895f0f2c1e088ae892312bc248877c895f02b405787628707041c1c1449d8a8e11f2249c2e50635124605587c2891714942af4485805e00e40b742ed843a2d82175c57107a21d12173c2ed05ce0baa241c27d0ec90bb617382ec88d71f34056876685db0bb4174872085d71c9c17587d488c72c9c3f1859f0fb91186230847e80fb127c03e44278a121cac213446184c6198a22ac4f90a8a092c1f244118276104204cc095013108b609d822c836f06c40db81a90e79104609b8010880304dc07e8170836f06dc26d81b4836f06dc2b981a909161e4a1ffc01100e211aa0dbc1b703521e0a0e0c095011612840e043f381f611ea160c3310581026604c8010877309e41cfc2ff0c990e162dc89fe86d70dac0ce879686d70dac1c284230ea90e1640e81a70f2d0dae41b81a90f2d0da6198874a86cb0bfc1438358861f042404c854e80a7014c18742db80a62dba15fc0530c090ae61ec845485630be428d41bd850e06f2140c5a105010a8e2d384b305b50a7e2a383cf073d014e1ff80528153180409740538152014c386429b80de0a7c034801083f72a5c151405380a61b420d5c40d02f1014e029848b0e09056e19a82bf02b60fcc0cb40cf82762a9404dc09701360042046c5210a3e1d12029c08d019e014c1b784850e15014e06781ab08fe0e14029813b026e004421f84c702fa13642568085074906ae067849108fe198c296810d0dee065c1dc864680a711fc08684d9168607ec029816e819f124c26386c9090a1b0c06786bd03561ae2046c08d09260a6c0ab84af0baa0dac1b486bb0c3e1aac35c817b05610a6e2498462811b06dc257836906d6175426e829b0d5611840bd808d057215cc36b429b811a12bc14d85730326043418a85db0b32198c0db86e90dd618f424186e685370ae4046c4df09ba12bc2ea836506d60da414d84610cd6100404684b08537137c14d817b093a1042258c48b074a1c12226c67708990ae615c84cf0823122c36c42b9828e12bc2ea836b06d2122c37d84110dc61b6415c861e893b2aec36a42b982f60ae214dc56b0535118e24586c0884f131c53f42bf807212c415f874487e710543a243b9880e04340cb42f185ea0fca0bcc335099a06840cb803908a6092c294874481530bc40bc86ef01520dee25d8402815302a4379837b090e1c0a1bdc4d5084e13041dc429b86ca0da425a829b06f5109e1ff86d0883f12fc2ff84e68773139c0bc83b887ff067436e417987fe05e437e44119106055c3604363847e17e41b143ff87fe06bc368848d092a121c38286c50e12101c1d243ff81521bd2121c4bd093a13920bcc179163a10ac05486f506ca0da414c8711096a1254362845d0dca187c359860307fe10042b5808d06fe1b820bcc0a90dea121c05486d1048617e438884270d8a1c0420884b702f2107c26986dc884f125437a42438486104638282f18152123437a42dd8412081c1f4426984d20b72147c28f05e20b5a054c6dd053202a21dcc5fd0ddd02a60d180a886cf12f434d40a98e22069c05484d70c1902a623180a90e0210b437e40a982f60dac1b483b90dd21be435f842706ce02a42088670877317540bd836506d60da425a84610cd6)))) (q (q (q (ReplayFast.packedGroup 6 0x3406c836f0a0a167206cc40f01fa0dbc0058aa5066a1334004836b035600241b5840f01fa144c1b7800d011a2a9419a84cd001605f426c8179031205a42a181a1041207dc0ca80d9025e064c2f584370b8e03320cac745081215ba0c9c74501b22c24138818d086e226c06f89f8831300241b5840f01fa144c1b78aa5099a05f40ba83ff019e0214426843708de137a0bcc4d902fa0f442d885bf15da19b4042809b052900d60868663074a11fc04b803482b708c42274097832205bc33e80970821003600682988257132c04d801107de0652078c4c7021a10fc1d2845708c210040b8813b0135003630081b7081e00340b6836f02f2056c079800b031220143f2882501e204ac2d281fb05ee1fea0c4c439052500360db840f001a059c1b7817902b603f4289800b154a0cd4266800906d605f40348011010a020c42681e30312064c13341e3869a0e0c2554189832e0a244ea8579139d00de2f585c1077900360bc840f01fa002c004836b006e0cd40be84d9042a0034144825d04be078c130818883570e2428283d1023e19b404d830282f300241b5840f01fa0dbc55284d9047205b40d5839d013605e422a41ab87ce06ac1f2423980120dac20780fd0a260dbc55283ff010a025c010817900ea05d423783e4846327f41e5889a845b1674550849c843b0a2439a41c1836e16bc11e41a1827a146c1c1868b029a1d120c9c5c10706065c14489d6831b06dc32b412f8f8a028c0418312825706dc18c40f1836e1ed4402400d841e179c10c400b80160cc4214800c81c7136421340a981fa04dc0b7406b81c6032c49d400d80160c3c004836b06ca08b418580f1016e0702005c00b043a02a4004836b09aa13041358a7b16520cc4004836b027600340be834d025e0c4a030c13b073a0182005c3310152064c09585af098229dc079800906d61354273826b02760034005836914f62ca40978435016e19b41ce806b07fe13942f4847903ee07bc21d83e506ea060c0c6819b83da1fcc2cf87ea831b02dc0cd81a10fd612cc226818c83db16942d081a70f2906860d081a7090624a4502842513dd068618b81a7090607ec3ba419b816e069c241847b1251060e2d7846309221034494412f8b8219b421a412b80120dac054826b066213041b48a7b03260dfc59484d503420bac005800906d605f421a82950cda0e74035823907ca02342c940a9836e1e7a004c009015204bc1968428815302a4004845d069d02a613a80098152108c0958009067504ae00487e081771dcc3ad876b01761da2080c7e30fb21f6c05d87a2815b07b440c40298ef61df405d875c8013002421180a8801300a40808abb030602b417485a1034e09fc252833900121d82056c1830152135c0148783094a0a34171812b0336191405684870d5a090c30f84b51015060e054827b0306069c3ce4183815209ec01487f90f0a0b8c146854b03350406054827b00520c9c131812f03060ba42d08481046213bc18d87b906720022014c0a9025e00a408081a7096d08c62d082e9098205f41988a7b05da29dc14580f3090208c425a81a70f110406054812f04c600a6086810103260e942688307061200a2193c481106900a61a481e305ee2a0c16a8a7502ee026c2f4802904ed02a609780a9064e10a2153c1b70f7906c60db883880130c7c1a98009054d055e29581568013126400440a9836206dc054434f8c020a62140c1b70f3106c60db81b10f36069c41041b18b5a0dbc0db81a709021e42097c1b1084606c422e812f05020cee0d38770850306c422e812f0fc106c60db8481036215cc41841b1836e120409781b1065a0a040d381930f210a060db8658836306dc3ef81b70cdd019e1d48066825f04bc29e83a506fa06c42608b1b1576043422d84d70eca0d3c14484830bae0a5c140863906e10a0619d8281096a1e2a29ec45b096f12043c9445b834e0df2054c5d70151103606e886a86fb04bc21187c7025e108c3c1812f084602ac09784c10362175c14b84d704c6043455d83a51636065c14483710af6198449387b10ad620321b8c5b30486103405b845b123e2a7c1e08924825f06dc0d885d7025e18042b9864c845706dc40041b184561e740d381b086c706dc3e8422b84560a5c13dc5f904f508ae0db8781036308ac0db8327084606c441c422b836e08ac1b1882109ae1834243880886c708ac0db8363103d09ee552836f07120df429384cd02fa135c11f850507a216c413d8aed06e217c214cc1b7025d08ae14b853d053208ac0db8573016e108c416879b086e1d3c2d7842d096e24ea115c22b0c090a6641182990b5b06dc40f453d8b5a14f414b8605036e15ec2b984230bb220b43cd87d30f7e16bc3a780ab0126243433089448c0b17ec181453d8b5a065c14486050c561e1440d87c90af6203c3d983a5015614f433089268c5706dc1b7862b102d18162d68289032e0a5c22386050af6203c3d9853d08c616bc50046058c0a18ae2fc83028c0b06dc40845ad836e204c1158423105d11ee23d876684ff09fc3b043ef86120fba277c27f0f7111ae235847b815e02ac3c74455886e0fa20a0c051028103c620880f1002100160028484884f17a423d41a983521d5a0abc31709dd054e0ab815286bb131c21342398aa2115209cc239000501c60388139002106c61a385fb06b9) (ReplayFast.packedGroup 6 0xf9c22781f703ea0432055c3230879025e097808c801706d400582ff0261002e055809703620d3c06c800b013208ec14382a6801702ac04b834f01b206c42ea8281035205ec441800a812f0a642fd8096815702ac098c34f012f025c0ab40bd869a161c11240ab868e0d640d4409784ea140a005c08d063e02ac11585730016025c19e82a6815702f404681b50352002c153831d02ae04c41a1835901b2086c2b980970b4a0a041a080ab04a209e4004836b02f602dc16b851b029a0a2c2bf883f04b502f60da8131017a06a20abc00d0a0504c609882f30b5904c617b81b30e2904be2d08588825714ec5bb412185f20ab2049c09101261cfa05dc44b0175043608683c9078e0ec445f410d851e0f2c1db8a44808b127c022410b897e0cca084ca0f142e0fe447e4101894219d203ec07d165103f624480ac81331e2c0d38099101a03f40ce878a81fb108c3a840f3887e111408d40f195d206142c840e3904e1eea06cc28501b20d8a06dc8e702ba23f206cc28508461d040ce876481af095c3c540cf8e7e04c43a840bd8012042c2f6836a81770f0430e8679015102363b8808d033a1d0a056c1b70c7902a60db8496813706dc2184099836e20aa04bc1b71061025625e84e6811b06dc3f784c1012a1fb426a808d09cd025604a80090e4902560db87ef034a108c3f0408d8bfa069c3f040818102168a01dc4c11522003201bc4d50c1900d628f86968053002c00482fd0582042c1b5829107da0da404a82550131003601a8029001a00241b58037098210fc1d28457080e118201bc00906d600342608b290052033c26a803b001600dc12180d9017a069c3bc87930f3a1dc417286368077146c17084b8806f0034004836b0982035c01ac075005100ce0cd846280530034004836b09aa00cc1218029006a00dc0d3848d0f2500de006800906d613540198243005200241b5803501b100ce004836b001a026c014c00d005200241b584d50c1a130405b834d02fa00cc01b813b0112213422184710bee16141a24033801a00a4005800700120dac26a860d1626192c06784c1165200cc2d7817d007604ec0b480890b2e018201dc00d0052002c003800906d613543068b130c9603cc260864f062a0c1c0678b29006602dc01d808d012e069c05d85a10ae1025e0d380bb04fe07ec3bc408d801a192c07980cf0b5e002c2bd810108c6023448680d111b100ee1a6851b0b8209a2014c00906d600340148191015204ac09d8175019e135430680350b5e090c005803b0412123440c84ef01c6028a01dc00906d600340148191015204ac09d80cf09aa183401a809701e6090c00580ad007609e406c863b01b61234071c1a70eda16843ca40db834e12343b681fb0eed03662468818807716bc24680db03ca084c01d881901b213bc2e7860281b716bc0cb818302b6173c0f6895d124a06643b640d982b602f624684ee815b0024280836a80530034004836b09822ca421a800d098200241b58b2909aa00a4067800b006616bc01b80ad03ee05a453b8209060a0c2413681970306066c05140ad80120dac0148037027a003426a84c11652033c1e9800b09ce05dc0848411015a015c184808b07e216042ae85be815b15ec0be818b153a020c426821f088617bc0eb8344806f0034260800906d62ca41e980cf00161354273857b08f211f425484430bd217ac2e0803700ae036c1a24029801a00a4004836b0137130406b403780120dac26a800b02de04240be818b025d00a6067800d00120dac26a84c109ce2ca4005857b006e04f401985af0052192c02b80bd01e604240b48305061210443d2855300c216d42f4827704e6076413c808d034e0ba43bc8339051a055c162408d90461294151882680c303640784033821a10fc23f835d079a11da014c00906d6002c00684c1019e13542738037027a16bc0198251069a15d4030817705be11442f48029011a026c0d381ef04fe02b2046c5cf0b8e023204dc09b0b96254446e841d139902b60bc809a8053002c004836b019e16bc01b813d024204042318823013600a425280ad067e0a3435584f70b960b1a030c4c100120dac594800b02fa04240c58a9d043d00ce0be800906d6002c00684c11652135401b8033027a04ec144821902d229dc26e8213060a079c2fb4033807600cc1f28a9d08de213201bc0cf001a00241b584d50982139c054800b02de05d4084810d006e015c1828309017a0184228801101c612a404540bd8b5e065c14480bd0b9e028e44d80c5125100de004836b001a05d416f816f021a042407980cf09aa130427380a9001605f40c580a3010600dc23e80fd0c762a2c1898337069a065c10e8353038a194c31f81a7017607b415241798b96281a07ec00b001a00241b5816f0212028c041818b021a033c26a80a902fa2a2c189834d0512060a078c623143e173453340d98b32171c31185d11441035e21a8b28819f09ec006409b91aa03144a0408d91ae03144a1400d801600241b5800d0136023406780d70cc611fc32e83dd0c321b4c07840d7841a06dc2d7874f0382082c1338a09027a063406b829b071a020448840cf801a026c300808d80120dac2078167011a01d4116409b8532180406c840f01fa00340468aa5001600241b58aef02f21d142ce8aa109b2151c2a4856715c6033c57d809a82f3)) (q (ReplayFast.packedGroup 6 0x32428b801f0ac2006431285b7057d014e02081c1110a224444e86170b8e223c44f889b0a4603e42998a8910a2226427f8053112e01e6205856c80a7150402681b90a2e007c2b08625017201e42db81e0809301042a28049112206943d4888e809315142c181d70f522762020c0411126160c4f4404183561594448403f93de171c4f8402b8a8e005410681f700562214592888f032a009c28e8893038e217c2af851f0a42225c44d85c7113a227c01f85e9113100fe0dc853b02561584319861b00a62612015c1f703ae00ac59289aa805700ac0eb8565002a06e459289db0a8e2a244f185c713ca157c28f89df038e211c0fb81c102b600fc056891f05fa17a44f082710a7604ac12c85610c36014c3e0403f8a8e157c27e8a89105202b417f82f70b8a11cc0f484c48057075c59289e6802b00ac43e8015033615942c181d7130e000c4c189810a8e1ea200ac03f005621f40b08014807f00ac43e803f0082010c4aa897b1306026c4bf81f7130e172c024409b805621f4020897b0086260c2aa803f12aa17442e6898d15be263a00ac015130e026c4c183d3000600ac06f887c8147040420b409b8056026c43e40178866002a00ac5cf131a172c4c785d312fe028c07b8955132203f4015887d015a005c1e689810036144405d84211296184415486730e760f140f28989088e0fd400a85af11da0036005803107d6003438e811c802f173c4c685cb131e174c4bf858f0aae03f4015887d030a1884296894b002e019c309867b0152111c005823f0b55028e015887d1306026e05180ac80930e9c4c7402b8092049c04d818900560f744c385cf0b9626344ce898e813701240b1897e809304b40c4402b81fa009400181891302050c1eb89871322174c28885cf0b9625fc4c6898f00ea03dc0fa895512f614dc02480bb129600ac154873b13120fdc0f786910d1e1a4c33980b909e207b40ef809b088e0944057811b0162245205dc1490175050e0c4802500ea1fdc4bf8163015900de01b800a804b06241ef89870462062403a80ad03ea00944bd412782b2252a012c18907aa260c02683df130e0f6c4c085110a6a07bc012868f129602e457a838f03c60adc093845f028625520c4c189130606cc4c3818d041a25fa0c6c189130606cc4c381a51302148c55085cd131d06265ac85470aa2261c2e5898e82e713e45ac412d80ea02b207ec0fd130e172c4c78489025a02b207ec00b036a117c07e821303122554233898307ae0f4c43e8173031a25fc2e8898d047e17cc087865c83130624119421388be263c234846512aa1ebc4c1412d825a255423389830aa2261c22f85cf0ba626344bf82f7159504b64c3812d042615444c180a3046701d443e412d825a06cc4c1421388be261c2e785d3131a2b6c4bf418d8146260c0c6829f130106360c48955007e028c4c18547031905ce0c48955007e028c4c183cf1302151c0318173031b051c17b83a3159626320c4c0a3074e260a051c583014606344c080430722018c0a3823707b2261c0058535047206244a5801700ce183c57a81e30466117c4bf82cb042508e611b818d13020f643438986846f037c001423385be06344c0839100c60f644c3800b0b9e10cc26d898c8463174c4bf40a3801606344c0898f0b96261c1ec846507220dac26a80a2831b0e440a3818d131e11941c586650b9a19ec4bf836b015211f42258169129506361c8806306ea0f942a2800b0036010c0a3855d0746019c4c6860f0c26163c57a867b0a1608c40f180a90a72111c4c585f30ac612fc2f4818c8463117c23385c512aa0bdc1688594820b1304004810506d5057e2c7815e845b0c94025422b89ae002a10ac19d042908963a481a70e71087e10f81ab034a28ea10fca31032a292a10ec4bb08b1036625080d88437069c0c542198efa06bc39b4215835e1dfa0fdc9ad034a26aa0f7c3a90ab102a61d480a883db0ea41bc41e787522dd20f2c3a915ed078e1d4839881370ea404d41d78786113a0e2c42f089d0706246844e836f0efc22741b5890e113a0d9c3b5089d06c61d9844e83570ec422741a9875e113a0d2c3ad089d06861d5844e83370f2c227415385f2054a090c323024104ae023812a832b0eec2274193811a080c3d84191832224d406288c88323037c433418d8bca0cbc2f0418b8e9a06743c1418987ca0434219845280cb019422740d5897a002a061c6a70186035447040ed82de03b20c2c29307d2113a0c1c3fb0ccd05f625f800a82f70e4c22740c991b6032447782351209032611982371335030e06480c310a505e608488f907ee23ea0b5c49b089d05761bb844e82b7125422741578bba002a0a9c28703a2201a0a6c397001504c62fe800a825f108c0054103820629a42e58a728207173c2e38a6a81db1e9c05640d9894e139a051c04508ed016e06c82c90146016c0fa80ec80b7136402d825301de04fa076c0ed0592016c0f7834d01462cdc09f800f06da040c04f80b28207003c19681530f8a040a076c0a301b2136409781ef161a0b241a3864100b603b455f813f0166132433f85db09961f12097c0a305920c02051c0d909b207dc164805b02d604bc0f782ff05fa043423a8ae309e600342818b2b047e16bc06685c700d701ac051410d821a0f9c227412f9582017c261810d089d03665bc81f703ea) (ReplayFast.packedGroup 6 0x4c00a8019003e008c561807680472234062891c803f006400a8013041607e44d880cb1239006600a80130aba10d41fa843900021494291852109f2143400f820b03f22d6400c81fa803f008c00f86b70c1607a402388871116217443a84490259011e0eb80c51231007e00f8919018a221a011c1f31586007c32380dd0b06276200ac4f90aba0ad400985230a3e008c00a804f008e22b44db80dd03e62762023c55d0a42148c27c82b50046147c0008015009e01942c18046809f004c291820b03f200644d54015886a10e425e8a33002a160c45d402389f2157415a8013086a0fd400085250a46148428681a5003e07e44d985d11379007e0eb801f00c9004e2ae80010a46148427c802300260ad40278065041627bc0d289e2809f148c27c82b5009e082c2e88056809f13e415a84350a4a148c02781d70b061744505404f89f20ad41fa850d003e011e2e888a0803f069422488810fea228a009c55d00460004291852109f2004c00f804704162d640274047808e075c2e8892a808f1744430401f925224c410581d710d5004e2ae8439086a12f400085230a4213ec00980bf018a011c454806510b220f42e686b7003e11cc46e4047887210d425e84fb036a17442e3836b1076214c45088ab003e069423988a28027148428f855d08720224009809d09c2008c0ec84350002149429184f904162d641388057018217a42f780b504da197c11182e7007601bc04f84cf004b06d41b54013808e02742ae8439004610d41fa80010a4a148c29084f90a1a0c442488095025618cc31380970026082c012805705d2073401384e8802704ac31982590a7607640dd80010a4a148c28f85210aba13e4286848b051208a4085846b00ca004c2cd80b0812f2d6435b8ac70c16085c0f48175051212c453d86a50fcd025604b8b590c1605d404a4097812e082c084806502b60e8c0d288c2813b157421c85fd0111025e4f681a513c102560a584b08113157421c8435097a1534273407780ee160c0eb8a3280ef231c0d288ba80cb019445b81a5118901962c181d71461015e4e781a513a1013e48f81a51241008e0ec855d0a9a10e400c809508690056027801480331574000852504f2083c21c8435097a006403480c88033157421c80190002149413c820f0bfa008c01f803b00ee015a011c55d04f210d405d81970a9e027401f40198aba00042928279041e013c28f8523086a10e425e801593fe022420d4013802629040d28a508027004c5168a0f132e039414e864280270694224899b14260a740e740018002032c00a4001802615740eb801300ca00040e38015041a149428f85210a1a216c434801910d5004e00a80dd00ca00040e38015041a148c06588628003000429180c7002a083406e88ac80031574290851f0a46149400a80c702b20834286816310fe22dc4598235001605e404b80130c66189c01181c910e60a5c08c84230001004e02680e50c5e094418888b4800315040268301056e078431986350c4e2cb40118af310e6004c0008b1710ee053c4d3409782f2002c28f8523041a031c0b18521116e0bf4093809682f308340b180c70a46002c29088b703d205e417b86490b8e22e20bcc5210a46002c0f48163018e083445b84fd09f2171c45c85c505e61c6a0b1c55d0b0505660fb89b7041a160c44340c78aba075c00a820d0a4a147c290850d018e220446288c10033009c00c40c78aba0692032c5250132083429180fd000600540fb851f0a42157428680c700ca056446580198bc611243168acd07020064005415983ae031e0a48a37115e26e42f18625017214c451c8609018e24ba0a4c149115e160c514414983ae069445e4143828628da08dc9b9035226ea00ac2090a4a157400a40c181760752051c215044901960eb88ce80330fd40fb8209041a0264292851f0aba10d400180650452153c30386250172030400c811b01460c440ea8331070a02ea08dcb290d6d006629180188183157404c820d04120194085854f07ea10d427c84c1097616e456380e30aba0fd421a85210a46083427c82090a9e16e456380530a4a026400182290c0e189405c81f70a3e028c18881d50656025a051c0a3117a222419088cc814706a408d85311375019629283f5086a000c291851f0a4213e40a4812707fa0fd421a815d0182028c0528065046a038e44981a913d101961fa84350f6e038c0f4836b001205ec05680651179030615a8ac70d4203020a4c9f51196050c15a80c7126d050e52381a91195028e42a81a9120502662ae80a3038a0262096c1990f25028e28f85230856002c25e80a2824f17e4341411b835206dc524405380a6292c46781a9147504265178583116903f600187d7004e22ba029c053146206c445b4053836e014a07cc109030605e207bc0f7147e159445d40f7832a075c46940eb8a0e03ac11040df91a606a452740c988061c6a05dc3050a3102c62b082da815f24042bc890681530e7c005409b86f6002a004c00906d501e651e8a4d0352234200fc085003d014e46281a1119d012610c81a7033a1d1a020c3b9001500fe10d818b005706bc39e401f880a0a5200cc0190aca065444740199126075c4ed4015802a06e4015820d03ee010402480530b06075c4f8803f135a2764290853f01f214cc4f988f313da2a2427f807913d6))) (q (q (ReplayFast.packedGroup 6 0x5d40bb80e9013600e4098812f0831010603a80ec804b1e1c020800300490106087835e807b0c34284403b824a1ffc0918796806b05f408f40338a8a0372017c3df01c9008e06a810a8007025400180d500ca04c40114003800601d40378187049e05cc01e4003800601d421a80d50216008a003c12f0075000e00380b101fe000c078810901ca067a011c03b007d002e47f85d31215000e03a83f50dbe001c07f81c50006082c102800b02ba008c03d85a30106092419280a2804701d407f800707ea1b7c0e2800304160814106800b02ba008c0528093027203e447a87ab00820b943d6400b87ea002c480807b0125002e4ed8081019624ba001c075038a0fd436f80690006002c396802e801701d41fa86df038a000c0348a35034a1cb4522400380ea07141fa86df0046001c07f800b0006021c04080af095e024c048802f0af22b0c07d89b9147a00cc10083951419000e03a81c507ea1b7c01a8003008a0124561802f034a2912024c3f50af212bc52b89bf126a029409582291091011651a802f01f6172c51e403580ea07141fa86df03d607f413882270f9e057431c892e801701d4034806f012a0044208844507e6002a019c24d00f60c94103874d092603e2017c1b30af228a200fc527155d001e05c807702fa0354003802f09a6005400f82fd01c5007e03b80b902fa0354017806b0162001c09684d3002a0f8c28085df0af600d402280f101fe02540ba83a7003e2b8c1f18175074e02dc06185cd0199007e09b8095048201640188021048a028400f82af04e6017a017c0b90162001c0968077030a05b40b3807d0d3a039405c80d501fe072c0cf842d0091001e0038077016202e406a85de800f001c019817101720354058802f02fa01ac02d83e1009e174410f406b89a601d400a405b88ea0182019c0b101fe01d417f8128800f05bc019805b021a11d405880b9070e001c06685cb0321016e01980b1082a05dc10480b2806705dc0b7805b017203540be80b1030a147c30a84d30aee157c17f82fd05ba141c05e80b7006601aa071c0b902fa025407180eb0af504b601c838681d701d40b4807d0bd202e4058851b0b7a17ac075848500620b7405940eb89460e1c0c282dd068a03ac12380b28253070405141278456037a027c1270356013a093ca0d034a284201ec909087e059c093400b807a002a082c1050015049e10e800a8237196c005410b8806002a01dc03b00150426340800a81b30364005410186ce002a07fc6cf001501f603e800a81fb0d5400540f7883e002a022c045001503c6080800a81cf03c400540e5961a002a071c60d0015037e07f800a81bb164400540c989a2002a063c569001503160f4800a818304a400540bf8a1e002a05dc45d001502e6594800a816b0e84005407f80fe002a058cb2b00150276590800a813313b4005409795d2002a04ac4d50015022625d800a80f317fc005407789d6002a032c4e70015015e271800a80a71304005404f832a282a026c6af0571011e1f2816a805f14a4017403d888a237a013c18102fe0042011c4b9027a2b0c2e082f705b100060008aa0803f16540008210803b0c8c17c869503a20abc30a8012803323a40aa88fc802b00042af4013850e06fa000c5250132004c00185210a46157400c8ac303f2014c000801f053a147c0a181f300ca08d400a800b0bfa0d440c94019802a149404c801300060004291851f0a42157427c8019142e28dc52e89c1004e15f431280b900462d6415a88cb126e2da405a85e90039008e00080990026147c00c8a170a42297429280030a4628dc013857d0c4a02e44e0855d0286291c105804d01ca022431780568033005400980010132149429185210aba011c03b83110bd2094401e80190046013a00cc9d3141a284410580188047025404b820b004601e431282bd0a7e077204bc5c913f502564fc820b00a500f603b831104a200542f485250132004c00180010a4614842ae84f90a1a2d6415a86b7158e182c07e845f007a025404b86330c6a189c27a81cd013a28644b08a1b0a7e163416185ba812f076c0ef853f14360aec4b54077808e149404c80130006000429185210aba13e4286809716b20ad430580fd00ee02c405d80b5125a24e407389128177075c44440b58256075c46640b1937228e4095892e80ef18cc31381cd00ee18cc31381cd013a075c452409d853a233c062893a812f0264291855d0112082c0a4408993b606944f44047802a149404c801300060004291851f0a42157427c850d04f208d41078b59008e189405c8089012e094405b8226812f09e411a80470c4a02e404b89b501ca284204bc279046a011c31486990c4a02e404b80e51452292c524829d02562d142098933011a240c1fa82030565025e4dc81a51375022627c8b59062217a41288089012b26d44e285c9138d02260728a4d142217245254047808e072403bc8331419015e128831114b5005604c80130a461574005801503f22b0c02b406581c6276a02bc0df147d005600980010132157400a404f935e046c1058888808f009c30384410afa27e411a8a5c8047000c07e80530afa007e5068a11003306a445240158a4a000c291852109f2143451f89c91006009c0e6862501720054188825101ca293c5ac80f6802b17d453080b7025624fa009c5230aba) (ReplayFast.packedGroup 5 0xa6244836a804304bc003871a803b0744090401b87e2008200bc22b0d51000e22f8002800300040d68758800306b43a985a701ea0a5c2d78001023204c44a940038076000a008c14f00050036039806d0021002600080ac8007005c43d8003015a006c4ac800d005225b41ed8967001225bc2e9848f12ca07d4099895a803700244b7801710f608042e98964802f018c076800912de018c00b804708a6173c4bb400d805210d44b64009805225b4004887b005225b421a800d02c202b4000802912da0f644b3801b07a625a402181f3041207fc033895b12ca256430881650a3a189c1288ad515e5003643d802912da10d41ec896700360f4c4b48043001a25d429c855b005e007403389770c1e2bd41c581e312f2117c2c785c504560d2a00ec02912da0f4c4b4804307b20e8c4b3400d92be21ec01780ad005225b41ec896700360f4c4b480430746019c4bb86110c1e19cc3138af5071625e400e89730a2a21b413e81e503ce25644a483fd088e0aac475800d0be500c601880e1013d00a62158076802f21ec076801701a223aa010c22b0959005e018807710f6066c00b802912f2173c4bb802f015a04142e985b901421c744b28ab9010a0aa404a814d08da0082017c16110f500a61e985cb12dd009604a8100803b158c00e40238b1e0272002c01700090076293815e80130f7c21a40038006002400ac001007d004e1158056800b035405a400181ca000408580d500ea10d2000c0a9000200141ab801500ed00060028001002605d402a810d002b008c21a4005826203640008015021a005c02380130012001417a822d009605dc0ba80a5061200e409a807101160a1405b400580020054023801301ba19240858005013100560098009002a01dc1e6801d004a010406e82fb00262ae411580df0edd009617a82fb002600040b4805d074e2adc0a280ef02361414081401d802a004c5bc817702ea03a402e83a7028a0d0c16a830700950056009835702ea017455b83a702ee03a403c8b79028a0004363826f00c1000606e80a9002a0bc40728001002e0a14143857b0026002405280b700910056009828501cd004e022801300660052009c04501ee004c0448025016210fc1e983d9009a1bc42c780c480270bfc022802f02ea04dc09e813b02ee00dc07b80130af600a400e8283050e047435180d2802701140178175026e05dc01b80f7009e00a4192801d03a6004a027c04f093e042a027c0e5008a00bc0ba813702ee00dc04a804f014a00c454e80bb0041013e03f8045005e00dc07b8131012e0d8413280498f4a033c0ce80d6808b000c17f8175008a011c23a80dc808b)) (q (ReplayFast.packedGroup 4 0x340a386a5142a005c018801902ae004200cc0c702b5005e58c818f00160ac41508287045d004e58c800d02b6051c05f8153024e1a940188a15018e004600a800b011e035c2bd88e910ae054447e400d82b6049c58c81470d4a00341258abe801b0094008400b802a2c640a3815b001602fc039800f0052003400b82f9002600940648153022e035c2bd808f014e006200bc00d0052003c0ad8073028e2c5c08c80f300a6005c05c401382622c62006c00d1631003e04d8b18801b0304010400b802a004c0ad80230066163c58c814705f200d400585a9003e003400781070522070c2d1801d0af600b2006c43f011201b40398027001a00bc00d850a805f0e6c2e1813f1211007e08980c0801700d458c801305f2008c019815b155e007c2f9852f0262005401280c9037a023c052800a80272c640118033005e022421f815b00e6004c08d813102b6051c07e80c9022a005a011cb190136008a01ac1571631004e1ed872b00f2004a016c08f01ae036a011cb190066008c1a1802f064600b416982ef026207c41ad402d963200cc017832300460d0c2c7814702820dcc02882cf005a0b34007817f015618c408881fd00f200f2017c505005d00ce06e8b18805f16bc1e8832900f200d2010c1470e25005601081a3002a02b2003c0070159) (ReplayFast.packedGroup 2 0x5400187830002001c00a802a80070024000c00b00061f9c58c81570182003c00082f90119000e58c81310006051c0028127023100160978b1880072c640978127001a00441b58b1905de056c0a386a50b16000c0028b188023049c00982ab1632)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16633 : (runProg 6 (evenMask 217) (s16633,get4 s16633 0) p16633).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [60] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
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
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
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
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h44 h56 h60 h64 h79 h80 h84 h103 h108 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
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
  have good : Claims4 f s16633 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5698 u56 56) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1029 84),Z7679,(R u84 Z1029 84),(R u84 Z1029 84)⟩,Z1946,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨(R u65 Z221 65),Z6797,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u84 Z1228 84),(R u60 (R u44 Z2245 44) 60),Z3738⟩,⟨⟨Z489,Z6993,Z489,Z489⟩,(R Z1462 u124 124),(R u113 Z2512 113),(R (R (R Z4635 u56 56) u103 103) u120 120)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z7502,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1737,Z2803,(R Z5263 u79 79)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5745,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1077 93),Z7721,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z1989,Z3427⟩,⟨⟨(R Z295 u72 72),Z6829,(R Z295 u72 72),(R Z295 u72 72)⟩,Z1329,(R u109 Z2315 109),Z3854⟩,⟨⟨Z512,Z7109,Z512,Z512⟩,(R u29 Z1509 29),(R u113 Z2550 113),Z4979⟩,⟨⟨(R u16 Z781 16),Z7542,(R u16 Z781 16),(R u16 Z781 16)⟩,(R Z1813 u103 103),(R u60 Z2959 60),(R (R Z5427 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6369,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1137,Z7760,Z1137,Z1137⟩,(R u109 Z2116 109),Z3566⟩,⟨⟨(R u8 Z356 8),Z6851,(R u8 Z356 8),(R u8 Z356 8)⟩,Z1377,(R u109 Z2359 109),Z4095⟩,⟨⟨(R Z560 u79 79),Z7160,(R Z560 u79 79),(R Z560 u79 79)⟩,(R u29 Z1567 29),(R u49 Z2591 49),(R (R Z5111 u56 56) u120 120)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z7607,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u44 Z1832 44),(R u127 Z3044 127),Z5514⟩⟩,⟨⟨⟨Z139,Z6737,Z139,Z139⟩,⟨Z1181,(R Z7814 u64 64),Z1181,Z1181⟩,(R u44 Z2193 44),Z3642⟩,⟨⟨(R u8 Z372 8),Z6890,(R u8 Z372 8),(R u8 Z372 8)⟩,Z1414,Z2469,(R (R Z4355 u56 56) u120 120)⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z7345,(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,(R Z1657 u80 80),(R u49 Z2682 49),(R (R (R Z5218 u56 56) u79 79) u120 120)⟩,⟨⟨(R Z960 u20 20),Z7648,(R Z960 u20 20),(R Z960 u20 20)⟩,(R Z1865 u108 108),(R Z3205 u125 125),(R (R Z5604 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5715,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1033 84),(R Z7686 u64 64),(R u84 Z1033 84),(R u84 Z1033 84)⟩,Z1960,Z3320⟩,⟨⟨(R u65 Z233 65),Z6810,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1251 u72 72) u120 120),(R u60 (R u44 Z2252 44) 60),Z3765⟩,⟨⟨Z496,Z7011,Z496,Z496⟩,(R u93 Z1486 93),(R u113 Z2519 113),(R (R Z4679 u56 56) u120 120)⟩,⟨⟨(R u16 Z684 16),Z7507,(R u16 Z684 16),(R u16 Z684 16)⟩,Z1760,(R (R Z2836 u103 103) u120 120),(R Z5278 u79 79)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5798 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,Z7733,Z1095,Z1095⟩,Z1999,Z3491⟩,⟨⟨Z300,Z6836,Z300,Z300⟩,Z1349,(R u109 Z2322 109),Z3868⟩,⟨⟨Z528,Z7115,Z528,Z528⟩,(R u93 Z1530 93),(R u113 Z2554 113),(R (R Z4998 u56 56) u120 120)⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z7559,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,Z1818,Z2992,Z5441⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6681,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1143,Z7772,Z1143,Z1143⟩,(R u44 Z2150 44),Z3589⟩,⟨⟨(R u8 Z360 8),Z6857,(R u8 Z360 8),(R u8 Z360 8)⟩,Z1394,(R u109 Z2363 109),Z4115⟩,⟨⟨(R u44 Z569 44),(R Z7187 u64 64),(R u44 Z569 44),(R u44 Z569 44)⟩,(R u93 Z1590 93),(R u113 Z2605 113),Z5141⟩,⟨⟨(R Z905 u20 20),(R Z7611 u64 64),(R Z905 u20 20),(R Z905 u20 20)⟩,(R u44 Z1836 44),(R u60 Z3056 60),Z5540⟩⟩,⟨⟨⟨(R u84 Z175 84),Z6743,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1193,(R Z7841 u64 64),Z1193,Z1193⟩,(R u44 Z2199 44),Z3651⟩,⟨⟨(R u65 Z434 65),Z6927,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u60 Z1426 60),(R Z2485 u80 80),Z4519⟩,⟨⟨Z594,(R Z7369 u64 64),Z594,Z594⟩,(R u49 (R u1 Z1678 1) 49),(R Z2731 u125 125),(R Z5238 u79 79)⟩,⟨⟨(R u84 Z1017 84),Z7652,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R Z1870 u108 108),(R u127 Z3242 127),Z5633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5727 u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1037 84),Z7697,(R u84 Z1037 84),(R u84 Z1037 84)⟩,Z1967,Z3352⟩,⟨⟨(R u8 Z262 8),Z6820,(R u8 Z262 8),(R u8 Z262 8)⟩,(R u93 Z1286 93),(R u60 (R u44 Z2259 44) 60),Z3794⟩,⟨⟨Z502,(R Z7035 u64 64),Z502,Z502⟩,(R u93 Z1496 93),(R u49 Z2525 49),(R (R Z4715 u56 56) u120 120)⟩,⟨⟨(R Z719 u80 80),(R Z7511 u64 64),(R Z719 u80 80),(R Z719 u80 80)⟩,Z1765,(R u113 Z2927 113),(R Z5293 u79 79)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5843 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1106,Z7738,Z1106,Z1106⟩,(R Z2051 u56 56),Z3498⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z6842,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,Z1356,(R u45 Z2334 45),Z3876⟩,⟨⟨Z536,Z7134,Z536,Z536⟩,(R u93 Z1534 93),(R u113 Z2558 113),(R Z5058 u79 79)⟩,⟨⟨(R u16 (R u8 Z792 8) 16),(R Z7577 u64 64),(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,(R u44 Z1823 44),(R Z2996 u124 124),(R (R Z5460 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6719,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1148,Z7788,Z1148,Z1148⟩,Z2179,Z3614⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z6861,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,Z1406,(R u45 Z2395 45),(R (R Z4175 u56 56) u120 120)⟩,⟨⟨Z573,Z7290,Z573,Z573⟩,(R u16 Z1623 16),(R u113 Z2615 113),(R (R Z5161 u56 56) u120 120)⟩,⟨⟨(R u84 Z920 84),Z7634,(R u84 Z920 84),(R u84 Z920 84)⟩,Z1848,(R u60 (R u44 Z3068 44) 60),(R (R Z5577 u56 56) u120 120)⟩⟩,⟨⟨⟨Z182,Z6753,Z182,Z182⟩,⟨Z1197,(R Z7848 u64 64),Z1197,Z1197⟩,Z2231,Z3682⟩,⟨⟨Z455,Z6951,Z455,Z455⟩,Z1442,(R u49 Z2491 49),(R (R Z4540 u56 56) u120 120)⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z7390,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,(R u113 (R u65 Z1704 65) 113),Z2769,(R (R (R Z5243 u56 56) u79 79) u120 120)⟩,⟨⟨(R u84 Z1021 84),Z7658,(R u84 Z1021 84),(R u84 Z1021 84)⟩,(R u109 Z1917 109),(R u127 (R Z3258 u125 125) 127),Z5645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5734 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1041 84),Z7709,(R u84 Z1041 84),(R u84 Z1041 84)⟩,Z1973,Z3366⟩,⟨⟨Z290,Z6825,Z290,Z290⟩,Z1309,(R u45 Z2301 45),Z3813⟩,⟨⟨Z508,Z7097,Z508,Z508⟩,(R u29 Z1502 29),(R u49 Z2530 49),(R (R Z4929 u79 79) u103 103)⟩,⟨⟨(R u16 Z729 16),Z7531,(R u16 Z729 16),(R u16 Z729 16)⟩,Z1789,Z2946,(R (R (R Z5303 u56 56) u79 79) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5864 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1114,Z7744,Z1114,Z1114⟩,(R (R (R Z2081 u72 72) u103 103) u120 120),Z3506⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z6846,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,Z1365,(R u45 Z2339 45),(R Z4055 u79 79)⟩,⟨⟨Z546,Z7148,Z546,Z546⟩,(R u29 Z1554 29),(R u49 Z2587 49),(R Z5066 u79 79)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z7589,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1828,(R u60 Z3009 60),(R (R Z5490 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6728,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1167,Z7805,Z1167,Z1167⟩,(R Z2185 u108 108),Z3633⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z6875,(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,Z1410,(R u127 (R u109 Z2420 109) 127),(R Z4227 u79 79)⟩,⟨⟨(R u44 (R u16 Z578 16) 44),(R Z7319 u64 64),(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,(R Z1653 u80 80),(R (R Z2651 u20 20) u56 56),(R (R Z5188 u56 56) u120 120)⟩,⟨⟨Z936,Z7643,Z936,Z936⟩,Z1856,(R Z3180 u64 64),Z5599⟩⟩,⟨⟨⟨Z194,Z6775,Z194,Z194⟩,Z1201,(R Z2237 u108 108),Z3726⟩,⟨⟨Z483,Z6982,Z483,Z483⟩,(R u84 Z1450 84),(R u113 Z2506 113),(R Z4591 u103 103)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z7397 u64 64),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z1733,(R Z2783 u120 120),(R (R (R Z5254 u56 56) u79 79) u120 120)⟩,⟨⟨(R u84 Z1025 84),Z7664,(R u84 Z1025 84),(R u84 Z1025 84)⟩,Z1937,(R u127 Z3293 127),Z5661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5711,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1030 84),Z7680,(R u84 Z1030 84),(R u84 Z1030 84)⟩,Z1948,Z3317⟩,⟨⟨(R u65 Z226 65),Z6798,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1229,(R u44 Z2247 44),Z3739⟩,⟨⟨Z491,Z7001,Z491,Z491⟩,(R u29 Z1483 29),(R u113 Z2513 113),Z4651⟩,⟨⟨Z671,Z7503,Z671,Z671⟩,Z1749,(R (R Z2809 u56 56) u63 63),(R (R (R Z5264 u56 56) u79 79) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5748 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1082 93),Z7725,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1994,Z3463⟩,⟨⟨(R Z296 u72 72),Z6830,(R Z296 u72 72),(R Z296 u72 72)⟩,Z1330,(R u109 Z2317 109),Z3855⟩,⟨⟨Z518,Z7110,Z518,Z518⟩,(R u93 Z1527 93),(R u113 Z2551 113),Z4980⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z7543,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,(R Z1814 u103 103),(R u60 Z2961 60),Z5432⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6370,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1138,Z7761,Z1138,Z1138⟩,(R u109 Z2121 109),Z3572⟩,⟨⟨(R u8 Z357 8),Z6852,(R u8 Z357 8),(R u8 Z357 8)⟩,Z1380,(R u109 Z2360 109),Z4099⟩,⟨⟨Z562,Z7161,Z562,Z562⟩,(R u93 Z1580 93),(R u113 Z2602 113),(R (R Z5123 u56 56) u120 120)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z7608,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u44 Z1833 44),Z3045,(R Z5534 u103 103)⟩⟩,⟨⟨⟨Z141,Z6738,Z141,Z141⟩,⟨Z1182,(R Z7816 u64 64),Z1182,Z1182⟩,(R u44 Z2196 44),Z3644⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z6893,(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,(R u60 Z1417 60),(R Z2482 u108 108),Z4443⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z7349,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,(R Z1658 u80 80),(R u113 Z2708 113),(R Z5224 u79 79)⟩,⟨⟨(R u84 Z967 84),Z7649,(R u84 Z967 84),(R u84 Z967 84)⟩,(R Z1866 u108 108),(R Z3207 u125 125),Z5606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5717 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1034 84),Z7688,(R u84 Z1034 84),(R u84 Z1034 84)⟩,Z1962,Z3328⟩,⟨⟨Z244,Z6815,Z244,Z244⟩,Z1254,(R u60 (R u44 Z2254 44) 60),Z3767⟩,⟨⟨Z497,(R Z7026 u64 64),Z497,Z497⟩,(R u93 Z1489 93),(R u113 Z2521 113),Z4687⟩,⟨⟨Z714,Z7508,Z714,Z714⟩,Z1761,Z2893,(R (R (R Z5281 u56 56) u79 79) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5807 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1096,Z7735,Z1096,Z1096⟩,Z2030,Z3493⟩,⟨⟨(R u8 Z308 8),Z6837,(R u8 Z308 8),(R u8 Z308 8)⟩,Z1353,(R u109 Z2324 109),Z3873⟩,⟨⟨Z531,Z7118,Z531,Z531⟩,(R u93 Z1531 93),(R u113 Z2555 113),(R (R Z5008 u56 56) u120 120)⟩,⟨⟨(R u16 Z787 16),Z7568,(R u16 Z787 16),(R u16 Z787 16)⟩,Z1819,(R Z2993 u124 124),Z5447⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6682,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1144,Z7773,Z1144,Z1144⟩,(R u44 Z2151 44),Z3594⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z6858,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,Z1395,(R u109 Z2364 109),Z4155⟩,⟨⟨(R u16 Z570 16),Z7203,(R u16 Z570 16),(R u16 Z570 16)⟩,(R u127 (R u93 Z1592 93) 127),(R u113 Z2612 113),Z5143⟩,⟨⟨(R Z906 u20 20),Z7625,(R Z906 u20 20),(R Z906 u20 20)⟩,(R u44 Z1838 44),(R u60 (R u44 Z3060 44) 60),(R (R (R Z5562 u56 56) u103 103) u120 120)⟩⟩,⟨⟨⟨Z176,Z6745,Z176,Z176⟩,⟨Z1194,(R Z7842 u64 64),Z1194,Z1194⟩,Z2209,Z3671⟩,⟨⟨(R u65 Z440 65),(R Z6931 u64 64),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u60 Z1429 60),(R (R Z2486 u80 80) u108 108),Z4531⟩,⟨⟨Z599,Z7375,Z599,Z599⟩,(R u49 (R u1 Z1679 1) 49),Z2754,(R (R Z5239 u79 79) u103 103)⟩,⟨⟨(R u84 Z1018 84),Z7655,(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R u45 Z1873 45),(R u127 Z3244 127),(R (R Z5634 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z5728 u56 56) u103 103) u120 120),Z35,Z35⟩,⟨(R u84 Z1038 84),Z7700,(R u84 Z1038 84),(R u84 Z1038 84)⟩,Z1968,Z3355⟩,⟨⟨(R u8 Z263 8),Z6821,(R u8 Z263 8),(R u8 Z263 8)⟩,(R u93 Z1292 93),(R u60 (R u44 Z2261 44) 60),Z3795⟩,⟨⟨Z504,Z7060,Z504,Z504⟩,(R (R u93 Z1499 93) u125 125),(R u49 Z2526 49),(R Z4904 u79 79)⟩,⟨⟨(R Z720 u80 80),Z7514,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1770,(R u113 Z2933 113),(R (R (R Z5294 u56 56) u79 79) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5845,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1107,(R Z7740 u64 64),Z1107,Z1107⟩,Z2067,Z3500⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z6843,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,Z1357,(R u45 Z2335 45),Z3877⟩,⟨⟨Z537,Z7137,Z537,Z537⟩,(R u93 Z1535 93),(R u49 Z2576 49),(R Z5062 u79 79)⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z7579,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,Z1825,(R Z2998 u124 124),Z5462⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6720,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1154,Z7789,Z1154,Z1154⟩,Z2182,Z3615⟩,⟨⟨(R u8 Z365 8),(R Z6862 u64 64),(R u8 Z365 8),(R u8 Z365 8)⟩,Z1407,(R u45 Z2397 45),(R (R Z4176 u56 56) u120 120)⟩,⟨⟨(R u44 Z574 44),(R Z7291 u64 64),(R u44 Z574 44),(R u44 Z574 44)⟩,(R Z1628 u64 64),(R u113 Z2616 113),(R (R Z5174 u56 56) u120 120)⟩,⟨⟨(R u84 Z921 84),Z7635,(R u84 Z921 84),(R u84 Z921 84)⟩,Z1850,(R u60 (R u44 Z3072 44) 60),Z5579⟩⟩,⟨⟨⟨(R u84 Z183 84),Z6754,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1198,(R Z7852 u64 64),Z1198,Z1198⟩,Z2232,Z3684⟩,⟨⟨Z459,Z6973,Z459,Z459⟩,(R u84 Z1444 84),(R u49 Z2494 49),Z4563⟩,⟨⟨(R Z615 u108 108),(R Z7391 u64 64),(R Z615 u108 108),(R Z615 u108 108)⟩,(R u113 (R u65 Z1705 65) 113),Z2777,(R Z5245 u79 79)⟩,⟨⟨(R u84 Z1022 84),(R Z7659 u64 64),(R u84 Z1022 84),(R u84 Z1022 84)⟩,(R Z1920 u103 103),(R u127 (R Z3260 u125 125) 127),(R (R Z5648 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5736,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1044 29),Z7710,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1975,Z3413⟩,⟨⟨Z291,Z6826,Z291,Z291⟩,Z1321,(R u45 Z2312 45),Z3823⟩,⟨⟨Z509,Z7099,Z509,Z509⟩,(R u29 Z1504 29),(R u49 Z2531 49),(R (R (R Z4933 u56 56) u79 79) u120 120)⟩,⟨⟨Z750,Z7534,Z750,Z750⟩,Z1799,(R u60 Z2947 60),(R Z5305 u79 79)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5986,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1119,Z7745,Z1119,Z1119⟩,Z2083,Z3531⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z6847 u64 64),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1368,(R u109 Z2356 109),Z4071⟩,⟨⟨Z547,Z7149,Z547,Z547⟩,(R u29 Z1555 29),(R u49 Z2588 49),(R Z5068 u79 79)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z7597,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u44 Z1829 44),(R Z3025 u63 63),Z5492⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6734,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1172,Z7808,Z1172,Z1172⟩,(R Z2186 u108 108),Z3637⟩,⟨⟨(R u8 Z369 8),Z6876,(R u8 Z369 8),(R u8 Z369 8)⟩,Z1411,Z2435,(R (R (R Z4238 u56 56) u79 79) u120 120)⟩,⟨⟨(R u44 Z580 44),(R Z7331 u64 64),(R u44 Z580 44),(R u44 Z580 44)⟩,Z1654,(R u84 Z2664 84),(R Z5209 u79 79)⟩,⟨⟨(R Z957 u20 20),Z7644,(R Z957 u20 20),(R Z957 u20 20)⟩,Z1857,(R Z3181 u64 64),(R Z5600 u103 103)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z6778 u64 64),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u8 Z1204 8),(R Z2238 u108 108),Z3729⟩,⟨⟨Z485,Z6984,Z485,Z485⟩,Z1451,(R u113 Z2507 113),Z4595⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z7489,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z1734,(R Z2784 u120 120),(R Z5259 u79 79)⟩,⟨⟨(R u84 Z1026 84),Z7665,(R u84 Z1026 84),(R u84 Z1026 84)⟩,Z1940,(R u127 Z3294 127),Z5667⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5712,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1031 84),Z7682,(R u84 Z1031 84),(R u84 Z1031 84)⟩,Z1954,Z3318⟩,⟨⟨(R u65 Z227 65),Z6806,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u84 Z1232 84),(R u60 (R u44 Z2248 44) 60),Z3756⟩,⟨⟨Z492,Z7004,Z492,Z492⟩,(R u93 Z1484 93),(R u113 Z2514 113),(R (R Z4659 u56 56) u120 120)⟩,⟨⟨(R u16 Z682 16),Z7504,(R u16 Z682 16),(R u16 Z682 16)⟩,Z1753,(R u127 Z2828 127),(R Z5266 u79 79)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5769,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1083 93),Z7730,(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z1996,Z3488⟩,⟨⟨(R Z297 u72 72),Z6831,(R Z297 u72 72),(R Z297 u72 72)⟩,Z1333,(R u109 Z2318 109),Z3861⟩,⟨⟨Z519,Z7112,Z519,Z519⟩,(R u93 Z1528 93),(R u113 Z2552 113),(R (R Z4987 u56 56) u120 120)⟩,⟨⟨(R u16 Z783 16),Z7544,(R u16 Z783 16),(R u16 Z783 16)⟩,Z1815,(R u60 Z2962 60),Z5438⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6371,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1140,Z7770,Z1140,Z1140⟩,(R u109 Z2122 109),Z3574⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z6853,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,Z1382,(R u109 Z2361 109),(R (R Z4107 u56 56) u120 120)⟩,⟨⟨(R Z564 u79 79),Z7164,(R Z564 u79 79),(R Z564 u79 79)⟩,(R u93 Z1581 93),(R u113 Z2603 113),(R (R Z5134 u56 56) u120 120)⟩,⟨⟨Z883,Z7609,Z883,Z883⟩,Z1834,(R Z3049 u124 124),Z5537⟩⟩,⟨⟨⟨(R u8 Z159 8),Z6740,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1184,Z7835,Z1184,Z1184⟩,(R u44 Z2197 44),Z3647⟩,⟨⟨Z406,Z6896,Z406,Z406⟩,(R u60 Z1420 60),(R (R Z2483 u80 80) u108 108),(R (R Z4455 u56 56) u120 120)⟩,⟨⟨(R u44 Z585 44),(R Z7352 u64 64),(R u44 Z585 44),(R u44 Z585 44)⟩,(R u49 (R u1 Z1669 1) 49),(R u113 Z2719 113),(R (R (R Z5231 u56 56) u79 79) u120 120)⟩,⟨⟨(R u84 Z968 84),Z7650,(R u84 Z968 84),(R u84 Z968 84)⟩,(R Z1868 u108 108),(R Z3208 u125 125),Z5612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5721 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1035 84),Z7689,(R u84 Z1035 84),(R u84 Z1035 84)⟩,Z1963,Z3335⟩,⟨⟨Z247,(R Z6817 u64 64),Z247,Z247⟩,(R u29 Z1255 29),(R u60 (R u44 Z2256 44) 60),Z3774⟩,⟨⟨Z498,Z7028,Z498,Z498⟩,(R u93 Z1490 93),Z2522,(R (R Z4695 u56 56) u120 120)⟩,⟨⟨Z715,Z7509,Z715,Z715⟩,Z1762,(R u49 Z2895 49),(R (R (R (R Z5288 u56 56) u79 79) u103 103) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5809,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1101,Z7736,Z1101,Z1101⟩,(R u8 Z2034 8),Z3495⟩,⟨⟨(R u8 Z309 8),Z6839,(R u8 Z309 8),(R u8 Z309 8)⟩,Z1354,(R (R u109 Z2328 109) u125 125),Z3874⟩,⟨⟨Z533,Z7120,Z533,Z533⟩,(R u93 Z1532 93),(R u113 Z2556 113),(R (R Z5017 u56 56) u120 120)⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z7569,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,(R u44 Z1820 44),(R Z2994 u124 124),Z5457⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6683,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1146,Z7774,Z1146,Z1146⟩,Z2161,Z3595⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z6859,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,Z1396,(R u109 Z2365 109),(R Z4159 u103 103)⟩,⟨⟨(R u16 Z571 16),Z7207,(R u16 Z571 16),(R u16 Z571 16)⟩,(R u127 (R u93 Z1594 93) 127),(R u113 Z2613 113),(R (R Z5144 u56 56) u120 120)⟩,⟨⟨(R Z907 u20 20),Z7630,(R Z907 u20 20),(R Z907 u20 20)⟩,Z1845,(R u60 (R u44 Z3062 44) 60),(R Z5564 u103 103)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z6746,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1195,Z7844,Z1195,Z1195⟩,Z2229,Z3675⟩,⟨⟨(R u65 Z446 65),Z6947,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u60 Z1432 60),(R (R Z2487 u80 80) u108 108),(R (R Z4538 u56 56) u120 120)⟩,⟨⟨Z605,(R Z7376 u64 64),Z605,Z605⟩,(R u113 (R u65 Z1695 65) 113),(R Z2757 u56 56),(R Z5240 u79 79)⟩,⟨⟨(R u84 Z1019 84),Z7656,(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u45 Z1886 45),(R u127 Z3245 127),(R (R Z5639 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5730 u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1039 84),Z7706,(R u84 Z1039 84),(R u84 Z1039 84)⟩,Z1969,Z3357⟩,⟨⟨Z281,Z6823,Z281,Z281⟩,Z1304,(R u60 (R u44 Z2262 44) 60),Z3799⟩,⟨⟨Z506,Z7083,Z506,Z506⟩,Z1500,(R u49 Z2528 49),(R (R Z4917 u56 56) u120 120)⟩,⟨⟨(R Z721 u80 80),Z7523,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1787,(R u113 Z2934 113),(R Z5296 u79 79)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5848 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1108,Z7742,Z1108,Z1108⟩,(R (R (R Z2079 u72 72) u103 103) u120 120),Z3503⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z6844,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,Z1359,(R u45 Z2337 45),Z3878⟩,⟨⟨Z541,Z7146,Z541,Z541⟩,(R u93 Z1536 93),(R u49 Z2578 49),(R Z5064 u79 79)⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z7580,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,(R u44 Z1826 44),Z2999,(R (R Z5469 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6723,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1155,Z7803,Z1155,Z1155⟩,(R Z2183 u108 108),Z3616⟩,⟨⟨(R u8 Z366 8),Z6871,(R u8 Z366 8),(R u8 Z366 8)⟩,Z1408,(R u109 Z2409 109),(R Z4195 u79 79)⟩,⟨⟨(R u44 Z575 44),Z7308,(R u44 Z575 44),(R u44 Z575 44)⟩,Z1645,(R u113 Z2617 113),(R (R Z5179 u56 56) u120 120)⟩,⟨⟨(R u84 Z922 84),Z7637,(R u84 Z922 84),(R u84 Z922 84)⟩,Z1851,(R u45 (R u29 Z3115 29) 45),Z5587⟩⟩,⟨⟨⟨(R u84 Z187 84),Z6766,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1199,Z2235,Z3691⟩,⟨⟨Z475,Z6974,Z475,Z475⟩,Z1445,(R u49 Z2497 49),(R (R Z4575 u56 56) u120 120)⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z7394 u64 64),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,Z1712,Z2778,(R (R Z5250 u79 79) u103 103)⟩,⟨⟨(R u84 Z1023 84),Z7662,(R u84 Z1023 84),(R u84 Z1023 84)⟩,Z1924,(R u127 (R Z3261 u125 125) 127),Z5658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5739 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1070 93),(R Z7711 u64 64),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z1976,Z3417⟩,⟨⟨Z293,Z6827,Z293,Z293⟩,Z1322,(R u109 Z2313 109),Z3825⟩,⟨⟨Z510,(R Z7106 u64 64),Z510,Z510⟩,(R u29 Z1505 29),(R u49 Z2532 49),Z4957⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z7540,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,Z1800,(R u60 Z2950 60),(R (R (R Z5308 u56 56) u79 79) u120 120)⟩⟩,⟨⟨⟨Z88,Z6018,Z88,Z88⟩,⟨Z1127,Z7746,Z1127,Z1127⟩,(R u45 Z2084 45),Z3540⟩,⟨⟨(R u8 Z354 8),Z6848,(R u8 Z354 8),(R u8 Z354 8)⟩,Z1369,(R u109 Z2357 109),Z4079⟩,⟨⟨Z548,Z7150,Z548,Z548⟩,(R u29 Z1564 29),(R u49 Z2589 49),(R (R (R Z5069 u56 56) u79 79) u120 120)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7602,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1830,(R u127 Z3037 127),(R (R Z5499 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6735,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1175,Z7809,Z1175,Z1175⟩,(R Z2188 u108 108),Z3639⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z6881,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,Z1412,(R u44 (R u16 Z2442 16) 44),(R (R (R Z4239 u56 56) u79 79) u120 120)⟩,⟨⟨(R u44 Z581 44),Z7337,(R u44 Z581 44),(R u44 Z581 44)⟩,(R Z1655 u80 80),(R u84 Z2670 84),(R Z5211 u79 79)⟩,⟨⟨(R Z958 u20 20),Z7646,(R Z958 u20 20),(R Z958 u20 20)⟩,Z1860,(R Z3182 u64 64),Z5601⟩⟩,⟨⟨⟨(R u1 Z207 1),Z6794,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u8 Z1209 8),(R Z2239 u108 108),Z3733⟩,⟨⟨Z486,Z6987,Z486,Z486⟩,(R u84 Z1453 84),(R u113 Z2508 113),(R (R Z4607 u56 56) u120 120)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z7493,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,Z1735,(R Z2786 u120 120),(R (R Z5260 u79 79) u103 103)⟩,⟨⟨(R u84 Z1027 84),Z7675,(R u84 Z1027 84),(R u84 Z1027 84)⟩,Z1943,(R u127 Z3300 127),(R (R Z5689 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5713 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1032 84),Z7685,(R u84 Z1032 84),(R u84 Z1032 84)⟩,Z1957,Z3319⟩,⟨⟨(R u65 Z232 65),Z6808,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u84 Z1238 84),(R u60 (R u44 Z2250 44) 60),Z3763⟩,⟨⟨Z495,Z7010,Z495,Z495⟩,(R u93 Z1485 93),(R u113 Z2515 113),(R (R Z4660 u56 56) u120 120)⟩,⟨⟨(R u16 Z683 16),Z7506,(R u16 Z683 16),(R u16 Z683 16)⟩,Z1759,(R u127 Z2831 127),(R (R (R Z5273 u56 56) u79 79) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5779 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1088 93),(R Z7731 u64 64),(R u93 Z1088 93),(R u93 Z1088 93)⟩,Z1998,Z3489⟩,⟨⟨(R Z299 u72 72),Z6835,(R Z299 u72 72),(R Z299 u72 72)⟩,Z1347,(R u109 Z2319 109),Z3866⟩,⟨⟨Z522,Z7113,Z522,Z522⟩,(R u93 Z1529 93),(R u113 Z2553 113),Z4991⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z7545 u64 64),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,(R Z1817 u103 103),Z2965,(R (R Z5439 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6454,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1141,Z7771,Z1141,Z1141⟩,Z2136,Z3575⟩,⟨⟨(R u8 Z359 8),(R Z6855 u64 64),(R u8 Z359 8),(R u8 Z359 8)⟩,Z1383,(R u109 Z2362 109),(R (R Z4108 u56 56) u120 120)⟩,⟨⟨Z565,Z7165,Z565,Z565⟩,(R u127 (R u93 Z1583 93) 127),(R u113 Z2604 113),(R Z5140 u103 103)⟩,⟨⟨(R Z904 u20 20),Z7610,(R Z904 u20 20),(R Z904 u20 20)⟩,(R u44 Z1835 44),(R u60 (R u44 Z3055 44) 60),(R (R Z5538 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z6742,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1187,Z7840,Z1187,Z1187⟩,(R u44 Z2198 44),Z3649⟩,⟨⟨(R u1 Z408 1),Z6912,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u60 Z1423 60),(R (R Z2484 u80 80) u108 108),Z4515⟩,⟨⟨Z593,(R Z7361 u64 64),Z593,Z593⟩,(R u49 (R u1 Z1675 1) 49),(R u113 Z2720 113),(R Z5233 u79 79)⟩,⟨⟨Z988,(R Z7651 u64 64),Z988,Z988⟩,(R Z1869 u108 108),(R Z3209 u125 125),(R (R Z5621 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5723,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1036 84),Z7692,(R u84 Z1036 84),(R u84 Z1036 84)⟩,Z1966,Z3351⟩,⟨⟨(R u8 Z261 8),Z6819,(R u8 Z261 8),(R u8 Z261 8)⟩,(R u93 Z1281 93),(R u60 (R u44 Z2258 44) 60),Z3793⟩,⟨⟨Z501,Z7029,Z501,Z501⟩,(R u93 Z1493 93),(R u49 Z2523 49),(R (R Z4696 u56 56) u120 120)⟩,⟨⟨(R Z718 u80 80),Z7510,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1763,(R u113 Z2921 113),(R (R Z5290 u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5830 u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1102,Z7737,Z1102,Z1102⟩,(R u8 Z2043 8),Z3496⟩,⟨⟨(R u8 Z310 8),Z6840,(R u8 Z310 8),(R u8 Z310 8)⟩,Z1355,(R u45 Z2332 45),Z3875⟩,⟨⟨Z534,Z7129,Z534,Z534⟩,(R u93 Z1533 93),(R u113 Z2557 113),(R (R Z5047 u56 56) u120 120)⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z7570,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,Z1822,(R Z2995 u124 124),Z5459⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6713,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1147,(R Z7775 u64 64),Z1147,Z1147⟩,Z2170,Z3613⟩,⟨⟨(R u8 Z363 8),Z6860,(R u8 Z363 8),(R u8 Z363 8)⟩,Z1402,(R u45 Z2386 45),(R (R Z4174 u56 56) u120 120)⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z7285,(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,Z1606,(R u113 Z2614 113),(R (R Z5153 u56 56) u120 120)⟩,⟨⟨Z908,Z7633,Z908,Z908⟩,Z1847,(R u60 (R u44 Z3066 44) 60),(R (R Z5568 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z6748,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1196,Z7846,Z1196,Z1196⟩,Z2230,Z3677⟩,⟨⟨(R u65 Z447 65),Z6950,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1440,(R u49 Z2490 49),(R (R Z4539 u56 56) u120 120)⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z7387 u64 64),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,(R u113 (R u65 Z1701 65) 113),Z2768,(R Z5242 u79 79)⟩,⟨⟨(R u84 Z1020 84),Z7657,(R u84 Z1020 84),(R u84 Z1020 84)⟩,(R u109 Z1906 109),(R u127 Z3246 127),(R (R Z5643 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5733,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1040 84),Z7707,(R u84 Z1040 84),(R u84 Z1040 84)⟩,Z1971,Z3359⟩,⟨⟨Z282,Z6824,Z282,Z282⟩,Z1307,(R u44 Z2264 44),Z3800⟩,⟨⟨Z507,Z7087,Z507,Z507⟩,(R u29 Z1501 29),(R u49 Z2529 49),(R Z4923 u79 79)⟩,⟨⟨Z722,Z7526,Z722,Z722⟩,Z1788,(R u113 Z2939 113),(R (R (R Z5299 u56 56) u79 79) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5853 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1111,Z7743,Z1111,Z1111⟩,(R (R (R Z2080 u72 72) u103 103) u120 120),Z3505⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z6845,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,Z1360,(R u45 Z2338 45),Z3881⟩,⟨⟨Z542,Z7147,Z542,Z542⟩,Z1553,(R u49 Z2579 49),(R (R Z5065 u79 79) u103 103)⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z7588,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,(R u44 Z1827 44),(R u60 Z3003 60),(R (R (R Z5484 u56 56) u103 103) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6726,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1158,Z7804,Z1158,Z1158⟩,(R Z2184 u108 108),Z3632⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z6872,(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,Z1409,(R u127 (R u109 Z2411 109) 127),(R Z4211 u79 79)⟩,⟨⟨(R u16 Z576 16),Z7312,(R u16 Z576 16),(R u16 Z576 16)⟩,Z1650,Z2628,(R (R Z5183 u56 56) u120 120)⟩,⟨⟨Z934,Z7641,Z934,Z934⟩,Z1854,Z3158,Z5593⟩⟩,⟨⟨⟨(R Z189 u72 72),Z6769,(R Z189 u72 72),(R Z189 u72 72)⟩,Z1200,(R Z2236 u108 108),Z3710⟩,⟨⟨Z481,Z6976,Z481,Z481⟩,(R u84 Z1447 84),(R u49 Z2505 49),Z4583⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z7396 u64 64),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,Z1723,(R Z2781 u120 120),(R Z5251 u79 79)⟩,⟨⟨(R u84 Z1024 84),Z7663,(R u84 Z1024 84),(R u84 Z1024 84)⟩,Z1936,(R u127 (R Z3263 u125 125) 127),(R (R Z5659 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5743 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1076 93),Z7720,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z1984,Z3422⟩,⟨⟨(R Z294 u72 72),(R Z6828 u64 64),(R Z294 u72 72),(R Z294 u72 72)⟩,Z1327,(R u109 Z2314 109),Z3830⟩,⟨⟨Z511,Z7108,Z511,Z511⟩,(R u29 Z1507 29),(R u113 Z2549 113),(R Z4971 u103 103)⟩,⟨⟨(R u16 Z780 16),Z7541,(R u16 Z780 16),(R u16 Z780 16)⟩,(R Z1812 u103 103),(R u60 Z2958 60),Z5426⟩⟩,⟨⟨⟨(R u1 Z90 1),Z6159,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1135,(R Z7747 u64 64),Z1135,Z1135⟩,(R u109 Z2110 109),Z3564⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z6850,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,Z1374,(R u109 Z2358 109),Z4087⟩,⟨⟨(R Z559 u79 79),(R Z7151 u64 64),(R Z559 u79 79),(R Z559 u79 79)⟩,(R u29 Z1565 29),(R u49 Z2590 49),(R (R Z5098 u56 56) u120 120)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7606,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1831,(R u127 Z3042 127),Z5501⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6736,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1179,Z7810,Z1179,Z1179⟩,Z2189,Z3641⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z6889,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,Z1413,(R u44 (R u16 Z2453 16) 44),(R (R (R Z4240 u56 56) u79 79) u120 120)⟩,⟨⟨(R u16 Z582 16),(R Z7342 u64 64),(R u16 Z582 16),(R u16 Z582 16)⟩,(R Z1656 u80 80),(R (R Z2675 u120 120) u124 124),(R Z5213 u79 79)⟩,⟨⟨(R Z959 u20 20),Z7647,(R Z959 u20 20),(R Z959 u20 20)⟩,Z1863,Z3195,Z5603⟩⟩,⟨⟨⟨Z218,Z6796,Z218,Z218⟩,(R u8 Z1215 8),(R Z2240 u108 108),Z3735⟩,⟨⟨Z488,(R Z6991 u64 64),Z488,Z488⟩,(R u84 Z1456 84),(R u113 Z2511 113),(R Z4623 u103 103)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z7501,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1736,Z2787,(R Z5261 u79 79)⟩,⟨⟨(R u84 Z1028 84),Z7676,(R u84 Z1028 84),(R u84 Z1028 84)⟩,Z1945,Z3306,(R (R Z5694 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16633 ok16633)
