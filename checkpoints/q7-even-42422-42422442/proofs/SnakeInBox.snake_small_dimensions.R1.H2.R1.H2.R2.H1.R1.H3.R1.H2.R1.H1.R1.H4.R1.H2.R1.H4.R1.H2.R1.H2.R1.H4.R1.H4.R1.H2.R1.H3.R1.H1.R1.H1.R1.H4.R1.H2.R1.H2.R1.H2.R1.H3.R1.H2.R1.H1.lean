import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s29889 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3408255) (lf 548871) (lf 548871)) (node (lf 1351717) (lf 7526983234382605828120) (lf 1351717) (lf 1351717)) (node (lf 105015844192414) (lf 8265042165009354391606) (lf 105015844192414) (lf 105015844192414)) (node (lf 1925351) (lf 8560081960708442816524) (lf 1925351) (lf 1925351))) (node (node (lf 110510650499207) (lf 116561319460892) (lf 110510650499207) (lf 110510650499207)) (node (lf 26941055082509) (lf 98959536488476) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893197963) (lf 1062972117002059788) (lf 13893197963) (lf 13893197963)) (node (lf 9224444023324234301610) (lf 114360215797796) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 927820697673220230) (lf 1008913531129298998) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 102816619602099) (lf 6715389548831227346974) (lf 102816619602099) (lf 102816619602099)) (node (lf 6510223377) (lf 1062972118612672548) (lf 6510223377) (lf 6510223377)) (node (lf 3129466) (lf 6494019616045590200356) (lf 3129466) (lf 3129466))) (node (node (lf 2080579607) (lf 774698303698042896) (lf 2080579607) (lf 2080579607)) (node (lf 532533) (lf 1008908577555300392) (lf 532533) (lf 532533)) (node (lf 729113) (lf 104462731952136) (lf 729113) (lf 729113)) (node (lf 3506497) (lf 936845484885508144) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597587) (lf 878304191582781456) (lf 1597587) (lf 1597587)) (node (lf 127005875298439) (lf 7084324427007554584600) (lf 127005875298439) (lf 127005875298439)) (node (lf 117111747322053) (lf 7600959383852160712768) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564549) (lf 9003074034455920082956) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476770955) (lf 837756396606275614) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577765) (lf 954857684640038940) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886871693) (lf 130856044838926) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315726417) (lf 11408998442) (lf 7315726417) (lf 7315726417))) (node (node (lf 10035389090457605750792) (lf 1008913531800387648) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 3557187605) (lf 7527091324072197799966) (lf 3557187605) (lf 3557187605)) (node (lf 696403) (lf 950367285326413872) (lf 696403) (lf 696403)) (node (lf 3326217) (lf 882795691481989156) (lf 3326217) (lf 3326217))) (node (node (lf 10330573011789929414664) (lf 6862999522521609830416) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 94905178124558541550600218) (lf 8264952087519248678956) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827037) (lf 8707610875103090622472) (lf 1827037) (lf 1827037)) (node (lf 3440975) (lf 1062947375842558002) (lf 3440975) (lf 3440975)))) (node (node (node (lf 11074117765) (lf 810737553325326360) (lf 11074117765) (lf 11074117765)) (node (lf 26940786647049) (lf 7822239225953552613400) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893165191) (lf 8265096220299510841420) (lf 13893165191) (lf 13893165191)) (node (lf 16577798375) (lf 96766955749396) (lf 16577798375) (lf 16577798375))) (node (node (lf 81000834017453136196747268) (lf 102265520603176) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 4228177935) (lf 864793387331960860) (lf 4228177935) (lf 4228177935)) (node (lf 1504246261309063182) (lf 14161330214) (lf 1504246261309063182) (lf 1504246261309063182)) (node (lf 7852564565) (lf 129754318340146) (lf 7852564565) (lf 7852564565))) (node (node (lf 936845489248239752) (lf 6641512492847125954576) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 99517816152213) (lf 8265042151815214858270) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406036) (lf 129756532932668) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3440925) (lf 8560054953404329705510) (lf 3440925) (lf 3440925))) (node (node (lf 12550627475) (lf 7527136352371890192400) (lf 12550627475) (lf 12550627475)) (node (lf 35738221977645) (lf 8265069181109560524844) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510321749) (lf 91268860657676) (lf 6510321749) (lf 6510321749)) (node (lf 3408225) (lf 1099008059235991612) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13355786375) (lf 94568939094044) (lf 13355786375) (lf 13355786375)) (node (lf 1053944578930204834) (lf 8265060162915189489688) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 119310502109321) (lf 1062965519663857672) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638249700) (lf 882786895388966932) (lf 15638249700) (lf 15638249700))) (node (node (lf 1140973579) (lf 837768490630152227) (lf 1140973579) (lf 1140973579)) (node (lf 3288702993) (lf 954875276826345500) (lf 3288702993) (lf 3288702993)) (node (lf 44535523155985) (lf 15839518828) (lf 44535523155985) (lf 44535523155985)) (node (lf 1007731) (lf 129755526299716) (lf 1007731) (lf 1007731))) (node (node (lf 83417800140907063963435012) (lf 900799095143366672) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 100617327796375) (lf 864790088797028392) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728663) (lf 1062977069569114216) (lf 1728663) (lf 1728663)) (node (lf 3244331) (lf 8707664936990316838954) (lf 3244331) (lf 3244331))) (node (node (lf 1288063580368977934) (lf 774702701744455704) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 34638576148511) (lf 7600959377255090946100) (lf 34638576148511) (lf 34638576148511)) (node (lf 1585320401323098192) (lf 738667308729532428) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3408241)))) (node (node (node (node (lf 1138821) (lf 3539327) (lf 1138821) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 810731499300388888) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187619047702576) (lf 8265069186607118663734) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990891) (lf 801717703512834060) (lf 1990891) (lf 1990891))) (node (node (lf 110511187435657) (lf 86865915215902) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926672416781) (lf 109955994943516) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928551710789) (lf 1098994316951322636) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726093) (lf 134151425392676) (lf 15906726093) (lf 15906726093))) (node (node (lf 1187857) (lf 918841538850160698) (lf 1187857) (lf 1187857)) (node (lf 133602810945683) (lf 8264916051025648255006) (lf 133602810945683) (lf 133602810945683)) (node (lf 123709085573321) (lf 1004399485067329574) (lf 123709085573321) (lf 123709085573321)) (node (lf 25636585534) (lf 7674611236765148987428) (lf 25636585534) (lf 25636585534))) (node (node (lf 10268893331) (lf 864770297587630096) (lf 10268893331) (lf 10268893331)) (node (lf 532521) (lf 954868679756480552) (lf 532521) (lf 532521)) (node (lf 15101272265) (lf 15973023752) (lf 15101272265) (lf 15101272265)) (node (lf 3227973) (lf 1098975073886765104) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483101701) (lf 918841536031588368) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981061849222) (lf 8264916047727113371672) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125908377247941) (lf 7822338327135587500096) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 9529950222) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624270987) (lf 927848736225869854) (lf 13624270987) (lf 13624270987)) (node (lf 1062946280693907620) (lf 864790088797028380) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130306960629957) (lf 950356288330924052) (lf 130306960629957) (lf 130306960629957)) (node (lf 202317388120144) (lf 127554758180906) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 114908697059469) (lf 927853686511222860) (lf 114908697059469) (lf 114908697059469)) (node (lf 64324987412517) (lf 7084387480700872769566) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728659) (lf 1062972119417978928) (lf 1728659) (lf 1728659)) (node (lf 3293453) (lf 130852890050596) (lf 3293453) (lf 3293453))) (node (node (lf 972861642219094152) (lf 7600869285471334072336) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 102816351084699) (lf 7379535393577343860780) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810587) (lf 8560081958509419560968) (lf 1810587) (lf 1810587)) (node (lf 3391829) (lf 1071961176864702514) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221798021) (lf 837753097467224088) (lf 13221798021) (lf 13221798021)) (node (lf 57727112224777) (lf 7527109335172172431384) (lf 57727112224777) (lf 57727112224777)) (node (lf 40136939708425) (lf 1004380791356112904) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 114359142055956) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552835723) (lf 107215269134376) (lf 112711552835723) (lf 112711552835723)) (node (lf 1450033) (lf 954865381221548060) (lf 1450033) (lf 1450033)) (node (lf 131405666967695) (lf 14966718512) (lf 131405666967695) (lf 131405666967695)) (node (lf 134706483601589) (lf 13959299132) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12013707411) (lf 7379382255796850196496) (lf 12013707411) (lf 12013707411)) (node (lf 99517749035156) (lf 8265096195010743402526) (lf 99517749035156) (lf 99517749035156)) (node (lf 729111) (lf 15973736508) (lf 729111) (lf 729111)) (node (lf 3473695) (lf 130853024268326) (lf 3473695) (lf 3473695))) (node (node (lf 33537050976269) (lf 7527172381168909221904) (lf 33537050976269) (lf 33537050976269)) (node (lf 95507501207548606221221916) (lf 8264961099116549947444) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 6241820701) (lf 9395732492) (lf 6241820701) (lf 6241820701)) (node (lf 3514795) (lf 1071984268622495824) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208417415) (lf 107214463729692) (lf 11208417415) (lf 11208417415)) (node (lf 1417261) (lf 86864103194652) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769540) (lf 14966423564) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1925227) (lf 130851816308756) (lf 1925227) (lf 1925227))) (node (node (lf 5301739535) (lf 878307492533633076) (lf 5301739535) (lf 5301739535)) (node (lf 106114751766673) (lf 1008922871206674460) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510223439) (lf 16376291444) (lf 6510223439) (lf 6510223439)) (node (lf 2056435) (lf 134154378182736) (lf 2056435) (lf 2056435))) (node (node (lf 117108257235091) (lf 1008885487810871312) (lf 117108257235091) (lf 117108257235091)) (node (lf 1107989974220161174) (lf 837769590141796392) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2023575) (lf 130857723125868) (lf 2023575) (lf 2023575)) (node (lf 3227955) (lf 1044928579018129450) (lf 3227955) (lf 3227955))) (node (node (lf 999903581552459926) (lf 864774695634042904) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228341791) (lf 8265069185507607035956) (lf 4228341791) (lf 4228341791)) (node (lf 193520556769360) (lf 7674593209172499939340) (lf 193520556769360) (lf 193520556769360)) (lf 3506545)))) (node (node (node (node (lf 1138823) (lf 107212047712272) (lf 1138823) (lf 1138823)) (node (lf 810742502000967812) (lf 900803493189976088) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1614019) (lf 7600923351756606799930) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 1044912086343712780) (lf 1990819) (lf 1990819))) (node (node (lf 900803497552822404) (lf 810734798842003486) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 59927477723149) (lf 123151745089564) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535388872717) (lf 1004392886386851854) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676909) (lf 104464745218086) (lf 15906676909) (lf 15906676909))) (node (node (lf 26939175854089) (lf 1008913531397734458) (lf 26939175854089) (lf 26939175854089)) (node (lf 6863008549520194945170) (lf 7379508364282998194206) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 114912724066449) (lf 950373881725190182) (lf 114912724066449) (lf 114912724066449)) (node (lf 3195139) (lf 792723698397610020) (lf 3195139) (lf 3195139))) (node (node (lf 10671546515) (lf 954842291477217296) (lf 10671546515) (lf 10671546515)) (node (lf 1531963) (lf 954873077803057192) (lf 1531963) (lf 1531963)) (node (lf 1007709) (lf 738665109706276872) (lf 1007709) (lf 1007709)) (node (lf 3375433) (lf 8707800048277673082928) (lf 3375433) (lf 3375433)))) (node (node (node (lf 4630618117) (lf 1008895936393117712) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241189) (lf 7379508360984463310872) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670170696942895236) (lf 8265096213702441074752) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676901) (lf 15973072910) (lf 15906676901) (lf 15906676901))) (node (node (lf 1155085) (lf 94568939094056) (lf 1155085) (lf 1155085)) (node (lf 3288686631) (lf 954862082686615580) (lf 3288686631) (lf 3288686631)) (node (lf 8117504253868195217548) (lf 950367283447365652) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1657384043480219696) (lf 97868346441776) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 97316510998665) (lf 954876383787122766) (lf 97316510998665) (lf 97316510998665)) (node (lf 7852236853) (lf 7822257243650597011486) (lf 7852236853) (lf 7852236853)) (node (lf 64327135043605) (lf 950373882530496562) (lf 64327135043605) (lf 64327135043605)) (node (lf 3457297) (lf 1071961175925178404) (lf 3457297) (lf 3457297))) (node (node (lf 118757524668552) (lf 7379517363785671557136) (lf 118757524668552) (lf 118757524668552)) (node (lf 1126004372998013082) (lf 7600923344060025405484) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1728715) (lf 8707908112678497615880) (lf 1728715) (lf 1728715)) (node (lf 3359063) (lf 1098982770468175932) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2617319431) (lf 878307490654584856) (lf 2617319431) (lf 2617319431)) (node (lf 7046766601) (lf 7379562404179991855128) (lf 7046766601) (lf 7046766601)) (node (lf 99135754527527676485877768) (lf 950350789967396872) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9076870068535266164902) (lf 6493992585651732906004) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552835717) (lf 123156241842216) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362477609) (lf 927847081589604380) (lf 4362477609) (lf 4362477609)) (node (lf 8191291231262545068174) (lf 12751364158) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 134705544077493) (lf 16375513148) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 15944596496403) (lf 8264825971336519286800) (lf 15944596496403) (lf 15944596496403)) (node (lf 134152566636692) (lf 864785690750451752) (lf 134152566636692) (lf 134152566636692)) (node (lf 1540279456575832086) (lf 950373883738456132) (lf 1540279456575832086) (lf 1540279456575832086)) (node (lf 3195173) (lf 8707908129171172032550) (lf 3195173) (lf 3195173))) (node (node (lf 10478164998020038606868) (lf 7600977371862391160848) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564735) (lf 7600896326860307644468) (lf 1564735) (lf 1564735)) (node (lf 1843421) (lf 127552744914956) (lf 1843421) (lf 1843421)) (lf 3309923))) (node (node (node (lf 13745036271623) (lf 107214866432028) (lf 13745036271623) (lf 13745036271623)) (node (lf 59926672416811) (lf 837756396002066460) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262142083443769480) (lf 1004399483322499084) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846266603) (lf 1071984264595963924) (lf 16846266603) (lf 16846266603))) (node (node (lf 87420906365067) (lf 1008913530995081268) (lf 87420906365067) (lf 87420906365067)) (node (lf 12886352016) (lf 837756396002148382) (lf 12886352016) (lf 12886352016)) (node (lf 5436448841) (lf 1004399484933111844) (lf 5436448841) (lf 5436448841)) (node (lf 16846250171) (lf 134156257230956) (lf 16846250171) (lf 16846250171))) (node (node (lf 117110136316053) (lf 6715326490739862650896) (lf 117110136316053) (lf 117110136316053)) (node (lf 3691421721) (lf 927841584031383592) (lf 3691421721) (lf 3691421721)) (node (lf 5973385289) (lf 8559919828922833928200) (lf 5973385289) (lf 5973385289)) (node (lf 3391803) (lf 7674701312056231444522) (lf 3391803) (lf 3391803))) (node (node (lf 303139) (lf 954846689523630104) (lf 303139) (lf 303139)) (node (lf 516127) (lf 7527109351664846848054) (lf 516127) (lf 516127)) (node (lf 942183) (lf 765688906493804556) (lf 942183) (lf 942183)) (lf 3424633)))) (node (node (node (node (lf 1204363) (lf 878300893047848976) (lf 1204363) (lf 1204363)) (node (lf 8412526040113556504708) (lf 1008889885857480728) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734412161093) (lf 7822338323837052616762) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 8707718963693170966540) (lf 7047258149) (lf 7047258149))) (node (node (lf 2885787659) (lf 819741998096760862) (lf 2885787659) (lf 2885787659)) (node (lf 95119232770189) (lf 864785690750451740) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947140) (lf 116008006680590) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040935654) (lf 15973269542) (lf 16040935654) (lf 16040935654))) (node (node (lf 44531361882121) (lf 918841539252813888) (lf 44531361882121) (lf 44531361882121)) (node (lf 8929061901273685835922) (lf 8264952079822667284510) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1008921229322190992) (lf 130856045035558) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3326211) (lf 9002803831672416895012) (lf 3326211) (lf 3326211))) (node (node (lf 12282159239) (lf 7379472327789397770256) (lf 12282159239) (lf 12282159239)) (node (lf 33539064422427) (lf 1008919572671741992) (lf 33539064422427) (lf 33539064422427)) (node (lf 1007691) (lf 1071946880394756104) (lf 1007691) (lf 1007691)) (node (lf 3391821) (lf 1071986465498300464) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10000343173) (lf 734173610880778264) (lf 10000343173) (lf 10000343173)) (node (lf 2751782921) (lf 7084369463003828371480) (lf 2751782921) (lf 2751782921)) (node (lf 13893181639) (lf 8265069196502723313736) (lf 13893181639) (lf 13893181639)) (node (lf 9003074085041038983332) (lf 1071954577378918414) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 42334217707533) (lf 100059182333987) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288653839) (lf 900819985864507420) (lf 3288653839) (lf 3288653839)) (node (lf 8707854109071898083468) (lf 130856044888084) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16846315699) (lf 129754184122416) (lf 16846315699) (lf 16846315699))) (node (node (lf 792713258540826760) (lf 684626310076760080) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 33538661720085) (lf 7600923336363444011038) (lf 33538661720085) (lf 33538661720085)) (node (lf 134704738771093) (lf 122608297689148) (lf 134704738771093) (lf 134704738771093)) (node (lf 3277077) (lf 1071984265669705764) (lf 3277077) (lf 3277077))) (node (node (lf 3959676955) (lf 7600896307069098344464) (lf 3959676955) (lf 3959676955)) (node (lf 35738222026781) (lf 7600959372857044434988) (lf 35738222026781) (lf 35738222026781)) (node (lf 1663131) (lf 6493920523659648335884) (lf 1663131) (lf 1663131)) (node (lf 3440987) (lf 1062977062656868412) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4765048839) (lf 1008913529116033048) (lf 4765048839) (lf 4765048839)) (node (lf 90068884532266470469812234) (lf 7600959361861928157208) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 114912455614601) (lf 116007604027400) (lf 114912455614601) (lf 114912455614601)) (node (lf 860233) (lf 765693304540315668) (lf 860233) (lf 860233))) (node (node (lf 918828891648401546) (lf 1008900885470511148) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 532529) (lf 927851479636181020) (lf 532529) (lf 532529)) (node (lf 1712209) (lf 14966980688) (lf 1712209) (lf 1712209)) (node (lf 135805928259766) (lf 15973466174) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 46731190542357) (lf 810727101253779472) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228309031) (lf 954857684640038952) (lf 4228309031) (lf 4228309031)) (node (lf 2023641) (lf 1044951125986181200) (lf 2023641) (lf 2023641)) (node (lf 3326245) (lf 8560081977201117233194) (lf 3326245) (lf 3326245))) (node (node (lf 1302559) (lf 8265069165716397735952) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 7600923348458071916596) (lf 4362592287) (lf 4362592287)) (node (lf 1843423) (lf 6125057699778824273932) (lf 1843423) (lf 1843423)) (lf 3309933))) (node (node (node (lf 40134926016521) (lf 109964249595932) (lf 40134926016521) (lf 40134926016521)) (node (lf 33538124898317) (lf 927828389891653660) (lf 33538124898317) (lf 33538124898317)) (node (lf 13893214411) (lf 950367282910494732) (lf 13893214411) (lf 13893214411)) (node (lf 16040943819) (lf 97867541135396) (lf 16040943819) (lf 16040943819))) (node (node (lf 113810124972175) (lf 918841538581725238) (lf 113810124972175) (lf 113810124972175)) (node (lf 92484965266054652776169490) (lf 927828389891735582) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 5436448785) (lf 950373881590972452) (lf 5436448785) (lf 5436448785)) (node (lf 2007277) (lf 7674593222366639472676) (lf 2007277) (lf 2007277))) (node (node (lf 954862087250813074) (lf 7526983229984559317008) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 532535) (lf 900822184887795752) (lf 532535) (lf 532535)) (node (lf 794713) (lf 91268592222216) (lf 794713) (lf 794713)) (node (lf 3309885) (lf 8707908131370195288106) (lf 3309885) (lf 3309885))) (node (node (lf 1351843) (lf 6641539518842936737816) (lf 1351843) (lf 1351843)) (node (lf 105015911309471) (lf 7527136373262611120182) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925349) (lf 1071950179198124044) (lf 1925349) (lf 1925349)) (lf 3219847))))) (node (node (node (node (node (lf 155659) (lf 3441023) (lf 155659) (lf 155659)) (node (lf 29140078370853) (lf 7822131139562495524888) (lf 29140078370853) (lf 29140078370853)) (node (lf 1581121) (lf 7822338321638029361206) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 8707655913298387664908) (lf 1990887) (lf 1990887))) (node (node (lf 110511187370119) (lf 123158389325852) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926672416805) (lf 100059182333980) (lf 59926672416805) (lf 59926672416805)) (node (lf 8634004080183119200394) (lf 130851279626252) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1941613) (lf 127554355527716) (lf 1941613) (lf 1941613))) (node (node (lf 927828394321764490) (lf 864793393975787578) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 100617462112403) (lf 6862963501421172195358) (lf 100617462112403) (lf 100617462112403)) (node (lf 114912858317001) (lf 130856045019172) (lf 114912858317001) (lf 114912858317001)) (node (lf 25636585534) (lf 6567806592340562624548) (lf 25636585534) (lf 25636585534))) (node (node (lf 2080563219) (lf 810727101253877776) (lf 2080563219) (lf 2080563219)) (node (lf 434217) (lf 900825483422728232) (lf 434217) (lf 434217)) (node (lf 15101272277) (lf 114358336749576) (lf 15101272277) (lf 15101272277)) (node (lf 3522881) (lf 1044931877553012784) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7158066364012550996100) (lf 864780748316999696) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100066766635142) (lf 7379472332187444281368) (lf 100066766635142) (lf 100066766635142)) (node (lf 112713432342661) (lf 7822320312737077985344) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778560549) (lf 90169483231246) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624254603) (lf 878304192522305566) (lf 13624254603) (lf 13624254603)) (node (lf 130304007577741) (lf 1008900880973791260) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323589) (lf 14161182740) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315726385) (lf 104465013653546) (lf 7315726385) (lf 7315726385))) (node (node (lf 10035389090457605734408) (lf 918844288233209928) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 7852171315) (lf 7600878300367170224158) (lf 7852171315) (lf 7852171315)) (node (lf 1745107) (lf 950373882396278832) (lf 1745107) (lf 1745107)) (node (lf 3178765) (lf 936838887815741476) (lf 3178765) (lf 3178765))) (node (node (lf 84122774184073) (lf 7084360451406527102992) (lf 84122774184073) (lf 84122774184073)) (node (lf 94905178124557991190806554) (lf 7084369473998944649260) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1810643) (lf 1071947979906400264) (lf 1810643) (lf 1810643)) (node (lf 3457359) (lf 130853829574706) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13221601413) (lf 819738698689306648) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128485) (lf 8264961083723387158552) (lf 57727649128485) (lf 57727649128485)) (node (lf 15503777927) (lf 8265096221399022469198) (lf 15503777927) (lf 15503777927)) (node (lf 15638257863) (lf 97866467393556) (lf 15638257863) (lf 15638257863))) (node (node (lf 81000834017453136398098436) (lf 102259078152232) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1360121175547920422) (lf 900822184887795740) (lf 1360121175547920422) (lf 1360121175547920422)) (node (lf 1504246261309030414) (lf 14161362986) (lf 1504246261309030414) (lf 1504246261309030414)) (node (lf 7852433461) (lf 134152364916786) (lf 7852433461) (lf 7852433461))) (node (node (lf 3422724115) (lf 6715299469142098378768) (lf 3422724115) (lf 3422724115)) (node (lf 134702322573477) (lf 7822338308443889827870) (lf 134702322573477) (lf 134702322573477)) (node (lf 9002984002601856041108) (lf 129757338239036) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3522845) (lf 792724797909237798) (lf 3522845) (lf 3522845))) (node (node (lf 12550627467) (lf 7600923328666862616592) (lf 12550627467) (lf 12550627467)) (node (lf 35738221977629) (lf 8265096202707324796972) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510321741) (lf 93467883945996) (lf 6510321741) (lf 6510321741)) (node (lf 3440993) (lf 1071971073274806334) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10134610055) (lf 94562496643100) (lf 10134610055) (lf 10134610055)) (node (lf 1053936882281627786) (lf 7822347312344609701912) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128106595131529) (lf 130856044789768) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108541542600) (lf 936830091722719252) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1140973575) (lf 837768497676632116) (lf 1140973575) (lf 1140973575)) (node (lf 4362477609) (lf 1008918473160097820) (lf 4362477609) (lf 4362477609)) (node (lf 53331750412361) (lf 1949779) (lf 53331750412361) (lf 53331750412361)) (node (lf 1007723) (lf 127557308317776) (lf 1007723) (lf 1007723))) (node (node (lf 83418980840616371454885892) (lf 918813493921284112) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 135801968418983) (lf 900818886352863272) (lf 135801968418983) (lf 135801968418983)) (node (lf 1826967) (lf 130857453813843) (lf 1826967) (lf 1826967)) (node (lf 3359023) (lf 855777391849996330) (lf 3359023) (lf 3359023))) (node (node (lf 10551816850382935736334) (lf 810731499300290584) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228341815) (lf 7822320306140008218676) (lf 4228341815) (lf 4228341815)) (node (lf 1585320401323098192) (lf 8560027917512914272268) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3441009)))) (node (node (node (node (lf 1204357) (lf 878285499884830736) (lf 1204357) (lf 1204357)) (node (lf 88255274414894044026257412) (lf 819738698689347608) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575601) (lf 8265096208204882935862) (lf 12953575601) (lf 12953575601)) (node (lf 1925315) (lf 855760899175579660) (lf 1925315) (lf 1925315))) (node (node (lf 684626317392527492) (lf 107212987236382) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 33538124849165) (lf 112155286634524) (lf 33538124849165) (lf 33538124849165)) (node (lf 42336231399437) (lf 950340894765252622) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726061) (lf 93469628776486) (lf 15906726061) (lf 15906726061))) (node (node (lf 9346855575561) (lf 927848738104918074) (lf 9346855575561) (lf 9346855575561)) (node (lf 102816619585683) (lf 6715425577628246376478) (lf 102816619585683) (lf 102816619585683)) (node (lf 114912858284177) (lf 950357389050527782) (lf 114912858284177) (lf 114912858284177)) (node (lf 1843393) (lf 8560054952304818077732) (lf 1843393) (lf 1843393))) (node (node (lf 10671562903) (lf 900799095143464976) (lf 10671562903) (lf 10671562903)) (node (lf 532505) (lf 1008911876090232872) (lf 532505) (lf 532505)) (node (lf 15101272217) (lf 6125057697579801018376) (lf 15101272217) (lf 15101272217)) (node (lf 3260741) (lf 8560145030894435418160) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630585349) (lf 954852740864573456) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663461) (lf 6715425574329711493144) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412670172896167502018) (lf 8265060184905422045248) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241445) (lf 104463134605326) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476885643) (lf 1008895937332641822) (lf 11476885643) (lf 11476885643)) (node (lf 1062946280693907596) (lf 900818886352863260) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130305886822541) (lf 950357387842568212) (lf 130305886822541) (lf 130305886822541)) (node (lf 202317388120112) (lf 129753781469226) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 97316511015049) (lf 954875282128011340) (lf 97316511015049) (lf 97316511015049)) (node (lf 64324987412501) (lf 7379535385880762466334) (lf 64324987412501) (lf 64324987412501)) (node (lf 1744981) (lf 130856045117488) (lf 1744981) (lf 1744981)) (node (lf 3326221) (lf 1098968476816998436) (lf 3326221) (lf 3326221))) (node (node (lf 118757524684948) (lf 7822230214356251344912) (lf 118757524684948) (lf 118757524684948)) (node (lf 855786745484361882) (lf 8264979109117012951084) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1827019) (lf 1044909887320457224) (lf 1827019) (lf 1827019)) (node (lf 3424597) (lf 1044939574134423612) (lf 3424597) (lf 3424597)))) (node (node (node (lf 7231862348606289805445) (lf 837759151089598488) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288670217) (lf 7600896311467144855576) (lf 3288670217) (lf 3288670217)) (node (lf 44535120437257) (lf 950340894362599432) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 129752305074196) (lf 16040911015) (lf 16040911015))) (node (node (lf 95117487743109) (lf 109962102112296) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288703017) (lf 1008908577555300380) (lf 3288703017) (lf 3288703017)) (node (lf 113813078204559) (lf 14161428530) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443547861) (lf 15570108476) (lf 16443547861) (lf 16443547861))) (node (node (lf 12013756563) (lf 7526956208386795044880) (lf 12013756563) (lf 12013756563)) (node (lf 134152566751396) (lf 810742494416699432) (lf 134152566751396) (lf 134152566751396)) (node (lf 680007) (lf 134154579509308) (lf 680007) (lf 680007)) (node (lf 3490079) (lf 1071961176059396134) (lf 3490079) (lf 3490079))) (node (node (lf 51131384569869) (lf 7600959357463881646096) (lf 51131384569869) (lf 51131384569869)) (node (lf 11658630518499585720364) (lf 7084387492795500675124) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 6241755165) (lf 104463000387596) (lf 6241755165) (lf 6241755165)) (node (lf 3539297) (lf 1071986467645784144) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13356032135) (lf 100066497314844) (lf 13356032135) (lf 13356032135)) (node (lf 26941055131685) (lf 774706000279355420) (lf 26941055131685) (lf 26941055131685)) (node (lf 7969930299079227113608) (lf 1004392886252634124) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315742795) (lf 1098959680723976212) (lf 7315742795) (lf 7315742795))) (node (node (lf 2080497675) (lf 918841538447507508) (lf 2080497675) (lf 2080497675)) (node (lf 12886352044) (lf 774706000279437342) (lf 12886352044) (lf 12886352044)) (node (lf 53331750412305) (lf 950350791846445092) (lf 53331750412305) (lf 53331750412305)) (node (lf 2056427) (lf 129757942218856) (lf 2056427) (lf 2056427))) (node (node (lf 117110136283283) (lf 711647908646338576) (lf 117110136283283) (lf 117110136283283)) (node (lf 1107986125593821334) (lf 864791188308672552) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076798002143725928598) (lf 76974940848136) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3178809) (lf 1062942977796046890) (lf 3178809) (lf 3178809))) (node (node (lf 999903581552459918) (lf 900803493189877784) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228309023) (lf 8265096207105371308084) (lf 4228309023) (lf 4228309023)) (node (lf 15101305041) (lf 8560036924712169029644) (lf 15101305041) (lf 15101305041)) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 774708755769425936) (lf 1204359) (lf 1204359)) (node (lf 1026919682631049378) (lf 918817891967893528) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1630403) (lf 7822284280641524072506) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 1062926485121630220) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 900803498022609030) (lf 878300893987373086) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 97318390292645) (lf 810742494416699420) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162573) (lf 950350790370050062) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906480301) (lf 114360350015526) (lf 15906480301) (lf 15906480301))) (node (node (lf 44531361898505) (lf 900825489529700416) (lf 44531361898505) (lf 44531361898505)) (node (lf 8929061901273753084066) (lf 7527082316872943042590) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 123709085556881) (lf 1044951123167608870) (lf 123709085556881) (lf 123709085556881)) (node (lf 3227907) (lf 7674638258362913259556) (lf 3227907) (lf 3227907))) (node (node (lf 12282159251) (lf 1008885487810969616) (lf 12282159251) (lf 12282159251)) (node (lf 34638710399027) (lf 1008916274136809512) (lf 34638710399027) (lf 34638710399027)) (node (lf 761883) (lf 7010501413119470108680) (lf 761883) (lf 761883)) (node (lf 3408201) (lf 1071971072335282224) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4630683653) (lf 1008885487811190800) (lf 4630683653) (lf 4630683653)) (node (lf 3288670247) (lf 7600869289869380583448) (lf 3288670247) (lf 3288670247)) (node (lf 8412670172895966150788) (lf 7600977402648716738632) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547845) (lf 1071947980309053454) (lf 16443547845) (lf 16443547845))) (node (node (lf 15944059559947) (lf 94562496643112) (lf 15944059559947) (lf 15944059559947)) (node (lf 4228259883) (lf 1008905279020367900) (lf 4228259883) (lf 4228259883)) (node (lf 8707800064226900869260) (lf 950373880517230612) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7852679219) (lf 11811651632) (lf 7852679219) (lf 7852679219))) (node (node (lf 114908697043081) (lf 1008919579315667022) (lf 114908697043081) (lf 114908697043081)) (node (lf 3557072917) (lf 8264979101420431556638) (lf 3557072917) (lf 3557072917)) (node (lf 102762974726248130400632900) (lf 1062965522482430002) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3490065) (lf 9002866882067200196644) (lf 3490065) (lf 3490065))) (node (node (lf 1269787) (lf 7822239221555506102288) (lf 1269787) (lf 1269787)) (node (lf 1126002723126591642) (lf 7822284272944942678060) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2056403) (lf 1071984263790657544) (lf 2056403) (lf 2056403)) (node (lf 3424599) (lf 1044942872669356092) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1543626759) (lf 918841536568459288) (lf 1543626759) (lf 1543626759)) (node (lf 1400875) (lf 7527136356769936703512) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485861384) (lf 950356287525617672) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1908841) (lf 738671706776043540) (lf 1908841) (lf 1908841))) (node (node (lf 774698310208405636) (lf 123158389325864) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288670225) (lf 954868679756480540) (lf 3288670225) (lf 3288670225)) (node (lf 8781650092566125297806) (lf 14966833214) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1103514964915290292) (lf 114361960628286) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 46730922074131) (lf 711647907975233552) (lf 46730922074131) (lf 46730922074131)) (node (lf 1499191) (lf 900814488306286632) (lf 1499191) (lf 1499191)) (node (lf 1777875) (lf 1044951125180874820) (lf 1777875) (lf 1777875)) (node (lf 3227941) (lf 1071984265803923494) (lf 3227941) (lf 3227941))) (node (node (lf 10478164998020038606860) (lf 7822338300747308433424) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 35738356244511) (lf 8264979113515059462196) (lf 35738356244511) (lf 35738356244511)) (node (lf 14832804045) (lf 129751768203276) (lf 14832804045) (lf 14832804045)) (lf 3342691))) (node (node (node (lf 13745036271621) (lf 105564055535644) (lf 13745036271621) (lf 13745036271621)) (node (lf 33538124898341) (lf 864777994168942620) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262142083443753096) (lf 950357387305697292) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726091) (lf 91270471270436) (lf 15906726091) (lf 15906726091))) (node (node (lf 113809185431691) (lf 878304194132918326) (lf 113809185431691) (lf 113809185431691)) (node (lf 105564995944592) (lf 864777994169024542) (lf 105564995944592) (lf 105564995944592)) (node (lf 44535388905489) (lf 116009483075620) (lf 44535388905489) (lf 44535388905489)) (node (lf 2056437) (lf 6272640672762163413028) (lf 2056437) (lf 2056437))) (node (node (lf 117110136283269) (lf 6862900443329807499280) (lf 117110136283269) (lf 117110136283269)) (node (lf 450613) (lf 954863182198259752) (lf 450613) (lf 450613)) (node (lf 729173) (lf 78074452492296) (lf 729173) (lf 729173)) (node (lf 3178813) (lf 8560145027595900534826) (lf 3178813) (lf 3178813))) (node (node (lf 319523) (lf 1008889885857382424) (lf 319523) (lf 319523)) (node (lf 106115691405495) (lf 7822257256844736544822) (lf 106115691405495) (lf 106115691405495)) (node (lf 942187) (lf 7010528436916257636364) (lf 942187) (lf 942187)) (lf 3449251)))) (node (node (node (node (lf 1335435) (lf 819744752043212816) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 6641602569237720039448) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 7822347331036307374138) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 8707745985290935238668) (lf 7852630117) (lf 7852630117))) (node (node (lf 2885804043) (lf 878301993499017246) (lf 2885804043) (lf 2885804043)) (node (lf 130303739125925) (lf 900814488306286620) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344237589254090412032012) (lf 950363984509779982) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 131407344877774) (lf 134151559610406) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 44533509398541) (lf 927847087293972544) (lf 44533509398541) (lf 44533509398541)) (node (lf 1482805) (lf 6863008537417445982238) (lf 1482805) (lf 1482805)) (node (lf 1008921229322158224) (lf 950357389721616432) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3350935) (lf 801730897652367396) (lf 3350935) (lf 3350935))) (node (node (lf 1253401) (lf 7600833256674315042832) (lf 1253401) (lf 1253401)) (node (lf 67624059232299) (lf 1008922871206674472) (lf 67624059232299) (lf 67624059232299)) (node (lf 614427) (lf 6494001586253917896712) (lf 614427) (lf 614427)) (node (lf 3457357) (lf 9003074054247129382960) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11074084997) (lf 878288798956634136) (lf 11074084997) (lf 11074084997)) (node (lf 7046766631) (lf 7379517368183718068248) (lf 7046766631) (lf 7046766631)) (node (lf 15503794375) (lf 8265096218100487585864) (lf 15503794375) (lf 15503794375)) (node (lf 1892455) (lf 130851413655566) (lf 1892455) (lf 1892455))) (node (node (lf 42334217805837) (lf 100066497314856) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228210727) (lf 918834384642424860) (lf 4228210727) (lf 4228210727)) (node (lf 1695823) (lf 1098994317488193556) (lf 1695823) (lf 1695823)) (node (lf 9224480056519836713138) (lf 15973351472) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 936828446616682632) (lf 5829855753602429288464) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64325524299813) (lf 7822284265248361283614) (lf 64325524299813) (lf 64325524299813)) (node (lf 134704470204565) (lf 116011630624828) (lf 134704470204565) (lf 134704470204565)) (node (lf 3424537) (lf 6494019617145101828134) (lf 3424537) (lf 3424537))) (node (node (lf 10671579283) (lf 7822257235954015617040) (lf 10671579283) (lf 10671579283)) (node (lf 33539064504365) (lf 8265042159511796252716) (lf 33539064504365) (lf 33539064504365)) (node (lf 2056347) (lf 666609714691473420) (lf 2056347) (lf 2056347)) (node (lf 3490139) (lf 130857453813820) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9597689991) (lf 107212987154460) (lf 9597689991) (lf 9597689991)) (node (lf 102815948431499) (lf 7822320290746845429784) (lf 102815948431499) (lf 102815948431499)) (node (lf 128106595147913) (lf 950363984107126792) (lf 128106595147913) (lf 128106595147913)) (node (lf 860201) (lf 792714902304587796) (lf 860201) (lf 860201))) (node (node (lf 918828891447050372) (lf 1008913530458210348) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 401425) (lf 954873077803057180) (lf 401425) (lf 401425)) (node (lf 44535523156041) (lf 15570985064) (lf 44535523156041) (lf 44535523156041)) (node (lf 958569) (lf 134153170223166) (lf 958569) (lf 958569))) (node (node (lf 46732801155093) (lf 819734300642738192) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642841255) (lf 1008900880973791272) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777815) (lf 1062965524495695952) (lf 1777815) (lf 1777815)) (node (lf 3162407) (lf 8707655929791062081578) (lf 3162407) (lf 3162407))) (node (node (lf 1288046537603203086) (lf 8265096187314162008080) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 532543) (lf 7822284277342989189172) (lf 532543) (lf 532543)) (node (lf 1827023) (lf 6272631652368769122316) (lf 1827023) (lf 1827023)) (lf 3342701))) (node (node (node (lf 40134926082057) (lf 112163272884252) (lf 40134926082057) (lf 40134926082057)) (node (lf 59927477723179) (lf 954849988058529820) (lf 59927477723179) (lf 59927477723179)) (node (lf 15772262603) (lf 1044951121422778380) (lf 15772262603) (lf 15772262603)) (node (lf 16040943787) (lf 11006345252) (lf 16040943787) (lf 16040943787))) (node (node (lf 113810124955787) (lf 927848737836482614) (lf 113810124955787) (lf 113810124955787)) (node (lf 92487031319406406334308386) (lf 954849988058611742) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 6510223433) (lf 1044951123033391140) (lf 6510223433) (lf 6510223433)) (node (lf 2007261) (lf 8560036937906308562980) (lf 2007261) (lf 2007261))) (node (node (lf 954862087049461892) (lf 7600770206279531741200) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3691323417) (lf 918836583665713192) (lf 3691323417) (lf 3691323417)) (node (lf 6510288921) (lf 93467615510536) (lf 6510288921) (lf 6510288921)) (node (lf 3350935) (lf 9003074050948594499626) (lf 3350935) (lf 3350935))) (node (node (lf 1368227) (lf 6715326495137909162008) (lf 1368227) (lf 1368227)) (node (lf 105565935583414) (lf 7600923349557583544374) (lf 105565935583414) (lf 105565935583414)) (node (lf 1990885) (lf 792710504258076684) (lf 1990885) (lf 1990885)) (lf 3416479))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473791) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88253503491431971867082756) (lf 8264852997332330070040) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592317) (lf 8265060179407863906358) (lf 4362592317) (lf 4362592317)) (node (lf 1892547) (lf 1071953477733056524) (lf 1892547) (lf 1892547))) (node (node (lf 84122371432581) (lf 86864103235614) (lf 84122371432581) (lf 84122371432581)) (node (lf 33538393350157) (lf 102258474024988) (lf 33538393350157) (lf 33538393350157)) (node (lf 1679437) (lf 130856044822540) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 129753378816036) (lf 7315497005) (lf 7315497005))) (node (node (lf 927828394321764486) (lf 878307492936286266) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 133602945179827) (lf 7084324430306089467934) (lf 133602945179827) (lf 133602945179827)) (node (lf 123709085573325) (lf 130856850325540) (lf 123709085573325) (lf 123709085573325)) (node (lf 25636585534) (lf 765702100633337892) (lf 25636585534) (lf 25636585534))) (node (node (lf 2080563207) (lf 819734300642836496) (lf 2080563207) (lf 2080563207)) (node (lf 434201) (lf 918839882200645672) (lf 434201) (lf 434201)) (node (lf 14564368585) (lf 127552476479496) (lf 14564368585) (lf 14564368585)) (node (lf 3547567) (lf 1062946276330930224) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 878307490117713936) (lf 872488965) (lf 872488965)) (node (lf 126456052375714) (lf 7600833261072361553944) (lf 126456052375714) (lf 126456052375714)) (node (lf 125908377215173) (lf 8265042170506912530496) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906709733) (lf 93468018163726) (lf 15906709733) (lf 15906709733))) (node (node (lf 10403045515) (lf 864780749256523806) (lf 10403045515) (lf 10403045515)) (node (lf 130303739076749) (lf 819754091852234780) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 950349691261059092) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315529777) (lf 107763548586026) (lf 7315529777) (lf 7315529777))) (node (node (lf 79724190736521) (lf 927851487487967304) (lf 79724190736521) (lf 79724190736521)) (node (lf 33538661834789) (lf 7822239229252087496734) (lf 33538661834789) (lf 33538661834789)) (node (lf 1728707) (lf 1044957720908464176) (lf 1728707) (lf 1728707)) (node (lf 3244301) (lf 1044925280483246116) (lf 3244301) (lf 3244301))) (node (node (lf 119307280490633) (lf 7379508356586416799760) (lf 119307280490633) (lf 119307280490633)) (node (lf 105015911276715) (lf 8264961094718503436332) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810635) (lf 8560054936911655288840) (lf 1810635) (lf 1810635)) (node (lf 3490127) (lf 8560145031993947045938) (lf 3490127) (lf 3490127)))) (node (node (node (lf 11074183301) (lf 819738699561877528) (lf 11074183301) (lf 11074183301)) (node (lf 2751766537) (lf 7084387477402337886232) (lf 2751766537) (lf 2751766537)) (node (lf 8486430125394151096454) (lf 950336496316022792) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257831) (lf 9932603412) (lf 15638257831) (lf 15638257831))) (node (node (lf 95117487743115) (lf 107214866432040) (lf 95117487743115) (lf 95117487743115)) (node (lf 1360121175547920398) (lf 918836583665713180) (lf 1360121175547920398) (lf 1360121175547920398)) (node (lf 1504245711217672206) (lf 14966669354) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 16443662549) (lf 12751192124) (lf 16443662549) (lf 16443662549))) (node (node (lf 10134659219) (lf 6862873421732043227152) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573461) (lf 8265060166213724373022) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002017000365523092) (lf 15972589628) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3359007) (lf 8560081975002093977638) (lf 3359007) (lf 3359007))) (node (node (lf 837756402512576650) (lf 7822284257551779889168) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 35738221912093) (lf 6863008549512073887796) (lf 35738221912093) (lf 35738221912093)) (node (lf 6510321693) (lf 96766418878476) (lf 6510321693) (lf 6510321693)) (node (lf 3473761) (lf 1071984267414536254) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11208351879) (lf 107213926793244) (lf 11208351879) (lf 11208351879)) (node (lf 8633913990596238000266) (lf 8265069170114444247064) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107132035209) (lf 950340894631034892) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638249672) (lf 1044916484390223892) (lf 15638249672) (lf 15638249672))) (node (node (lf 2080514063) (lf 837768491234181172) (lf 2080514063) (lf 2080514063)) (node (lf 3288670225) (lf 954876376337989660) (lf 3288670225) (lf 3288670225)) (node (lf 5436465225) (lf 1949907) (lf 5436465225) (lf 5436465225)) (node (lf 1007675) (lf 129756331606096) (lf 1007675) (lf 1007675))) (node (node (lf 83418980840616371656237060) (lf 927820693310242832) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 855784546461073558) (lf 918833285130780712) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2023623) (lf 130857454690408) (lf 2023623) (lf 2023623)) (node (lf 3457327) (lf 882798990016872490) (lf 3457327) (lf 3457327))) (node (node (lf 105014032031887) (lf 819738698689249304) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228341791) (lf 8265042163909842763828) (lf 4228341791) (lf 4228341791)) (node (lf 193520556802136) (lf 8707601870102859120652) (lf 193520556802136) (lf 193520556802136)) (lf 3457393)))) (node (node (node (node (lf 1335429) (lf 89619861569552) (lf 1335429) (lf 1335429)) (node (lf 99517413499013) (lf 837753097467265048) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953567408) (lf 7379562422871689527354) (lf 12953567408) (lf 12953567408)) (node (lf 1925283) (lf 882782497342455820) (lf 1925283) (lf 1925283))) (node (node (lf 7379382255801213173892) (lf 810734797835231262) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59927477723173) (lf 113254932480028) (lf 59927477723173) (lf 59927477723173)) (node (lf 59928551710733) (lf 14161133582) (lf 59928551710733) (lf 59928551710733)) (node (lf 130307900154029) (lf 96768163708966) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 26939175854093) (lf 954865386523361338) (lf 26939175854093) (lf 26939175854093)) (node (lf 133603213631667) (lf 6862999530218191224862) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709085573265) (lf 116009617293350) (lf 123709085573265) (lf 123709085573265)) (node (lf 1835200) (lf 8707628904894762926116) (lf 1835200) (lf 1835200))) (node (node (lf 10268893319) (lf 918813493921382416) (lf 10268893319) (lf 10268893319)) (node (lf 335897) (lf 918844280247222312) (lf 335897) (lf 335897)) (node (lf 14564270233) (lf 6272631650169745866760) (lf 14564270233) (lf 14564270233)) (node (lf 3293509) (lf 8707746005082144538672) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1409392645) (lf 954870333050617872) (lf 1409392645) (lf 1409392645)) (node (lf 2751782949) (lf 6862999526919656341528) (lf 2751782949) (lf 2751782949)) (node (lf 7822338331541218279556) (lf 7822347334334842257472) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443613413) (lf 114358739402766) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624500363) (lf 1008913529518686238) (lf 13624500363) (lf 13624500363)) (node (lf 1062944631225090188) (lf 918833285130780700) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306960629901) (lf 116008409333780) (lf 130306960629901) (lf 130306960629901)) (node (lf 202317387923504) (lf 15973302314) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 114908697059465) (lf 954875284275494988) (lf 114908697059465) (lf 114908697059465)) (node (lf 4094074917) (lf 7527109338470707314718) (lf 4094074917) (lf 4094074917)) (node (lf 48933972254741) (lf 1098994319367241776) (lf 48933972254741) (lf 48933972254741)) (node (lf 3375377) (lf 8560145024297365651492) (lf 3375377) (lf 3375377))) (node (node (lf 972861642219094152) (lf 8264952072126085890064) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1126004372998078634) (lf 7379562415175108132908) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2056415) (lf 8560145008904202862600) (lf 2056415) (lf 2056415)) (node (lf 3473749) (lf 1062953972912341052) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1105927) (lf 837753098071392280) (lf 1105927) (lf 1105927)) (node (lf 7046832169) (lf 7822257240352062128152) (lf 7046832169) (lf 7046832169)) (node (lf 57729259970569) (lf 14161084424) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 15973122068) (lf 16577781927) (lf 16577781927))) (node (node (lf 112709673787525) (lf 113260637044776) (lf 112709673787525) (lf 112709673787525)) (node (lf 4362477613) (lf 900825483422728220) (lf 4362477613) (lf 4362477613)) (node (lf 131405532717199) (lf 1728572) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443547829) (lf 15838576700) (lf 16443547829) (lf 16443547829))) (node (node (lf 7748434236364146507923) (lf 7600743184681767469072) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134152566751380) (lf 819749693805658152) (lf 134152566751380) (lf 134152566751380)) (node (lf 679959) (lf 1044951124778221630) (lf 679959) (lf 679959)) (node (lf 3522847) (lf 8560226090190170095654) (lf 3522847) (lf 3522847))) (node (node (lf 10478020865789331144716) (lf 7822320286348798918672) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11658617006051033448476) (lf 7379535397975390371892) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 15101305045) (lf 107761535320076) (lf 15101305045) (lf 15101305045)) (node (lf 3162467) (lf 9003074071839315427408) (lf 3162467) (lf 3162467)))) (node (node (node (lf 7305658333200028598407) (lf 107214597963804) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 33538393350187) (lf 810734797835190300) (lf 33538393350187) (lf 33538393350187)) (node (lf 8560226109437932765320) (lf 950350790235832332) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315742763) (lf 8560226080294565445652) (lf 7315742763) (lf 7315742763))) (node (node (lf 2080497671) (lf 927848737702264884) (lf 2080497671) (lf 2080497671)) (node (lf 11879678096) (lf 810734797835272222) (lf 11879678096) (lf 11879678096)) (node (lf 5436465169) (lf 1004393987374891044) (lf 5436465169) (lf 5436465169)) (node (lf 2056379) (lf 15973810280) (lf 2056379) (lf 2056379))) (node (node (lf 99516071190661) (lf 6346391609265000529936) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107989974220062870) (lf 900819985864507432) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1777753) (lf 6051162634893771505672) (lf 1777753) (lf 1777753)) (node (lf 3211577) (lf 130853292703786) (lf 3211577) (lf 3211577))) (node (node (lf 999903581552427150) (lf 918817891967795224) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 516151) (lf 7084387493895012302902) (lf 516151) (lf 516151)) (node (lf 15101272273) (lf 6494019602851450667020) (lf 15101272273) (lf 15101272273)) (lf 3375481)))) (node (node (node (node (lf 1335431) (lf 878296495001272336) (lf 1335431) (lf 1335431)) (node (lf 1026915284114751620) (lf 927825091356852248) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663171) (lf 7822320309438543102010) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 130851279437836) (lf 7315726437) (lf 7315726437))) (node (node (lf 900803498022609028) (lf 819741997224189982) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 97318390292621) (lf 819749693805658140) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928551661581) (lf 950356287928270862) (lf 59928551661581) (lf 59928551661581)) (node (lf 1067481769849749676) (lf 127554489745446) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 44533509398543) (lf 900827140743299136) (lf 44533509398543) (lf 44533509398543)) (node (lf 8929043885775664726162) (lf 7600869293167915466782) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709085524113) (lf 1044957720237375526) (lf 123709085524113) (lf 123709085524113)) (node (lf 3252619) (lf 8560081973902582349860) (lf 3252619) (lf 3252619))) (node (node (lf 10671546503) (lf 6862963493724590800912) (lf 10671546503) (lf 10671546503)) (node (lf 34638710399019) (lf 954875276826345512) (lf 34638710399019) (lf 34638710399019)) (node (lf 680011) (lf 8560027915313891016712) (lf 680011) (lf 680011)) (node (lf 3424585) (lf 8707908134668730171440) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4630814725) (lf 1008913528579162128) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663433) (lf 8264952076524132401176) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630279) (lf 7822338331533634011208) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 7010528438015769264142) (lf 16443547813) (lf 16443547813))) (node (node (lf 24740957921293) (lf 107213926793256) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288686607) (lf 837769590141796380) (lf 3288686607) (lf 3288686607)) (node (lf 8707854109071898132620) (lf 1044951121959649300) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8255332403) (lf 114361021104176) (lf 8255332403) (lf 8255332403))) (node (node (lf 114910844559501) (lf 1008922875703066708) (lf 114910844559501) (lf 114910844559501)) (node (lf 7852171301) (lf 7379562407478526738462) (lf 7852171301) (lf 7852171301)) (node (lf 102762089264516544363790356) (lf 130856045133874) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3522833) (lf 8560226089090658467876) (lf 3522833) (lf 3522833))) (node (node (lf 2080612379) (lf 8264961079325340647440) (lf 2080612379) (lf 2080612379)) (node (lf 9224227823600260169882) (lf 8265006130714777223212) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1728667) (lf 78074720927756) (lf 1728667) (lf 1728667)) (node (lf 3359067) (lf 1062957271447273532) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2617368583) (lf 927848735823216664) (lf 2617368583) (lf 2617368583)) (node (lf 3959791659) (lf 7600923333064909127704) (lf 3959791659) (lf 3959791659)) (node (lf 114912455614661) (lf 1004399483054063624) (lf 114912455614661) (lf 114912455614661)) (node (lf 860263) (lf 9002749779680795328532) (lf 860263) (lf 860263))) (node (node (lf 918813498284261508) (lf 878304193461829676) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 401449) (lf 1008911876090232860) (lf 401449) (lf 401449)) (node (lf 8781650092566125265038) (lf 14161576004) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577880247) (lf 127556100358206) (lf 16577880247) (lf 16577880247))) (node (node (lf 46731190509587) (lf 79167521783824) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228309043) (lf 918828887084204072) (lf 4228309043) (lf 4228309043)) (node (lf 1827033) (lf 1062965523690389572) (lf 1827033) (lf 1827033)) (node (lf 3260709) (lf 792726996932493354) (lf 3260709) (lf 3260709))) (node (node (lf 85837127663780156267462668) (lf 8265060158517142978576) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362592315) (lf 7379562419573154644020) (lf 4362592315) (lf 4362592315)) (node (lf 1810645) (lf 15973056524) (lf 1810645) (lf 1810645)) (lf 3178861))) (node (node (node (lf 22541666230281) (lf 107215269134364) (lf 22541666230281) (lf 22541666230281)) (node (lf 24741897609229) (lf 900806791724777500) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 116007872462860) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 93469494558756) (lf 15906726059) (lf 15906726059))) (node (node (lf 87420906365063) (lf 864791194952532022) (lf 87420906365063) (lf 87420906365063)) (node (lf 1466419) (lf 900806791724859422) (lf 1466419) (lf 1466419)) (node (lf 6510223437) (lf 122606552842276) (lf 6510223437) (lf 6510223437)) (node (lf 2056429) (lf 6494001601647080685604) (lf 2056429) (lf 2056429))) (node (node (lf 810731505810817156) (lf 7084261372214724771856) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362526761) (lf 1008906378532012072) (lf 4362526761) (lf 4362526761)) (node (lf 5973385241) (lf 666607515668217864) (lf 5973385241) (lf 5973385241)) (node (lf 3244349) (lf 8707718980185845383210) (lf 3244349) (lf 3244349))) (node (node (lf 352291) (lf 711652306692849688) (lf 352291) (lf 352291)) (node (lf 106115691405471) (lf 8264979114614571089974) (lf 106115691405471) (lf 106115691405471)) (node (lf 106994141370981130044981282) (lf 8560054939110678544396) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506553)))) (node (node (node (node (lf 1597579) (lf 878301992559493136) (lf 1597579) (lf 1597579)) (node (lf 3691323431) (lf 6715389545532692463640) (lf 3691323431) (lf 3691323431)) (node (lf 97926681115941660810297348) (lf 8265096210403906191418) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 8707800028486463782924) (lf 7315693637) (lf 7315693637))) (node (node (lf 9597722763) (lf 837756396002107422) (lf 9597722763) (lf 9597722763)) (node (lf 130303739125901) (lf 918828887084204060) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114947084) (lf 1044951121556996110) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040935630) (lf 96768432144426) (lf 16040935630) (lf 16040935630))) (node (node (lf 44533509398537) (lf 927848738507571264) (lf 44533509398537) (lf 44533509398537)) (node (lf 4094074931) (lf 7084369466302363254814) (lf 4094074931) (lf 4094074931)) (node (lf 1008921229187940496) (lf 116010288382000) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3514795) (lf 1071954578855313444) (lf 3514795) (lf 3514795))) (node (node (lf 1677910025) (lf 7822194185559232315408) (lf 1677910025) (lf 1677910025)) (node (lf 34638576115755) (lf 6862999537914772619308) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007643) (lf 747672308961034248) (lf 1007643) (lf 1007643)) (node (lf 3490125) (lf 855781789896507442) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221568645) (lf 89620398538776) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241161) (lf 7527091320773662916632) (lf 57727112241161) (lf 57727112241161)) (node (lf 13490512007) (lf 7822347340931912024140) (lf 13490512007) (lf 13490512007)) (node (lf 7047274535) (lf 90169885884436) (lf 7047274535) (lf 7047274535))) (node (node (lf 80999653353768227677749252) (lf 100060054863912) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 2886000655) (lf 954863182198259740) (lf 2886000655) (lf 2886000655)) (node (lf 1504246261309063238) (lf 14161313828) (lf 1504246261309063238) (lf 1504246261309063238)) (node (lf 2007157) (lf 11945869362) (lf 2007157) (lf 2007157))) (node (node (lf 936845489248256140) (lf 684626310882066448) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 64325524299797) (lf 8265006123018195828766) (lf 64325524299797) (lf 64325524299797)) (node (lf 9003002018649834406084) (lf 116012436029500) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3375389) (lf 765703200144965670) (lf 3375389) (lf 3375389))) (node (node (lf 10671579275) (lf 8264979093723850162192) (lf 10671579275) (lf 10671579275)) (node (lf 33539064504349) (lf 7822338316140471222316) (lf 33539064504349) (lf 33539064504349)) (node (lf 9224371956932425629850) (lf 7674512144379207122956) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3318163) (lf 1099005860212703292) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134560903) (lf 10939072540) (lf 10134560903) (lf 10134560903)) (node (lf 129205167038635) (lf 8265042148516679974936) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107132035269) (lf 950373879711924232) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047028777) (lf 8707655917696434176020) (lf 7047028777) (lf 7047028777))) (node (node (lf 918828891648401540) (lf 819754099167117364) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3288703017) (lf 1008916274136809500) (lf 3288703017) (lf 3288703017)) (node (lf 53331750412365) (lf 15571083368) (lf 53331750412365) (lf 53331750412365)) (node (lf 206715971502168) (lf 114362363281476) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 46731190509573) (lf 837748699420655632) (lf 46731190509573) (lf 46731190509573)) (node (lf 105015642841239) (lf 819754091852234792) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728711) (lf 130856045379664) (lf 1728711) (lf 1728711)) (node (lf 3227943) (lf 9002803834970951778346) (lf 3227943) (lf 3227943))) (node (node (lf 1288063580369010710) (lf 711652306021744664) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 4362592287) (lf 8265006135112823734324) (lf 4362592287) (lf 4362592287)) (node (lf 1826975) (lf 6493992581253686394892) (lf 1826975) (lf 1826975)) (lf 3285391))) (node (node (node (lf 79791760605869319544422404) (lf 113262784528412) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59926403964941) (lf 1008893184392282140) (lf 59926403964941) (lf 59926403964941)) (node (lf 13758980235) (lf 1044957718492545036) (lf 13758980235) (lf 13758980235)) (node (lf 16846250155) (lf 104464611000356) (lf 16846250155) (lf 16846250155))) (node (node (lf 113810124955783) (lf 954870335600754742) (lf 113810124955783) (lf 113810124955783)) (node (lf 92487031301390908245950482) (lf 1008893184392364062) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750363153) (lf 1044957720103157796) (lf 53331750363153) (lf 53331750363153)) (node (lf 1941725) (lf 8707610890496253411364) (lf 1941725) (lf 1941725))) (node (node (lf 954862087250813060) (lf 7822131135164449013776) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 450601) (lf 927843783054671912) (lf 450601) (lf 450601)) (node (lf 729161) (lf 96766150443016) (lf 729161) (lf 729161)) (node (lf 3375425) (lf 801737494722134064) (lf 3375425) (lf 3375425))) (node (node (lf 1400995) (lf 6862900447727854010392) (lf 1400995) (lf 1400995)) (node (lf 105565935583390) (lf 7822284278442500816950) (lf 105565935583390) (lf 105565935583390)) (node (lf 1876163) (lf 7231916387398939181068) (lf 1876163) (lf 1876163)) (lf 3359103))))) (node (node (node (node (node (lf 1106053) (lf 3506559) (lf 1106053) (lf 1106053)) (node (lf 88255274414894044227608610) (lf 774702701744554008) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362575921) (lf 7822347328837284118582) (lf 4362575921) (lf 4362575921)) (node (lf 1892515) (lf 9002803818478277361676) (lf 1892515) (lf 1892515))) (node (node (lf 110511187370117) (lf 89620801191966) (lf 110511187370117) (lf 110511187370117)) (node (lf 59927477755949) (lf 105557411561500) (lf 59927477755949) (lf 59927477755949)) (node (lf 59928820162635) (lf 130856850128908) (lf 59928820162635) (lf 59928820162635)) (node (lf 13429720636300764741676) (lf 15973253156) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 927828394254614662) (lf 900827140340645946) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 102816485367955) (lf 7379472335485979164702) (lf 102816485367955) (lf 102816485367955)) (node (lf 114912858316945) (lf 950356289538883622) (lf 114912858316945) (lf 114912858316945)) (node (lf 3129406) (lf 7010528450110397169700) (lf 3129406) (lf 3129406))) (node (node (lf 3691241495) (lf 837748699420753936) (lf 3691241495) (lf 3691241495)) (node (lf 4362412057) (lf 927847081589604392) (lf 4362412057) (lf 4362412057)) (node (lf 14564368537) (lf 129751499767816) (lf 14564368537) (lf 14564368537)) (node (lf 3178821) (lf 130853695356976) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409359877) (lf 918823943845543952) (lf 1409359877) (lf 1409359877)) (node (lf 126455045701766) (lf 7822194189957278826520) (lf 126455045701766) (lf 126455045701766)) (node (lf 117111478853765) (lf 7600977398250670227520) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443580645) (lf 96766553096206) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476787339) (lf 878307491057238046) (lf 11476787339) (lf 11476787339)) (node (lf 792728653582860428) (lf 837768490630152220) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130306155323533) (lf 950350790772703252) (lf 130306155323533) (lf 130306155323533)) (node (lf 7047094321) (lf 114360618450986) (lf 7047094321) (lf 7047094321))) (node (node (lf 97316511015053) (lf 1008916280780783688) (lf 97316511015053) (lf 97316511015053)) (node (lf 64325524299827) (lf 8264961087021922041886) (lf 64325524299827) (lf 64325524299827)) (node (lf 1990867) (lf 1062965522348212272) (lf 1990867) (lf 1990867)) (node (lf 3260685) (lf 1062939679261163556) (lf 3260685) (lf 3260685))) (node (node (lf 84122707067016) (lf 7527082309176361648144) (lf 84122707067016) (lf 84122707067016)) (node (lf 105015911211163) (lf 7084387488397454164012) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056413) (lf 792708305234821128) (lf 2056413) (lf 2056413)) (node (lf 3375445) (lf 8707718984583891894322) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221666949) (lf 878301993096364056) (lf 13221666949) (lf 13221666949)) (node (lf 7046766629) (lf 7379535382582227583000) (lf 7046766629) (lf 7046766629)) (node (lf 1646665) (lf 1004379691844468744) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 104463537258516) (lf 16577847527) (lf 16577847527))) (node (node (lf 112709673787531) (lf 105564055535656) (lf 112709673787531) (lf 112709673787531)) (node (lf 1360121175547887630) (lf 927843783054671900) (lf 1360121175547887630) (lf 1360121175547887630)) (node (lf 114912858300559) (lf 14161412144) (lf 114912858300559) (lf 114912858300559)) (node (lf 16443662517) (lf 13153894460) (lf 16443662517) (lf 16443662517))) (node (node (lf 10403094675) (lf 7084234350616960499728) (lf 10403094675) (lf 10403094675)) (node (lf 134702322458773) (lf 8265069173412979130398) (lf 134702322458773) (lf 134702322458773)) (node (lf 729159) (lf 15973638204) (lf 729159) (lf 729159)) (node (lf 3408159) (lf 1044926379994873894) (lf 3408159) (lf 3408159))) (node (node (lf 33537051025429) (lf 8265006115321614434320) (lf 33537051025429) (lf 33537051025429)) (node (lf 33538661785629) (lf 7084369478396991160372) (lf 33538661785629) (lf 33538661785629)) (node (lf 6241820749) (lf 97865930522636) (lf 6241820749) (lf 6241820749)) (node (lf 3490145) (lf 8707800059272789360708) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13355835527) (lf 98966985670684) (lf 13355835527) (lf 13355835527)) (node (lf 1053944578863022218) (lf 8265096191712208519192) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128107668906121) (lf 14161117196) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638233288) (lf 1062930883168141332) (lf 15638233288) (lf 15638233288))) (node (node (lf 43432789811215) (lf 864790095440904244) (lf 43432789811215) (lf 43432789811215)) (node (lf 4362477585) (lf 1008919572671741980) (lf 4362477585) (lf 4362477585)) (node (lf 44535523123217) (lf 1949919) (lf 44535523123217) (lf 44535523123217)) (node (lf 8255266875) (lf 15973613648) (lf 8255266875) (lf 8255266875))) (node (node (lf 99516071190675) (lf 954842291477118992) (lf 99516071190675) (lf 99516071190675)) (node (lf 1107989974220161190) (lf 1008905279020367912) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1630359) (lf 1099005866588143720) (lf 1630359) (lf 1630359)) (node (lf 3162419) (lf 936842186350624810) (lf 3162419) (lf 3162419))) (node (node (lf 999886538786652302) (lf 837753097467166744) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 516155) (lf 8265060178308352278580) (lf 516155) (lf 516155)) (node (lf 193520556802128) (lf 1071946880663191564) (lf 193520556802128) (lf 193520556802128)) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 107212047613968) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 864774695634141208) (lf 125906229502117) (lf 125906229502117)) (node (lf 565315) (lf 7527136375461634375738) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 936825693676208140) (lf 1990851) (lf 1990851))) (node (node (lf 900799099506311300) (lf 810737553727979550) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 59926403915789) (lf 116553870016540) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162629) (lf 950349690858405902) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906676941) (lf 11140562982) (lf 15906676941) (lf 15906676941))) (node (node (lf 44531361898509) (lf 954870335869190202) (lf 44531361898509) (lf 44531361898509)) (node (lf 133602945163411) (lf 7084360459103108497438) (lf 133602945163411) (lf 133602945163411)) (node (lf 123709085556937) (lf 950367284655325222) (lf 123709085556937) (lf 123709085556937)) (node (lf 3162371) (lf 1071950180808736804) (lf 3162371) (lf 3162371))) (node (node (lf 12282175639) (lf 927820693310341136) (lf 12282175639) (lf 12282175639)) (node (lf 11511056562061215858712) (lf 927851479636181032) (lf 11511056562061215858712) (lf 11511056562061215858712)) (node (lf 761931) (lf 6493992579054663139336) (lf 761931) (lf 761931)) (node (lf 3342661) (lf 8560226095687728234544) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483134469) (lf 1008885487810928656) (lf 2483134469) (lf 2483134469)) (node (lf 22542605918217) (lf 7084360455804573614104) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412634141899923931268) (lf 8265069192104676802624) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 127552879132686) (lf 15906676933) (lf 15906676933))) (node (node (lf 7453250302387237781643) (lf 94560953106467) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062946280693858444) (lf 927840484519739420) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707854109071898132676) (lf 950363984912433172) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 202317119488048) (lf 134151828045866) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 114910844559503) (lf 1008918479804039244) (lf 114910844559503) (lf 114910844559503)) (node (lf 4094074901) (lf 7600896314765679738910) (lf 4094074901) (lf 4094074901)) (node (lf 51132995510293) (lf 950367285460631602) (lf 51132995510293) (lf 51132995510293)) (node (lf 3440913) (lf 8707718976887310499876) (lf 3440913) (lf 3440913))) (node (node (lf 118757524684936) (lf 7084369458605781860368) (lf 118757524684936) (lf 118757524684936)) (node (lf 1126004372998078618) (lf 7527136367765052981292) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1826971) (lf 8560226073697495678984) (lf 1826971) (lf 1826971)) (node (lf 3539285) (lf 130854634897468) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1006706695) (lf 878304192119652376) (lf 1006706695) (lf 1006706695)) (node (lf 57727649128457) (lf 8264979098121896673304) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135164195684672269221896) (lf 1004392885984198664) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15503777959) (lf 134150351650836) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552868493) (lf 113262784528424) (lf 112711552868493) (lf 112711552868493)) (node (lf 401453) (lf 918839882200645660) (lf 401453) (lf 401453)) (node (lf 8781650092566125297862) (lf 1826876) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16443416757) (lf 1949756) (lf 16443416757) (lf 16443416757))) (node (node (lf 1220629) (lf 7822104113566684741648) (lf 1220629) (lf 1220629)) (node (lf 1098977826827436180) (lf 837764092583575592) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 581655) (lf 130856045232190) (lf 581655) (lf 581655)) (node (lf 3178789) (lf 8707800042780114944038) (lf 3178789) (lf 3178789))) (node (node (lf 10478164980977407000588) (lf 8265042144118633463824) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11658630518499183001628) (lf 7527109350565335220276) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 15101305037) (lf 114358605185036) (lf 15101305037) (lf 15101305037)) (node (lf 3228003) (lf 1071986469256396904) (lf 3228003) (lf 3228003)))) (node (node (node (lf 1122313) (lf 102265520603164) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 819741997224149020) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262138234951729288) (lf 950356287794053132) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040960235) (lf 8707800032884510294036) (lf 16040960235) (lf 16040960235))) (node (node (lf 5301854223) (lf 1008905283517022260) (lf 5301854223) (lf 5301854223)) (node (lf 105564995944592) (lf 819741997224230942) (lf 105564995944592) (lf 105564995944592)) (node (lf 53331750395977) (lf 950356289404665892) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846315707) (lf 15973843052) (lf 16846315707) (lf 16846315707))) (node (node (lf 117108257235077) (lf 6641539514444890226704) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653868811560468630) (lf 918834384642424872) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288981) (lf 6124949611188743929864) (lf 6510288981) (lf 6510288981)) (node (lf 3277113) (lf 1098971775351881770) (lf 3277113) (lf 3277113))) (node (node (lf 8191210140077751713934) (lf 927825091356753944) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228309023) (lf 7379535399074901999670) (lf 4228309023) (lf 4228309023)) (node (lf 1013431976714764496) (lf 6567806579146423091212) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3408249)))) (node (node (node (node (lf 1597575) (lf 810737552788455440) (lf 1597575) (lf 1597575)) (node (lf 1026919682161262724) (lf 954846689523728408) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1613893) (lf 8265042167208377647162) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 1098955282677465100) (lf 7047258181) (lf 7047258181))) (node (node (lf 1006739467) (lf 819744752982736926) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577771) (lf 837764092583575580) (lf 130304007577771) (lf 130304007577771)) (node (lf 59929625468941) (lf 950357387439915022) (lf 59929625468941) (lf 59929625468941)) (node (lf 131407344877774) (lf 129753513033766) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 26939175837705) (lf 918839888039215168) (lf 26939175837705) (lf 26939175837705)) (node (lf 8929061900174174208146) (lf 7822230222052832739358) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 941365585509941392) (lf 1062965521677123622) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3293443) (lf 8707655926492527198244) (lf 3293443) (lf 3293443))) (node (node (lf 12282224791) (lf 7084324422609508073488) (lf 12282224791) (lf 12282224791)) (node (lf 33539064487979) (lf 1008918473160097832) (lf 33539064487979) (lf 33539064487979)) (node (lf 1007699) (lf 8707601867903835865096) (lf 1007699) (lf 1007699)) (node (lf 3375437) (lf 1071984266475012144) (lf 3375437) (lf 3375437)))) (node (node (node (lf 9463472261) (lf 107212584484888) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128487) (lf 6863008534118911098904) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302198343) (lf 8265060189303468556360) (lf 5302198343) (lf 5302198343)) (node (lf 15369543845) (lf 1071953477867274254) (lf 15369543845) (lf 15369543845))) (node (node (lf 42333143965709) (lf 98966985670696) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228259879) (lf 864791188308672540) (lf 4228259879) (lf 4228259879)) (node (lf 8707854107422429315212) (lf 1062965520469164052) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443662515) (lf 127555160834096) (lf 16443662515) (lf 16443662515))) (node (node (lf 114910844559497) (lf 1008922877850550356) (lf 114910844559497) (lf 114910844559497)) (node (lf 7852171285) (lf 7527136360068471586846) (lf 7852171285) (lf 7852171285)) (node (lf 102762974726248130400632852) (lf 116011227922492) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3178773) (lf 8707908128071660404772) (lf 3178773) (lf 3178773))) (node (node (lf 3959660571) (lf 7084387473004291375120) (lf 3959660571) (lf 3959660571)) (node (lf 35738222026797) (lf 7527172396562072010796) (lf 35738222026797) (lf 35738222026797)) (node (lf 2056395) (lf 81373255860236) (lf 2056395) (lf 2056395)) (node (lf 3391835) (lf 130855843004476) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4764852231) (lf 954870333587488792) (lf 4764852231) (lf 4764852231)) (node (lf 7181131819) (lf 7822284261949826400280) (lf 7181131819) (lf 7181131819)) (node (lf 110514274869385) (lf 950357387037261832) (lf 110514274869385) (lf 110514274869385)) (node (lf 860261) (lf 6494019607249497178132) (lf 860261) (lf 860261))) (node (node (lf 7527046280383705464964) (lf 864785697394393132) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362477585) (lf 918844280247222300) (lf 4362477585) (lf 4362477585)) (node (lf 8781650092016033906830) (lf 14161674320) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577781943) (lf 129755123646526) (lf 16577781943) (lf 16577781943))) (node (node (lf 29139004497941) (lf 774698303697944592) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691405351) (lf 927836086473162792) (lf 3691405351) (lf 3691405351)) (node (lf 1777863) (lf 130856045281348) (lf 1777863) (lf 1777863)) (node (lf 3309861) (lf 7674638261661448142890) (lf 3309861) (lf 3309861))) (node (node (lf 10478164998020038557708) (lf 7822347307946563190800) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 4362592311) (lf 7527136372163099492404) (lf 4362592311) (lf 4362592311)) (node (lf 1810637) (lf 134149814779916) (lf 1810637) (lf 1810637)) (lf 3244397))) (node (node (node (lf 40133852274697) (lf 109962102112284) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926403964965) (lf 918821190502694940) (lf 59926403964965) (lf 59926403964965)) (node (lf 5302231115) (lf 122604942229516) (lf 5302231115) (lf 5302231115)) (node (lf 16846282987) (lf 96768029491236) (lf 16846282987) (lf 16846282987))) (node (node (lf 113809185431687) (lf 878307492667850806) (lf 113809185431687) (lf 113809185431687)) (node (lf 32439284441139) (lf 918821190502776862) (lf 32439284441139) (lf 32439284441139)) (node (lf 53331750395921) (lf 950363985986175012) (lf 53331750395921) (lf 53331750395921)) (node (lf 16846332141) (lf 747687702123823140) (lf 16846332141) (lf 16846332141))) (node (node (lf 954846693886673028) (lf 7379409277394614468624) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362526745) (lf 864793387331960872) (lf 4362526745) (lf 4362526745)) (node (lf 6510288969) (lf 90169080578056) (lf 6510288969) (lf 6510288969)) (node (lf 3277117) (lf 1071961176327831594) (lf 3277117) (lf 3277117))) (node (node (lf 417827) (lf 6346391613663047041048) (lf 417827) (lf 417827)) (node (lf 106115691372703) (lf 7379562420672666271798) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892581) (lf 8707628891700623392780) (lf 1892581) (lf 1892581)) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 837759150552727568) (lf 1335443) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 6862963498122637312024) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115943859833552900) (lf 7527172407557188288576) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 8707908114877520871436) (lf 7315693605) (lf 7315693605))) (node (node (lf 10403029131) (lf 837759151492251678) (lf 10403029131) (lf 10403029131)) (node (lf 97318390243469) (lf 927836086473162780) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886871749) (lf 1044957718626762766) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040902862) (lf 97867943788586) (lf 16040902862) (lf 16040902862))) (node (node (lf 10035389090457605750796) (lf 954870336271843392) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 3557187621) (lf 7379517371482252951582) (lf 3557187621) (lf 3557187621)) (node (lf 1728595) (lf 122607358148656) (lf 1728595) (lf 1728595)) (node (lf 3211529) (lf 855774093315112996) (lf 3211529) (lf 3211529))) (node (node (lf 1677893641) (lf 8264916043329066860560) (lf 1677893641) (lf 1677893641)) (node (lf 94905178124558541550665754) (lf 7084360466799689891884) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12765696388744587329562) (lf 8560036922513145774088) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 3359055) (lf 1044932977064640562) (lf 3359055) (lf 3359055)))) (node (node (node (lf 10000375941) (lf 107212584583192) (lf 10000375941) (lf 10000375941)) (node (lf 3288670245) (lf 7600878297068635340824) (lf 3288670245) (lf 3288670245)) (node (lf 15503843527) (lf 8265069198701746569292) (lf 15503843527) (lf 15503843527)) (node (lf 16040927463) (lf 93468420816916) (lf 16040927463) (lf 16040927463))) (node (node (lf 81000834017446539126980612) (lf 102258474024995) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228210703) (lf 1008906378532012060) (lf 4228210703) (lf 4228210703)) (node (lf 12322785372643846045710) (lf 14966620196) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 7852679253) (lf 104465550524466) (lf 7852679253) (lf 7852679253))) (node (node (lf 936845489248256136) (lf 6346364587667236257808) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 64324987297813) (lf 7822320294045380313118) (lf 64324987297813) (lf 64324987297813)) (node (lf 8117540287063797563540) (lf 127557509644348) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3391773) (lf 7010528451209908797478) (lf 3391773) (lf 3391773))) (node (node (lf 12550660251) (lf 7379562399781945344016) (lf 12550660251) (lf 12550660251)) (node (lf 33539064438813) (lf 8265060173910305767468) (lf 33539064438813) (lf 33539064438813)) (node (lf 1810525) (lf 90169349013516) (lf 1810525) (lf 1810525)) (node (lf 3375457) (lf 130857722282044) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11208302727) (lf 13086556188) (lf 11208302727) (lf 11208302727)) (node (lf 837764100167843978) (lf 7822338305145354944536) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912455598217) (lf 1044957718224109576) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108541542600) (lf 855765297222090772) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1171471) (lf 878301994975412276) (lf 1171471) (lf 1171471)) (node (lf 4362477613) (lf 927853678659469340) (lf 4362477613) (lf 4362477613)) (node (lf 5436465229) (lf 15839420524) (lf 5436465229) (lf 5436465229)) (node (lf 2056315) (lf 127556503011396) (lf 2056315) (lf 2056315))) (node (node (lf 46732801187861) (lf 864770297587531792) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505322675) (lf 837768490630152232) (lf 135802505322675) (lf 135802505322675)) (node (lf 2023635) (lf 1098994321514725456) (lf 2023635) (lf 2023635)) (node (lf 3162411) (lf 801734196187250730) (lf 3162411) (lf 3162411))) (node (node (lf 1288063580369010702) (lf 83565568294936) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 4228341815) (lf 7527172400960118521908) (lf 4228341815) (lf 4228341815)) (node (lf 1843297) (lf 6567779557548658819084) (lf 1843297) (lf 1843297)) (lf 3375473))) (node (node (node (lf 84122371432583) (lf 116559171977244) (lf 84122371432583) (lf 84122371432583)) (node (lf 33538393350181) (lf 94560953106460) (lf 33538393350181) (lf 33538393350181)) (node (lf 15772278987) (lf 1062965519932293132) (lf 15772278987) (lf 15772278987)) (node (lf 15772246187) (lf 107763145932836) (lf 15772246187) (lf 15772246187))) (node (node (lf 711647915559436422) (lf 1008906383028650038) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 92487031319405306755432466) (lf 6641602572536254922782) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5436416017) (lf 1062965521542905892) (lf 5436416017) (lf 5436416017)) (node (lf 137455329968348) (lf 1071947981785448484) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1237015) (lf 8264852992934283558928) (lf 1237015) (lf 1237015)) (node (lf 450585) (lf 954865381221548072) (lf 450585) (lf 450585)) (node (lf 5973286937) (lf 9127297032) (lf 5973286937) (lf 5973286937)) (node (lf 3408193) (lf 882802288551755824) (lf 3408193) (lf 3408193))) (node (node (lf 1466531) (lf 7084261376612771282968) (lf 1466531) (lf 1466531)) (node (lf 105565935550622) (lf 8265006136212335362102) (lf 105565935550622) (lf 105565935550622)) (node (lf 1876131) (lf 7674638245168773726220) (lf 1876131) (lf 1876131)) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p29889 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d340c7913315d606d44c08a7f0b7e2d342eb8b55016e074c0e783b907861bec0a78b4f222a2d2a86acb512272281e1c58a068b4316a42d090d4a27329fc5ad9125169a063c3e187f30f2a1f043fd87a90af216fc2eb85d516aa2d642909137029e06ac0d8858d00de2d4c277841908a61b6c29951378a422d340c791250f821fec3d485790a6a10645a991358112401a899c5a1169a43dc87f8b4ea263400c3f7512f810a01fc011512d835e06ac01c910ca2571fec3b847b18ffe1ec42a850bf8b3a42fa894c5870a811e0e3c28782a23f201488dc7e70f452d365a6911b15d60de45a8911f14fe449e0da85790b8a17943df87ff0e8a3f6e1f58fdaa24b15e4891c5c50bc9448637283e321a5447686585e4a23729fc5a6911d2236447e3858b5aa23715e42e285e50f7e1ffc3fe83ed0e061b9488d8b4ea23b2d341bc8b50a2373f7c0c5837f140d0bde17b8fe4a23305c42a0511787e21c1288ac301069917862bb84fb0bc1444e07c8ff6a223028c0114ce78d3a339a887c62b04253f7e2ee8fdea21b17741fb910d00b607b2886c5dd07ee435c85081bb0045442e2bb84fd0bc53f7e1fa8fdea213440c3df51078b8a42ea87fc6e521fd44161ee82d908121df4881c7ff0ffa1c1a880c167004541f6291907ca1ff0f5486850fda17606043e581dd0e9b1e143a650fb9da20cd473d50f98b9e144c2f750f787f23f7a39dc7f30e7543d621b84770f49429e85387fca1b343643a250f3807e05d400c80daa1e303e426850ef8a461502876c4210a7943ae2838479096143a63c0874b03bd439e23a84b6a1cb148c29e50e38f921f1a870c149062102560db83b903a1024e04980070129437e07281e08e8314843a050dd86020eaa86dc301075d43663ff87bea1af17741fb90d5832e07a2869c5e521a31efc867c7ff0ffa1c0a866c1bd01e2079a865c7bf21931ffc3fe50c786020da2862c3d70e05430e0df85dd1fbe0ebc0c88197062943063df8fdca17f0fbc38150bd87f2065c7ef50bb8af6179285cc2d9081142de21c8470a16b0f4c0dc81dc8f27114c3d487fb0f251eae3f987aaa16714842b78537200a3f72858c7fb10011d0629b87ab0fe61d040e850af831e06aa3a5c7c90e9542b63fd873ea15701bc09050a98f8e1f243fa50a78ffe1df2852c7450ffe1cf2851c18b1fbd408e2ec9022a14306f40f44209806a082284fc5d3084214fa84ec4811fe1426e05090248c9f193c326856aa13319ec34c50978c1a180402f8226a12b00fc06d50938142034a848c6250cc1423e3138660a11b19d4050829d04c94156325869881bb02ac2de40d981b2002406e4753a0aa1d4a819c64b0cf640cc114508b8cea098283fc1ff20fd422636d86aea10f19bc15650858c8a4122841c75521030f2c3bbc7dd0eed41fe0a48345205941f62e68540a0f7029c131441f881e125420f478d8f7a1e3283cc6250eb941de2fd86090d2941d606d84a1095a16f2839c43b08e141c63368686a0df10f4011506d8c0617ec330506b881e14c420e50698392419e04b810d017941962c2856aa0c7011c29d817aa017011c805506183860704011505f809a008a82ec6090d31416e3878004a0b307041d7505783e60d5c17d47118e22001282ac7eb0ee9414e33e85bc886710442558432a0a316142a044a98952127c2de47678fee1d9a827c5b7096941362fa87d50fee1f32825c4110865412603282268fb7088c11280110c02099a38dc71b0fb51d6e3fb875a8fa707e40248637042d1d7631f86608e2b1c543ae46738bea1c6c3e946718ce219cc2de50478cde1a62822c6130046088430980230dae06641b6503583f2410c10a85f70bf240d2821c0070012089c3008262a0831914330503f8cea098a81ec75f0ee540ee20880490c6e10ba81cc411009218dc218475f8fee1d7a81bc6750d2940d611390338022098a25cc55b06d912ce25c85a5096540c623e84b48e531ef4394502f8e4a1e263f58788a05b1adc18b502b83f2012431b8214a0531fac3a950278cfe02b413247cf8e2a1f3c2fa50258cf6098a811c5cd0b0617ba810c72d020b1ffc3a2410382060044082501b8d6e0d0c36949cb939613fc278901a9397408480d84df1395408627c84ed1865407e1c483790716282a80ec37d071a28e280dc9d109ca272280cc0a70cea099a80bc6590cb62bd2333c5d90b1214542f746658cce17dc33250158bb2148c2c1856a845708dc1158d94a0271764282847909a13fce2ed8ff28d3719ec34d50118cfa098a807c6790d2d403637886ef0c2511ce0de802288db11cc2ab846ca017104429d8633086519e633c86770b7940262c681aca00f16340d750058f82400e3fd87a8a003172429a81cf1fff1eac3f987409ffb17140e785e31ff71cfc3fd87c09ff311dc24d47a5900e12f438ec71d0f493fde2ed843908f2140c2684ff58bb214247f9c43909a93fc621c85d90a1213427f7c6ed0dfd3fb66cd823b1b511a7e33d82668d3b1a7c300869c9fd706e437281df1fd31c0c7f3c74b0f92201a7f2c1b7077a0e7a1d6c67f0b7906c60d8855b034d0eae1d685bb07553f8e344868f0c253f8634586910c253f7e0df81e89fbb15bc2e085e49fb7061c0ee4fd98a0215ec2f44fd78b8613dc2bd85e08147027c05185bc9fab052418a4fd383e208227e8c03f01a9) (ReplayFast.packedGroup 6 0x42360fe908ca10b07ec842502783fa409a81ac293206945be0c481a883df17740f7516d860a184a8b5c43b0ad545a621c850b08e1459e23c84b4a2cb00dc04551638a2211aa212c5230d9610928b0c5db087215aa8a8c1ab035e05a489750cd8bba433288cc5311a59428e2ec90a2a21f0b94357479d8f921e72331c62b0cc543de1c68184a16303c407a8022a147173c28785ee976b06d47ed4bb38ace11c25d8c479175f173c28284ae975b17648514ba782e222ca5cfc18103b92d3627d86ae960b07e48874a21829e06aa4cbc5d10ccd0bce87b82f28ffb1bac37486128f47141c25747958b5216ec37f47858fe61e523a1c7850e851da63f587688ee31b941f1870285ef0bdc39f90b10ee10bde37283e305ed150605b8dce85e7061451082f3174e06dc0c28b4d160a45445da85d10cb6162c37283e90e061ff440088050ffe1fec3f387b70f462ebc4cb82e51fd622d406f80e70a9215345d88383173e44645d985c90b3e11d47f88bad00f213fc2a04baf8b16176433385ef175a1364286851317622ebc8afc43721e145465a68b0505e62e9c87ac5c521a543c623b84bca1cf1aa425e868321cd434e2bc86e507d2434a6d1c5dd0872142c8784ba38b0e44625a6c5dd05e62e9c0c28b4d0ba2196c2c585ef09b22e8c4cb82e50e7e1ff43ff87df0d5d2e8e2ee858b0bde1364372866707ce14342898bad0e062ec487a8bae969b22bc5da48d7819a008a29ac5210a691fbe05b81d285e743dc0c282f314411ea621b84508a831e4439684510242048c21a843701be02dc5d89013175d113e3cf872c85e7368c38685d1089e15f45d68667132e15cc5d9818505e60b942a086cf07062e7a2a0c667132e162c0da90ed0a822ebc06c873d016e13e43ff8b4d1bfd113e0c2870d0b16196c46b85d10dda0df45d1818f22ba2e7c18091510d7a1b3c36e8bb30fde14842e487fb0f5214dc0a7844f0359454637f834b069a01148a8515d870606122a0c58b0a4615040a790ed0cce2ebc4cb8b4f8b962d3a5a6c4d90a122d345d8515b83f20d2a8acc6f90965455e0228176a1ab057c0e847bd869643541a64717800a1ef438b51558b8a06d487e51198d9e4462812c1fd204944a629185d52251454e16a86aea2a318c410a514b8a42053c29b50d5808a08526d1d0d5229643dc58247358f0a1cd26cccdb31b3208c46d1479f8ffe1e7a8a5d0f72295453e37690daa29b00dc069503f83fa40fa8a5c185144217442ec858b214617bc1e884d922930b5432d91478d5e1c1c8a2d0c90fbd450e2ce859103a14506290857302be1b0c2e48536a1db148c876509f816e138408f47e58a46427a29ec7e70fc91096212853ca27f0df40c250518a4617543679050a233148c2ea9118a277062c2ee81e7035e06ac078913a9fdb3d141288feca277059c89750d5830a0e2486a51378bba428a87bc389030943a640287658fce1d9286acbb5160a4354510c38d144143562ee85c50af2179485187bf0ffe1ff41e88706a17b05640e850b585ae039487484089fd31b945adc3e911692d660b9816b00452d5e2ee8197037e07ba5aac65908a12d4e2b3856506d12d462ea86fe969f02dc0e74b4d8ffa1e7c5a5c0e715d71c042cc84c094ff11e42de4a0782d2008a4c0c6c50c251d0639e81d28e1f057c2e486c30e810d9e176840c86cb0d942b48366830b0614385870e916b3fa40ee470f94fe2d6c38788af169d22ce0c788b18b0e06aa457c5790b8a1f1e2f287818f7e1d163ff87fd0e7f1b9438047238b4e16a41d7470f969a0f0c57583f116b615e42e291090bc90f0e2ee90bc830b2d4450383c315d606142ec90d50b1617bc5a883dd0e1e260417982e713022bac0728e271d761324081470f89b2199c289850d16a62d545ab843708ee1e9438343c3830a17642c58b4d031e29fc5a890f7169e0ee41e1898107aa1b94173870307a7429c20443c3830a43542ec85ef0cce14345a986650cb2069e34e8eec830b2d445038a7f16b62d4489287c70f921e043e087fb0e7e1efc3ff87450b8a43545a688b1031e22d457581b5030a26041e181a707022d2c38781d3089e2d3c1e981df021a1022387cb4d11620ee45a7844fa27e0c0401d8348878744943e087fb0f521cfc2e28579169a22c40a7809503a2073c5a783c3016e1bb45a58b5502da05c41808b590a4244ec29b4185821206d45a6818f16a244943e187f30f2a1f1c3e487810f821fec39f87bf0ffe1d142e28579116222bc4599137228207440e980b1005a069c0d5806f011202142c38b5316b2057c0aa8b4b227e2d3c1e990b503be10242a7818501be025c1648005027a1c3c26c87f7089e1c8c20c80bea27f0c041a6913f069145065a6818f11620ee41e18b4f16960c040d3834d0692021489fc6cd042944de5a891250f821fec3d4873f0b8a15e486a8b4d1162053c04a81d1169e0f0c3768b4b02da05c41808b590a4244dc29b8b5522771af437f834b0d1e085245aca7f16a217745a6818f21ee2d3c89287c10ff61cfc2e28095029e1efc3ff87fd227607b485081e9037622d43e587850e6a260406f8b4d031e2d440d381ab00de16345a984fd05ce048245ac8b1116a03d4011913d810a06c289dc3d122731b9438150d58ba24352899c18f0b1606aa86acb51140e435453f8b5b16a244943e087fb0e7e)) (q (ReplayFast.packedGroup 6 0x49b46ed82851e0949b6137826d1bc149ae02292698c6a0862933c3ed07e20f9c58d52658cb2451a3edc5c10fb5497e2bc925ea4c716442f252618e0e432c2f1525f8ae6160453352538b8e14da321c6430c8215aa8c3c5c10a6d434627887928ea7171c24e91870a6d0c9e3a983ce864b0c9c192433ba1a2178a193d253064e0cea92ec631054a086292dc5dd08010c9676883251d85496620c8534a4af0ebc80883aaa4ab00241314325864a3a2219dc33b1cf1494e75e83291cf5494614e903ea49f164c2c888b4a49b0974309524b9b6a35cc08b8e26a49314042f352478af23ff2922c5c50af247da921c18f200d489e9138468a4830fcc1808722a1bf061c86f4fe9830206d47f4523fa1a6287a0bed005228105e60be800b02f148f627b80b71ff9416e1f8905aa47703943e852398db61aaa91bcbb50e96201c1f78706a46b140433952338082034a339c2db0d5d01c60538022800b19cc0388004a463195435446f187ee1bc2917d1ab098548b6190839ea45702841315229a17e1efa8b2c05f22c9489e01e904aa44b10542de52238e6a0482910c5c10bc5487e39f8b02a43b18fc3138612a1bf0fac86f521b8cfe098a90cc67f015a098a863c55b0ab20fcc863521787ca077a90ac1bf229d455e180914f069a0d2c0a39156a427010410c52118c5a483e3378612a387039c8e184c083b7039c0ed520d842a001c113520b8ef61d62904c62f085d481e0de80fb03cd481632c857d08ee10dc25e87a1223647c440285970e01480e0da81dca21b061c886479d8f3a201a900c533226344c436e51ff816e10646e651fd886e19648f887a1100646828f8c7850aa211440bf91f0a3f7062c0d551f98e7a04143cf84bf897e076a8fbcffb0bc947d60c6808ea3e7027406951f180de06ba8f7c439099d47b60c781aea3d743343f851e98b3212728f3c7b30db947960da81d0a3c7438c2f351e18ad206aa8efc6330861477607b8022a313462429b51db886218bc25a51d980ca08a28ebd1b30dfd41368268686a3ab053c03781b0a3a7130c08886aea3a30c3435d51cf886e130a8e6c6372095472e7718e9304623a028e4c569035d471e88d87c4a38b062c0d744bf8a9e12fa8e1c59b03b5470620b8534a37f19bc34a51bda236201438347938832171c3c98534a377039c3e851b9808610ba8dbc6b91fa946768ce8804a36b12f488f870088a715fc35e8545082e1b6c22951b38b6e12da8d8c03d011907be06f81eea21b06e488651af811a46b60098174a357446c3a451a98ffa16f28a5c6bd2295469e25780430861469601f80d2a34711ec25743058daa0c1435d51a1897a467e2cc8700a17f041486490bf1fb51bc60df830116ae0ebc1d586f120f5467688d84c0a33706fc0f75199803205d28cbc037096146560539024a3271a0c356519188fa12c28c7c03d0859064e0cc8192a2b343b42109158a31b0fc48aa518b830206d40ed5189a0061f042f251878f361eb2859c5c10d8642ca8c2c4c32307447c3825181a0061f042f147b58f6a201a8bfc4bd0d521c7638e87e896ab10dc5aa517d8322008a8bdc1e7037e0fea8bcc633085d454623c84cea21b1b941f088b4a167178c8028536a11706440a647b78d9e439238bc7170f6d416e5cf90438e9640ce4038706a03b028406d50018cb2114a7f5c0490c6e086254cc30106c91ffe023842e8ff711e426847f987da1c1a38fc62908551c46388871e8fef0bcc54c47f3807200f429f41938326008a3f8c58722a11fae0cb910c8fcf148480047dd8b8242ca3edc57922411f461f48fea8413188c10447cd83fa1f6a3e4c1fd2115107e30e841e8f7707f4819423587124072115c23504550bf60fe904283ef07dc17e42fb83ee0bea17fc1f705fd0be60fb82f884b307d412c441b881e106a20ec40f0839081e0f88206841707c410545378a4214da299c5210a6508160f882048f6b1f243da47338f921cca389c7eb0e251c463fc87108ea31fe43a8479b8fce1e6a398c7e70e6115463f985508f671fcc3f847198ff61c623ccc7fb0f311e3e3ff87b28ec71ffc3b1477b8ef61e3a3b7c7dd0edd1ce63ee87388beb1fdc2fa47b98fee416a2fac7cd0be91ede3e885f48b3f1ee42cf47b58f76167a3d9c7b50b3d1c663db859e8aa31ecc2a840058e320012389c71300092d6e37281b916b518f631e821f83e6087a8bbc3a504c2182412f917580320c5a876c5850ba643b28b9c18b03d110962ea8424a1f3176487c50a18bba4282870c1ff21c141ee0fe907aa09307ec824509b83fa426a80cc1fd2031406e31a901aa05b07fc816501183fa404234fc1fd0d3d08660fc8218842f07e410b442b882210aa218c41108611aee29386ba829b14a40a6421383f2084a10ac1f9042908460fc8210845307ec114425f83fa097a2f7c5d90bdd089e0fd8226844b07ec112422383f6088a2a2c5230a8914fe291853e8a87148c2a14483882a120a216c411085945c604f8fd0885f104421744d18bb61342222c4130889099e0fe826684c307f4130426583fa0992131c1fd04c5134e2ed84d2899f176c26744d58bb6135226bc5db09ad0c5e0ff8316863307fc18c431583fe0c52188c1ff06210c4e0ff83129fab07fc7ea41ed8bba07b20f3c5dd03cd07a62ee81e883d717740f550a38b12428a5abc3f916ad) (ReplayFast.packedGroup 6 0x6ba9bac69909ad3d4e6d98f53045e3ce29a7c4fb04630b3c8a3422b84624d3c1158efb0482367a9b9c411082616342375371a50a401a9b7c3e90e05080610092cf051a3c329b6c74303a94dae97f82a892531bb42de4925925213742778924925324a42718922a6d31044209936381121634235534f846236a478a822f1e8948361de81b703a13e8e14b86949e3b3c7418f831d1e513c7678e832d1f451206079848109a143f62e6853e9a5314ec2184d018bb617642ee8b0901de2f0267ec5910b3a43f2678ccfd19e209fc1468d2899e333c41438d008867010c31784329a0b01bc0914ce18c8a18ac9064c87990e0a2c6824c8186820eba63bc25f04c200249b14c6ba69e31dc635828d190132fe6678ce1051a32fa928c2630765459605092508d031a043094cc99992333c13f8cbe9a8704c48b24d158c02098a166c2cd030933f66a18d1f050633d2676cced19fa08b468a4ced8476091c67653678c5608529b2c04125b94d8e2fc8214998b331465f53618142097a662ccc904d633129afc62b26bb010410a4c6998d232fc1458ccea6b7191411253578d660bfa638d35718e231dc13f8c6aa6af4d5c678828519e94d660088262a6af0a041458d1ea6ab18ac9a9c03b04294d3e9a7828f0516350a9a8c6010d294d3e67a82911a014d363229090a0d300b4834526da4da082a684d34d19e208b4684534d846608fc67642298c8a017c1144c9f8c960892648c7290ef131266488247048a327c9a28c48a1b701941114c5f8b5e16b486d4c4f989e09441228cfc989f317c1238c4e9a4b00e40474c559a4a08fc116824518a934966928cf10466092c6769345189d31566928d09268a31529a5c05f044d4d2602f8222a68f0ecc200534580be4d0e3228226a6830fc41f68aeea67f03a40728af8a4db49b405e533d844e005c309422184420daa99dc05f2673192c1134ce78bb6339a99bc051043d4cd62ec870ca667017c01153318bba499a997c0a70d3d4cb60da85c5039d4cae2bc85e8a44315bc91053298c964122796c02f040936b619783331e5534966d68d25048e33c26d6c23f049a33f26c9cd93048e09146d64d939e5a09446c94fd3869614ec1a4402980523f4a993c02f1fa54c9622f903aa647162c87c532189d2130298fc6b706294aae01b8125255530ce27a8c32a63b137c2728c36986713a427d8c32a637133c26b812d0a3946a62eb91a8a633118c314803d08614c5e29b8fff169d4c562bb84e30bc54c4e0a380a500454c462bb85e8a61f065c986c3f703d94c2e2be865923cd4c2640288072236438c25e93078a8e178a8ded1bd22bd4c162c3808502de06a2981c57709f60cea980cdfb1e220a3c7c252ff84c2099c05082aea0af1acc82b52fd807a18a4231842ea5f719d4318829b0d294be632d865917254bde7778ebb0d463bb297ac2990082036a979c267054d4bc611682451b3d4bbe2bc92a30bd14bb629e87c4a5474a8c3e252c18baa175c8254d9b888e197a6c7c00d0036034a127c65b1721090e32d8a88846f19645b142318462090c11b824f1b1508c66c782490462366a6c7d2c11b1d4bae9748f691e4a09ac7c152e9a5d209b413f8f0aa5d33c541398f589e073c0c7928e1105023e0a781cf031c0209fc6f14f0385160a1478a4e099b0a3a541178e829bdf196c0c24ddf9bbe38247af828b1bdd382613982751c11377e7818f1b04f2377a973c35125cb052418c52cfa5ca4b3c6f882771bc14b3e13e92cea5cb384c79382751ed53c36972827905163c32972cdf704e63792971c127026a1342970c009003205da70cc007002605da705c01d001e036a6f9ce0b1be63dd413c8e189be709ec1488df29c173eb47b1827d1c154b7e32c8926a5bb18c410a52db924e13944994f739ee60e741c98f689ee73eac1cb8f72a5b31cd43e552d78cb62d7296ac0b702454b4e31a8212a5a3370c1398dbea59f0a3c78252cd80820842965c19f02454b2605191a4a58f3fec0e952c584aa2f4a961c67b04c14b0611e8ef4a57f00640bd52bd81461e94069470f8ae61c3a95dc63104254ae601f817aa3b3172c05d81d483af192c8ec41cd839a164c0eb52b78c821b624a5c50109ea252a95ac04700454ace2bc85e4a563170c2f152af8b8613d42f140fb81fa03ec01152ad80864aae04e80d4a553028406a52a7808a1512952c045009214fa927c1870af20fbc9279229a4521792951c53d0d594a860ff81fd0756238a94ed0e5253a43ba94fd0ef21ca052494ec04702e94a6e2d385a907614a6600380d4a52f110426852958902008a3f2c5850fc94a4e27c80b71bfd4a4615c8e988f4b00fc021853e8e1310dc23b87a50e1142c694090b0a36f0ec48db83aaa16342c40cad28103da07ac0ca8472a4bb010492e528f813a0402946c5fb06254a2e372833aa51316dc2575287837e07aa942c55b0ace11ba07bc44101ee1342941c6090da54a060dd819103d146262e09188a11706ec845527f83223f7a93ec4c90a3149ee01b80d4a4f311dc26052778dda0eba35cc6b9062945f60ca917ca2bf13c48af5275886e12f2939c659163d49c60da8b9ea4df120c2de522fa45e078a936d0290e4940661538f55a0320aba780cf0124de49b47aa828b1bd949be135828104fe37c2936c27304ea37ea780d26d1e22377413c8f00a4db))) (q (q (ReplayFast.packedGroup 6 0x2dd2a53c18703c552968f38802a9471f4c25b54a18a22108425846c98d920c12a4fc2e90819527602d8022a9370e241bc8a828fcf02dc20c87e6a4c7498c382430783820c1a8edd1db096152662ab9012a92f05b40d854958a26408aa49c5cb0176074aa48c2f5073d408681081dea52b06e494a548f8bfa008aa46c4fd0245522e23c85070969186630c820aa9130e2454754878ace06baa42c25b0765520e1bf8abca90302d40e9547f80ca03faa3ec7a501a9012e21387f30f4a4a94025546b8f7e51ac45a547b819e12caa3cc4210b0a41bc040846a9f5719947d55477819e0502a3ac5050bdd51ce28a9022a8e3162c2f7546f88524de2a36c09d028151ae2c985e48e3b1abc38e84c2a8d3196476553e38a264f8a8fcc0e708ee47e40e950b5836a42d2a33c409056a0e82a32c37907020e2c51554638afa1964a24424f8cb2093aa30cbd507062e0aa2fc65b0cb22e0aa2ec7350f5d516e4d18373135d48062e384190cb24802a2cc5730b8e14ca0eec54f03b945ae36b916a81af0a6406b4fa781ca0fc47d354578c5e10aa900c57d240151560c781aca8a710e428593a2a8a31b343638612a86f1af43418feea1d343a41624633887214242c4922708d218cca1b86fea89f06e41f486e50fa21c1406f88011fe211d438c544d8ae64802a25d3bf0db951260dc83e90dca1c14400880322561ecc36e833106460e7a38fc71f14ad510681d9441085d511e33f84829ff313847fc471f88321c7a855cff51f8e037c855507d8b0641f2a22c58908721424235506f882641baa21c4f30245510631782a8a87f0e14a1ec37f178d08c61f88230a877160c3d293fea873167438052278a1210e42c492271f8d50de317862508d150d632c8bd4817313e405c849d8d0a1272810d021023d1c7e76e871f1dc5152e2a58718a867037c7f854318a1a408aa17c6cb0d221bfa9dcc10521924ee2a16c50b1fe550ae32c84f10d5d46ae26f80ef03c646ac93c478f88ee1e7c3c794298a9643c2a13c659086e1a148bf542580824f5aa11c6050c1e1b649da54218bfa181432f541f8c86197aa0ec605044d4dd630284130c1610549ba541b8bfe181c330541986fa2f22a0bc09d00b603faa0ac36d06ca1b5418b5413942e01e44a751cd80924732a08c477274220022cfc5510b3d503e2fc86010cc150360228216a81711943325145859e1c1c8a286aa8433011410c52e7a5ce0d2aa04c09d01fd501e0a48316a80b47a451a54038dae1b547f0540197a644345e453ed8cb24fb2034c223044a01a432753ff8b0641f48bc90fca7fb117c3f9842ea7f7064c2b553f9a1921fe29fbc0ad04cd4fd621e9064a7e707fc1859044a7e30fa41f78bf4a7df11fc2de53e7a7ce0e341bf8b72a7db0b6c8a342378cb608da263c4c70b79286e1c68a1aa7d718c410b53e98cea099a9f3ca1706fa29029f2c5590ab60da29f1c50d09054f8602d808aa7bf18d49eec29f26b94f6e725819f1b0d0d7e9ea8a35070628621aec35f06ba15aa2aac5550b794f66316862f0a894c262b9857d1875137623b84dd26121c1a8eec4dd25610866318821881af028406b40f381e647729e1c3f127854f5e31a8216a7ab0e141c68b66a7a7110426b53d18bb610e483253cf87ce0cea9dbc20d055d12e62ac84b89ef34edc7bc53cd87d244e29e5c25307614f2621c8480a78f00dc206836d0262017c04752838bf24a0a9e2c25507414f0e67e8702a78318d437f53bf8d064ef635e86fea7771fcc0d451e983022d6a85bc6590cb6262a7e6c007001203fa7e3c5890a1242da166c2e3059939be7e68e6f0a623f1a3f0c7df0fc243243cc87030b2247a280ac6d7087e40529dcc7050b3a2e7a7d3c1052192077c2ce87049f4311dc21b93949ec33d847ba8fa7072e3eb27b0cfa11ed60e4c7b04fa1873a0e547d053b78db63dea9dac4130a4a15aa9d9c6850d59032e06280cb004545be2c3816922dd4ec6848862526a10c1e183814ca75f154c2b081a89b73381c2988db8829b06240a653ad8aa615840d551e18ab247829d5c18d00d94ea60ff81fb06d54e9e7bf8f890a62396a9d2c43d00d94dce044937b26e54e8e238846b0c52412a4ecc4f909ea137c4ec53a18a42171c38c539f90fe220401142438cb2090a9ced2790e3a1aba3c9c4f10cb21e4a9cdc707223e49e29ccc35106921adc18c5397831a020c0d453958dca46d29c9c5890a1217ba9c8c50d0bde155c2ad84d10b72079a92cc5c724b14e3e32d865914214cf60fd933ca71b171491447ef8b961fba868c57121a142ce2bc90b28f2715c43c950b587b242d27d1c6751f454c76274931ca717189c3ae50578646415a0c8c19103cd36b619b8daca3cb17148f24d298c6634a297ac0a125e94e2601d8210a42b029c12f420987f248520f8c1f10411107e018841ea70f062c7ef50fd8b0643f2935c34724d510962c28424a6df1b941ea8704a52b0e7c895880126dd135626a84d308824a529c2c5e109f61f1429e86b0a0cb148c832527589c649d29c1c1bf0bba1bb42eb85bca70306fc0f3537f831606bc866912ea6fb098c1d8537b8c0a17f43304baf882210545d753798b0617348724f53882a182c20986050a1a4de277fc411082618142fe85890a2a19842344d999ea6366411e82491dfd4da62889368a6f31a6426753778ac6) (ReplayFast.packedGroup 6 0x72405e4097812e02fa78bce77049a3a0a6f2cde51e2e09fc1408e129e2f3794701828b26013796146828f050637ea6eecde51e2e377414893009e2f0a1ca844de59e2e37941428f26aa6308fc1238eb69cff3a2471e85311cfd54be33e8260a327062c803509f9fee037c17391928bd3170c27b85e6897b1f7c3f4879f21c6179c2f4858f0a8e12f21e9d36f07720f4a227c47709c203a4260844f213d4e460a38174a2f70f6c3834f4d831645eca9644fd89fa3d32262c0f9272216942d484d10ace079a0f0c1e103be153c2cd859d23061312a96c18b03d954ae1f6821d1e9554a60128615092a549e226841a83af0d6c0eb5525a3c61fe2a91c15f078e36ea89dd13b03764dfaa90c67520f5547e9a581aeaa3b063c80380870fd5512e32c944aaa371a848f3551987d20f7460855178f3e04148e153f789be49e28c3c56f230d05360e0814ca61315e498452598ae249629cbc58d272d06460dd81908cff19fc9fb51f18afa47c2902c4df2409474e27691d2a62f172498b52bd8a464af2384c4db0e11430ea5e90c2a45b0eec91655159f4e1efaa89d0c9279954461f89108a327047c0589192aa1f192c84c48b5830e22d2a86c0a728fd4c4627e9310aa170aac9f582a6aa130a246f04d498f7e179a643cc871a912e464c880771721086693582190dfd541e37683b0a7e70c349f955058d7a1f729e9c47927a51c7e27d871e99fb0fc49dc4b9fa1c61d2c85d8593173d06062bd818107de48a467e85931169478e8f18806a87f50fca35ca2f06e628e23fac5790fe94ee667e81810af24ee4a3555038c8e1b629e4c50b2791400620c900081af010406b5501a9721b1c30986cd297148962929224a9ff14042f454fd8cb21aa2a7dc4b7096611e428d54f99f823dbc1388f88a9ef17f430786d2829b0c2c0a654f197462712a74c47909a5538e34986fe94ff176c53f54db87e21c1aa59d24f1285470e07391c2a8c30b849d9519388f2140c8c984b4a387470c2a784c2a70b0b843584f3583723cd290bc4790a0647ba7a6c077024112fe23b80e7097d3cd607292169b5f36bc79a822f1e9947f632c9384a3ef536c40051c18b8a47dc9965153a0064702898d1310a6d434604481b08e3f13a461041dd8e3e07742e3d3230e19077638f81dd298e52cc2e3857d21a230ac61485d10b1617bc29084d90a1a47f461350d18e3e1c342c585c70ba217bc26c850d03ba4344a71920506fa2fea868c5c729661c7c0ee870d0ba2162c2f784d90a1a19649028c2d122747b4857806f029e43422e3d4b30e3e077438685d10b16199c2f78c1f184614346108acd036a171c5fb818707de46aa3c7c561031a44422e3c5c71706196ca308b8309b247b4042807f0f1e1f7c8a9478f92262454864878f0e0e1b941e88c0d20c2453aa71c57d16d6061ca7154b383ba1c7ca6394e929e252caa7ac2d5228d53c60ee871f298e53a42c394f10e1a408c28684d9070648145c354f3887e15aa8ecc3c723b153c638f81dd0baa2e8c386866728c153a62c385d517462f745eb866720462f5426c850d240a2f620bec17d1fb9535e023846a89bb170c26e54cf97b20ef460851c7a38e178a8e4c559239145161df87f6a1f306240b381a88e3f53a40ee94d721f21c7c2eb81dd299e53a4a788a570e1a199c52885c90a2619648a292371471451637685d70602451435e86f9289a105c25784b30b7211f423d80cf24a145162eb8fef0d061a4c3fb83f1228943e6a7481dd0e3e1c3452290f90aae1f4406f901301de2952a78c71f29df525438654ed82b214daa75c0b103994ef6006801f02e91c7e0ee870d0ba2199ca748a5314a213c432c93bd14aa1434811871ea77b15f432c84f108ee10dc8af917f236a1e8434186df0f664ef436e54e9a9ca533aa73c37f17f953960da905aa9c753845c354938146036a9d0c3bf2925122e24593a0a9c313c48af8477086e1e848da85970aa1537e87785450b0a40eaa6ec4fb09ea307aa6dd12b07415366317904aa99f0774a6754d5a9aa535e5078383145d53561c2838d16c1534e13b8ea0a9a30dfc5b554cf93d20e3454354cd808a05eaa33c3ff1d891e0e0da83b926de1b943e88801101244ac3c194669a53011c69454cb8ba24efa9c7c4fb0bd1498e2ab84d08feb1fb493187f483bb077422381d90cca4e3c32c83dd07fe3b529c7c1dd271e111c332818f0cb21c342e8858b0bde06bc09b8eb7080e3b2a5a6c6591699532629f917921dd531e2ef870ca917175c0678693291552660228210a71f0774223870d0cca17441c58389271e0f744ef81b50e0e0b644038eed228e1d2c34e84d909e2077c2f78a1301be5262a5cc30521e33f8c37f4b8f87020e241c58a08971b0e2c4ef41dd8e1a1744a5c858b0bde143426c86672646531c0da8389171e2e341ee8707100a201c88d874b03ba43c2a63c3891511433e3f68591219d0c1e0b38306a98b04e40a0850b020d530e2c6816f0095498e86490e324c5530697686aea9731c342e88667297152fe367907c8e2f057438b51d18d8a4742a5ec1ff03fa0eaaa5dcbcf1fee2f42a3bc51128ed2d463678b50a9730e241c58a10a487022492154b781ee4182a5ac3f103bd52ce1c18b84a96345bc01154af950e0df455b462d8c5e18b487254ad807e05da3fdc5070ff552ae1b994a98706)) (q (ReplayFast.packedGroup 6 0x3a82acad2c72b2a5664142959b84de3a82acccdc904da370aacbc6db1d5156569638e9d1b8a09e475952c784d20362905c27d1d39445e1ee9102969717140db83bf016a4b1c2f347498e9a20243a4911b1695188eabb8fe7222d07c6311841d241607c2ac9ce8d1cee08bc6be4073886e4612002c073000953ae0a794eaa54f01249535591a2fa15aa273c43709ce130aac7d54f244156362bc958b8b32163c19d55898d7a3fba683cd1b06ae341a381c6a31ac91ba6204877d0efe432485691430e050c163748304a62b4c543df879f2192467e8cf9274ab0f056429a55858f024acaa76c5c929d91d4e2cd8752a62f05642ba9316ab0705cc025558185921032abfc5c902b2073a7fcc5cb016e3fe2229c453029e068436d854eaafb17542de557b88061c32abcc5d10bdd259e23b8966aaef0394a5a55758dca1cfc1f3880122564f12a98c18b219a54c489755739e2e179a8fcc1b5016e13848fc54a1897e1cf2a46c3db09b951e603b948c96b355c42dc85a90a221f94a509191028e4e44063947916b155c62dc85a90a22108c06684b0a3af175c34991d6aadf11e47fb843909620494235556d89921a727e3cfc70d3955ae1f383f115e1554e0c59552aa1318d4a84445b8ad6116c0d7556983fe07ec1b25567950a0fc41f68a6907862a0aa93c6172a4d55961f891171fce480aab1c30107e62a641d5834b2ac340d4206510f8cb6443a04fc09f01a9557e1cb8d34aabb063c1b681af0356553602f8d24aa2f062c0f3471d81d21c72a52c2e5138151d60548100a4db37140858d7ca05f40bc0604459851e187c936444588b20184222478f83121e3a263c1e5098d4c9e27f86591f1d3efe7db8fbb0d423efa8a7c0f9261d26ce85289b2a1ab52949e649db848a08e477b49d7874a1f224e2c1491faa0fcc18b49b38b9243524d5c4ed2a2d264630f828f264d25f60c5938092cf03a48ce8700929f063c1b4482b9322271441589d6905b173ca3a482b93222714415882d270e259c4be482d905a26cc1bf894e905b453c4d5882d13222714415938712fa1c2c4ed89678af2536c40390e32246259a8a7c991138a20ac1f990c706022a648a7818f2a770da436b951ea29f253c4158991138a0fcc104914f12fa06cc82d5297a7f217924ebc70b13b526761e88704905720ac4ce49bb8ab254ea415c9bb07ce1cfc415880713ae253a8a8c63f2a9a1a625cfcb9f100e1cfa4ebd0e3220e259a4e9c17b035926764ed89910e162712416c385129d20ae4dd955d0dca1c14400912b12ce4f144ce8991138a1b9438589db0af2171419d955f13a6175c27489d713222714372870b13b615e42e2833b2abe274c34984d9105a20ac23c84b5095e03440649561077a26ac8a88167004603f494b5561816226444e286e50e0a2004856870b13b615e42e2833b2abe274c26c81b703aa053c8a8c0d1031606ac2ab858d22a2393c21853c5836e0efc9e2555f9322271438584f513b555764c889c50e16276c4dd897d21ea259aaadd10727f34fe43df55598f7e555e864917a93230e244c8555585b24992aa9c58b2aa35544a96406b80d6089aaa8d53b03d1553e57587bea23b15e488e936ea82706340419006a19f15e432c90a9219e1b729ecc0c901a2008a8a2c3b92289393e2fb85f90d312e469ec854521de12ac2c291b88d03149429385b10b661a0252dca5b1c8a0cdc7684a5b865e0cc472749cd94b62e4403d80751399296ea098a5a88571174215554d8bf219821c9d5491d8a0e4c1ce8ea0aa9709a4175554987260e5c75155478cda0962820c62b20814a4675d92911c615516069809f03cd4b3e14d9354821f043c6e2408b802200240454f0da59e3c34148827b1bb507de1ab81f6a55b4ab4955846aa0df16348378023010611aa9bfc18b035e4dfca98c12d0376079aa62c3f7032e45cc0dd953b282a156482483690c060c5a25fc79f020a06d425f44c58a1a1312a3bc18d01ea079a8c8c0890b1a174c21087e50a22530c235816920de031c8c851f5835647d40d84161828605829b8c3451fa94db626f939aa68f4db43d7500b828e07122ffc2e90112401c0c485ff031a4dcc0658139031e464c0d8900b298a002405280a702f6103415382ab06821bd49a352858b82170c2e28ae0a097029c09c45ffa016022417494770bfe181c006904b011219849b8500baa620224174947703f207ec30385ff03fe401c0d881710cc24a14115900b064a22daa98d3732a61550e4498373113554c6044916f2a62032c0c69134aa830aa437f8fef0dd6099aa9fc5c5265a42b43e085e6aa7b0df4540553181120ba40a0850b0272148c2ea94c3200e06c48c9840d0ac606340c78107262602a44948400a66f17a478bd2d9023d17c6a988f1683ef1d6c3b393370be207da854c5790cb2178485486dcaa7706bc0d5805b00724c4aa47c1f9291e085aa9cc03b0c56085aa9bc5290a4605eaa9ac6e507ce4c0a7e2c69907ce3f12a99c60f001e0c5c0bd91e106d14eee2c3816f27750f86066814083c706e40c383e103c554261a3940ca603406402293eb042e0aac2fc8de5814e099a6eed14102be1ebc3a181cc8aff37946ee454f8afe153c0ce84508097161402541638392058a33ec67d04c9336666b8cd90b7943fe87f932a95d71e7c8648aea9e4f004411340bf805a) (ReplayFast.packedGroup 6 0x24dc5d188f10706234a3d4c8830b9214840ce81b70c161edc20886050d2e1b943808801100a1c6488d853d08ee24bc2eb87a928424b7c96d89271f763f2421b83bf0a36439c06788da8f534da441a84ed221e234a0cec883036e182c3db8411001e008430288590b0224c434b86e50e02200440190ad200606744648177126e0564a7686bd1cd20efc46d91d7016255fa0cec7850b021edca1092df25b6249c6b187a9086e06742a84931910606dc497847709be172c3728b06923b0dfc47c48c98b0a217e2ea8411001e0084464853e9053095471244db843a0b2c79d43d39ece3d5c13f8f0880f7136c49984db00f61edc48e83d310be06dc87f883512621b949b79411105143fe77f885e9e970de447c485f901e13b41ea91030fbe443c42f43d3923a01ec1e98881110610449bc86cf1e1b0e0443443d380f60f4c4158eff85ce571a1e9c4db00f6161420885d521ca1b3c1e9481986f224021e9c3d507020f4c1738818923b01ec3db84e921fd232646490e491f71044007802121fa4de4464c6cf02e9136e03d860b0c0a1a5ca1082f310f20ee4767407b80f62474412407b8f6e23ec49086e500f64dcc9918915123210dc26d8477236901ee47d89211192003c30586050bfa005c4288eff0cc21a5c32d8915012201ec6d948fb8f6e13a447d8e398dca15e49e74e338316508a641d0fd24d64de2499ceff0e1924763db84ed0dca1c0440390e3123a4cac490491d8f6e1b9438088030f0a201488d853d123a2454400860b0c0a1a5c084800f003a21d40db89311232035423b80b70b96320c38c49318822003c20a801d0b9e143c25884af0d26034a48ec4ed0afa196421b91d292170ef447448fb8b8a21d2476cec52a923afa467ce3906ae38ca100c2011e1922a61ab8f4a90fb1bb442ac5dd037e48923dbc7b7123a0e2446747b78f6e23b41c188ce8f6f22a442a958b1216104492090c70f6e242c43e83f3115221542c0893122ae056435e870b231224ca454c90b0c0a4e1c38588a91266493c47d83f3218e063ca8f8a98ab170dfc47d490b92161c2c49988af10f92ee62c38bb8aaab569cad454819e2e178a983c3bf290113f696c84fc83df06cc0f752998baa43925d9d0070b1a2eca946c29326a52d2e2808b4aa3a7474c3d45257821a35aa90dc09d25324a3a3cdc79b093522c60b888b08e0b1b9438290cb25652a7e8ad87bc95374a3410b48659c8a067c6bf4861a4ae098c304831481e30b3443087f7154603c41f68a9507860f9c54b40f190ca2a5c37681bf1fbe0fd494385610762037c07c80f124362a7c9b693831539219639f8805100e446c8718865152a4c3c8a780df153e13a499084c30b1e4c1a432c73f100e438c1bf89e1031621941b98a9290c30f6c1668aa310c2065c1e18a970e7e201c871838b13c221941c08a9290cb2e8c55091350b82178454d4861952a21841bb89e090c32a54aaa84030316218443283fb03da42c406f80f9260a2a7ca9d8aa0aaab1fe4402911b06ee27844be80df01f22a7c27484c30982151cac5553b89d2563a26ec3ed09b93fee27c8ffaa52b1c2c0ee51a1aaae1fb2363c43709ca4682182c6c706093bb6372929485e7196477642cdab7e1744179870b0b160b343fb42f393c21c2c17953959fce55da166c2cd222f17bc26c904c901306d4abb874d8e9a20248bd50c189fe41361ed9554861b1b541868368876b0ed42f44bb982e2150a5dbd1172181288e180953b1531265e2768bb892cf1ab437086e320990b3638582cd14460bcc4b3899712ae428c54e87f707ba13e4ae28a9f0a120bbc9ca496785e6265c5db90a312ce2a729cac2e71d692ee61ee95c4976f29ac5d6897d07a2037c8518a9d26da2a7c5d4c5d127252c1e2a5870092cf2a5c2e8939312ae162c2f784d9153e1b944b34999831644d22a5d3950a962002166c70b0fee2a6c4cc8ba9059a571a4ccc999176e1c2c51195c103ba2c1c5d6897d098a0f4406f936d177157065db95c11535266638587f71446162c2e793230bde266428295c2ab8f0f541e955c58e92039c0f04a23ab8a56fc51155c1890a1fdc4cc80d92b81571638587f72b7e17449c98667127e570e173869d05de3aeaae0c0b705ce0bbc6e255bf8e160e2c3fb54a18e9a20243fc545d836a52845a75269a54a49a285ec5c9217940860ac807724b2517496a4ffb836a039481043b59ff61fba1d6c3ad07694dc635b9370ab7b3a541238e72ab77180c36b831706d146be01c91aea56b022489a94130362062495a55278056549a810c2db016e40826cec9db1b3956e6023842cab6f0b5475b55b5844a436c1118605000e0652ad9c01d0042071491252a7a5a64a9c10851f98b9647e2ad8c2d7089d56be77186db1dd156b62ea8544ab5705ec0ba95978b0e4392a69c68329a656a46e1959704f609c475993df1da209a49af86db1d95565e34194d31cea56ac75782691b864d7cacb55ab84d218d410a80411b8541ae019906a83ef050c0fb559d8022034a9abc14326ad1c863bd872100f9370eace8dc91b8609ec6e955a99cea3a1413d8e7a9dc314c477055a7ab4e534e14694d2ab4f3aac1398eccab4b00f490455a3ab4639d41458ea0ab4709e413a8e7aab43067c24a853114bd567e75482791d953bae77886db1dd55676ace8eab04f23b32acec29104fa)))) (q (q (q (ReplayFast.packedGroup 6 0x329a650c5230a62067c5134bbd8162168c20b85b1096e148c6308bbd1895188631086bd18b316cc2d186fe8c43107c66181f90c4a316431083411971188620f81f90c4a330c13793450c42103c04c85b50b660ecc31581f90a4e14942af85611a8e34d41cb86b3194219a4309864506d634641ab8b68994307d412c82b50ec20ac465087cf1a3218ec824534583f218941258c6298b31af429885530ac2053c0d68523069a31640e482b3151e27c4291824b18b608cc1bd8c5106b62af262cc5530ac206b42918c5926d2092c50b441f83f2107c3128ce495c30434646441fa6aa09a401d80b119860aac20f8ae117e3125413486210062358c20d8bef888e1992570c0b10b46105c2d884b7198616d42d985230abe15846a08cb706820ecc9a28d3306d6345c1cb835717e62fc420c849117de11946ad441f8b4602c420b85b1096e148c2a9814f0a62107c6a081c915c212446ad813708ca47d4049441f8a62188424a8d63083d4ed60e4939d833e277a9c7c5610aa606ba4e9c5230a5215842a989d2a6eb148c29494cca41f00f4a6c46258c7e18925dec531092a2ef2312c5270a4a1894907442d8b62148c2d191db08594dce01b85250a520274a4e4c5b995e067c62d5369995a067c62c520b9952067c62945558aa615527adc26d1c2537b67ad920b1bda09ec6fd4f5b9c063d6c13c8f84a6cb09a41775357a07654248725337841e0d2a976c4931aa94b6e00b801d01fd3956a8a8fdc986f30dc27c84f5139d30de4e48501186d132e2ed855d099616f26d6ce551b5a394c19a8e6aa10f1a6484c90869cab36b419683311ca91f5e38a87d6a00305240bb4db99b7237f208fc2e1023d0c9e193820a973f0f945cf4459805e11620b1c02d02c523ce278900083e315bc4794035806a07c22bac5752b0d0cae1959356a4f30494a0b52258aea53b2835c62120d53fe63778ff8a3e74dd403d4f539ea601ea8eec29f26bd474e1529364a3a302b4a234baf975e01ea8e3c5d72a01470e2eb94b8a08b55a482246338ba218ca800c5732001462627691c2a26315cc8984fa189be3e8288fc4df273943fe27c9460a14b15dc9c74ff98daa47427f6cb8f29a93d2e2e6943a89cf1c0488f84e69e2b42943f74e4d8d5e4bb49104da989ee4cda6cfc03723e5358e3368b078f1a1f643434931ab2608cc494c23f1ce5249e4938fed049a092c6cf4927846608ec11c8da8924b2494116823304763c52492c925047e091c7a249259dea093477d49238bba16f42b081e8923b252c4a884f914c124260fe8009003a029c0ca4907842608442fc800904c9215e90a885691fb3b9424a8edc8053187c01448eb810e06a242bc1eb037a097a429c1972829213e74c82b11d591ede540821d15491e861fa80f9250d1d361e284088d2f05ec011818d0fe1130e94083111d7d041e3a68b0680f7182c302869700f607643db801d002e041c87f411f816a047a179c65b05ba1aba03dc2f300f61e8442788710986244447d890f02b2003c01081770c16181434b8e4c90330dfc48047a18f42130c179881912020dfc42c48198786474a3d0d1d3037e24a2179d1d30bba062c17987a10b160f0ca1147a1a3a60bcc9c384c312420f0c40c42f3a3a6130c03d89110ba201ec30586050d2e062c2ee858b276a183c36c85ef0f420bcc85747a18316162c00e801703ce040426ec12d23890bce26e890728420bca354c7a110061b1a26ec667214620848b889091ba9130e8e985dd00f61edc30786050af21374261938703161aa4483858d276a21c42e286d907ee4dcc0f6882101be13ac41fd54f0bc51aa603d84c3270e20fc3db44c380f6130c3db86a9120e20fe43885c52629202e87283470a7d15161a083430a89130e35483f5250e037c47b84150a4a4e0c94284c28d531aa440583f5250e3f7c2ad937b0822104c234812d08dd202e3db84e90d52202c41f892711d520fe3548927101620fc1bf881c907f177c49384150a4a4e0c48e800f003a035428c8540901720fc35485df0f6e003c20a85250042007440584eb11ee215c91087c127061e6442980d502ee20dc7fc80b70a6224c241fc6a911ee1aa441f83c312460dfc47e4923878615e447988eb86fe21b241fc6a90786211c1be883e8d5301ec35488ea91e705648c448eb909e23ac464890e91d715e46b191888d5301ec475807b121e3f7442787b706fe23cc27487c50a7a1af449190d70b761bfc34186db0d51248e1fb85a091d71af442784110b0a43942d4837f21ae23ca26ed1d309ba01ec48288eb10e1137626e88f78baa21f2475d559224913762bc87b7082a14949c188eb123221d448f91dd0f82400c8a088e90412137447b48eb882a14949c188eb291a1eda261c579098624948e348eb90f624b489287c12006450447582091e95130e3db892524f2130c21b8922a3a7216c3db91d3115a13a42bc85c50bc61f1429e87bf21921c3438383d1244a560435752258cb6222a8e9c70b114e0e2444550ff81de38c2494c5d9082a14942e88928a1cf13b4ae24f57836a077a3a4c4ed0e913c26a698eb8921321c405b89089a932bac6a44d6382b221c2583c0ef296924ce37c857e926314646de4927803a005c0808b5680f71edc03d84e90e8a1ea63df932a833b1634208841326f611a203dc19d0e1601ea0cec19d0f52) (ReplayFast.packedGroup 6 0x47630e80310835044e0898d831c5a044475a41138226045408e8d72822735f40898e269897312c80f8a0e9897407ca684bf189ea27ca5dec24503092b862fb9350953b175c25a4a278bae12c247ec8fd1b9d255e1ef83e51615218e1ab8e908f770aec74747279b5a501c192472587062bf2381c58325391ace1c98ebc8c4f001c8d64621819e12d227ec37d16cd055e0af815714ad128e004919886df193c1b7449387062a1222cc15b15a510ae314862721c90ade27e823e84830f947fd423f8b8a442a0ebc7d321c900d62238034835b141423c91a722cd030e2af856106d102f637c8350809b013437c80bd06a1013618d81ad017a090411f81d7040a1d5c394804d059202c415782b71ad202c42d185b10a461a9465c8d471aba07242158a9d018612dc08b931918c50ade02682b71ad110ae2918485092a355c314842a8573117c8c7423f8502075e05e804d1a0502f611f804d017a330c2ae855f057209a40eb8458857306b402680bd1986061414d82b91ad11166142841f851235020ebc63103ae085417e8650857308fc15bc04d0e0508fe05882b7056606b40268d470572128c22c81c9047e355420f8c61275e4e7215cc04d0572351a20fc523151e125420c8d5b08ca2a2215cc0b10b460adc2d882b3096e06b40268a8b039232e215bc04d1a8e02f466181d70c8a4b3c14d8675035a4ebc15b8ca720f6218a15bc1c91896277a0d6c233035908fe24a8d56835b06b40268d18835b01340d6823f1a0506b605e8cc3035a013412581fd1e4e318c292852900764cca159c5b10a46168c8e6903908ba12d20ebc1fd0a4e149433a86310c2506b6322804d049a3592026c0bd198619ec0268269050a4654131801119324ce415c8d0c809b075c05e8cc30cf607f42938525009a192c309820f0c6a327c88a92c2809b075c05e8cc30cf607f42938525009a184c107862b083e0612026c1d7017a330c18d863f09260e440268d0d194e344c39281c9005a1de439490671926465414d86b2809b124c31f841f0c76075c0c2841f017a330c0fe831b0a4a14a414d820d04b6008c02682b300b606b415b8cb50d4632da15bc1c9199906b62a98561035a157c4ef82b718b60e941b58a8306ae32ac0cf8c5685670e4443189570c4207243ba87790e2a1ca415b821f05660d4c1d287ba892718fc20f81d7017a330c2af8561265e4b0c14d872710c6255c0e482b9193a124c1a1836b0f75255e15c8c9890c70ae464547bb95060d5c15c8c968e4f344c359c6a31a2d107e119824d1a250ace69b8caf20d2326a0ebc0bd198619ec0fe82c901620acc1348351055e075c5f8864b124a107c1a480bd19860c6c1c88301074a1c9c3598cf3194a33ac67b81c906b22a0a393c7550eee1c9415b8d370c4232ba392cd0d194e1886203861983920f2220fc2c9017a330c0fe8351056602c41578bf10c9609a4120831b265e107c35987570e52323415c90671a1a072465344a3996e1254658441f991e0ae467542b3817a330c33d81fd05920d241a892c306021eec0eb815305020a1467941d78a4e149490e4153924a061205ec153017a339415a956d1915054e5138ce504de0c6c0a98cbd0d661d5c394841f05620ad415981d6883f09bc04c82db017d054e05880bd144e07fc67282530592149c29285230686054c10782ab0cde1894309864b083e07242498d671a2608cc54785311aa6128c8e644938db633a220fc6191a95054e5138343017a339412981531a96124c69d841f0c331b6c69f44938a46473481c84a308ba2ef20a9c26f03fe026412981f50a4607245508863005a0b2405885b50b621494294956d15c24eb405780bf12ae2784392813902a600ec82f871283af34dc68681d719310906017802d194902f65138ce5017a090465981ff0c4a1a9c65a424199661a9465b40bd817a09040e48d3d0d4a3502120c5a3016216c405e84b504a60b24155826f153a090469e84931a81090613780b10b46094c16480bd055616c425a8a9d144e0c6c291861904820d0c8e684591ab2357c3108d5088b312449764241805a09bc04c852308b2046c2488493017e33fc6aa8d610e4a4c648148c610482081222cc5231ab2356c67c8459092a045c6a8931918b918660588253059202f4155826f049a061205eccd7144e07fc6728625017a07243538d3e817b046c0ff8625005a09bc04c831b017a1c9481487271a7e186467986db19211c9e04c802d023609bc05e87270eee0c6c20383ce944f289c6654c918686352a513ca27072e16d42d9825305ea0ecc651826f01320c6c0e48a8505a60b4405f8c9107912fc629385252421289e51382b517e1312e0cf8c4c97e3351c9948c98977b34fc3518d40944f0ac466046b3805e08fc102441f9986107c13c8ccc883f188420f862b0d662ef410a8185008a289c2988ce11895289e2a98561035a148c1c68a26977b07e431282a11a551ace20f8cc3177a1acc5f88c608d67107c5de8cc30ac2154c35981ad194214c405885a3082e16c425b85232b42148c6a081c9033e27c2359c41f177a330c04c831b0c5607e41a093451a8234cc1cb86b30c7e35a2359c6b31986149c29286130d0219a412c87610ed20bec82b8353193e345a9a2cbf1198532865f88cb6977b18ac2b08553042a061402281ad177a3284670c23919c2)) (q (ReplayFast.packedGroup 6 0x32acab486b700aa16343a8956b2a3a1dae1f388c48ea3063c51146b787ce0fc450683c313e901562059569174e0154ab585a107ce102cab591730b76559c4628b7916fe554c2e48b810dfe1af48544055831e431c54c955d0c9a547a014c2e908161adc201803506360e3c3b5876d0ea23b5c01486a11db2454476a402996de0b247698ed92ada00a4715893d00aa063c748933b200e272a5b6c18f200e1992014c2692ada38ac02a8e912676360408580291b960a7c73e40558eb60af402a8b6c96df1d6c4c28ed9193e3a4441e8ed32ada38ac07182bd16db087c751863b213120f627c850109fe2dbc5ba90a316d91ade35b883c9423187c8418206907b102c1a98cab05d220f44aa923712d520f676c869d2066438c3a590df0e162bf428085e9214a3b4c57b850315e91ade205835319560b2494086b70d6620f43fc95b5100a3b6474887650d3a0d5c75f81e306324a1c06f956d058a3b4c129850109fe4a6c50c939314211ade205928106a64e1c8b9818b0b5216ec0f690db1d220d5c75f83190d6e1bfa655ccb126824e1c659471586fe2dd21cac3ab072634dc5c042b782e206c20f9cb81141a2de415b8a84800334f401a82c91c9e1d741ca86050c0e32ac0008707100a14f4356840b19710006325863b1c9e1d7469e803506360ba4134840307a233e438086df0dc61b84372837f1a06195c36d8d1903e61c54ab680011d91346601a831b059209a42018e8f1d360f2c37c87751d2e40a468c8207052639ca38ac1f3058238a4000c3cb0eea1c543e780010c79340e7718e9524fa0b047174cab9c9e1d7401a82e90592102c82886cf02e619dc6558d030e02201429e90889a070b2436f86e516a21a0c14b92ef1a0532ae3678cf91dd21c0493e86df032a2d44ab58cab268134f628084f9172d19de76a86db1db50e56727875d21321a6433b866f16a20b242058d191dae3aac76683951a0634de28092ee9a3332e468b956b1966168437f86bd0b02346438088032a3633e268cc59d0dca2dec5bf93172acd345e1d583b1060206fc9a04d0399422e0467fc1bf076133e640390e306fe4cac5ba8ce199420f9c1e18b80997316043838ed50db6200440288070d42400c39890e326562e5c5cd945924a612549654b5d8d3a393c9134a5b81d24fda359c2e9127a0ba4359870b13251ace17489550af60ba42e28b5d0d6613a427d898f13163fdc06f85e50f7e0414864918b12d61fe452d4b5d8b8a15ec17485e30f7e04145ae896b07e249c25aec57b0b8a178c3df90c905d2549452dc73f130a0f0c4c349cba4ca262a431c4f521964ac2391c31d0e460dc452d800b263d1c8e18e89c526e217eca068cf68d730c7435c8cf720fe0cca35cc863063b0c7475e86b9065a0cc473c95091d850c7618f8323063a0c847688e7b2a12391201ac40b00691ae675e832f1c850dc652d93d70665078e301905c806b078c01a837115da44dc1e18a0906fe2d721b8c03505d2260c1b88a8089871f7c35643718e162d9ca8a9124814b0eac35c83b0806b078c01a92810786029414983ab263e3382052c1e3006a0f0c0df913725020e441748cb919ee0ccc98f91b70e460ebc14b8295196216dc67c90632ace12dc1b88985016e2dba01ac1e3098600d44e58cb905d2029414a8cf919fe0fc44b580b714d133fe65c83f115ed33e66df832d1b91029626181e3006a272c65c8cf9065a39d405282bb1ce502960f184c3006a272c65c8cf9065a39d405282bf1c4502960f184c319c20ba4a3f80a50de60ec267ccea11d9e0aec7479329057e38a2199ccf91cf60ccc7224cf9865a0cbc71e49cb99c21adc17482932a12315c31a929b1f9a1c2c37686d307624a9402585b90aae147426889cb1d920cbc7244ce194b633dc0a482930fa6011494d95aa806b078c01a8cf7053e0a8414987d319c24a6c8d983b099ef43ec198832d1d1133ae3768ce58bae538a01ac4c303c600d41d481b307221c2c37c8ce119720ab4ab38ca10162171492281cf065e074a670c5b90b520a7ca51403583c600d41499506806b078c37983b1052a32e426182e926820c2c38586fb194200d465e8a7f0d3a3a1a01ac6bd04d20ccc1968e450fba418c65780351d8d32861f88afc91db16e40e09063096d1ace28084f51319130e0f183ab05260a54261934106ca3c74188c64b210d078e17481e319c20c44359886390c6296c816800b18ad218e02294070bf6085a359d56b09873b1418e8ebe86230ba40f18ce105264a0465a831119420e4e47683930d660e5474f41e3930622dc5af8ce519d62d740f18aed2b6a218c26141e381ca52840f14ceb96be32d491d8aec99cb2d7c1ef83e516ba32d45764ce1997232cc65a956a996f3c7c65b833506663ec483f8e5e99733b141968e7c83bf03940dc81df21b24caa65bcf1f063e3e7265ad281032e07b442995bb209132ce1f383ed16d132c61f68a0a995f1a4c2eb94fa99570c041a5863107560a6c54f4ca781d246125dacf15176932962408a8c99430dcc5b44c9b8b1a45a23d1c4790f45114e3d987850e76114c36e48f3a3aa23ca649c65909fe1aba583c61d160e0472648c18b27024e0c23e810100b64712647c263243209840e185bc991706d43874c638ad2156409b81ae98c3028c84a4c5d8d1e12da62dd3790ffe41f262bc34327ad) (ReplayFast.packedGroup 6 0x297a3f5c4030fd62d0c2c585d10bde13640ee882b132e30f45d4904d18691fae495892d0fd630a42c5955307a217442f784d905b2451c32d8b948fd7162c8f687eb007244ca6a8cd571aa1356e6ad8d5d1e4a0a446f14d5d851a0a3c7084d5b9c3e3cdc1458fb89ab30fdc8584d57a076202a2cac595236932d61e18cb49aab15f432c91e70d51354e07791849aa34a949ab93d729bd350e0b786968a971cfc23b854a8353162c0c581a89a7f173c53f44cb80ce15742de84cb28e934f678082a703091166492892700764faa0abc15708b227a269bd2850bc933e641e92b899c30ce47c4826b1edd0cf6728833d1e312d9629187a5292513be5b38b6309de2d921e9c3d319f209cc6704cf999f23c8a68cd0db269204e268bc0070022036a19cc27304fe0ce472b4d038dda0eca67cc3d304da3c4a670cf6704d63e02658ccb1197332e4668c27304fe3a7265cce7704da39d2658ce7b19573a841358eb2973b104c20a84cf00f52dbe376952e84cb02841324b6da4aa0852549c70513f9288e7798ef504da3bda508ca111e7a09ac7a14a1184fe09cc79d49cb8946006400485d5253a56b42c29208933b33f44f8471b87ce1c6a462cded118a26741378f5a933b23147b582851bed2316143828904e237c241ec0190016036a3ddca0916ce4ee457646118a4655f2187c6110daa008c18786ba8f6b2e845498b9d21ea2bfa00fc00d003e05ea3bcc15f22823ffc8ec476d84be098400880190c021824113831706c91dae009800702f51d660af85c90e9f4d1c8a0467782be19da38dc3f116651adeab4914f0d6701ec85846778d8644c2336c58706c51866a6986690c323ae2334d4d31d5518661358e84896b4d842bf4497806e367caa2448d836e0e621e7c25f242a0e6e05581e687331b9412a83e723ee1cfa1cac1b30b3a26748b943638baa3fac93490e486c34ee44f141c582960712193c101251e11f451343118016052c83a42c1820a55da15fc0190016034a103c5d5009507cea89873c83bf002495f41cba2ea09920cac63524250466251939124dd0306000840c816718ac330408b8a7a443a02ac64526962db201ac50107ca077a014d5bd047608b474140018816015404580011d4200a49a08cb3250e436c3dd4029806a022c0008ea100aa102c86e956b032e07b415d8ecf26523a3a000c05507ce015401a840b0116030408c870b032a00a40cd86b30592559c0f981c9016602dc0458269080600d418d83cb0ee61d7c08c877520523cb40e5870b0052066c35982070d260002103c447011609a4201803506360f2c3b9875f02321dd48148f2d0396393c34e87890e160654058802903361acc20582c9055a08341039547023a389475284cd2ada4b0425a8000840f0e541a08e4a839709a47568e872a8e0a84777419582320154045802903361acc08582c1057e3a2c756933b1af5046602a808b0052066c359840b006a0464ab481cb01be47cc16082bf1d163ab43258e4f0ffa089c68b8007032a55aa0e5c2c903961c2c67041cb8a023c5c7ec4119881632cc060c6ed1a2d022e02a808b07ce0302045c1fd00aa00a40cd86b3081604649a08cb301164a1c7478359107a3b3cab68ec8823300d414a829300aa102c76783110cf62a6413389092ad5030614a8293052e00d413480c10636374c6df861f064e081a060c293052e0154205803504d20464ab589090d3e03047778e870eaa264208cc29300aa00a40cd86b3081600d418d826902322a649a0928703963cb4193c0c10ea9072e7398359107a3a1cab68e8082330a541498035063609a418880c10eaa3cb474340c18636100c840408bab6a4d0202ac02903361acc205803506360ba413484031d8a01541c8808b052e0a4c14a8ed71cfa372c841899081170e44762819b06363a8c1d583010116372c08c8d8126923a440e593e10181072e1068039017a0ab208cc10b023238ac769956d1db1022e134829f054639f45088ed680ab102c01a802903361acc673831b05d209a402a8ed70116372c14f82951cfa3a8c30f866d040e1d6438d81cb1b0201dc0cf8e47007e0c9c715809d01aa121434343278c3e081c3a7875f1d46037c15e809b23e63b64748954703f6327c325839301ca0654113900106c20d8c9fa8af4839700dc6a193e11d22030615e8e2a8117102c02a8ed719a200d4762802903361acc18d82e904d2100c058808b064e3a8c04c83cf03961de47238729005a2a14060839907361cfc24b848d0f690c9e20182e9006a102c014819b0d6601540458ed71d8a0c6c13482931cfa187c017832681173b140e48e47016e02cc0588ed704d2072c1498e7d0c3e26443ac871b0d0e19a41338de5011638ac0858d8083973b5c762831b04d20ab4751834107260f2c81e954680ab102c01a8ec50052066c359831b04d2100c15082a31cfa372c79687550eee01540e580b707961c2c3498b97068b140471c405588163b1418d8403079d00a62058035063609a4201802905420a8c14b80551cfa372c79687550ede1ddc1c783530c3202f476286b707264b941a2906d0ced1ade18d83ca8c333b1418d83910756186472383451db241e433b40558052102c01a8cab0d6e01543a8d0c70ea101560c7803508160a84ab5928121421dac05e83050d161a440b690448053102c01a82e90052))) (q (q (ReplayFast.packedGroup 6 0x1e49c385e703d2041452f8b168bcf21fc0f487eb0b9613d4a8885e6820b4e1c3f585cb020a13d43a89525164904163f58751036a172c52085e70f7e04147ed8b73149b0fc48a44a4189ea1faa495c58d0112514a486c653125521fe385887f18161c2c486487f80f20fcc10c93870e162d240f487eb081a21fc1649243049e29041f8914690ff280c4154395a5520aa2120d46d027d01e612081e90fd6172c10c887f0e16293460e882b1abe1f2c39a87bf21921fac05b84f5031615e41ca923d029e01e45bf4a4d84321c2c60e81e90fd613d40c58579255e49843df83d10f3e07b406f80f927ee306a43fc21903d21fac526882b0e1613e4457887f18161dc4402853d221e2e6a526c219048207a43f58bc30e16062c4cc873f148230ec40188050f66446c29e915f188603e40f385a90b764c24a2594fc8bd30214a4b424183d21fac526882b04822cc43858c1d2a2a17a203cc2e5024601bc03c9009182909060f487eb149a20ac120870b16921e042f44241949a07a412087ea949b086438581e90fd6172c5268b31183a13d42f387bf217e30a2526c70b03d21fac5268b4917871cfc40390e314cf15e49574a4d843207a43f5870b21ea0fa437293cd100244ac9e28bc30bfe30ec520865929ea2e6a520c4f509e230ea3f0c7e10d59280e1f88ffa84331c2c10c49f18d5253843c2854e84830904415499d9002201438c911b2851086650189f1290608641e18a03133a2ba2501c219149a299c0f487eb0b9613d450183c32a4a2902601c0b71b51280e5268a0314cd293610c8a4d07864f9a59fd439247929366018b3e926f16dc2dc83ae843308646038a4c893b02ec24e42198432497c0f487eb0f024aba311c1b72741086660e81e90fd624dc10c8623186a20ac27c83e705b6451c32d8b9a986b0ba45724beb8fde2d0e3a2873c83d31c2c5a18485006a2ba40f48c1d186a2fac1c18b9a986b4e1c5a48751246e302a3a8c3f30ea12e7e9ca8706968707a42428035183a2d0c1e186229687121401a8a6715d22cfea728b4895cb0fdc2064adb95b63b120f4c70b03d2121401a893695b7102c75949cd88163b1249bcae9036e34dc5e141e98e1607a249ac6590e3b10dc16d871c83d3121401a81e9181624361be8b9a83d3121401a81e910fe20ac92182e9187610341e883f71692522c3728c4309ca10dc6a9487f85b624dc49a873f07ce201c3a58f351692547443f8c3a83d3121401a81e90e16188a43fc4ff24c9188e533837f181507a60f482e9090a00d420683f70e16086653391e9169107a60f490a30dca20ac43f83d107ee08640db8623167e220627f93ec90ff024c4e683e71b0108664f891e914f507a6242803514ce47a45a483f7071a030201ac7eb0432357401a407381e63fda01ac90d03d227c401a86e500e62b4c1ea873f100e4324871887f105622044cc8ada910313ec826487f8a023104a7f8ae50a8e329a039c03503d227c443f88812a3a01cc56d882b09f60f9c9f641e983d22d0c41541e9a90630d4039c035032e1b9443f888107ee4c3c8a790b103d2037c572957107ce13a40398ada806b29ec6b28b9f006a20ac9218adb09f6490c56d83e92272201488d9265187a0b3c6b04b9f94f62e7c4f84d6594f6443455e4d6195ca522c5504d5f8b8a49226aec8af0431355e30680229a6f0efc1cc4c9b836e4c1a5f9d491069920fe3c09106843320fc10c8bf29883140439687bf0fbe4c449248adb0b7e427a5f9cac9298e24349c38a7b0af2243c415951529fd243e9c38a7b24862b6c27d83f3081a0fc41649264921b2af41be8a8e843308642e2883f0fd63104598890d1826326caac85e6921b3104598890f121a17142bc8c9b0bc61efc3e2879f219214f43fc8bf32a3a305432c86c70ce6306c8a7882a9937140427d84e9105630548898c1a988317148938c2998522fca61ec0ef239d30a61f891030f7e179c2f08501182a490c4154be385c255ca5cac0d1276d0866a6387eb107e2e5410c938707e6297c3a88b1694bf0e0c57d4219972a0fcc3a88219172923b616d80b52ae508662e2821914be20aa10cc3f324861034164821917c60fc41b8c4fb24c908661f9840d05d21bb42eb831d06160dc410c81df257233dc37c928311da4df21b8d13d06e12e569c38923164a4fe4892483f907e2e546148ac8986b0e2c5694c29878626764ce8a7a983313a45754b95972a20fc60183c3180f0e345bf4c03a31a0e3457d4bfd9f4e20aa5cac83f149a0f0c501ca0312470fc488187bf22461524821920291af031c46b483f907e248a1bbc3771579248e491837f07162ff2491ca4106f2295a3a6c2df0e9920fe41f8bf31592556c526483f972a1bb43f585d70bbe497c41f83f5037e07ac49180df08ea11e46018ae509d24c84575911b0f7e20142f185910e01300e06f91070f7e1e7caad9321180d20fe1fa86ed037e175c2ef925f13e2171441f4a638a02549241fc1eb1246037c23c8a6309d220fa5cacb951806556c8c68b2498072af49278a7a972b29049278a0296871e047ec47eb968630643f58c41250a56125a1c7eb188215e469b87bf2192536c5a183c30ff2300a52fc5012a2a179a4cbc0b5078e074a2cbc3f1220516562cb85948fd71c2c3f58c289257022464d47eb92560de43f58c02925b0774415492b8716) (ReplayFast.packedGroup 6 0x6dc5ef85cb0a9641345f04bdfa09a2f7a5e7c5830b9a26845e7866728622f349028bd0971f2e8c9919023214613644d2d04d13491e76404810907021ba41dc8ba30b9a0b9cae38b0d20462e3c5e780b70f3a4e4cad88bd08f3b062c5d185830b9a148c2ec8bcd0f3a1964903947d1bda37425c7c50f21822f3258bd205165d2c563648dc88f3b145c81146e987722e8c2e6879d0dd2199c47bc38111ed1ba63ce83b90dd22e8c20183811072077447bc389130520e62c1896f16224c8ca1886ef8dde2c4a3cec8090f391f8637c92988f3b0e041dc86e917460e2457646c78d5e1f7c3cf90c90d8d1bbe9028b148dd31bb41dc85830b9a148c2ec88f7031606fc1e18bad12fa4eec2de9023098e02a403393e31922120a222c2d921d245ea033c5230c02183430486d90ad6019c22294b087af1ff42a143b987160f5c5c794bf029e1ba41c48a0d077206dc9b78801215a07442e58a128dd32e3c36790ed07ae52541ed82d92b8e25144408a4687af17342c18b8f0d9e43947f794bf02e6053c47d85230bb20f5c90486e9060a0c047e981f903320f1458b46e9971e52fc0b986cf0b9a3fbc2c190e507ae48243f08683082e0de43778a3d07ba172c3ce9393147d0f5e3f08b8f297e053c36788fb19d60b341e282df07ae1ba44fd88391b511f865c786cf0b9a3fbc341858321ca52fc0b982091cae482433382d907b60de44a18a3d016e13e43f04da9860a52fc0b986cf0b06173429185d91fde36a47f181c320c21b5c22193fa9caf06fc6d44e518b0617343d280d509463d2a723c4e128b913565ce84d498bb175c62e41f7864207da25fc4e1097d047624a811c8aeb17242ba4ad380f22b4a721c0212a6538f69c394c488b7163422d4e2f88224ad23c7c5630f1d131e2ed84c683ef08e40fb4e2b83f656d2714c50b2add3896925926d0222495a711c5cd0b060abc15480a128f937de0c588b08ddf0de41c589fa8d93028ca3e436f837e17342c185d90a460c040cb83f92ad20dbc1d6c6ef0d910dbe1d686d706dd37b6215941e99073fac6414da98dda148c2ec86cf16a212a49bc4d9f8da251ba3cec4df08ee1c1c3ce84989b0310ac32f4c158a1e30526abc5cd0a46176421094c30a1e4564051906e982b1f94a759158829b05a40a641998dda066460a4b7f831647aa3bfc5db0dae53ca3bec4eb1a91150e7f08b50875b40341d6861288130f6c85c43d787ae1df42044427884e150a3bec77d0efe43248568b7e9853062c86685dd037e1bb461494770b7a355c2414d7389a201ea6b4cbc5043a2d7a346c68d25e5359e2ad81e6933b26742f74d659fea1d743194d6199d61a4c23c85051ac206b454e938b1fee49e47e34d6199d61a4c90b86cd0359357627990209aa71a7475d4d3f8d262af269bd42300452d565aa834a9a0b0c0486e836527ca030c12e864f2679088612e825b0c26008c36b822098871b3499b4c4184ba0aa261ec16d041a0d2261dc06b06d930c61478dc8985303e44be4bf3935a26d417b89bc87ab06dc1dc86e507aa2fcc04a4c1d80de47125a7c59d169d306e035836a982b45ac7f04c0b819e475a603d4ad007e006406a42c383ea0b0a5f9c14f17e52ff69c68bc4973f063403f81ae9737175c87546e987ba1ba25bfd143218926ce4d99576835b173c0d644c389da440c2614b738d3a040c71b4b55a2960d22035c56b0c9e01aa598d1430e012c96289947a833306640c9906129092c5e16c83db0dd11f9e2b887e6878b0f141664afb89ca30f2574c5cf157b14148b346b381f21aca53dc22b1a791a7e7228ec70a623b421cdc69f265e0e6a52fcd050361296e1ab8eb0942f053ca82499d8b52079a3fdc13709651e0e07c87fa8bcf197435743d9a40e03f4011424f87b21e0a10cc5531a7d069e23b84df0b9606dc39f86e5133900d610c85e70b1600d403c8a17034e20ac1278a41105a1fac27c80b705ce471403781230e5b555c3964a4187122bea127c1a710560b9c34e82f11d75069e2c585d10cce17bc12786650a1a069a50bc1dd142e20ac85a84050b163fec41687ea942f20ac0ec869d02060394718471d81ea01b22f3c0790e1900d610c8079006a162c2e8871d1056179c3f58a031676285c3838881100a308c88d8ba914b630b250bc3d107ce2eb4609490f836a0fc45cf471d8b164c8c33387eb0bde308c2869205185900d603c8219186200d42bc92af0f7e43244918b3b0e7e1c1c60983d1226d179e2e790a30bde308c26c85050cb21c7461642198432179c43fc389142d179e1c5821889970b6c227421980f2295ca73821900f2295c1e194e51675086603c8c130996174403c8c13036e295c8f48b3b04321fac2e585e7105613e42a58c2d0e7e0f9c16d88051102451c3988c230ca620fe5ae90aa8a971b942a545e7898a199c6168fa11845086603c8a5723d22cec2e885e710560f9c44082188bcf13142898667185a1a7461184e51dcd132e03c8a57107e30c210cd0a31845041627f86a90f0a04120f4c4cb0ad504162c0807716a901e603c8219020a29ec9c38ac903d21fac3858bc315d1041603c870b15d207a43f585c30af204149148abc820b01e43858ae903d21fac2e184f5020a15e42f187bf17fa086403c890e820b01e456480790e162ba40f487eb09ea170c2bc85e32a261efa03cc21910fe)) (q (ReplayFast.packedGroup 6 0x1b1c3738bcb036e2d0c0e846e78ba2176437681bf16ae32b42de8e69099a1a72363c0952879041604a89a30e4a2f2c0db837f178e04145f58bd6820b065c2c185230bb202540cd86c717b204145ea916b0dcd1c9604a83c328791bbe1c280588dcf109447d85d10d261f9487686e7277a2602373c4210a1e468a363c583105918f603b80751705152e26f854a89cf0f9c44044e187ea527a228c69d1d9d016602c845109c2139c319c725163116561b98b2689cf139c299c3f71969139e27384fd89fa2f22273c4e705ee52a2273d38706e62fd2270c0590e19130e27080e9273511461af805980b218ca1fdc6590afa13fc27386a9086e1b1c3c2811108a107565fd8ba917ed03b60ea84370b29016638585d1059a025402c8b0f01da2ca40db86e507ce1cfc4008803215a44ac80187b3073e450459d8323166a199c4ba80950fde305459b40ed8e1602540768b3b02be45043d387af21921d0c59840ed812a1c2c45288a70b1617442f784d901da2ce45d4850d166a25d42be8659110219cc1f687e3163a1ecc0c78ff9202a1b747f0958881db162c25d869d1a8a075459a947301da25d20eac6590d5210dc8f840ed897603a4033c1030d3a38ea02cc2cd00ce075401a870b0ba2025402c80ed07ce1cfc400900322822f642628ba907f503b62e48095179603b4241c15f0d86196489840598b1617bc04a805907ce1cfc0d38801200645045eb93230a1e0fee4d1888117a9016604a8bcb22820dcc3d58bed0d5201620eac2cd00ce1c2c1fd818b0ba24eec2c585ef09b21c2c04a848300b203b40db83e70e7e452440090ad170e2ea44168c1f27fe172c0a781d5098a02dc4df40ed98222ea460640598b1617bc26c809500b24c8c3338c0d034e307a02cc353012a14cc0db86e507ce1cfc0d38801100a44ac3b2853d01da01644df90a3138101668a482db01d2329c33984c3058e016432b86870fae18f2299c9b7181a0b6c07490a3181e2ddc32d911e8907062c9dd858b0bde136422384830a66131441693ff02d21b9c1f3914911022622373c4c50316241448189b707b220e4440453380f6304448d83e726fe22044e144838cb215f435484370f0a307422843fb8316162c2ec83fb284614ccaa941e987ce3b62033c58b0ba217bc38585d9012a1bb45d681bf12fa55b4033803501be0f4426c80950e0e351c40088050b7a131c801911b08ea45042608bd880cf2eb42c585d10bde25f4ab680df07a20f0c0df86ed10aa13640c5870b0bb2148c9dd8611098e11d4054806709064f8c675850f03d21b1495b86e71842467438346e78cb23eea319c0950c661c2c4ff46338e1602545178633148a1b941f3873f1002200c89590030f663f948a08a57064629445d49473214629544a38a5301d2113a191c57d0cb20c8c36e4633812a0f0ca354533812a240c47a82f711cd137620683830001113e8c193f6888b02dc5c2419986020c145a895830b0a06621eec65b1d6d0f560c993d0878b402c2de43b980f603e48f9430382ce0c0c84542d98d7a3392161c70f0069095e36d8f82849f03642e992bc843f482415741e98316177429185870ba607a20c1c42b0cc1041e004879c81db1b9c12b83a081d712345274095aaf6100c04a81dd012a0e2407583d5049e261a075c0950712111437683b907aa20ac1bc83dd036a45ec16c8107220a20044018805100e0f1480187b30eca14f43a58f572406037c07680eb0306087c4c28301188626344c78d652856262a10fc5c90ae6121467586bd0a6e14cc36e815d081e185c32a865908361e1c3ad87b9043e0b0a222c8f707ab202404a42e78c5206b204ac09509ba162c17385d1089e199c99185ef0a1a18cc9b788030f66200489590ad0702042422283b9006a17242b9838915ea196436e86bd07a918ce5958b171659113e04a82e707122bc477f896a888b162c2f7896f0cce4c8c28686ef16210b9e17385d109ba162c2f784d90cce0e2404a83db05b2499457a42e7888a02541c48633077200d42b9872d15ea1bb43a6809507720b644b58af707b613e4227914705ce2be23a6cceb0d9a100c17882d91ac225ac99f8b728e5b1cb41ed82d92182499427889788e5b196467586bd23421b72319c389012a0e0457644dd812a0e241c589f4888b0b341ed917b214e1d32173c6530c6502562e883b9088a162c2f7803509ba02543338f5305ce0e24465937e85cf131429084d90b161964173936f100647c41c48437119a4dfa173c58b071223049bf409589ba0ee422280350ba2162c2f784d903160b9c2e4872d26de0254400472d87b645244c342e785ce571c26e85d1134e0e245bc939321462df42278b7a89bb11142e8858b0bde25f426e83c30e5a0e241bc8984934f11142e889a58b16445a396c44512fa037c2e8858b0bde136417391c500de1cb409044458716111416c95c707122832222c1bf0dda407c1fc8b5701be0f6c9e5844493431394363c6590d8d24d68c795b9035120e61e8952c881345ec85384088f3b11f48ed4095a15a288404a46e989da24d21dcc40307722e8c37483810f3a20e40ee824f134120e63ce83810dd20ee45d185cd171e2f3c0db88390cce269c2e59023175213642a589a890730ee45d183810f3a20e481184d917be13144d24bdf87722e8c3ce8381204613643748b8f179e) (ReplayFast.packedGroup 6 0x19da18bc2bf01d616540ce80590c66063c134938707ee435c94081ed282a56ecab481b3242a1c3c03c8e4300ce54749f283170bf6197c3738be50cb24b147b446e78b9202d4373470f831e161ca8f459581d60afc0ce80590e1e06742ca80eb057e067402c8373270e12345fa470f96324e1c2e9c48d17a50ca62c38feb24d2565a075c19d00b209a44a880b50652067451a82bf00b21d0c4a881b5016a1c3c03c85230ba603ac13486ed199e372405192c924660cca3a1c19d140a01640ce8951016a28d415f87431bba01e23a1c19d0bae0afc02c80eb0dda0fd493f8fdf2186156c362929c8ce3141c23c94b714fd0afe386819d8e16016415f819d0ce11b9e0af874e8ce307743388269065303646e4419d865206d401a85c9012a1eac0ce80b50dce074a194d4950651114627f8bd48653160c3a1832886bf06d485f80e70e7a16444cb4329812a251c170835e85df052495c42bf80b20254194858b0e9217442f7803509b20afc1778b0f166e057c2b986c301761de4342875285df016419482bf0e92162c2e885ef05de143422842ef806a09a406c867105de2ea43d742ef84d203643388095126a38343ad95230d86385c177926b12651d6e5eb841917a919c604a875a857f17442c587490bde136413480952646428c416867103161e7415f8497257206a23d7c69d1c291e76991858b105a02542e885ef09b2428c36380b504d20b841778dfa8eb702d405d89c08e93162c13480950a46173481184d919061d249918f53286251cc338818b219a4eec34e80db299205a461483cf0e9b3ca470a82751ed91d263a4826901b2162c64185cd05de1d2e2bf8f010c5a40da3a4c58b0e87408c26c8269012a428c41686c705c20bbc34e8f868d8f270c07689be8ce32ce40768b34865302544ff8a2f0652295c8a083730f4e28e486483c30e7e2912194c5d1012a408c26c8329098a52543338a5514a6294423b9426865302542c1826906c617445178947074202d41708de11bf60d7c52986851c261be43168fa3253e385c1948dde86bf428c416835f14a10fa633886948743160c2e885d9057e093c379870286bf268452a41db818e1fc40c4818d11ad03162ea82691b923b4466786f32579019e0c5912c80b30164a728067018a060e8ae8ba0818b060c0338059018a01e40ed8c8b146a2f4c9e688011006201440390030f0a446c3a58f35135a17fc5f282c395f62fa4a458be703e723cc92c41db8306016403380c500f21cb464581da818b060c033805903e60d7c0da82c3031e1ae447888ef17a61b941f493cd1002201c895874b0742094c79a89ad05d24c143f880c52a150e7ea0a95bb044d0c8e1c18b80858752aca0041f383060164033872d2956076e91b8bc883ab0ba439241838e1a019e02c870b00cd039e1f788b480cf0b340ea80950e9a019c073819d0306322c496419d83ba268a0c1c183036a02540ee89b713824f3437283e90b962004895839f279a200485683212419060e291818f0b1617640da809526461a4c5d78823136e4f3437283e91002200c89587b3073e0c8c36389be81cf17440da809501ce1eac5e58bdb2a2617248dd873d03a62f643f780b11a7e2f5a073c58b036a02540738bcb2a2646ec39e8bd90fde20b45eb40e783b6039c16181f281cf063c0738183202a0254212850927a2067436a8a03122e303c30987d108fe50ca0f9c1b5012a307c0f98c0c858702542be86592892280c60741db8b16076c416809518225464a898eed0fda1cf41918c151841076e0da80950e9246ec0ed91891356152488d87ed0e7a201460a8701181a450c32c83370db9060e0da8095182207cc61340e7812a47e48dd8c0e80cf162c04a80e703ba268c5018bd7105a019c5ec40e7859a06d407382c30306063c2e893bb0b1617bc7fc80950dda17640ee8823104a27043648743137e145c32c90151fc2360437f8e111f7245e424a8fb28e873fe4291818f084a45ac30982171fc2097415641839ff21bb40c785d1012a4c8c3498baf19d6208c35e86cb0e8626fc2be86590dba1ecc354875b1385039e0da80e7136600d2073c1090dda063c2c585d10bb202542f780e70d92372405b81831752405460f8d8128d11b2629186c88307148c084818f012a145c8b581831d96196c5c291f9170d039e416845080cf04240ec80e700cd1d6e55e9015284a184c1788c408e9b0254517874d03ba251a3a6c1b5012a1c3c52b874d148a0fa48dd95131dda29543f68ba9064629423a6d0230b06148c08485d10bb20254376875b0e9a294a3adcceb0a1e141435e8a511aaa29520eac5d1036a02540ea8bc707de07744d18bb5217e22d45eb873d0b221a4c0e990e701622af45ec41d58f561d6c04a81d5020a0fbc0ec946683ab162c2e880950f5e1e7491b8bf923f207523ced0a30f391ebe22386591d9610ac32f863f1d9d1eae645803483e707cc3f7479d812a48dc5fb475b812a51aa363c4250d8e1d0a3a6c0b716291d0e6ab81690fc91cb61f983f11d891c961f9840c8ddf05bc83046e79f4e1cf2299ce2f08d504160ee89ae80b30164082870b0dde14cc58c46c7a2d61ff2299c53306fe2f22082c059012a1fdc3778bdd161e174408284c50cce2f645ea8581086e196427286a90f0a1a742a78ce30aa1041604a810517b605642e4819b02f2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x291a1a2c2090b8a212c512893f068a287a512c5c52aea307405a85011abe4bbcab987c50d0a037c074853d1492292c5a68ff7148d212e1fb85c507722b94987914f025e1a74425957507ce28942748fc290974c3c06f914f149654ec425807898730b6c49f4c37927e298c50e4c3183e201e2614c5c5016a1404a404c1daaea25121accec506b23a3a60ac4e91f6d1ec6a9d8a3e8f5b175c81387c904c2097c9b080ab096e17e40048611086111262c687ac834314840ac85750f6211240d04bf383165542490c883012a24825f8cbff012a2afa475c1fb11d5212e42583f7229e35642d08a4b2b064c54523410180f6040403289ba97d7215c7514b3d967a025453e49bbaad226ec1b64bdfaa223f725e7d0cd077244ba5e4c3f70bd21ada5e3cbf113d92ed672e8f8d0a623e6a147cef91e9e0a3c6f44ba189d239324f5d0ed13d52e3e548837d157d109e0b98585084d2dee32d89f491d7249446847ad831e05b4475479b8f5a166c3cd4677988a0134629452b804e19da0abc52b012a05640ab4b7380ee510a5abd1b1232d2d0e32d944880c301848094b3ba7524ccc3964b31a2c2040258bd575136d2c561bf89ae957b0e244aa4a4194822cea55dc9b7012a257253fcb35012a29d24dfc9bf012a2582510d0c909264f34536838314d1124e2498aa680b3053c02c49cd870a2f5a4e4c4f909fe307a4d9c1dd13fd26ae0cf8d7c87ab4f241ea43e18a260f824d4c58b23d9269e1bf8aba85a30254168498f89da2baa11ac2351895263601a8ad29303361c6bb828f1ad524d6a698d8692670a5c42a8fa3125b175c33149178cde415247bc16b20a123d67b28e590a623dba35dc7fd0d763f821d0cc33074109d67b482751e4923ce20984151ae5198e33a866291d319d45b6470f8e1e3472466cdbb1c1a14c470b48b5ab46372234dd0db193e1a6c7c346e78dce3e0c1288da690ab17dc2fc9359044d20e6003959c901309a413147ef81420a6491944538c7e114a3ebc03b27ad174e13480d28b2b00ec2ca84650a36023c2e993d28f731f4c36791cc8ef3486434e9099232a1de23d7c213042217e492a47ab8b4e413a0abc157145d1e7628d93d30a391de632484d08eb713fc61b4313a5ce0c4a3accd9d13b608b46c84031813200c23a9c7531e4a09446c84753848a091c6d5474f9ec63c7c13b8fac8e97089411185f7000e08523a4c223044a004468a47438b0635423a0c49500610b5e008800901210b4616b82d112a91cf6315875c8e5f1774ac8472d83260daa387c04d18e91c0e6a58d3b0a6232b2373c24d049636aa34dcf6d056a38ea33ec10901fd19de0cf81608cc71f243768c8e8c6719ec14ac2952455174e02d85d28b2b11942ca445d88ba40ea2c8c5010b2118be31882a126a500c6018902f0835174e096808e8b2b18fc331459189ea13ec4e444c98c5e46e2229c4c90d35112e12a89e087d303a456842bf87b60afa1d0d31d187213c461f431789e2275206ec6750cfe037413342bf87ce2b02075c2c90d62196c00040e7a94a2e1206cc67f20a5019e6db8dcd0a62375a02cc58b23f500de033805901ce03649ea819b04d200dc0bc831707d203aa01bc0950e1617442ec826907421bd437c907d17b605646568e6b08a610cc73082bf17ae524c3ad80370a2a511473184df17b10afe04a85131cc60afc09886671aea112c5ea445382b2174404a8dbb01762f5c3448159195a09a42298e5904ea394c58286db1cc9114e2ec8c8e8743025438588e711d217442ec83a117b617240ac8cad1cce1a145eb85131cc61a848988e651cd21af431f87950dfe1ff480786290f450e862e885d904d2160c83e86f301d652545b240eb84d2320c38580950afe0b240758bd70176080e3428e1281d71c2c2e88513157a45645ec89a117a903660738067033601641348203135a02d46e480d90bae03ac1708581016a02545ee8e4502b201e43f28be500ee196427f812308a61cba101c19b04060e840bc4203812a1c2c0cd83a104062f6a1d0c0950e16268c05a826907423722254c2691fde1bfc33e8618891b534c76643e9a92a43ca1afc2811cf50c8e7668c311cf50c5e2c185230ba2176437a86f90c5a4de4381814709520fa215fc2cf1cb5080e0ac8e44833b539458740eb89464692073c38500cf01640ce80e70ba6019c15f819d01ce28d49c38b1901d60fcc9218be507e22d9c32e8faa81d7067427e80e781ce06740758058839b4e241088045036103ae246832280d7315403540e780ce0afc0ce80592956039c92180eb00f2057c2e486c325f244c2075c3f3081a063ca5e83c30dda09a42c3866d260a47b403f812b23e641841d892190c2234e467a82031941039e0ce82bf29560f0c3968a04818b09a43a5406780ce0afc0ce805901ce031439685d2818b019c15f81cd01d601e42ea80c481d706d43ac40c580b203ac134832901d6161c02c81cd018a1af467b41cd833a016405a83831325039e03381b5033a01640e689ad179202d407390bf0b221d020e6c067036a03ac15f819d00b2165418b8bf327e20d7c5fa86e5279a544c400873d225648b40e643178dda165418b826919160b8403c85870c660fc44e646339a3e093c6fd4595816a0c5e1b989b480cf03ac15f819d0b2a0c5c41889ad106a25fc033951d0b0e273c03c86590b92) (ReplayFast.packedGroup 6 0x3e40928c5706121a74328871d1fc2475c1558c3304a63b8c2f18e6f0f7e1d8c35182c4908738e45b4471d8cca00149c3818b079e085431884b3118a30cc6f78ee28a3b2664332807f04460ee49c3871d07a2102c492851d034a210c89d451d817a4e640c8812502a20abc90a4319831622c403c81b102ce26642f483b903164334332831903f20d1c858851d0046102c68c947723a61e5218cc1b102ce26642f483b9270e1c741e8840b06321474115884391820d1446543198ade436c112813f0c06136418c85e3200a2d5238ec9990bd215bc0c588b122e607b420690b10b5216e407c812f024e07fc8ed8b5518664602277c5df16be13bc71c4657a60204e2239c1e7275611ca28ed13b0aae062c86681b10e3a4402209c817103e0bdc40d43458dca4c0a19dc5c50dca55d419d84e9133508fea9d89b883df1a644544151825604944928d3c823f001408f83f7270e4a04429818b2b7641240f6411f8bbe00140c59387014a0fdc0f680df21ae06cc85092812ad217145d18ae503a201e4164811f02a23f740a781010f821f2c3ee83d9215a1cd435e86050c16073c3ca8699016a2e7426c812100de401c28e86931c7223520e8c18b07ee42840f690d715ca05b408f4151814a435c2dc818b07ee42840f692812ad24e1c08083d90c0a104c3058699099e136471c8820823f16e40d591e10362155c2c6836d278e016c99d8101011e0bb498d803d195d02961fb8bc9196900162ef870d03a20e140e8837f014a074488387c50a7a00141a2850125ae19ca002c1d1070a0f0c05281d1068a441c3e2853d0f8242b43df90c90a02047c002873f11ca23840f74005823e140488387c50a7a1efc864815105b61cfc33988e511c2195432b87010fe60cdc37186e101c20014461411f8a02441c3e2853d0f961cd43e090ad0b8a326c05a82e1023e08fc06f80e9179a4ecca5d43b5871a2d7a052c1d1014a0d141c6898283df1c045a7833683a307bc42481d107ea06fc37683b1068a17742e28d5f0a021efc3e087c52192400c29e884d228201e4308921904d2549442288430e020cdc2ce80b7076a0cbc923484daa4a28aa0f7c849014a0d140f7894090930f0c0e847f3a24a1f1429e87cb0e6a1efc864850105b6047c601833683df0dcc4a141d1915e21840e88a37014a25142e28a6283a31fcc05291250f8a14f43e587350f8242b43df90c90af2065c1fb8849109a25142e2850103de50e40e8832f247a0cde33982db0cae19544b3870083a344943e090ad0b8a0ed40e88a49029e0cdc3f28a4683df265c0f7811e866f0cdc85448618fe6212e0be80788fe70d144578a2c8f8f17142b787c68ad311d451341e989d213ec52c40a5a98e0d140f48569014a0e144764569868a07a42b480a5837e0fd493f80a51212527c4304569868a07a41dc85c5127a03e4425873f036e0f9c3728801260622fc6d18439279250b42d285b108ea16e423f871903ce1a64290855b0ad2181c31f80790e5e1fcc8b4493d868a07a42e2893f10960bdc49e8a3e83d30d141e1930f229e037c0f491070f7e432460c873f070a2f420f4d14f0d3a4c3c06f914f07860d142e2893f03d20ef44a48a4a83d3453c98783c307ee252c61a81e9143d252e167957514963e1c0978c14929313a46a4493f945a28cc49ec4e91c7123b688387bf21921fe439f8bc491530fb44548fa890c3218405248bf946228ec17b8a468e23008c294872e80fb0b6c60188bf01c60384388807c843f40ec10f4345868a531a461cfd725b222fa11fc23f25b251e22a2d02b0a8913ae07484eb0b8a23b245fc4f725a91a6e3e6869a917b05cc1a843458bbe0d1245cd3fd05711ec6a32943e8eb704243ad47438b9a1d0a391c079148119b65d1866c899312ac264422183fa088208cd53702311a5e34b817486230c6c391401980320c4202ac05526b509f613e8d62861f183c18747a19422288a35bc3f70d6d1de624a8b068d730c6c35c473b812a526a2a7c6bd0d9e30c20d0d1070f861cec3c287c120061efc2bd84fb0cb2153c0d04345868a1de43d891070f7e432438086e10dc61b7c2ce838d0ff21f1429e87c1200642b44c288bd11721e823d8c209220e1efc86487010dc21b8c36f859d071a1cfc3e2853d0f82400c8568987117e230c3d0c2db0a0219cc5a692ef0caa195c34185f516a21e1c03c8575023a55fa3bcd1070f7e432439f87f90e0e0e341e887b119661e84943877916e11ec6104930f229e037c60c8b7c8ef3037c60c4345868a1de449e85c50f620b5449f884b0f42282c50a857907da13a4930493f8e7e201c87185791c724abc274893e8f630ba42e287b110961e846a947b18e7e201c87185791c724abc27487b106fa24fe509948b14291ec651e948b147d1de61a28c35041222bc4a285011abe1f1429e910f14190d161a282c9059e30e457287b0868b0d142e287b1186e17742e28a2507ea06fc37683b12432184492f87790a02357c61495250f8a037c29e919b276615849c18a3c8ef3250c1f6926109b213a427d894b0ef2253490b8948927b171449e85011abe54943e2808b141524f64a1837d12791ec62e287b1109655d489f8a1c8f6317743d083f5037e1bb4943869d0762037c86d92190c2201e43d8953b2a562852425ca370af20fb493084e909ea13ec5258a492226)) (q (ReplayFast.packedGroup 6 0x17943e187b316f61b7218cd00106a10c262ab8167215d0b16a8487d703610af600f82a3871a2bba11fcbdf00f1069603c8bdf115e01e400f85c512e6069458686c306e60e148548b1b13fa490c59541a5803e228c44f80790ade171411f85e905464344921941302ce2c6c01193f903490a8e2f488a3113e2cac2f0865909f61efc3e087c30f3e43248018785233e07cc5978b2d2916175c2838479160603dc8ed88d702ce06c4578866502620b747c7423f803e08ae4fe821d871a2bc210bcb1106e62c7a0f7c65b2b6d06ce15a8f70834b178c2f084e916564f2459741918a022f8a0bdc6050c161a645ce415181d21df2097c1550e2d048615181b0823f40e4694834a82273c0496e88c481d707fc8ad409f872a0aba047c5e109f61974a60401f8002531a002c18b03da17a435940018002102c04f801f023e00149c3818b0b8a03ac0379349011e007a075c1af0362401c2c390e10cca1dac1118112813f00042058001023e1714002801f031622c403c809f269201bc047409f8816062c80386650362053c2b793870bbe3f743ee87c10d7a400c04f834101d6044e493850105b6210c52d8e8c81d7042464f822321b61e74089409f8362059c0b6818b035e155c5aa92e703fe180c304860f03c6089411f8de5109e3aea000c11f000a062c2ee9173250207b485085b5013e03ac02d8121081a38ac00080290076523a000c01f02120002090c1a50cc903ae04f800503164a0400f8109023e06bc0d890070b0e19940bd8045081a38ac014800180020bb204fc005031607b406f801f1162103403c82c91fba1f2c39a809f00de1404090409f800a062c206801f116201e47ee87c50a7a1f048569173036617140d8814f0fba073c35e80b50f2a1a0c16485010d6203ac6f7408f800a4e1c0c58d5f0a020b6c3e5922301be3a3494882bd07363a7200fc12f081605440029387023e027c00f84130316177494081ed2142016c04780870b1a34da047c151000a062c0f69387013e047c00f81911c56016c332808f007600a2097c151000a4e1c08f809f003e06440c585dd0b8a10349a4812f0106021c2c681ab2a6e069449284590fa61f5c10b92990f2a17dc2fd81df03ce1b6459841a5a0da4adc22d412f85aa199485b812f1e8a15dc10e89b082a305440029387023e027c00f818b035e401c0d885870cca42dc0c8840b250238ac0bd92f1008a3a0a0c8c983130e0bdc4c24151800a047c00f818b0b8a06bc803856d081a04be1e883188027001c0098696803f007c00285ff0cca0ba40c590cd013e047c9c385c5025e01fc0429349034a24940a88191179e22dc46082f7117505460928f5502a1069617487d30fae2a6ca478c0b0322422c9559300825f527c2ff866505d24e1c0c581af0362195c2c380cf2572004c1118927062213ba00fc0050316069400f812b081607b200fc005031606bc2c3809f036252640d289990cca047c9c385c5003e0f4409781ef030904be115817b002604ba115c007025f088c014401f831606c40d78587003e4e1c87089990cca0ee48b9928103da38ac85885a90b724ae407c812f008e12c434e8c331152366442141a5800a2664332809f023e4e1c0d29349271224940a98cb303df0b3caba837116f1069600289990cca027c002818b035e161c03c81b12932047c9c383cf034a05ec00981910446037c07c822b02a654ecaba8b7c834b001c01f822314f5027e16285c5000a047c0c588b100f2027c0f7833b270e0c24205818b250207b402d82a3029e06940b68d25064e2fcc39f881e86774e1c20683d10ade0c240c583190106021c2c682a3029e059c3838801100e0c9c80190e303ce461c95785bb037a1af4672882700450c9e06f953b0ade2004403900321c614d42f192af082e136419383d90872506c2344327864e274218cd26109f626c41be898a83df0b14002818b013e125c45880790ade047c9c385c5079e0bb418c81ef270e062c1e782ed063210341e883091162079c0c885a90b7206f419d816d0046020c93084d923b6164219dc8b103560a8c9cc858d000e40e410a926118ba16420f7c09f058a001408f93870316016c0f782a2863307e47808812854706ac2c6808f001600ec9cc41ef800a0b149c381ef104255d440a423f831611ca0f7c00502da059c162818b116201e49c380df07b208fca9d95751335027e00282c50362027c1a381ef08160bb48b982a10f2907be00281b1068e062c80388b12072199403c82c50ade047c9c385c5081a0f440f7926109b216442eb8ce50d264a220f7c74b124e261caba8184813f00140d8816d02ce062c80382c51162047c18c840b05da45cc0f68e2b00020c2404f83d903fe181c30681ef1035027e2dc85a905da19942ef851b013e476c2c890b71b5d027e2dc85a90546027c3ca91df095d0c66002818b200e19940d8816d058a047c9c385c5081a0f4418c833b0456261c1a2898a8677436c3e681e7054e0aa4349809e86330014206818b200e19940d8816d02ce0b1445880790ade047c9c383cf063208ac0a99575130d0c661e885df03f6327c11190db0f3a20e426a8f0106762652184c81d06fa2042162c005133217a41dc818b219a22c403c856f023e171418c807f0446199428e81f9207244ec89795312162155c2ac81a50322422c1e8840b01be) (ReplayFast.packedGroup 6 0x220426c84ed09f227cc56e8ae715c61354349847915390e5634b81550ada1acc0da81d902460fc4383870b100226f42ac83950dca2d6c5d185490a9a01e42e48719132611d44188833105e0fc438388050a7a2004801826905aa196c8a486ab21aa136424386830cd61af430d86bf13aa1a1c2eb8ce5095e1f5437584170bea14d431d814f0cad1ace38589688adb0fcc060870b12d253944a88751070626b20aac6af0d6615e40ec85970f7e448c95790a526564acc2b6896312c213640aa85bf0d2613548b346b38af21a5c1f980c10d661af46758217149a13d44b146b38af2196c36e85970fd91ab61e880c08d2f1c2c34b86ad121e2afc357c5970a021ea2356c6972942437a34bc70b0d2e493c91b89688d2f256c49189b48caf0d441a6820f22d91956ac2897281b3036413346519ca63c842988f2a8c2b0c948708dac8c1f24dc06183aa8aef15dc55245e3954a0fbc536459d92b22204555419187da06420a4c35102920d2a2bbc37f13c515b619b895c8ab326f44a891e912fd153e1c689388a3b1cfc538451b86fa0e345214519a83623aa277c3832831075e16281d689d71dac0d844d5a82650247fb44bd8aae521a179c2f3143102ce52789fd0af202ca239c03707360ef4a02445b93be47a4534445989ea2a2a209d0f513e90eb64b791e912810e6e01b83bd16310e5601b83bd13590cde49c91e912a50cd61de8036864f0e145e942f386fa290a16cc4d109a610fc84c42c18dda33942ea959722523fbc264821f808e087a0f8cb6714122a048c68aec839f393c97b419187e225c20c0c37d13c9057e4ef8a6903022a0a0aecb6706e62dd20aac4e90a0225920a8c6bd219d04be94f90592539048e96d91f281c723cc06540e186020d9407080172839038686e825d04b60c041d680e106920d2c0b9816b0da24112070d0dd04b6317ca5e820d041e064c68240c3895e459425840b9803e499a03ec2891f01013e03980790ade17142f2804f00fa06d40f8407d8ade17142f287c12006450428087c50a7a42b43df90c9003e224444687f305b619cc07180e10e022d3432a859d0dc61b84097404f80f215bc2e280730bca545403980790b8a15bc2f287c1200601f429a840f02a2030c376804f14c6007c44a82d8809f1f7435e85c50ade17943e090030a6a1f1429e8799215a007c05a81cf0b3602e40278a63064d013e2e280b5032215bc2f287cb0e6a14041708123009e00ac06f82690f8a14f43e187b30bae057c37f837d06fe1a0c17991fd0e42549a03ec01f02a201e42b785c500e617943df90c90f82400c061815902aa05743e2853d0f961cd419a82c106fa222403e42c1803e226416043358b8a007c039815100f215bc2f287c12006030c28087bf219205641a2814f0f961cd405a82e114bd0c9e87f8b2085e71b749df938480fb221403e42c1803e225403e415f8a02007c0af86731fee49ca0a8c07300f215bc2e285e50f7e05440da82c0842f1714a8885e482a3054413485c500f215bc03985e50f82400c00f82170a6a103c3c0889d05b314042e285e50f8a14f43df90c9167e0cda10bc15104d2171403c856f042e01cc2f287c50a7a1f2c39a87bf2192066c00f815d02aa0b64450889d00fb140419b86730cb6196403e42d98f8e01e20a8c07300f215bc2e285e50f8242b43e2853d0f7e432400f85c5243e02d464d850105c20644339815101be19649d98b2f16563fdc59642bd871a2bda10bc0790ade17142f287c12006085c91280790ade171403985e50f8a14f436d9234842f01e42b780730b8a17943df90c9003e085c0d2423f961a44845854217836a17142f281f185821efa0d2c73f13f904be35686af0c2a17d409787870a6a04740e7415f803e2c042758b228167171487a9229146d01ce03c807301662f7c0af417d8bae43c20afc01f02fa25ba059c07917be01cc03c801f0b8a02cc0d281f102be1b0c1b990b309d213ec5918217121a44c20f8c0730166007c576801f06fa2c2a0d2c17d003e06864fc837f161502ce03981a500f2007c2e283f3016607549219569081a0b240e68665202e06840af81f1078e45720f8cf251cca0c7c0ef83351f3e3ef418594f725061be495c912f04c608045de8daa83432c440478aec816701e40d2807310961bb41c8801f13f2171495987c1200615d43e2853d215a1efc86481f10d821afc35e81a102b2007c4468891012a1c042ce86e3228655fc0598aff07961de4672877516261f3c27a923081670a14148923880e701cc0d2807917be02ca079c16d01e606c2061c30107e62a6411f90dc816715bc00f85c5057a02cc94b8970816715bc2ef830107e6431c54c8c5f21ba063c5a9893701865434a87864f09ae17944bd87bf0f821f0c27484bd2192400c3d9870116aa1b7c4b580b30cb60bcc7e486dd12da0b6428c42bd803e24ec0f886bd2ac60dfc4b8423faac22d52039c23f00e503ce01d803906a101ce0d2832700f2007c2e282bd060e03cc1be88870bd215bc9a0888b24c213a427a84fb15f22bdc0398af481e717a4577889b112e196c16a8ba1011e2c8c58f80f306e33fdc49542bd80f215bc2e281a5064e17943df90c9003e0d141bf8079003e15bc2e285e50f7e432415e83458ff227ea19dc5290ce10c9e03c875117be0fcc03c801f0b8a455c35e854f0ade))) (q (q (ReplayFast.packedGroup 6 0x2b9453e80b923d227ca05cc0b301c21c2c5658151157e03041748ae514fa4f34402911b10061e14400900301722e8c2ff807915ba07cc57d8ae329162b9a0a8c70b01660df454840e18e1602cc06081d5171d02e6059870b156602e41c289f2817302cc06082e90e1617fc559840d15ba02e4565946314fa0dcc1fb8abe817302cc38580c103aa0dcc55f40b38172057c0599109220d02ce0d0815f02a202e42e280c105d202cc57280e11525068649180b882bf030417480e101662b9405c8151224a1efc86483f1034a0e3439f80c105d22b9457841518172013c2ea85c501820ba40598ae50af2038418885ff1746161c206856d1aa20f443328151161a17945884151a1ea17c45af40b98172030417480b315ca03840a88a7113ba0e3422d415182a202e406082e901662b942bc80e12772279c9e69513100a1efc88d92af13da522c22d89ef0cb613a486a958d24421af493a89eb00f1054606082e901662b94070812587e20f9c53840b981820ba40598ae501c217fc20683d101722e8c03c85c10af2049453885e514e904965d1857902a2033c349854f04860abc86a90390d7a302a05cc0c105d210341e885ff0622179c2e185c1155a15b403c40b381c2057c09280b90b8a007c2ef870501660dfc8aa8b1a824b0304092815f293e0f442bc8707100a201c88d90e3255e068427492212b1a452403c927513be269c36790ed151106860d0838d134e522c54641a18ab2522c4f7415f824a030417485ff1746103403c804f07a2170424141518b8215e40a887bf0f821f0c86490030f0a4f3456181f3158905462f092af15ad04962bc80e10622049400f85c502be08fa092c3110aee0494070831101820ba42ff8587081a0f440a8801f0801057e87a8bfc82a32a9c55586e509f64c0c07685c3155e522c5564125809e03841888aa700f21f6c55240e181820ba4392812501c2013c3678ceb0af205540a8892302be0dfc151415f868a218c5004125862203840aa81510af2085c0d040e182be04941f980e1058904960af815502a20c442ef82c10d9e33ac09285930b8627b482d8a7682bf0304174872502bd0b160aa8151062206065368cfd13c5057e03c85c102aa0544092c12514de0dfc4ee4125824a06040af42c18bc60d820aac4e10181054618880c105d24e1c20685ff02a2013c2ea8ba30b0e0b045cf86f90d8a0b140aa94c902d227142c88923111e224c0114151818217fc174840d07a20c440a880790b8217d20a8cba30582054455545f5818217fc174840d07a20754241c57924c2120c27d837d1511179e2bc8aab09f64982188c3110d71179627d928a8b23070c12d8d028adb030417485d5019e1a4c0eb82ae858b030417482c489bb40e426e45598af2177c4f68bc70b8649822a7cac3150a152627d914886230304174872506221032162c0cf0d2633ac16282ae8a3307e428c453589f62a2228ec2d50bcd122e80190ad2afe122c2ba451b8a3615ec2f287bf2192049428e451b93ce434c4ee44dd8d1a0aba26ac1b5294d120e27d8ab8824b544485d40e3826604940714427884e0f521b0ca6d06c22aca1ecc38313bd0c5e3ad8591062e273a1cac61d0e810cd64ee923b13cd0c364f98a4f066a28d2163c5c917a6120c60b41d78b0e075a10dc57929fe28843df419192a6434c4ae4155a54a1e9415740d1831e0c3418090dd060e310c61e82208183055410d8191058e0e541e183f7032e435cab49281018207b42dc870b071a216452783e722921364276891d14ca1a4c54e80d101f50e5638582c70436146c5ba821b058e146c1bf8a18858f055410d870b270e0b1c1fb95690182196c65a81010c0a182c488937b1f890b1e0aa870b043606441638b7502aa064410d870b058e03041e887071002400c440818b270e1c2c5c98a9111a22e0446991930b1a504c17b808703562d9c0a78ba302ce01e401185730b9214d40de92070a6e105c0f38b99251e1af40d391d7172d0b1e0c5938706fa240447f8bf507ce22048a48c0109da13e48c9858d282630246028087242e10e490381e32a061c420aac70b02aa086c1638a05071a2bf21bdc38d14090b1e1638123043606440aa870b14fa22ac16d837b16661c6c0db86e5073644e44408ba3100220145a08b490a7a1634a0984490a42172457e90af0e32196c8a4816708ea1aac26c84f900461a0c5a280c915390dee10d8155058e1c2c3a883f309ba2c62163c21b02aa1c2c0e8cb2706fa2bf2080c19707ee42840f6928121ae04040e883d884370644280932b0f7e1f14864853d0e0e443c35641918e1606441bd8155072a20d44de83e7227220143b284d507ee065c86b8ae5018207b416480df058e086c4dd838d12a113560c889b506fa264a1bdc15503220e541e1938707ea1c2c4da895106f603021cac70b12fd06462ef8155072a064426a8001032e0fdc86b880d101e4a0406081ed2142153c08080fb03a238f226ac9530b8a19520c8c155032200044ad800106fa25521cac155072a0fcc1e180c112a6013c070838312dd0e560aa819100020fd44ad837d018106464a98971032215e402785c506fe498449d84d909f613a427a897712f625e426a915882ab0e544878549072a0554072870b0fa22b2a2a4c69707e61c94164870b01820e540aa890f0cb607641f89147071a) (ReplayFast.packedGroup 6 0x37405c8197000202cc2d081ed10ae32d406f8ae505da453c35b80f1024e370c37c811f00f20b0445e411faa760e3454640dd87ee02cc05283668173000405989e708960f9c5f5408b81c20374045811f0af202e432d815f024a146c89c87f50b861704403838d0dba27b403c90e30d7a42944f5408b81ba03840ad81750302086c5d180790b823f7486987c50a02022c53441818af206444a989550b82196c03c9449174625620bac15b01ba0cdc06e80e1017205d41c689dc82eb03848f4833482b703740708a7102b6279c09293b882b70374070849301c225745388ba31caa01e208fc15b01ba0384921811f151255ac121934e823f490c06e80e1023e04942a7411fa4860374070811f14ea04942a4411f8372490c06e82430af2056c0708125289243549e686bd10022014403912b0a7a438c372857924860b749578b4d15562b5c5d182552292175c1d184e90d560bd456c8683069a047c3d1415b8166037453580e1152e06142ef90d30b822a842bc91e913c22e8c5a187b481bb056c07080b301ba0f440ba8181034a0efc20982cb15b5069649189fc8303171488391550f8242b410e80b3036e0efc56d81d3050209bc73d8c771d4105d62e281850e0a075206ec15b0b8a038405980dd049d05262ea85231e02186466280c70df21bd425083c51721037606e815b009e175407080b3081a05d436782c106a2053c0a4912503021f0405d90ad0c464cb411541498baa0b04367835102e6053c0a48ce7060a55a48768665034a08fcad186f50d121a3cad991c3208a031c0e890171ba107468e0953f0af613640f4843f09010696a9787ac830344943df87c1219242b42bc818123824794148828b2b461f247424181857a06920bac6b90baa177c95381f10eda55540ba81810df2161494f839281bb056c02785c501c202cc0e882c708160374127c185071a093a06ec6cf0baa037463b854529a6565454f868f1d9a09fe784826d0cd1037636785d50a46339c1a8817305461bd406e92c91e01093e91f89f683ab0e3450f41d18bbe1ae405987b503022d2c1d64181876a28b20adc04f0baa03840598ba306520604921815b081619942ef86b90f6a08dc0e84181809e17540c793bb0b0e2e8c05983290a4603842ef82c708161ae43da8cc905461bd406e824f1e01057e5388cfd13cd056e0c788b30b0e05a45cf839e81c30fcc05980e102b61d4486390dd153249040ea91570d9a0bf410a415b81c20fcc05992d325763fbc3d7929a81c3038418083490696053c35e86cf0fba01e2097c12f04fe0a3475c412f9cee0a1c74240e185860384027807902f20b146d686bd0fba056c1ec40e1858602cc0af82c3078602cc07081810dda0c7467b86f92aaa32fc90c83a90c2103861f9840d0baa148c16194bd0dda0ba41e180b30bbe03840f881751192161409786f92aaa32fc90c8c8f0c2218041d48b59211e0d945b290971ab609444c041758cca08dc7658e83048a0a2c6c281311ba103861e385d519ee1be418e833301c20c8c18587a502e90b0e1938079009e0f0c7ee87bf05860ccc50b8cf6864f0fcc174840d2486063ca5e86ed0166148c2c385d5260a2e7c8f6812b026e04c44799061076248642de8665064e37bc66e432798d61be43328cf7062308dc66e430d85123b32179cdc51b9209fc6df42e987e60b1e0a8840c858b278c1c68a808587165c53642c183aa15149f242a38afe424c30c423f84024d84aaa4217896a18620ead02b10150746781936125d50686a698eea82bf06141c18a1a82a302cc17640e3ab464b4445a40e199ee14e419940c1aa9a0daa05cc45b150902ce059870b02a2030417480e315ca057c070851901720682070ca19170247a457e40b981820ba40718ae50e1602cc0af837b0cb6038436785d501820ba40718ae502a21c2c059871b02be0c1405c81d123d2544c42c87df05aa452435584d90d062d442db86eb26d6083c1eb86d70c4229840d3942b14ca109c52e41d1a9ca293a0d0c0e301820ba4572815f02a21c2c059871b017201e40d08a1929ca2bf20d0c37b0cb6172429081b5071a293c372873f2a260b548a488010fbe136438c86ab08ea1a0c2438a61019e2a720afc0c105d2038c572815101c21c2c0598ba30bfe103403c83d10cca057c5a08afd05aa45244d084f1168e522c5a2415fa5f22e8c98495b717022e4c89c90d51002200c35e90030f0a057c0f98b9682bf033c34991d720720aba071c0e30e1602cc179838d0e290556400880320061e140f940e381820ba407085ff081a0544200818b219a1c2c5d1930901660f4403c92f90e0e200440190030f661e1436e86bd01c6033c26e91d682a30304174872501720544385815501660744a7282f282a3038406082e9081a0f445d180790bfe1c2c059930925f21c1c400880320061ecc3c286dd0d7a33ac071c0e3172e07cc5c940e386fa452460084f11809038607180c105d2038457280b90e1602cc2398151064e0c320a8c0c105d21c9407040e381820ba40708ae501721c2c05985ff03aa10341e880e302a201e2071c0c10bfe0ba438580b30baa161c459856d173e47b40b4851903ae038c10f87e1055d054601b82c7077a0e6c89c8be51002200c40290030f0a446c16140e181661c2c277815c81731c2c05980e1159603041748151157e)) (q (ReplayFast.packedGroup 6 0x1c080801d200e0bb424b8112803b4e1c00080b3020200841b98ab5003a0eec2c983988043003c01080791bee4e1c0008aa5154e219c1f18b7f0b3900869c380010b820074010807b01aa0df454240d5801e1b941f19303043e21dc28084f509d2258456b8ad90f06155c89d407b954a2a9c55586e507c64c0a010c5c10d8642a41b98ab8800f001c0c5938702da17a4090401d80022ad4a9a8ab8801f01ec2ed800f0baa007438580211106000443680d510b621f41dc8871101e1dc440390e31fb220dc2c38e3281ab008400e870b053a220a010c00f0baa104409185870a7e053c06a800f02462e8c010801f003a0004aa141238042007c00e80010246003c208817b029e56b4367801d004200042bc938d108e0e1446f417b81aa008400f801d0002048e44d837f1075035600e8021000215e4059810100f610448e0938d016202d405d881d173623e2010c00f003a1c2c010891101aa2e8c42f8859218e206206ac01d0e1602cc08088f101a70f1c01b4021803a1c2c01088ad001e02cc08091e9077e21645d180368043003c2ea801d0e1602cc080887d2aea244200ec00f0baa104400e8021012a229c43e801f120a248487e88fb02e2242c078402181a6008443a40d3801e21d45d18f0c80430e2c151401d83b2077409140178db63e6a007c00f012a035406980171242248c4534017801e035406980b30202013c091817b00f6182c30285fd0a0e142c49786951c16197c96f86850176387a007c0d501a6003c010801d002e4e7c42d888304060a76000924f10d9080e72a81dd101d03567a9812301a701ec208800f082a149400e86050bfa0354059810100f20a741dc80d3057a007c41a80b504064e0c51389110a060efc96f865f1c21080e0598101016a007c30585fd125e0ab448883bf0d2a080a156c0b30c16007415642bd8166003c00e80d30c16220c000886d101e0af491087bf21921dc443882ad8dda0ab215ec411082a136427b8a2710f50a7638580d5857a24842e882c301aa21d443c838b134a20da06ac2bd12420b0c03d84c5053a174443e800f0042025448f890501aa05dc16082a2858701ec284817a858305640db8095001e005c48a808d0fce01dc48c8d75175e1a4c8a240d5812a01ec262829d0822003c00e858b105a2ea406a891923fe245215ec00f0042007400b801f273e170400f8875223a21c41c0886904120de443642ad84c60aae1fa8cfe8547214404a8836853b203c04a882484ff09fc2464281918a0aac080424f81660b3c080423f853a4072115c2ad0402040210fc5792515060e1168f468203087c08082cd0305087e080823f012a1fdc00f8001043e2c041b98afe843f248c11f4101859a04041158ba5043e0dfc514422b843e08fc115801f224e0dfc4fb422b847e087c00f91250f7e43240808a1d27862c0210fc2cd020208fc04a87f7227e2e940f9cba3009d04061668101047e02543fb800103e64c3c58441f3847e02543fb800103e628a412791e9175507ce0c78101047e093c04a87f700022eac0db88d911b62e9c10f85210b924c3458486e5279a544c3e880ef01ca20043c887a71782267c38c822b0bd211d45dd81f3177e175c28391db09a203dc18488d68203093c11f80950fee00045d588d911b60a0458483f7057a040411f80950fee000415142bd91b20014151d0f714510a0606f87d0849f08fc04a87f700020b3404a87f70de22c24a728751145108fe11f824f000244fc54a424fa98e08fe1668aa2845711241b841e19fce078210fc0790fee025455041818302064210ec28704e23da436d8f6e84371a140f8cc2b012a2b8a0f4c09515bd07562ea86cb085610a431c41d38baa50ba0e5c8e7012a219a0dcca8913422a320c2cbd501da2f620afc8c7012a21720adc1fd249901ae060806b02b6490c0a8415b8a46161c0c7815f018303040ad82f100d503060ad86d70c06047c0c78587174606e40c291ed018247d20dcc15b0b0e1b5caae4185938a47d20adc18f00d6161c291877f0dae180c5d185d503ae056c059800123da22cc0958131030a0dac4e2836c830b1a743278c87030a3404624415b8baa161c08f815b0b8e53220bac3c707760f04560415b82d205d42e3811f0bee06e45d185d503ae1b5c3038605031e161c291842f2b2e1bcc99a815b0ad60ab422180ca8373175437c8693085e565a0bac2eb00d5054e063847d15390536579809514d101ae36b86030c02047c0c785871746148c0a6866d00d60db41b5817522d6190c2b58153088606e41d281ca8373181c30285870baa148c78086190992565c29f86f702d244420bac6d7031e148c2c3806b06d60db4684818518e233c466283a5211901ae36b864f00d633240c2414d81664cd408f85230b0e063c36b856b088605d430386050c0206e415782a90142008c0a692fe83a3025401b8b61077a2dda0dccba30baa075a0d2cf971f261a847cc41919f921a947e741818d4e3f2a0bac6930166047c0c785870baa148c0ba829d0df2565c0af944082eb1be434980b3031e161c2ea85232252565c10f815fa66a45aa0adc5870a46063c3bf91d10dae181c302916b0ad616f4a6484430156281a08fc5d5031e4eea078c01f006d03761f88a72817302e4146828b1ba502e66df82911d09022e6ed82471be9000604580e107ee) (ReplayFast.packedGroup 6 0xd044a7874a8023004403f8029016607340458752807f09146d5401180fe003c01080290362472420580b3259a0054008803f03b6235c177818906d244d411186650cb6060a01fc029002206c401f80b3259a040406d8cf90142161c8f6822301c2060c4ed8185126901fe042865b00fd0216042808b8cca490ca07906d004202cc58280290202102c0d88fd501160804130826303862dbc1d7408b81662c1437c8cf700390216a07802101662c140c28295027d01fe014802100fe00a40598101010a09cc14682451b6245946d2408581660734741407f816604040e68c4f1ab6022c13c828b1e16365467d893304723bea014c021026204dc044808500fe030432d802881c3091c11d8ef6805318bc01481ce8183022433240298c5e02cc080808b005202cc08093492696175c060810723b640fc2d580e104e9022e7088de318f631f4139822d011624cc6f541cf81662b8437e9091269633b40c180e11bc608b46f5418383063c92070c0b3020209e41458f0b19f6198a03fc70b0166040401081310172003c01080b326a618d48159389177204c40e7840b010a07e4858812b011201fc09b81d518ee41840598c77243201e4815810116de0b6464083a101c239ba0eac0b3020237cc092929b1fdd049638d81f30249073e09887fa839708dc1e38242830b42449d88665087612ac253936281573e547c182911c01008601080b3039a17a410a862b0c62073a010c40d01660404010801b0afe028413185f90c021984492822507e60612010c6fd0df21bd420680b3015600742f4834b01d6275c007840d01660404780878f226a1994492835b26920082055c00f0df21034059810106360c946d680ab22ee2714780907703b60bba0e0c33d1e2106160598217020105ee2b3855b22c5034e18d80d282932cdc04a8a76827f02ccaaa8100824732dc198832d1e65048638f8c2509ca30ba089c2451b4903fe690911919510396787828b1bf102e605c832281c33b241488dce81ab4d040708ca0818b276406284e909da2752062c9d913a2140461f40398072535a05ad4d31dc9005600a80b511ce07f40ff8873018a229407883bd120606fc68140c5802a02d443981dd121e208a05ac0150702072a00dc2a90c32040200ac01b002a02ae20580b3020207f40fc861903f207fc05a401b83fa07fc1d580150166040400d80ab078e21ba055c1fd0c1a181c34c8f6d0c1a07ec30386991f5e0aec7a4401b802a02cc08081fd03f207fc1dd801b01563c6c13b8f61016b1be419240ab803600540598101077607f40ff83ab03f20e7465b401b802a02cc08083bb03fa07e40ff8f5f063e3c1200ac0b302020054950860d03fa181c34c825507ce3dda00ac015003a21041e8870b11de4ee41bf888f07ee237200ac0150156238c1fa92a0802b02cc08088170036005444780ff01ca02d40fe92a104aa0f9471a40b5902e223c0728015003603fc059810103fa02d441488e2816b18340fd860703fe0fcc34c88cf11b902ae059810104aa205c059810103fa219c6c783bf016a37c203dc5a7251101c600781fd00e101a60ee8b0e8043088c68c874b00ca345c30c84a7027d00760598101003a01a405580210dda004c0008011044601ea055c089271208dc33292ea80f706c405981010002073430c8cc51e021e8437e86f9007e274c63084ab0f6e565c0274069801e0084376801d0026000420594bd0762070c0e0912f00f600440d886ef009d004600a807f002206c2010c01d0026000405980ab0a46161c1b180c5004201a492d933119a500860598101000203545528aa70f6e0f7c12a802081ab0b240598101003e03546b483bf12ae2b6a06ac0b3020239cc74582731d1d03160558587003a004c2ea80b302020d8c78087a5198a1864291800100d21e843db801f0dea0524a4940ab803a004c00080b30202013c5528aa704aa2a0405584db0d364d6c3a5865b25d102ae02780b302022a9c12a80010f6e2a940038a6d07d60084111934909d500862058f3e803b004c00080b3020248643d78749003a2dbc010808900fe021409881370256031412f92c30f9202ac0a984d318d630cc308828f009e1eda062c00f01662dbc000921903fa418403d804f0c2219941884021801e004c00081fd004201ec027916f1a8606c203dd53d15490086059810100422dbc3d79219014202ac635861103be06c2010c0b3243240fc3e480ab0dda06c40ef858726ee184200ec0b30202004c00087490f5e103400e80890cca08dc4928f0316c6426c09984fb1f9100760d8801d004240fc8b2904a8043003c90c81fd0afe33c49b080a1007e0e9c13190952a6e18048d4401d8bf2098c0ef80a10baa161c31681d50189004e009802117ba00745f2924309f9008604a8ab2803b003c01085d70026111c47780b302022acc01b83bf17a61bb400e8be90a0e11e407b807b11ae033419d407b973601ec023913c803b139400e407b801e1bb42eb86710a0e10b45cd402180262f9c55984f10026007604a8bdd0166040432c8037077e2f4c9c382311631004e2e8870b0b164c8c2f7866709b214340c2809515562abc9028aac8023003c0088012800f001c00e953d06e6007600e800f0b1a0004435899917e6256c54183d10a024522003c18b000e44d400e4007a70e02cc0c583cf0002)))) (q (q (q (ReplayFast.packedGroup 6 0x6060d281810d460642188c5d704c2085403d93c084330864416426984d22dba080c5910201074e0e9810086171884080400f801e0402068c0d102010c26592810085fb406408041db83b6040217acb950201027e04f8100816702cc08042ef84d245320e7c1cf02010bb6134866285d709a49ae42e984d21d220ccc19902010b7661e81008327064c08042cd9c4604020c2c18502010b2e6218100858f09a481f42c584d22db2161c26929250b06134883c857b09a468b42bb84d22b8215bc26918c10abe13492c8832b09a40ca42ada916040200cc26900310aae13493608553421c08042a784d25482152c269237d0a8e1349352854309a47f5429f84d21ef214ed1d702010a6e1348b0485335504080429784d24862149c26920ed03de07b81008197032c080428f84d24ec2141c26926a909de134935e84eb09a4812426584d24e22131c26924d50986134902a84bf09a4808404f809e040212ec68b0201096e152810084af0a84080420d841a040212ac2990201091e14f810084870a6c08042418526040211bc297020108c612e810081930324080421584d20852112c26905d9036e13480da84470abc08042218d220402107c20f0201087e1538100842f096c080421399ca0402101c693020107de0cb916a819f033c08041a199860684136826b19e5068668e827319dd02ae2e886fe801702cc080800b24d618d496986cf20364d4c9ae831b0df206841018213061a02cc08082132056100c56d8f7d1cb63dfc6d38355033e02ac3c3878b03ee1dbc7a1838f20821b9a055cf852a5204745f780aa842702cc080828505223ae2101c00b0df202cc31a935d03423724059810103ff37141438dd28343002c37c80b30c6a4d749a992d30d9e406c93581010816370c0d8903506ca084c0d08dcb1b8e35ac6db8dc1033e0d5410141a183fe0682109c1b11afe39147478359033e080e11c8a0a83ff06c41488e4b27b63b5c1aa81c913c9068676082911d79002e059902b001618c410a80452b5a474c080807903fe02cc005863111d1002e0fc80b30f2a002c9ae935f0bee17e42fd820308160684376817d25ea0ec20d0c0b3020209940d0420381660404005935d0bf217dc2fd820304ca09fa108c6db1f71080e0fc80b302021bb40be8201a5ea09fa005c00b050202cc8158201008a08542fc885504c6029c727929080171e5400580b32056102c100834124ee02cc0808c771b85080605981012b5a01e434f806705223bc47708e4a801702cc08092bb259a002c4838dc2801702cc108800b0012084c2fd85f925761e543768201062a0fcc9be42018dda02cc92841ff8d3e019c13c8ea51c7e14c475741df83be019c1428bb5052236e200bc01703fe09ec12b94f883ff3d7436d8f5883e71bb4155408b819a022a0efd3a7119a0a247338fb50a623f02097c12f1d9a39ec1418eb282b719ec011400f801e056a068c00f01a1076e00793d882fb003c0be40fb801e03ea0ecc00f1675075600783d4839f003c35d41cd801e1cb20e1c00f0e5d066600781988327003c2a14187801e0dba0c2c00f0441060e00788d682ff003caa9415d801e5142092c00f22f9044e00791c6820f003c9f940f7801e500a065c00f019503060078192814b003c989408b801e42c2042c00f0fe101fe00787fc80e7003c89d4055801e4112027c00f1fc1008e0078612803b003c0114007810a2a22002c0050e16001c548808b00f202cc08082cf003a013c5c9805516ea0294650926480ab003c38580050116001c5488079003a013c468835302ba01542f483d107d642c457e4055972602cc08082cf24c9013e00288d10b1a02249218999226a06c425e8b7515fa053c0278b992792142c299404f836a0fac0bf85c901de46ac91784d5172e151c3a3915302f5007600280070e162344548808b0166040426c801d0b1a02249218999226a2ecc0d8938f097a11ac5ba8afd0ac618a401c93a320564b0471783eb02a609043319079081600fe7988f7704e63eba00ec4d9000a1c2c5c9805509ca2e6423c80f7001e175c002870b11a202cc080807f01a600742f4830711ae476a003c08b00f200140278007000215bc2e08a6915060fbc01f92610b1a14d201fc08b009e001c0028a6900022a0c1f7885d030e01e42e0856f0a4204243fc880324c2154401f84e909f610d42eb8a8d151201cc7178e28811702cc3368ba3003a022c0608001063a33dc9b88332818302cc0698100811700143858a9100022a0c5d18373003902168c88a8a80ff02cc080804f2aea2e02039c4d909d2329202acb9309e22e5a01fc07308b100a61368f78802f005c7ca40219b1a08e47794011851a09141168da0800b00a401080b30022339c2f482b70362059c0028665283601542c69135282615842b3807f26ce1d640598101010a091411c8dd9052209e477e803f1de502160598101010a0a2c14882791b2e00fc6c640859ada08b46b7407f801e04d446b93a2807f24b49d840058cb600442f48029004202cc08080051c1208542fc8631007e08e46d88dab052209ec6b882951b4900fe7a38f51052209ec6f582951e810016010840b005200440d891c90166040403f803f000a1d2464f8f3904e6044a002c029002202cc01091c90362102c03f8d9303f600144d48751024900fe01f8f2480ff) (ReplayFast.packedGroup 6 0x5ec291803482f703fc026812d98ca14c463c40af8b6a16c42948081025a02bc00e40c38a4e148c06186350da5030e061803b27d63162091ccbb191207246a540c3818602cc2a9855d08de18ac29385230da64dd49d7852302f605f41b0839917b5030e2a9855d08de18ac9ba81230186009c29385230ac200c466190090da64bec0ef817b006a26341e08ab082fb0cc41978cba82f7148c381936900f105462da85b30a4e14a41d883b307f20c52091c5230a525334061855d0aa6048c237829b0297090412b8cc3027f111c04ccc6719be33546668ca3013207241ca412384ca15742a9953908d204dc06ac0b305e1030e92e942518b1010e15a8c98804f009c09185110b62168c02184b7001618c40188cc30cea0b12021c123094e009c28880c28017002c9b24031806231d41368c6e806309e41378d1c804f16c42d18027040612da013c1f90a52076ca0982551986096c05981230a1e144424284470a4614a4a56803119be33546518c4d0c3a009c20d878d0fb20652018ccd503f2148c294803b0b2a05dc66d8ca30c2e010c01887ef048e4dcc6618cc7056a3232018ccd5090a16c42d184b718ce090c6668cc3039200c2021c04301a9048e2d8855d0b46154c25784b108d611a4141825a80f301e443f8a5681cb0d8451740e183920cbc1b340d598ce33341429365198d010e02187ef0186330c3188ccd04da4f74663404381aa010c1bc8ccc81ab0a34061c7ef29a6337a021d165198500fe27a850112c50016059803f25f60014145402180421d3201fc0050022002c10f402181ca09e41398de6800b474c8b280b3258e00141608011198a068437e86f50df200fc15b8b9100860082045ccc304da348a010c21f016601e4a56802119a239fa01fc6fd0dea0b0a010c21f016601e421993a711ea09ac328401182a21c2c002800b081602cc1ce8131026a049c00881fd052e09a431982ab052a459416c92870bf21804304940f007e022c2eb80c302fa00847df80e105d2035470c86d306020d2206acb510a761f940c881cb1f91022e15e80b2807f503c30080b3044e0384010c0d51db100460a8839d02621c2c00580b3002204fc091803f01aa008415d82bd044e09ea010c15102460044385840b007e0354005839d026204d4093808b027e1bd41d883ab029603ac059802103061a740bd837b0ea505ee1ce84ab02a2049c098934d0cca05ec9d2403f82a20e74059840b0016001438581310022022c09a8127027e1bd437e8123076216d42d781eb00421a7401f41eb851e0adc6c98dad06a21eea091c1510816002c385839d02620044045813f0dfa1bd400280b303d6048c0f6839b051e364c3dd8ce706a2353c15b41ed83d6102c0058151073a04d4093813f00421a7476c41eb801605441ce8131002204fc059956b0cb60da49a6827a8117002c05986f92aa900460a8839d024e04c4205800b016607cc9878e2b01161be4008408b82a20e74093840b03d616e40f6856725c616ec2d4930f03e604d4385800b016603ac37f835b01160a4c9738313071d0e76059800b0517038c059800b01721bf463482ed18ce32f41458ccc8727339c308436986d23b2a010c47907250046010801119650e4e26894e90c92411a1c7c38f07262f4c2748bd0851b337c65e828d1999015618280548737393c152402b889a549c015872087333354651853119d10d8e1488eea84f71d641b1824504f506460c883c70732139427d8be887332f942748be0871f3a9c76482731d010d967408ee5051a3b2213dce73047235da010c3650e9d00463ac8011071e008411c827b1df90e3e6c6827b1b2d0dee75682731d0d03160628cd886f309cc65e4371a58e174c256836f8dea028a1b6c631008a08521b4d59f1d52374413991d31d050d9e1b08aa886cb0d9413d82731e5d0d96783828d1ee90d8e6bd82731aed0d8604a838915010d7e18d872681bb0f6c06e435b863618521acd2ff00350c86190852a83f700140ee406583f601920adc1fd02b50d5640480b2843f3c0410f40eb81d600520ccc52303310a662548298839f08840e740198a52006214fc0eb053d088e2bf8222869b308404a8ad884e3330c0f0c1e104da09ec69341e19a3a09c46a0406188f2173c030410f87e20784383405b80b601c2086c10d021e36d408d8e26821f0454087434583ba277219ec18b1339038670480e104a20044704823b1b150bce19e82f3050a0d7a19ec2f31d660a2c73b42fb9c3a0a1c6ff42f9803e2a1a12cc75f0ece0be417d80030be60962032c09d00ca007219dcc45188e16f20adc63f02b505d60ba831d077e0edc554433797fe007c55b4335938e007c4af408d9d92373c1458e8080c301845ab808c80c3016c03043338b0e565c3ff90ee8123111c04841f78bba07da194c3e7136d043675a8dcf021a38b2193c4f509f2271a191c4f509d207a41914325864a30bc27689c6864b140427489c28243048404a8190864713d42748c26863f05a400e431d954e02545e54309879a02541e541958c3a41c207ac00b01ea012401d870d034a552c1f0419183222b9c2728adc832313ec2748ad881eb175c07a86670e1903d60c8870d034a03d4318821481eb069428985d70bde156c0fc84b3095e01ec05585b9032a098c1a181e7211603d40c141a584060c220c8d4ef2071)) (q (ReplayFast.packedGroup 6 0x268c242902309b22f6428b842500ae053c7238b0f00ca1f7c8878b6080cb43244c7873f01be25f418e405788ee0d9c05b85cb090a13642c185cd21fa105c45c849b03521e5c25f8b0e80a717340eb404d80820c42019c2f9171500c609a92c6804f19ec337801a804b1efc5334001804a24ec49c8095128e1c2c4a880012965009649c8095003e251c3858950800b1b3c62d4003800a00c401280030a464c648e6863703f2149c2af85610166009c10186d320360d1c804938b0d0219141b582348063001400180490a4647340fc85b10a5215742af85610aa600c423880250166080c54e81db0192020c62b81d9046900c600285230006473422f84a50ac200c41a39009199a313466d8c67194609449da4031800614a48318003054202cc29191cd094a328c66680e118cd009e12a8243056500961308002800b000c1308523239a16cc1094003800a030c00183470b66168c37f8243198600941a0831b004e347468d839706121dcc12c83531a0e327c69540278b6616d40618003068200141a385a30dfe090c1d98cc304b607e401280b3008a009c0268031049a092c1198c511a1a31b46858d0f1a26119420380328063157c2b0836b198602cc2d885a300a61894018823508ca02248f794710e760c9466b4053816615742a9846f08d202bc39d898901ce2a1c05b8cdb0db63222026c5b30b6a030c0018341000a0d1c2d186ff04860ecc66181f90a4e013c05986450c96336c666955f009900ce68883970922303a018cd47016634d42d985b504a60ecc1cb8031012a101c6838ab480632ddc5f68d0706ae092c62840258186001400183470b66168c12b86fe800b030c0018341068e15742a98005005a11bc3178024805b18ac14f40258186000c1a38c58800b0014001836d004a31d463f828718dd0096012841f1a39009614282911a4d0016013855d0aa60014012827101ae02fc099827708dd0096013855d0aa64774237846902664b1a002c36d0007000c31a802505d633340128005004e00b463780310522330c97d8d26805b333401280030c6a009c63382910322337a012c005004a3474123814a804b030c05980030ac20094804800506860c6c2da85b3005a02049ef8cc3076632a468d8c5324160e5c5228a0d012a0dd40328320805b15840129009000a009c0168241048632a46908d2718de482c24a81c913d900b62da80c3000615840129009000a0d0c2d98cc3076600b412b813e805b32a468d8c6f24160e5c0e489e6804b0014061800306860c6c2da85b3004a18bc6548d211a3a346c019802d0486096c66183b318de0e5c0e4806c805b000c00280250c5e18d401382a51a5500960018635054600140618003068618d418d8027088e02cc0128053198609040408ca91a42346c6938c6f039200b424a811d15162b3c3c583870e720582029c4470186000c31a8005004a0d0c18d81f90b6a16cc28f81f504a60ecc09f93df26e632a46908d1b1a4e32540a18033081e0e5c30e809b2a8e1d843b487890e260bfc20e841b00ae014c35a852f0a5a12242cf81c700db02cc5608a85070e0dd40b0806584b21cda021c61d092a09f408e40259a3a091c9468099198500160618003068607e42da85b30a520b24032806d19860ecc002937323a60784012807508ca010c0618cc3059207840598343004e02741cb8d2f1a66325c698848f022a101c4e0409d8186330c16481e1016616cc2da83430766101c5bb82d3136d01d616491d303c207e49b9804303f24dcc03a82b5193901d603a82b5192d01d60598397009b101c1268b76800b16cc2da80c300060d0c03683b31986019402682c9004e148c2af856118e61c3c6328281072e101c0028c1315822ddc0ac817d049a29141b58c7b01064d0a036c065018601340018635010201b463f82a3048501b6293855d0aa601b4234815b190901b623286a318f50196061804d0592009c2da85b30b6215842d1900900ca02043878c650676092c203819f25f631fc14380b3141d019600185530aba11bc032938b1a8d01962d985b50186000c1a183b319861584804804d0b62168c0328c7318ca0cec1cb824b033e2832032c0c3198609b410680b300060d0c2b0900903f214a42af806d013a01940e6823480db030c00185530aba11bc2358343198609b40368cc304da02cc2d985b5076632346268ccb02220e5c55d406d83f214a42ae8561019604a4820806c800701d400180270aba154c8ee824708de04c496340758006020403a91d304e102fe0fc85290aba154c235846905060092040c02725e901d62d985a304b61bfa012c0810195000e061844703f215742a9812308de03fc0968677000631643128c84800705ec387831b0a4601340128ca91a4241ac0e4878b0ef62b4c0c187390e562b240b18165076e000c05f8075151d05ee644804d1a5904b62a9855d024611bc0138c59051e095a07fc5530aba048c237862b0186009c0e5812d004e030c2a9855d024611bc315817b01fe065438141cb82f603fc3818c89032b31640c8cfa304ae09e4661417b859205ea091c0c318b218bc091819101fe05ee0bd804d19110646291948915a5060e1c8852315a60c6c6378d2d19523484835802d0f0e1e2c3b387390656059468d830106ed05f6026824d046631ec1148c6c8247030c62c862f0246) (ReplayFast.packedGroup 6 0x2fe0ac808080eb045403a80d30336024c05f8095131218f417882db1af902be5d48115017e025403a8989170e13b40578b850a1e045417882db0d3a3e4a057c485015d034e08a80bf012a283c06990a3022a035c2c580bf012a01d44c48b8505e20b6c0578a03252610e457992ad0679035e284850f015f045405f8095170e01d4057898905e20b6c34e80e91c0a486c71b40d3822a02fc04a8a0f0b1655e408a80bf012a283c08a80bf012a01d44c48b8309fe162c0698b850a0a03b45c340d3822a121405f809500ea177c2f580d30e862e8c5b0803703a203541e386ed059a074c37c833281a7045405f80950cca517c5c1858b1712480435e891316d6034c7f7818b02aa1dc2069c419090a515c76f4075822a02fc04a85d100ea2e140698a0f0b16199c2f78b830a1a48145c340d3822a02fc04a80d329ca2bca069c115017e025403a8b850ba213143338b871706517c2c084df13e101d608a85d1017e025428980d315e613143338b8717061994a2f807481a7045405f80952646539450740cd822a08d205fc115017e2a2c54380cd13be4c8c168858b214620b40be40bf822a2a1c5c6811501ae034c4aa84f9150e0b4424280bf080a0e041b08ba309861c1c8a38a8d100a194c398883e81af04540698955150e430454440d38ba203344ef858b0cce51c4544850d240a2a32066c11507162a1a05fc11508122a1a034c11500d102f608a8acf003e07c2059c11529ba13d427d816080a30454090402b80a200aa000c11503f207f4000409d9c42381c143811e80fb0a14186406d80da027403e8e0e813b0a4417d406d9d9a3e441428e1c80330454000c70d01c6064c25084a70dea1be400080b30bae17bc2aa801902f602f2034cc25003e2b3200ccce7028e00641a7400180d2000408a80b30042177c99180d3017d01a600081150166175c03486f90dea065404e806d0382338419c80d6813b052c10f4069832a006a010c1150e19000608a870d022a02cc2ef800106c20d9c01b8175013a01a406684790041033699180cd161e05449c140cd86ce53940724069802a033409380c7025a01a204ec0b3022a00042ef8367006e05d41b0932301ca087c00d81a109424e0c0ce40018166176408a85d7032a087c00d81a1094e12ac37a80a307a60d841778001013a51142284195844a02ca0c9d5550165038e07180b283230e241c689e883172ddc04a8a8483072fdc4d08bfa82fb06e404a8b8313422e1a015c23d005505ee8119471295902ce10180b30456033c178801a82df0d9c1b0801f17b905a6231866482cb025456e416384ee09520b0c09515ad047e08f8fc082b7025455e414b998a068415741439356390206ac22501a904fe04a94ce80230044aa5412d824a4e02094c6030bf601fc109412386c2004a010c69d0041047e7c482891c2d00a636286cb0045005e00b811f043a00a4108411fa9f20a1c1368f7a823b01041b841158022093c1ce811501420d5433d8eba822b0e7400880b304fe045465591d31cf5045600880b304fe0e748e98cb88223044408a828504f23a7208ad59b1d650446acc8dc481ff319c66382851999039e0738ecd1d720a146e940e781ce0a440ff40e79d660a246e440e1a39a428c81c40d7867e396a030c06109fe01dc6c140cb82de0c7a061cb3d09ea052205fc381070a27a2057c445131102765ec84ed1345026e1f38a4481332e2c04a8a90810302dc2e587e724b210643cd407589ca3b8a036c2e105be003a035c2e305ca003a032cacf09be2b4202bc4ed09fe3082007c70d000301d44af800f135e000491b8974801f003c4af858b0ba251c426c80651382172c0008975036a208c02b89a323da42bc037814f02ce05b43c989bf1752020c4e18989003a152c32d89b722620c0435e810106960db47f7405787062622007c58b0ba251c426c80650bb2177c4af8823105653c44d1803701a60ef44db86ed03a61b2402b8ff9023e01ac027800f1fde4f5c11540658b1620b485186c680af53c4a2d4001866a000403283290ba2015ca38400180ca00044db4065813a0cd42e88081175a51c41e8805789b245244c440018002257c036839100ca20ac02b8801065244e2032c6cf00c902061bf800080cb17544af85dd066a01949bc90ed082e27040408683013201b455d81bf0dda184423a809b013b0f0c4d7409b8b96160c3fc88010f32126426c85ee8133257c19a8065084a41f40b8800101322aec0c38b14813341f40b8800102d6020487689c10b96208c9bc80470b06148c0db854b06fe270c4d780fb0a120c140fb8ff30dea0e6c0c94081a1da27042e5882320fa4de402385d51fde1bfc4db85b7036e01b42a5816b138603ec7f84065866a41f42ea895f00ca3fbc4db806d02e201d6000838d131101b64d183bd01e1019683e9379008e148c904849f04064e0c58b4057a00642b437281b7091642f4abf92250aea27041df80b10d7a105c14e4053860a013a009c0530026428c02b8bd68027014c5ec8bd5086e13942e685df002650d44d1857d0d520fec3d985990dca1b748bf94370639014ea188583105a014c587836717ae280c4d14053a86200541b385830b9a148c2ec85df03164e4c41693bb240e53247e8816901f600744be9517088216e42b584d70c8e00dc0ba80530551015e1b385df0026))) (q (q (ReplayFast.packedGroup 6 0x104253811d0006022c27f80328083002400782e1005a0044784402d8fde00260088009005a09fa015c02b279207fa016c009013a0104008802c8083002404e8011018e04bc02680f500f204f413181b1008208a40a140798012004413f404d80120044097809d02660132004c09d00f2002405a80188083083404a81f28013002404e801101b601046584009813a004400480c7034202d68e9809c8167027403c809d23a60044658409d8022039c008800b19ce044407f82ec80fb0044179407981420b1a036c1e903a1019e0708020807f13b427c8147012a0742005c5d700161744015803f0bae002c2e885a503fe368c061403f8dfa175c963822501cd00c600781c309f2025401f81f0805700cc05984f103e1002e01580b10dfa02e437d802b0062019c005823d05221bf403e85d10baa175c03686530c560a6c10a80450d621fa487180f327b601e40ca9221017627ca036c6fd00560d8c11e400b826e002a033c02b0162085a018c6fd005602c4008806c80571bf42eb802b016a1bf42eb803104fe00c4016d2f5025d00ae04e82c9005617442ea85d7005a2b4c0b0817524421a14951402d805a17442ea85d703ee1a143f585d50bae16fc2b782510dfa1bec0a78067239a02e204ec02b0ba217542eb86fd04461bec8e6809d04020b3c70181f70d0a02f40a481610fd614c4a9f4251803e48848e08ffd0f8205242cd8799093908066fe8e1b050e3832015c5d700564b1c10082178dfa039a100c02b044904d623682168057175c0158201026a1bf405ac36525ea02d2100c02b0dfa04bc2eb8200805717542eb802b0fd61a14016c6fd1ba500ae2ea85d700561bf437d80b91b86473403392e104ea3752015c19b05be02542ea85d71b92373c6e286fd0df60f0409b80b91b86374c1078d6b239a40d434280671b9a37041a0802b005a374208fc11f06020532127c4cb001d0936284803284871634019414789f213b456f40d794de02540a340c381ae030a11ec011047907fe0ff81f109be06760ce809515cd08fe8b28018846b01fc11a423d859e3aca11ac5d70dfd04f62eb825f0dfd043609e810d001d04e609c8e25001d08c607b80cc834308fc06d86fd198a06841b74229a7b60a1c43240658382139403284e90066428c0ba40518066001c32e80511dc5038681180e0843b08e40034217889a00ca0adc4390065003e0ad800e840f532c36e41c78b1200ca0e1c207038e14040e141078462085c08341a7834e025453c417182e251520cac9ed012a0652098c01b026208aa0c1c39106b10566a269131083206540ac8160822b04540c14191822a064209fc115027d05be08a816e818704540614123822a048a10dc115295d01ae08a806a80cb0454032409b822a026a007c115001d004e08a8012843304541f44211822a0cda107c11506cd083608a8344829304540a44207822a0c9a0ffc115064507f608a831c83e304540f840dd822a03720fbc115043507d608a8bf082af04540ab41f3822a26ca0f6c115139907ae08a87b083c3045415f4105822a04120efc1151fd9077608a891a83b3045445241d1822a309a0e5c11517ad072608a8bf8838f045461541c3822a27020e0c11515a106e608a8c2c836b04545ec41a9822a29520d3c1151671067e08a8bfa833b04546174195822a294a0c9c1151471062e08a8ac082fb04545f6417b822a303a0bac11515a9059608a8ab682c30454567415f822a27a20aac11517b9054608a8a2e829b04541fe414b822a29ca0a3c115163904b608a8b28824f04545874121822a27fa08fc11507fd02fe27980be821f051ca5640f1924e001a077c115158e025460840618a0a0184019404ba14600ca01cc0390095039621c85090b123fc47f9909d0b6211fc34c86470c7e070c5ae8039040d038e23c91ef0065035e08a81dc81a7045433282f11f1d02be1c68006811f0df4003407589c6147404787df0b1e1e7c93a4033806601a61c4800680af177c0104033822a01a402b89bf01a6131401980af00ea29449918c1f159a4db40d380df12fa3032069c11514fe015c0ee89be815f04541f383ed01c501d608a80d280af045456680af166a015c5ea80f1077a30341b980d680af045403a803301d2015c57587df28be19ca03ac11501ca02bc59a806900ea1bb40df821880eb045403a8069159a3034aba8203035a2ba42fc820f0192099c0c940e581ca04545668c1f139201d4611810900d21744a388a5102b215046038e4881cb04540578b3501ca30341048bf706fa2e0a072c11509b20f9c8a48b8281c7303406bc3c317ed01d608a807514a2034e1c68b8280eb045406980af166a2b345d183c317aa01d407840d3822a01a42e68523015e2cd42ec8acd17ee034c5d18f4d20462f5406f84d905ee1fe460688050dda06fc5d6911b0c22131c23a84c10065034e08a8bf706fe2942057c115121e2b3203ac3bd181901a608a8075159a01a44918a7e813303bc0874075822a05946124033822a0d32003c075022a02640198095015e053400386af12a9001e08a80af029a01d401980950132057c67e859713be1efc5db8a67214a001c54740af80661cec0198095171a00cc04a80af07862a12057c1150066025403a80992b0a0e042e08a8f17460d82019c11500ea00cc579809912462a1a03ac0af00e9) (ReplayFast.packedGroup 6 0x1404a801f037200842e78015002e1af4011850f28e206a4016922480471af401e8005012a007c0dc8015002e00cc2b88023005b1e9c86480298e7e082407740238b920014010803d012a489429b80590351007e01e80050042005400b8d9f030e03bca4a800f0d9e43b41f3800d910200ca002c0150042005c002800d0d9e52fc0b9816b032e03ac07d81e6801b008400684c5001e0b6c8518505098a003c01984ff0cb2034a006c01700420054002800d006a1314007809505b608245d480230065003626281970b160c0c857920723da079c416816d24f603f407d807103f203ac37c822a800b0084262800f002a005c0df802d006600142c590af174e47b4416814f00de025401a879309ce05ea002c021005a16ec00a8005003e00e40108029000a043c0dd8177008a003426281bf037a005400b93e9043e08940294039807200842da8017032e17b43bf4039805206ec0028177008a043c0df81bd0b7216d400b81970072180421f877f04ce1344267822b03ca245c25c4039805206ec0028177001a008401685bb002a005c0018305009e007e00f8034800b008401685bb002a160c416800303a60012014c021005200b62d49392805300cc01084c5001e0b6c0df85bb002a025400194bf006a007c101802391020f9c04d8d5d02f5007e2e480330cb2025405586bd0d9a06b40ac401580420144262800f05b600b400a907d0d7a2ea4019930b0fc6324a00ac017032e0084028802d202a160c29185d1003e00542ee8029087214249e8842500721b54011807f27224fba014c017032e0084028802d202a160c291801f098a003c2e88003002a177404a80331b0246bc32c804726f200a423f86eb04ba16f45d881bf272245c495282a9110236cc03b809a808f189c2518003002a34a4023939100be02ac187804e80bf148c2e880150dda1bd403f80d928de18dc728822a805b008400f8051098a003c2e88003006a05e40ab805f006613fc32c802d0a0a11e410184af05ce39b2016c03309fe00d40ab80810059017e262800f002a162421c850921460394956802d016e13e46de4051812a00f40da801f070a06a201bc3c3002d007e00f803d002e0f0c028813f006d01460108015098a003c5d4803302fe0f44440403d807a0082026c0330a2a003a01ec03d09be174423b804d0066199c127404d886e19642be86a9236a45fc3d986df040d00f625d869d009a00f408480e9020638c201ec00f007a144c99184bb0d3a173c00b80030406069400080cf02a60c2c3d585b108f6001c32d805f08460304028405f8066199402ac4e51f9101460018213000217642c4842122d600d4847811302ae05e4738404d807a173c00b804d001e0f0c28980f50032000c101867f0615013601e86e9009500f601e8099029100f604a85d1002e00f4104817b07ce02bc0ca947109b201068a48006807b177c00b8095006e072c1de83c302f500b604a81ed0329005e0478017005900962cb8024802f005c2e88667002e428c0078017012a07242658ba9033d00b604a81f50422248c06b4017805a035c00b802d01ae0fc401980319102003a016c033012a0844016800f05b613fc018803d0cb2451c1e883e7175a05f201ec00f006602540c98061192607243f480b70e662dca018c2db022900b604a8211098a045416a80068057143c0194017812a04240824011800601fc02786fe801700ac0048017001640ec37c80211f8e4bda005c1f90c6e0124960801700160024008802d0dfe01fc32680f0805b07e400182308023002402491cd207618dc960800b002e537c01686f519ce0044001858503f241cc0e78341253d00468e680490c6e4b04a6f81f92076115483281450062018c008801c8063000c12d8017001204e2016c1f90b0a1bfc03f907300421454003806b07b9005e0018257239a40ec2c280490c6e4b040fc80090f721bfc03f8017005711740334017a0e6008428a80d4802302940548392801747345d180490c6e4b040eb4009807a00240058637239a4b045d181d68017002401e800b22f21be40018010801700240058ba3057200842e894708017002c90795a508be408c010400b801200f4001800b0023022404f808901a9002e008800b002a002497e918f0baa44a42c385ef0346032c042805f000e0c5c8e54011801200f422f82b9085e17542fd8fef06be083c1b0812302de07f40aa90f5024d002e00492fd001604c404480a7015a463c81182d900a1002e001803d01aa027a004c1df0016002401e8003002210bc8c781d30dda00f421785f905ae024c13381308023002401e80110baa4b04366831906950046230845f0bde0082005d20f2b4a161400586cf11ee339c22b845f0a4600f400182212582097400492fd1fa603341ae80552b5e0044333802a802317bc018400bab4a115c22f803d00060884960920f0df207ac2c290ef0016005400180f703aa097437a8ce70231002e00a800301ee002c83289cb0181002e2ec85ab0b5a16bc2ed80c480134c940334003802202cc073800b0142000c00482ee8017339c00180b30022006c14182710012002c00b86f301460bba001c02d00060024020823f258d01060018011025d00b603e8003805a00440018110805b000c00880e700060044153813880070024963823d0012003c008802d19ce)) (q (ReplayFast.packedGroup 6 0x8434e93272026071c00e801526e615aa021c065001100e601c8068807f0e44039403b975a01a201bc1bf00d100ae366802c8037008401580330a0a430400d4033806601bc0358037000e0e240318053005d00e602c81cc806700cc01c803b000e0e24003865d00c61a7402a403b97de00e60258020806711e4038400b8966002c1114029878601a200ec125009d006e3748062801700b40058017802e020c0034017802e091c00d4017802e007401c802908fa011a00ec63700922e8c01f40178bae18dc024803b0042010c03c802b002a00cc00b8007044e07e487c892703b6007412b903080f3001c31b8049007e01e403fc38900fd00a631b80490076020431b8049007607e400e818d035e00a4458803e80cb1404276819c800b0014032407f800a086a03ec005043101ce00281e080c700140e0405f800a059202ec00502bd016e002814a809f018c33e404397de012a008c5d7009e393c008403b8486161c01f402d800a001c1c1820e805300a401640318bde169403084d10ace2672007c00700ea003a016c02d0039005600a8032805f00140ba4009805e001c0048e81045a00c2017c00700123a041228d828013000c00d80091d4e091c12b8dcf1dca00bc01d8ee30c5605a476e80431b3618fc773403b805e001c11d80319d264cec773402f8036091c6e78d8300b638b4018802f1dce1a742668047001500c6842821d1d2500be7718d83026a3b72004c0310076023400482371d6a3a04007810d05fa0e446e7802f0eaa1ddc764832d080e00141e4402f805e3b241968204801300ec74080311b9e3b940048d8300b638b402e8991007600c40048d831b9e016c71687550eee017c9978ee680bf02347408ec907220cb4184405d845e092474990851dc5016e06f810b00e5002601d803104463b946e78e81005e023403a805f1c5a016c3ab87290012025a02dc03b1d02187c0188dcf005e0234764832d041500ee0018241003500d600281608063006c3198ee68013121400488fc8037001c007c00f0496003c03e82391d19003e0078035003600c40f7873d28163b9c75d86a51ddd00d616a81ef20f23aea018c00f00fa35ec6be82b11af1003e03e81ef006224c40b18139006a003c2298d88801f35ac6be800f0236360a01ac03103de01f44988163027208e47468dc1022e003c2298e98806300c403e803512523a3201ac233045a39da018c07d006a00c46608233198d00d60f78bef006900c60f78163007654e43158ce700620174040805b2816043202ec1ef0122017403f403183de54e40b1803b0062043402d8081010700140c8408182ce06240d5407f8c86366a03ec1ef208207bc32282d51cee09149a58d7c80ef001406e403d807a0024019406980d201da03cc58702e101c60018071008d01de002818a80eb042406a400f8282003a039c13b001d00de01b800e80e3033c007406f8a26003a035c507001d019e286800e80c303e4007405f8256003a02cc3a5020d014e16a807480a3011411a404f800604a2023ca9d008b000c101403f888e10c2019c471006500f623480328073117c01940378a2200ca01ac467006500c62328032805b020c0194029810e00ca00bc43d0065005621d80328027139407640058042001401e80950052004c00a81a71fd206a200ac01500520f9c007800d9752003200ac0050026025400a80af024100562868003055a00140098029072205341f381b70dca1cfcab287d12a2647a4400854d01be1f7c0ca85cb0e32513c23a803305b213c40d9942a8027001401e8013006e069a009c03f005200e40db803100262e8c00a80350aca14842e486e50e7e200440287190a7a11d426784d90a1a19cc007401380520ef40028095024e004c0164015802e063c2ec80450b16001400a4045807e00a41c88005029a0f9c6a7403f80520e44002814d07ce393c018803f0eba353201fc69d0062078c7278029007217441de858b002e063c002809507ce1dfc34c860d002200fc0099282807f078c2e8869d031e162c3bf8e4f0d32183400885d90cf242641c8814d000e005484782d50aca3dcc7c58fa501aa318c24081c4807300a400283e70722053476240318cb6001a014c029252a00c201bc1fb006100b60168031921e003a016c095006a165c0fd87a729ca45040a84029800a02540968029012a00140938383000d00a6002803d034e02540ec85d1002e00b4007803102424e4c0308033029200a405f87228063005c001830102020c14002803d034e02540ec85d1031e162c18382dd01a22e8c1658185003a0f443918d030e0e22042e485730b6a2004019877f20064e5c008834716a900b6002803d034e174404a850d015e51c409040298dda174400185d9297e1b3c9bc81d303321ffa00acc3b023e306a002c03d002e001400a83c301dd005601e8095000a005405781a8803f00cc333800e802b005401e8095000a0774010858b00e6003c00f803f0e7e201429e8023a21e001a00fc005004200f404a801f0372008c0148033006e03bc1f3873f2aea20048569003005a06a49918030805b15d420b81b72afe02c414e4029807a001404a801f037200842e78015002e143ca3881a9005220048018575082e00b407783f90602183a016d0030aea105c85685c90a4206dc372957f0e3202c42b44023807a) (q (ReplayFast.packedGroup 4 0x162c00f85ef0026019c0314001800a017400182db00010016003800b000a136427881c72af1001600280770081002e002805b19fa00ba002c007000a00bc27a857b25621efc86480098ff21cfc0148210800b0014004800d00c2002a006c3e70019002e00a85b900ce498c0184009800e001437280630012017c0cb803f0016004406f81e70b521c2400f4011889e001a004c35303360332002c0370052017c0088015000a018c00383ed237a0134004401580ce01846b38030802300a402f82db07da0006005800709f222048a386530001002e003806300fa4db2003c00700ae003c00a800b07160042005c5d128e2162c00f80670026002a000c1c7049a056c000803c802b00040f8401180020652005c00100d9001e000803480070f4401d80768003000403a80328003005c016801b0006000402282f50016032400a80110c82191400e80190c02060c2fb8007007201fa00ecc57000e073403f40178006006c022800b0192175c01682990dfe005c03d4011802a000c00d8045001603242eb800100220a6431580508023006c0198011002a00ac6cd80e30096010a008c0150002423c0084015808a175c000802d0006006c0c080150022057423d8027002e12ba00ac04500360604001800b00660b6c064802d05ea339c00086470c92) (ReplayFast.packedGroup 2 0x42000c00280008007003c0014001a09a0002002c4f1000d000e2e8801e8003001c0008003178600ba001c0070ba2000c27c80050fbe008a002c7450003001c000802f000a009402d4005800e000401784f50b86478c00440018ba20004001c00500ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29889 : (runProg 6 (evenMask 217) (s29889,get4 s29889 0) p29889).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6589 := (m.poolC false [29, 54] [40] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h28 h56 h60 h63 h64 h78 h80 h84 h87 h94 h120 h124 h126 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u63 (R u56 (R u23 Z2796 23) 56) 63)
  have u59 := (R u63 (R u60 (R u43 Z3005 43) 60) 63)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s29889 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3882,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z883,Z4929,Z883,Z883⟩,⟨(R (R Z1624 u87 87) u127 127),Z5675,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u113 Z2511 113),Z6977,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z174,(R Z4168 u78 78),Z174,Z174⟩,⟨Z1107,(R (R Z5075 u78 78) u84 84),Z1107,Z1107⟩,⟨(R u109 Z1931 109),Z6088,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2731,(R (R Z7301 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R Z349 u87 87),Z4496,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1281,Z5210,Z1281,Z1281⟩,⟨(R u56 Z2069 56),Z6336,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R (R u63 (R (R (R Z3232 u47 47) u55 55) u59 59) 63) u64 64),Z7411,(R (R u63 (R (R (R Z3232 u47 47) u55 55) u59 59) 63) u64 64),(R (R u63 (R (R (R Z3232 u47 47) u55 55) u59 59) 63) u64 64)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4784 u84 84),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u60 (R u28 Z1426 28) 60),(R Z5368 u84 84),(R u60 (R u28 Z1426 28) 60),(R u60 (R u28 Z1426 28) 60)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z6771 u16 16) u80 80),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3618,(R Z7654 u94 94),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4008,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z982,Z4956,Z982,Z982⟩,⟨Z1768,Z5754,Z1768,Z1768⟩,⟨(R u49 Z2530 49),Z7032,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4211,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1134,(R Z5096 u78 78),Z1134,Z1134⟩,⟨Z1979,(R Z6158 u55 55),Z1979,Z1979⟩,⟨(R u56 Z2852 56),(R (R (R Z7323 u16 16) u80 80) u94 94),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z378 u16 16),Z4572,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u28 Z1310 28),Z5250,(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6466,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3359,(R Z7454 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R Z587 u16 16),Z4827,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1490,Z5438,Z1490,Z1490⟩,⟨(R u109 Z2313 109),Z6802,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3683,(R Z7701 u94 94),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4070,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1001,Z4996,Z1001,Z1001⟩,⟨(R u107 Z1828 107),Z5823,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2603 113),(R (R Z7176 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z272,(R Z4270 u84 84),Z272,Z272⟩,⟨(R u23 Z1165 23),(R Z5138 u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R (R Z2020 u47 47) u55 55),(R (R Z6238 u16 16) u80 80),(R (R Z2020 u47 47) u55 55),(R (R Z2020 u47 47) u55 55)⟩,⟨(R u60 Z2960 60),(R (R Z7349 u16 16) u80 80),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R Z405 u80 80),Z4738,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1341,Z5280,Z1341,Z1341⟩,⟨Z2204,(R Z6586 u94 94),Z2204,Z2204⟩,⟨Z3454,Z7496,Z3454,Z3454⟩⟩,⟨⟨(R u109 Z663 109),Z4860,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1530,Z5489,Z1530,Z1530⟩,⟨(R u45 Z2330 45),(R (R Z6918 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3759,(R Z7792 u94 94),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4130 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1090 u87 87),Z5031,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1878,Z6014,Z1878,Z1878⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z7258 u94 94),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u23 Z303 23),Z4425,(R u23 Z303 23),(R u23 Z303 23)⟩,⟨(R u56 Z1217 56),(R Z5166 u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2053,(R (R Z6280 u16 16) u80 80),Z2053,Z2053⟩,⟨(R u63 (R u45 Z3117 45) 63),(R (R Z7379 u16 16) u80 80),(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩,⟨⟨Z480,(R Z4759 u78 78),Z480,Z480⟩,⟨Z1400,(R Z5342 u84 84),Z1400,Z1400⟩,⟨(R u107 Z2234 107),Z6674,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3521,Z7584,Z3521,Z3521⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z4906 u78 78),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1584,Z5618,Z1584,Z1584⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z6937 u94 94),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3886,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z906,(R Z4939 u84 84),Z906,Z906⟩,⟨(R (R Z1649 u16 16) u64 64),Z5688,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),(R Z6983 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z185,(R Z4191 u84 84),Z185,Z185⟩,⟨Z1111,(R (R Z5079 u78 78) u84 84),Z1111,Z1111⟩,⟨Z1949,Z6094,Z1949,Z1949⟩,⟨(R u126 Z2768 126),(R (R Z7305 u16 16) u80 80),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z353,Z4524,Z353,Z353⟩,⟨Z1290,Z5217,Z1290,Z1290⟩,⟨Z2080,Z6356,Z2080,Z2080⟩,⟨(R u63 (R (R (R Z3237 u47 47) u55 55) u59 59) 63),Z7417,(R u63 (R (R (R Z3237 u47 47) u55 55) u59 59) 63),(R u63 (R (R (R Z3237 u47 47) u55 55) u59 59) 63)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4789 u84 84),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u60 (R u28 Z1431 28) 60),(R Z5376 u84 84),(R u60 (R u28 Z1431 28) 60),(R u60 (R u28 Z1431 28) 60)⟩,⟨(R u107 Z2273 107),(R (R (R Z6776 u16 16) u55 55) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3635,(R Z7658 u94 94),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4020,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z988 u87 87),Z4961,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1774,Z5762,Z1774,Z1774⟩,⟨(R u113 Z2551 113),(R (R (R Z7059 u16 16) u80 80) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4228,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1143 u94 94),(R Z5117 u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1986,Z6186,Z1986,Z1986⟩,⟨(R (R u56 (R Z2861 u55 55) 56) u64 64),(R (R Z7327 u16 16) u80 80),(R (R u56 (R Z2861 u55 55) 56) u64 64),(R (R u56 (R Z2861 u55 55) 56) u64 64)⟩⟩,⟨⟨Z383,Z4624,Z383,Z383⟩,⟨Z1316,Z5258,Z1316,Z1316⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6480,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3378,(R (R Z7458 u55 55) u94 94),Z3378,Z3378⟩⟩,⟨⟨(R Z613 u80 80),Z4831,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1509,Z5455,Z1509,Z1509⟩,⟨(R u109 Z2317 109),Z6824,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3708,(R Z7709 u55 55),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4077,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1005,Z5004,Z1005,Z1005⟩,⟨Z1841,Z5960,Z1841,Z1841⟩,⟨(R u113 Z2613 113),(R (R Z7182 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z283,(R Z4276 u84 84),Z283,Z283⟩,⟨Z1201,(R Z5142 u78 78),Z1201,Z1201⟩,⟨Z2032,(R (R Z6248 u16 16) u80 80),Z2032,Z2032⟩,⟨Z2982,(R (R (R Z7364 u16 16) u80 80) u94 94),Z2982,Z2982⟩⟩,⟨⟨(R u65 Z440 65),Z4742,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1354 u92 92) u94 94),Z5298,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u43 Z2214 43),(R (R Z6592 u55 55) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3464,(R (R Z7536 u55 55) u94 94),Z3464,Z3464⟩⟩,⟨⟨Z688,Z4868,Z688,Z688⟩,⟨Z1540,Z5593,Z1540,Z1540⟩,⟨(R u45 Z2336 45),(R (R (R Z6923 u16 16) u80 80) u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3763,(R Z7834 u55 55),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4140 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1095,(R (R Z5057 u78 78) u84 84),Z1095,Z1095⟩,⟨Z1884,(R (R Z6040 u16 16) u80 80),Z1884,Z1884⟩,⟨Z2681,(R (R Z7262 u55 55) u94 94),Z2681,Z2681⟩⟩,⟨⟨(R u23 Z310 23),Z4432,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1241,(R Z5178 u78 78),Z1241,Z1241⟩,⟨(R u56 Z2057 56),(R (R Z6286 u16 16) u80 80),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R (R Z7386 u16 16) u80 80),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z489,(R Z4763 u78 78),Z489,Z489⟩,⟨(R Z1409 u92 92),(R Z5352 u84 84),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2240 107),(R Z6690 u55 55),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3557,(R Z7600 u94 94),Z3557,Z3557⟩⟩,⟨⟨(R Z773 u80 80),(R Z4911 u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u63 Z1588 63),Z5633,(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6953,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3988 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z930 u84 84),(R Z4943 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5710,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2519 113),(R Z7004 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z191 u84 84),Z4203,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1115,(R (R Z5083 u78 78) u84 84),Z1115,Z1115⟩,⟨Z1956,Z6112,Z1956,Z1956⟩,⟨(R u126 Z2778 126),(R (R Z7312 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z359,Z4536,Z359,Z359⟩,⟨Z1301,Z5238,Z1301,Z1301⟩,⟨Z2088,Z6378,Z2088,Z2088⟩,⟨Z3319,(R Z7425 u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u107 Z551 107),(R Z4793 u84 84),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1466,(R Z5384 u84 84),Z1466,Z1466⟩,⟨(R u45 Z2300 45),(R Z6784 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3652,Z7674,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4030,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z993,Z4982,Z993,Z993⟩,⟨Z1781,Z5774,Z1781,Z1781⟩,⟨(R u113 Z2555 113),(R (R (R Z7065 u16 16) u55 55) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z247,(R Z4254 u84 84),Z247,Z247⟩,⟨(R u23 Z1149 23),(R Z5121 u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1991,Z6206,Z1991,Z1991⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z7332 u16 16) u80 80),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z391,Z4652,Z391,Z391⟩,⟨(R u28 Z1320 28),Z5262,(R u28 Z1320 28),(R u28 Z1320 28)⟩,⟨Z2175,Z6510,Z2175,Z2175⟩,⟨Z3395,(R Z7465 u55 55),Z3395,Z3395⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4840,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R Z1516 u94 94),Z5466,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2322 109),Z6874,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3716,(R Z7774 u94 94),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4084,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u28 Z1009 28),Z5012,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1862,Z5974,Z1862,Z1862⟩,⟨Z2626,Z7190,Z2626,Z2626⟩⟩,⟨⟨Z292,(R Z4294 u84 84),Z292,Z292⟩,⟨(R u23 Z1206 23),(R Z5150 u78 78),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2044,(R (R Z6261 u16 16) u80 80),Z2044,Z2044⟩,⟨Z2992,(R (R (R Z7368 u16 16) u80 80) u94 94),Z2992,Z2992⟩⟩,⟨⟨Z460,Z4746,Z460,Z460⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z5317 u84 84),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R (R (R u43 Z2225 43) u47 47) u59 59),Z6630,(R (R (R u43 Z2225 43) u47 47) u59 59),(R (R (R u43 Z2225 43) u47 47) u59 59)⟩,⟨Z3489,Z7557,Z3489,Z3489⟩⟩,⟨⟨(R Z694 u16 16),Z4876,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1572,Z5601,Z1572,Z1572⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z6927 u16 16) u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3773⟩⟩,⟨⟨⟨Z146,(R Z4148 u78 78),Z146,Z146⟩,⟨Z1099,(R Z5062 u78 78),Z1099,Z1099⟩,⟨Z1888,Z6056,Z1888,Z1888⟩,⟨(R u113 Z2712 113),(R Z7284 u55 55),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z328,Z4452,Z328,Z328⟩,⟨(R (R (R Z1252 u84 84) u87 87) u120 120),(R Z5197 u84 84),(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R Z1252 u84 84) u87 87) u120 120)⟩,⟨(R u56 Z2061 56),Z6304,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u109 Z3151 109),(R (R Z7393 u16 16) u80 80),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z501,Z4772,Z501,Z501⟩,⟨(R u28 Z1416 28),(R Z5356 u84 84),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u43 Z2244 43),Z6726,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3591,Z7606,Z3591,Z3591⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4915 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u63 (R u23 Z1592 23) 63),Z5655,(R u63 (R u23 Z1592 23) 63),(R u63 (R u23 Z1592 23) 63)⟩,⟨(R u49 Z2496 49),(R Z6962 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4000,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z934,(R Z4947 u84 84),Z934,Z934⟩,⟨Z1742,Z5726,Z1742,Z1742⟩,⟨(R u49 Z2526 49),Z7012,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4207,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1127,(R Z5092 u78 78),Z1127,Z1127⟩,⟨Z1964,(R Z6134 u94 94),Z1964,Z1964⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z7317 u16 16) u55 55) u80 80),(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z366,Z4560,Z366,Z366⟩,⟨Z1306,Z5242,Z1306,Z1306⟩,⟨(R Z2099 u120 120),(R Z6390 u55 55),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z3327,Z7432,Z3327,Z3327⟩⟩,⟨⟨(R u107 Z558 107),Z4804,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1474,(R Z5398 u84 84),Z1474,Z1474⟩,⟨(R u45 Z2309 45),(R Z6790 u55 55),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3672,(R Z7682 u55 55),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4054,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z997 28),Z4992,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R u107 Z1815 107),Z5797,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2574,(R Z7125 u55 55),Z2574,Z2574⟩⟩,⟨⟨Z263,(R Z4265 u84 84),Z263,Z263⟩,⟨(R u23 Z1154 23),(R Z5129 u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1995,(R Z6222 u55 55),Z1995,Z1995⟩,⟨(R u113 Z2937 113),(R (R Z7339 u16 16) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4733 u78 78),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1324,Z5270,Z1324,Z1324⟩,⟨Z2197,(R Z6572 u94 94),Z2197,Z2197⟩,⟨Z3417,(R Z7480 u55 55),Z3417,Z3417⟩⟩,⟨⟨(R u45 Z634 45),Z4852,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1522,Z5474,Z1522,Z1522⟩,⟨(R u109 Z2326 109),Z6905,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3737,(R Z7787 u94 94),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4104,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1067,Z5022,Z1067,Z1067⟩,⟨Z1870,(R Z5994 u94 94),Z1870,Z1870⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z7218 u94 94),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R Z297 u78 78),Z4350,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u56 (R u23 Z1210 23) 56),(R Z5158 u78 78),(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨Z2049,(R (R Z6272 u16 16) u80 80),Z2049,Z2049⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R (R Z7374 u16 16) u55 55) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z472,(R Z4755 u78 78),Z472,Z472⟩,⟨(R u28 Z1365 28),(R Z5321 u84 84),(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u107 Z2229 107),Z6654,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3496,Z7573,Z3496,Z3496⟩⟩,⟨⟨Z724,Z4884,Z724,Z724⟩,⟨(R u23 Z1580 23),Z5610,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6932,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3816⟩⟩,⟨⟨⟨Z160,(R Z4156 u78 78),Z160,Z160⟩,⟨Z1103,(R Z5066 u78 78),Z1103,Z1103⟩,⟨(R u109 Z1918 109),Z6074,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2719 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z335,Z4484,Z335,Z335⟩,⟨Z1275,(R Z5201 u84 84),Z1275,Z1275⟩,⟨(R u56 Z2065 56),Z6326,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u128 (R u126 Z3195 126) 128),Z7405,(R u128 (R u126 Z3195 126) 128),(R u128 (R u126 Z3195 126) 128)⟩⟩,⟨⟨(R Z508 u78 78),Z4776,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u60 (R u28 Z1420 28) 60),(R Z5364 u84 84),(R u60 (R u28 Z1420 28) 60),(R u60 (R u28 Z1420 28) 60)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z6765 u16 16) u80 80),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨Z3603,Z7623,Z3603,Z3603⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4924,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1610,Z5664,Z1610,Z1610⟩,⟨(R u113 Z2507 113),(R Z6968 u55 55),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3883,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z894,Z4931,Z894,Z894⟩,⟨Z1625,Z5681,Z1625,Z1625⟩,⟨(R u113 Z2512 113),Z6978,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z176,(R Z4172 u78 78),Z176,Z176⟩,⟨Z1108,(R (R Z5076 u78 78) u84 84),Z1108,Z1108⟩,⟨Z1939,(R Z6089 u55 55),Z1939,Z1939⟩,⟨Z2734,(R (R Z7302 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z350 u87 87),Z4514,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1283,Z5211,Z1283,Z1283⟩,⟨Z2076,(R Z6338 u55 55),Z2076,Z2076⟩,⟨(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64),Z7412,(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4786 u84 84),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u60 (R u28 Z1428 28) 60),(R Z5373 u84 84),(R u60 (R u28 Z1428 28) 60),(R u60 (R u28 Z1428 28) 60)⟩,⟨(R u107 Z2269 107),(R (R Z6773 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3619,(R Z7655 u94 94),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4010,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z983 u84 84) u87 87),Z4957,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1770,Z5755,Z1770,Z1770⟩,⟨(R u49 Z2532 49),(R (R Z7053 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4212,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1137,(R Z5097 u78 78),Z1137,Z1137⟩,⟨Z1981,(R (R Z6170 u16 16) u80 80),Z1981,Z1981⟩,⟨(R u56 Z2853 56),(R (R Z7324 u16 16) u80 80),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z379 u16 16),Z4592,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u28 Z1311 28),Z5251,(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6470,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3372,(R Z7455 u94 94),Z3372,Z3372⟩⟩,⟨⟨Z593,Z4828,Z593,Z593⟩,⟨Z1492,Z5444,Z1492,Z1492⟩,⟨(R u109 Z2314 109),(R Z6803 u55 55),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3684,(R (R Z7702 u55 55) u94 94),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4073,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1002,Z4997,Z1002,Z1002⟩,⟨(R u107 Z1830 107),Z5838,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2604 113),(R (R Z7177 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z273,(R Z4271 u84 84),Z273,Z273⟩,⟨(R (R u23 Z1170 23) u55 55),(R Z5139 u78 78),(R (R u23 Z1170 23) u55 55),(R (R u23 Z1170 23) u55 55)⟩,⟨(R (R Z2021 u47 47) u55 55),(R (R Z6242 u16 16) u80 80),(R (R Z2021 u47 47) u55 55),(R (R Z2021 u47 47) u55 55)⟩,⟨(R u60 Z2962 60),(R (R Z7351 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u1 Z414 1),Z4739,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1342,Z5286,Z1342,Z1342⟩,⟨Z2205,(R Z6588 u94 94),Z2205,Z2205⟩,⟨Z3458,(R Z7503 u94 94),Z3458,Z3458⟩⟩,⟨⟨(R u109 Z664 109),Z4861,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1531,Z5494,Z1531,Z1531⟩,⟨(R u45 Z2331 45),(R (R Z6919 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3760,(R Z7805 u55 55),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4131 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1091 u87 87),Z5036,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1879,(R Z6018 u55 55),Z1879,Z1879⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z7259 u94 94),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u23 Z306 23),Z4426,(R u23 Z306 23),(R u23 Z306 23)⟩,⟨(R u56 Z1219 56),(R Z5167 u78 78),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2054,(R (R (R Z6281 u16 16) u55 55) u80 80),Z2054,Z2054⟩,⟨(R u63 (R u45 Z3119 45) 63),(R (R Z7383 u16 16) u80 80),(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩,⟨⟨Z484,(R Z4760 u78 78),Z484,Z484⟩,⟨Z1401,(R Z5343 u84 84),Z1401,Z1401⟩,⟨(R u107 Z2237 107),(R Z6677 u55 55),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3536,(R Z7597 u94 94),Z3536,Z3536⟩⟩,⟨⟨(R Z750 u47 47),(R Z4908 u78 78),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u63 Z1585 63),Z5619,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R (R Z2457 u16 16) u47 47),Z6941,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3976,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z908,(R Z4940 u84 84),Z908,Z908⟩,⟨(R u128 Z1660 128),Z5693,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u113 Z2516 113),(R Z7001 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4192 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1112,(R (R Z5080 u78 78) u84 84),Z1112,Z1112⟩,⟨Z1950,Z6102,Z1950,Z1950⟩,⟨(R u126 Z2769 126),(R (R Z7307 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z354,Z4528,Z354,Z354⟩,⟨Z1292,Z5235,Z1292,Z1292⟩,⟨Z2082,Z6358,Z2082,Z2082⟩,⟨(R u128 (R u126 Z3306 126) 128),Z7418,(R u128 (R u126 Z3306 126) 128),(R u128 (R u126 Z3306 126) 128)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4790 u84 84),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u60 (R u28 Z1432 28) 60),(R Z5377 u84 84),(R u60 (R u28 Z1432 28) 60),(R u60 (R u28 Z1432 28) 60)⟩,⟨(R u107 Z2275 107),Z6779,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3637,Z7662,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4026,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z990,Z4979,Z990,Z990⟩,⟨Z1778,Z5763,Z1778,Z1778⟩,⟨(R u113 Z2552 113),(R (R Z7060 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4234,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1145 u94 94),(R Z5118 u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1988,Z6190,Z1988,Z1988⟩,⟨(R (R u56 (R Z2862 u55 55) 56) u64 64),(R (R Z7328 u16 16) u80 80),(R (R u56 (R Z2862 u55 55) 56) u64 64),(R (R u56 (R Z2862 u55 55) 56) u64 64)⟩⟩,⟨⟨Z385,Z4626,Z385,Z385⟩,⟨Z1317,Z5259,Z1317,Z1317⟩,⟨Z2155,(R Z6482 u55 55),Z2155,Z2155⟩,⟨Z3380,(R Z7459 u94 94),Z3380,Z3380⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4832,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R Z1513 u94 94),Z5459,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2319 109),(R Z6851 u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3710,(R Z7771 u94 94),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z87,Z4078,Z87,Z87⟩,⟨(R u28 Z1006 28),Z5005,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1850,Z5962,Z1850,Z1850⟩,⟨(R u113 Z2614 113),(R (R Z7184 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z285,(R Z4278 u84 84),Z285,Z285⟩,⟨(R u23 Z1202 23),(R Z5143 u78 78),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2035,(R (R Z6250 u16 16) u80 80),Z2035,Z2035⟩,⟨(R u126 Z2989 126),(R (R (R Z7365 u16 16) u80 80) u94 94),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u65 Z449 65),Z4743,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z5314 u84 84),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u43 Z2216 43),(R Z6594 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3465,(R Z7543 u55 55),Z3465,Z3465⟩⟩,⟨⟨Z691,Z4869,Z691,Z691⟩,⟨(R Z1541 u62 62),Z5598,(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u45 Z2338 45),(R (R Z6924 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3764,(R Z7837 u55 55),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4142 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1096,(R Z5058 u78 78),Z1096,Z1096⟩,⟨Z1885,Z6044,Z1885,Z1885⟩,⟨(R u49 Z2687 49),(R Z7263 u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u23 Z314 23),Z4440,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R (R (R Z1249 u84 84) u87 87) u120 120),(R Z5193 u84 84),(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R (R Z1249 u84 84) u87 87) u120 120)⟩,⟨Z2058,Z6294,Z2058,Z2058⟩,⟨(R u126 (R u109 Z3139 109) 126),(R (R Z7388 u16 16) u80 80),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z495,(R Z4768 u84 84),Z495,Z495⟩,⟨(R Z1410 u92 92),(R Z5353 u84 84),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2241 107),(R (R Z6715 u16 16) u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3581,(R Z7601 u94 94),Z3581,Z3581⟩⟩,⟨⟨(R Z774 u80 80),(R Z4912 u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u23 Z1589 23),Z5638,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u128 Z2475 128),Z6954,(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3990,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z931 u84 84),(R Z4944 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5711,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2521 113),(R Z7005 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z192 u84 84),Z4204,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1122,(R Z5089 u78 78),Z1122,Z1122⟩,⟨Z1959,Z6114,Z1959,Z1959⟩,⟨(R u126 Z2780 126),(R (R Z7314 u16 16) u80 80),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z360,Z4554,Z360,Z360⟩,⟨Z1302,Z5239,Z1302,Z1302⟩,⟨Z2090,Z6382,Z2090,Z2090⟩,⟨Z3321,Z7428,Z3321,Z3321⟩⟩,⟨⟨(R u107 Z554 107),(R Z4794 u84 84),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1467,(R Z5385 u84 84),Z1467,Z1467⟩,⟨(R u45 Z2301 45),Z6785,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3653,(R Z7675 u55 55),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4031,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u28 Z994 28),Z4984,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1782,Z5789,Z1782,Z1782⟩,⟨(R u113 Z2556 113),(R Z7092 u55 55),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z249,(R Z4255 u84 84),Z249,Z249⟩,⟨(R u23 Z1150 23),(R Z5122 u78 78),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1992,Z6210,Z1992,Z1992⟩,⟨(R u49 Z2902 49),(R (R (R Z7334 u16 16) u80 80) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z392,Z4656,Z392,Z392⟩,⟨(R u28 Z1321 28),Z5263,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2176,Z6518,Z2176,Z2176⟩,⟨Z3397,Z7466,Z3397,Z3397⟩⟩,⟨⟨Z618,Z4843,Z618,Z618⟩,⟨(R Z1517 u94 94),Z5467,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2323 109),(R Z6875 u55 55),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3719,(R Z7777 u94 94),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4092,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1042,Z5013,Z1042,Z1042⟩,⟨Z1863,Z5982,Z1863,Z1863⟩,⟨Z2628,(R Z7193 u94 94),Z2628,Z2628⟩⟩,⟨⟨(R Z294 u78 78),(R Z4296 u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1207 23),(R Z5151 u78 78),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2046,(R (R Z6264 u16 16) u80 80),Z2046,Z2046⟩,⟨(R Z2996 u124 124),(R (R Z7371 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z463,(R Z4751 u78 78),Z463,Z463⟩,⟨Z1360,(R Z5318 u84 84),Z1360,Z1360⟩,⟨(R u107 Z2226 107),Z6634,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3491,(R Z7558 u55 55),Z3491,Z3491⟩⟩,⟨⟨(R Z695 u16 16),Z4877,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1575,Z5603,Z1575,Z1575⟩,⟨(R u109 Z2360 109),(R (R Z6928 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3774⟩⟩,⟨⟨⟨Z152,(R Z4150 u78 78),Z152,Z152⟩,⟨Z1100,(R Z5063 u78 78),Z1100,Z1100⟩,⟨Z1889,Z6058,Z1889,Z1889⟩,⟨(R u113 Z2713 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z330,Z4472,Z330,Z330⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z5198 u84 84),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2062,(R Z6314 u94 94),Z2062,Z2062⟩,⟨(R u128 (R u126 Z3185 126) 128),Z7398,(R u128 (R u126 Z3185 126) 128),(R u128 (R u126 Z3185 126) 128)⟩⟩,⟨⟨Z505,Z4773,Z505,Z505⟩,⟨(R u60 (R u28 Z1417 28) 60),(R Z5357 u84 84),(R u60 (R u28 Z1417 28) 60),(R u60 (R u28 Z1417 28) 60)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z6732 u16 16) u80 80),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨Z3598,Z7607,Z3598,Z3598⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4916 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1599,Z5657,Z1599,Z1599⟩,⟨(R u49 Z2499 49),Z6963,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4002,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z936,Z4953,Z936,Z936⟩,⟨Z1754,Z5732,Z1754,Z1754⟩,⟨(R u49 Z2527 49),Z7018,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z206 1),Z4208,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1128,(R Z5093 u78 78),Z1128,Z1128⟩,⟨Z1965,Z6138,Z1965,Z1965⟩,⟨(R (R Z2836 u87 87) u120 120),(R (R Z7318 u16 16) u80 80),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z369,Z4562,Z369,Z369⟩,⟨Z1307,Z5247,Z1307,Z1307⟩,⟨(R Z2100 u120 120),Z6450,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z3328,(R Z7435 u94 94),Z3328,Z3328⟩⟩,⟨⟨Z565,Z4806,Z565,Z565⟩,⟨Z1475,(R Z5403 u84 84),Z1475,Z1475⟩,⟨(R u45 Z2310 45),Z6794,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3675,Z7683,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4056,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 Z998 28),Z4993,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R u107 Z1818 107),Z5802,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2575,(R (R Z7142 u55 55) u94 94),Z2575,Z2575⟩⟩,⟨⟨Z267,(R Z4266 u84 84),Z267,Z267⟩,⟨(R u23 Z1159 23),(R Z5130 u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1996,Z6226,Z1996,Z1996⟩,⟨Z2942,(R (R (R Z7340 u16 16) u55 55) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R Z401 u80 80),Z4734,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1325,Z5271,Z1325,Z1325⟩,⟨Z2201,(R Z6574 u94 94),Z2201,Z2201⟩,⟨Z3434,Z7489,Z3434,Z3434⟩⟩,⟨⟨(R u109 Z657 109),Z4853,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1524,Z5476,Z1524,Z1524⟩,⟨(R u109 Z2327 109),(R Z6908 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3739,(R (R Z7788 u55 55) u94 94),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4124 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1076,Z5023,Z1076,Z1076⟩,⟨Z1873,Z5998,Z1873,Z1873⟩,⟨(R u60 (R u56 Z2646 56) 60),(R Z7229 u94 94),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R Z298 u78 78),Z4352,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u56 (R u23 Z1211 23) 56),(R Z5159 u78 78),(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨Z2050,(R (R Z6274 u16 16) u80 80),Z2050,Z2050⟩,⟨(R u60 (R u28 Z3067 28) 60),(R (R Z7375 u16 16) u80 80),(R u60 (R u28 Z3067 28) 60),(R u60 (R u28 Z3067 28) 60)⟩⟩,⟨⟨Z475,(R Z4756 u78 78),Z475,Z475⟩,⟨Z1397,(R Z5322 u84 84),Z1397,Z1397⟩,⟨(R u107 Z2230 107),Z6658,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3498,Z7574,Z3498,Z3498⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4889,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u63 (R u23 Z1581 23) 63),Z5611,(R u63 (R u23 Z1581 23) 63),(R u63 (R u23 Z1581 23) 63)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6933,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3817⟩⟩,⟨⟨⟨Z161,(R Z4160 u78 78),Z161,Z161⟩,⟨Z1104,(R Z5067 u78 78),Z1104,Z1104⟩,⟨(R u109 Z1924 109),Z6082,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2720 113),(R (R (R Z7298 u16 16) u80 80) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z341,Z4488,Z341,Z341⟩,⟨Z1276,(R Z5202 u84 84),Z1276,Z1276⟩,⟨(R u56 Z2066 56),Z6330,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u128 (R u126 Z3196 126) 128),Z7406,(R u128 (R u126 Z3196 126) 128),(R u128 (R u126 Z3196 126) 128)⟩⟩,⟨⟨(R Z510 u78 78),Z4777,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u28 Z1421 28),(R Z5365 u84 84),(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u43 Z2249 43),(R (R Z6766 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3613,Z7628,Z3613,Z3613⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4925,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1620 u87 87) u127 127),Z5665,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u113 Z2508 113),(R Z6973 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3884,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z904,Z4932,Z904,Z904⟩,⟨(R u28 Z1626 28),Z5682,(R u28 Z1626 28),(R u28 Z1626 28)⟩,⟨(R u113 Z2513 113),(R Z6979 u55 55),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z178,(R Z4189 u84 84),Z178,Z178⟩,⟨Z1109,(R (R Z5077 u78 78) u84 84),Z1109,Z1109⟩,⟨Z1943,(R Z6090 u55 55),Z1943,Z1943⟩,⟨(R u56 Z2750 56),(R (R Z7303 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z351 u87 87),Z4516,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1284,Z5212,Z1284,Z1284⟩,⟨Z2077,(R Z6340 u55 55),Z2077,Z2077⟩,⟨(R (R u63 (R (R Z3235 u47 47) u55 55) 63) u64 64),(R Z7414 u94 94),(R (R u63 (R (R Z3235 u47 47) u55 55) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u55 55) 63) u64 64)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4787 u84 84),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u60 (R u28 Z1429 28) 60),(R Z5374 u84 84),(R u60 (R u28 Z1429 28) 60),(R u60 (R u28 Z1429 28) 60)⟩,⟨(R u107 Z2270 107),(R (R Z6774 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3620,(R Z7656 u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4012,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z984 u84 84) u87 87),Z4959,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1771,Z5756,Z1771,Z1771⟩,⟨(R u113 Z2549 113),(R (R Z7055 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z231 65),Z4214,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1140,(R Z5115 u78 78),Z1140,Z1140⟩,⟨Z1982,Z6174,Z1982,Z1982⟩,⟨(R u56 Z2856 56),(R (R Z7325 u16 16) u80 80),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z380,Z4596,Z380,Z380⟩,⟨Z1312,Z5252,Z1312,Z1312⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6476,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3375,(R Z7456 u94 94),Z3375,Z3375⟩⟩,⟨⟨Z606,Z4829,Z606,Z606⟩,⟨Z1503,Z5449,Z1503,Z1503⟩,⟨(R u109 Z2315 109),Z6813,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3686,Z7707,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4075,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z1003 28),Z5002,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1833,Z5954,Z1833,Z1833⟩,⟨(R u113 Z2605 113),(R (R (R Z7179 u16 16) u80 80) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z276,(R Z4272 u84 84),Z276,Z276⟩,⟨(R (R u23 Z1172 23) u55 55),(R Z5140 u78 78),(R (R u23 Z1172 23) u55 55),(R (R u23 Z1172 23) u55 55)⟩,⟨(R (R Z2022 u47 47) u55 55),(R (R Z6244 u16 16) u80 80),(R (R Z2022 u47 47) u55 55),(R (R Z2022 u47 47) u55 55)⟩,⟨(R u126 Z2978 126),(R (R (R Z7362 u16 16) u80 80) u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u65 Z434 65),Z4740,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1343,Z5287,Z1343,Z1343⟩,⟨Z2206,(R (R Z6589 u55 55) u94 94),Z2206,Z2206⟩,⟨Z3460,Z7507,Z3460,Z3460⟩⟩,⟨⟨(R Z665 u78 78),Z4862,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1533,Z5587,Z1533,Z1533⟩,⟨(R u45 Z2333 45),(R (R Z6920 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3761,(R Z7809 u55 55),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4132 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1093,Z5037,Z1093,Z1093⟩,⟨Z1882,Z6034,Z1882,Z1882⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z7260 u94 94),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u23 Z308 23),Z4427,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u56 Z1220 56),(R Z5172 u78 78),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u56 Z2055 56),(R (R (R Z6282 u16 16) u55 55) u80 80),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u63 (R u45 Z3121 45) 63),(R (R Z7384 u16 16) u80 80),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨Z485,(R Z4761 u78 78),Z485,Z485⟩,⟨(R Z1407 u92 92),(R Z5344 u84 84),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2238 107),(R Z6678 u55 55),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3540,(R Z7598 u94 94),Z3540,Z3540⟩⟩,⟨⟨Z764,(R Z4909 u78 78),Z764,Z764⟩,⟨(R u23 Z1586 23),Z5620,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6942,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3978 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,(R Z4941 u84 84),Z926,Z926⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),Z5708,(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2517 113),(R Z7002 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z189,Z4201,Z189,Z189⟩,⟨Z1113,(R (R Z5081 u78 78) u84 84),Z1113,Z1113⟩,⟨Z1953,(R (R Z6106 u16 16) u80 80),Z1953,Z1953⟩,⟨Z2770,(R (R Z7308 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z356,Z4530,Z356,Z356⟩,⟨Z1293,Z5236,Z1293,Z1293⟩,⟨Z2084,(R Z6366 u94 94),Z2084,Z2084⟩,⟨(R u128 (R (R (R Z3315 u120 120) u124 124) u127 127) 128),Z7419,(R u128 (R (R (R Z3315 u120 120) u124 124) u127 127) 128),(R u128 (R (R (R Z3315 u120 120) u124 124) u127 127) 128)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4791 u84 84),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u60 (R u28 Z1433 28) 60),(R Z5382 u84 84),(R u60 (R u28 Z1433 28) 60),(R u60 (R u28 Z1433 28) 60)⟩,⟨(R u107 Z2277 107),Z6780,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3639,Z7669,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4028,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 Z991 28),Z4980,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1779,Z5768,Z1779,Z1779⟩,⟨(R u113 Z2553 113),(R (R Z7062 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4236,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1146 u94 94),(R Z5119 u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1989,(R Z6198 u94 94),Z1989,Z1989⟩,⟨(R (R u56 (R Z2864 u55 55) 56) u64 64),(R (R (R Z7329 u16 16) u55 55) u80 80),(R (R u56 (R Z2864 u55 55) 56) u64 64),(R (R u56 (R Z2864 u55 55) 56) u64 64)⟩⟩,⟨⟨Z386,Z4628,Z386,Z386⟩,⟨(R u28 Z1318 28),Z5260,(R u28 Z1318 28),(R u28 Z1318 28)⟩,⟨Z2170,Z6486,Z2170,Z2170⟩,⟨Z3392,Z7463,Z3392,Z3392⟩⟩,⟨⟨(R Z615 u92 92),Z4833,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1514 u94 94),Z5464,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2320 109),Z6858,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3712,(R Z7772 u94 94),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z88,Z4079,Z88,Z88⟩,⟨(R u28 Z1007 28),Z5006,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1853,(R (R Z5966 u16 16) u80 80),Z1853,Z1853⟩,⟨(R u113 Z2616 113),(R (R (R Z7185 u16 16) u55 55) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z286,(R Z4286 u84 84),Z286,Z286⟩,⟨(R u23 Z1203 23),(R Z5148 u78 78),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2038,(R (R (R Z6258 u16 16) u80 80) u94 94),Z2038,Z2038⟩,⟨(R u126 Z2990 126),(R (R (R Z7366 u16 16) u80 80) u94 94),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z455,Z4744,Z455,Z455⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z5315 u84 84),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u43 Z2218 43),Z6610,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3467,Z7552,Z3467,Z3467⟩⟩,⟨⟨(R Z692 u16 16),Z4870,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1544 u62 62),Z5599,(R Z1544 u62 62),(R Z1544 u62 62)⟩,⟨(R u109 Z2356 109),(R (R Z6925 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3765,Z7838,Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z139,(R Z4144 u78 78),Z139,Z139⟩,⟨Z1097,(R Z5060 u78 78),Z1097,Z1097⟩,⟨Z1886,Z6046,Z1886,Z1886⟩,⟨(R u49 Z2688 49),Z7278,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u23 Z317 23),Z4444,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),(R Z5195 u84 84),(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨(R u56 Z2059 56),Z6296,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R (R (R Z7389 u16 16) u55 55) u80 80),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨Z499,Z4769,Z499,Z499⟩,⟨(R Z1411 u92 92),(R Z5354 u84 84),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2242,Z6716,Z2242,Z2242⟩,⟨Z3582,(R (R Z7602 u55 55) u94 94),Z3582,Z3582⟩⟩,⟨⟨(R Z775 u80 80),(R Z4913 u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u63 (R u23 Z1590 23) 63),Z5653,(R u63 (R u23 Z1590 23) 63),(R u63 (R u23 Z1590 23) 63)⟩,⟨(R u128 Z2478 128),Z6959,(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3992,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z932 u84 84),(R Z4945 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5719,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2523 49),(R (R Z7006 u55 55) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z193 u84 84),Z4205,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1124,(R Z5090 u78 78),Z1124,Z1124⟩,⟨Z1962,Z6122,Z1962,Z1962⟩,⟨(R Z2783 u120 120),(R (R Z7315 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z363,Z4556,Z363,Z363⟩,⟨Z1304,Z5240,Z1304,Z1304⟩,⟨Z2093,Z6384,Z2093,Z2093⟩,⟨Z3322,Z7429,Z3322,Z3322⟩⟩,⟨⟨(R u107 Z556 107),Z4802,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1468,(R Z5391 u84 84),Z1468,Z1468⟩,⟨(R u45 Z2306 45),Z6788,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3654,Z7678,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4032,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z995,Z4986,Z995,Z995⟩,⟨Z1784,Z5790,Z1784,Z1784⟩,⟨(R u113 Z2557 113),Z7099,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z261,(R Z4256 u84 84),Z261,Z261⟩,⟨(R u23 Z1151 23),(R Z5127 u78 78),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1993,Z6214,Z1993,Z1993⟩,⟨(R u49 Z2911 49),(R (R Z7337 u16 16) u80 80),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z395,Z4674,Z395,Z395⟩,⟨(R u28 Z1322 28),Z5268,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2177,(R Z6522 u55 55),Z2177,Z2177⟩,⟨Z3399,Z7474,Z3399,Z3399⟩⟩,⟨⟨(R u45 Z622 45),Z4844,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1518,Z5468,Z1518,Z1518⟩,⟨(R u109 Z2324 109),(R (R Z6885 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3733,(R Z7778 u94 94),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4096,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u23 Z1044 23),Z5014,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1864,Z5984,Z1864,Z1864⟩,⟨(R u60 (R u56 Z2633 56) 60),Z7200,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R Z295 u78 78),Z4328,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u56 (R u23 Z1208 23) 56),(R Z5152 u78 78),(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨Z2047,(R (R Z6266 u16 16) u80 80),Z2047,Z2047⟩,⟨(R u107 Z3041 107),(R (R Z7372 u16 16) u80 80),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z466,(R (R Z4752 u78 78) u84 84),Z466,Z466⟩,⟨(R u28 Z1361 28),(R Z5319 u84 84),(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨(R u107 Z2227 107),Z6638,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3493,(R Z7569 u94 94),Z3493,Z3493⟩⟩,⟨⟨Z696,Z4878,Z696,Z696⟩,⟨(R u63 Z1576 63),Z5608,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R (R Z6929 u16 16) u55 55) u80 80),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3810⟩⟩,⟨⟨⟨Z158,(R Z4152 u78 78),Z158,Z158⟩,⟨Z1101,(R Z5064 u78 78),Z1101,Z1101⟩,⟨Z1890,(R Z6066 u94 94),Z1890,Z1890⟩,⟨(R u113 Z2714 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z331,Z4474,Z331,Z331⟩,⟨Z1254,(R Z5199 u84 84),Z1254,Z1254⟩,⟨(R u56 Z2063 56),(R Z6316 u94 94),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u128 (R u126 Z3186 126) 128),Z7399,(R u128 (R u126 Z3186 126) 128),(R u128 (R u126 Z3186 126) 128)⟩⟩,⟨⟨(R Z506 u78 78),Z4774,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u28 Z1418 28),(R Z5358 u84 84),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u43 Z2246 43),(R Z6755 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3601,Z7608,Z3601,Z3601⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4921 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1601,Z5658,Z1601,Z1601⟩,⟨(R u49 Z2505 49),Z6966,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4004,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u23 Z941 23),Z4954,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1755,Z5738,Z1755,Z1755⟩,⟨(R u49 Z2528 49),Z7023,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4209,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1131,(R Z5094 u78 78),Z1131,Z1131⟩,⟨Z1967,Z6150,Z1967,Z1967⟩,⟨(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R Z7320 u16 16) u80 80),(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z2837 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z372,Z4564,Z372,Z372⟩,⟨(R u28 Z1308 28),Z5248,(R u28 Z1308 28),(R u28 Z1308 28)⟩,⟨(R Z2101 u120 120),(R Z6458 u94 94),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z3337,(R Z7441 u55 55),Z3337,Z3337⟩⟩,⟨⟨(R u28 Z573 28),Z4807,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨Z1477,Z5432,Z1477,Z1477⟩,⟨(R u45 Z2311 45),(R Z6797 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3677,(R Z7697 u94 94),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4058 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z999,Z4994,Z999,Z999⟩,⟨(R u107 Z1819 107),Z5817,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2579 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z268,(R Z4267 u84 84),Z268,Z268⟩,⟨(R u23 Z1160 23),(R Z5132 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R (R Z2017 u47 47) u55 55),(R (R Z6234 u16 16) u80 80),(R (R Z2017 u47 47) u55 55),(R (R Z2017 u47 47) u55 55)⟩,⟨Z2946,(R (R (R Z7344 u16 16) u80 80) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R Z403 u80 80),(R Z4735 u84 84),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1326,Z5272,Z1326,Z1326⟩,⟨Z2202,(R Z6578 u94 94),Z2202,Z2202⟩,⟨Z3451,(R Z7492 u94 94),Z3451,Z3451⟩⟩,⟨⟨(R u109 Z659 109),Z4854,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1525,Z5482,Z1525,Z1525⟩,⟨(R u109 Z2328 109),Z6911,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3756,(R Z7789 u94 94),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4126 u78 78) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1077,Z5024,Z1077,Z1077⟩,⟨Z1875,Z6006,Z1875,Z1875⟩,⟨(R u56 Z2647 56),Z7234,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z299 u78 78),Z4422,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u56 Z1214 56),(R Z5160 u78 78),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2051,(R (R Z6276 u16 16) u80 80),Z2051,Z2051⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R Z7377 u16 16) u80 80),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨Z477,(R Z4757 u78 78),Z477,Z477⟩,⟨Z1398,(R Z5340 u84 84),Z1398,Z1398⟩,⟨(R u107 Z2232 107),(R Z6662 u55 55),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3501,Z7576,Z3501,Z3501⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z4904 u78 78),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u63 Z1582 63),Z5612,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6934,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3823⟩⟩,⟨⟨⟨Z165,(R Z4164 u78 78),Z165,Z165⟩,⟨Z1105,(R Z5068 u78 78),Z1105,Z1105⟩,⟨(R u109 Z1925 109),Z6084,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2725 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z344,Z4492,Z344,Z344⟩,⟨Z1278,(R Z5203 u84 84),Z1278,Z1278⟩,⟨Z2067,Z6332,Z2067,Z2067⟩,⟨(R u128 (R u126 Z3198 126) 128),Z7407,(R u128 (R u126 Z3198 126) 128),(R u128 (R u126 Z3198 126) 128)⟩⟩,⟨⟨(R Z511 u78 78),Z4778,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u60 (R u28 Z1422 28) 60),(R Z5366 u84 84),(R u60 (R u28 Z1422 28) 60),(R u60 (R u28 Z1422 28) 60)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z6767 u16 16) u80 80),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3614,(R Z7634 u94 94),Z3614,Z3614⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4926,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1622 u87 87) u127 127),Z5666,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u113 Z2509 113),Z6975,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z905,(R Z4937 u84 84),Z905,Z905⟩,⟨(R u28 Z1636 28),Z5687,(R u28 Z1636 28),(R u28 Z1636 28)⟩,⟨(R u113 Z2514 113),Z6980,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z182,(R Z4190 u84 84),Z182,Z182⟩,⟨Z1110,(R (R Z5078 u78 78) u84 84),Z1110,Z1110⟩,⟨Z1946,(R Z6092 u55 55),Z1946,Z1946⟩,⟨(R Z2759 u62 62),(R (R (R Z7304 u16 16) u55 55) u80 80),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R Z352 u87 87),Z4520,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1286,Z5213,Z1286,Z1286⟩,⟨Z2079,Z6354,Z2079,Z2079⟩,⟨(R (R u63 (R (R (R Z3236 u47 47) u55 55) u59 59) 63) u64 64),Z7415,(R (R u63 (R (R (R Z3236 u47 47) u55 55) u59 59) 63) u64 64),(R (R u63 (R (R (R Z3236 u47 47) u55 55) u59 59) 63) u64 64)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4788 u84 84),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u28 Z1430 28),(R Z5375 u84 84),(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u107 Z2272 107),(R (R Z6775 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3632,(R (R Z7657 u55 55) u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4018,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z985 u84 84) u87 87),Z4960,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1772,Z5761,Z1772,Z1772⟩,⟨(R u113 Z2550 113),(R (R Z7056 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4216,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1142 u94 94),(R Z5116 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1985,Z6178,Z1985,Z1985⟩,⟨(R u56 Z2859 56),(R (R Z7326 u16 16) u80 80),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z382,Z4604,Z382,Z382⟩,⟨Z1314,Z5253,Z1314,Z1314⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6478,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3376,(R Z7457 u94 94),Z3376,Z3376⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4830,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1506,Z5454,Z1506,Z1506⟩,⟨(R u109 Z2316 109),(R Z6820 u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3707,Z7708,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4076,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z1004 28),Z5003,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1837,Z5956,Z1837,Z1837⟩,⟨(R u113 Z2612 113),(R (R Z7180 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z277,(R Z4274 u84 84),Z277,Z277⟩,⟨(R (R u23 Z1173 23) u55 55),(R Z5141 u78 78),(R (R u23 Z1173 23) u55 55),(R (R u23 Z1173 23) u55 55)⟩,⟨Z2026,(R (R Z6246 u16 16) u80 80),Z2026,Z2026⟩,⟨(R u126 Z2979 126),(R (R (R Z7363 u16 16) u80 80) u94 94),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R u65 Z437 65),Z4741,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1353,Z5293,Z1353,Z1353⟩,⟨(R u43 Z2212 43),(R (R Z6590 u55 55) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3462,(R Z7534 u94 94),Z3462,Z3462⟩⟩,⟨⟨Z677,Z4863,Z677,Z677⟩,⟨Z1536,Z5588,Z1536,Z1536⟩,⟨(R u45 Z2334 45),(R (R Z6921 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3762,Z7819,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4138 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1094 u87 87),Z5042,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1883,(R (R Z6038 u16 16) u80 80),Z1883,Z1883⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R Z7261 u94 94),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z309,Z4430,Z309,Z309⟩,⟨(R u56 Z1221 56),(R Z5173 u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2056,(R (R (R Z6284 u16 16) u55 55) u80 80),Z2056,Z2056⟩,⟨(R u45 Z3125 45),(R (R (R Z7385 u16 16) u55 55) u80 80),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨Z488,(R Z4762 u78 78),Z488,Z488⟩,⟨(R Z1408 u92 92),(R Z5347 u84 84),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2239 107),Z6682,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3553,(R Z7599 u94 94),Z3553,Z3553⟩⟩,⟨⟨(R Z772 u80 80),(R Z4910 u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u63 (R u23 Z1587 23) 63),Z5627,(R u63 (R u23 Z1587 23) 63),(R u63 (R u23 Z1587 23) 63)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z6943 u55 55),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3980 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z927,(R Z4942 u84 84),Z927,Z927⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5709,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2518 113),(R Z7003 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z190 u84 84),Z4202,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1114,(R (R Z5082 u78 78) u84 84),Z1114,Z1114⟩,⟨Z1955,Z6110,Z1955,Z1955⟩,⟨(R u126 Z2777 126),(R (R (R Z7311 u16 16) u80 80) u94 94),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z357,Z4532,Z357,Z357⟩,⟨Z1296,Z5237,Z1296,Z1296⟩,⟨Z2086,Z6374,Z2086,Z2086⟩,⟨Z3317,(R Z7420 u55 55),Z3317,Z3317⟩⟩,⟨⟨(R u107 Z548 107),(R Z4792 u84 84),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u28 Z1434 28),(R Z5383 u84 84),(R u28 Z1434 28),(R u28 Z1434 28)⟩,⟨(R u45 Z2299 45),Z6781,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3641,Z7673,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4029,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z992,Z4981,Z992,Z992⟩,⟨Z1780,Z5769,Z1780,Z1780⟩,⟨(R u113 Z2554 113),(R (R Z7063 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z244,(R Z4253 u84 84),Z244,Z244⟩,⟨(R Z1147 u94 94),(R Z5120 u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1990,Z6202,Z1990,Z1990⟩,⟨(R (R u56 (R Z2865 u55 55) 56) u64 64),(R (R Z7330 u16 16) u80 80),(R (R u56 (R Z2865 u55 55) 56) u64 64),(R (R u56 (R Z2865 u55 55) 56) u64 64)⟩⟩,⟨⟨Z389,Z4632,Z389,Z389⟩,⟨(R u28 Z1319 28),Z5261,(R u28 Z1319 28),(R u28 Z1319 28)⟩,⟨Z2173,Z6506,Z2173,Z2173⟩,⟨Z3394,Z7464,Z3394,Z3394⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4839,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R Z1515 u94 94),Z5465,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2321 109),Z6869,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3715,(R (R Z7773 u55 55) u94 94),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4080,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1008,Z5007,Z1008,Z1008⟩,⟨Z1859,Z5972,Z1859,Z1859⟩,⟨(R u113 Z2617 113),(R (R Z7186 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z289,(R Z4288 u84 84),Z289,Z289⟩,⟨(R u56 (R u23 Z1205 23) 56),(R Z5149 u78 78),(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨Z2043,(R (R (R Z6260 u16 16) u80 80) u94 94),Z2043,Z2043⟩,⟨(R u126 Z2991 126),(R (R (R (R Z7367 u16 16) u55 55) u80 80) u94 94),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z459,Z4745,Z459,Z459⟩,⟨(R Z1358 u94 94),(R Z5316 u84 84),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u43 Z2223 43),(R Z6618 u55 55),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3488,Z7553,Z3488,Z3488⟩⟩,⟨⟨(R Z693 u16 16),Z4871,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1545 u62 62),Z5600,(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨(R u109 Z2357 109),(R (R Z6926 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3769,(R Z7843 u55 55),Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z141,(R Z4146 u78 78),Z141,Z141⟩,⟨Z1098,(R Z5061 u78 78),Z1098,Z1098⟩,⟨Z1887,Z6054,Z1887,Z1887⟩,⟨(R u113 Z2708 113),Z7279,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u23 Z320 23),Z4450,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z5196 u84 84),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2060,Z6302,Z2060,Z2060⟩,⟨(R u109 Z3150 109),(R (R (R Z7392 u16 16) u55 55) u80 80),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z500,Z4771,Z500,Z500⟩,⟨Z1412,(R Z5355 u84 84),Z1412,Z1412⟩,⟨(R u43 Z2243 43),Z6717,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3585,(R Z7603 u94 94),Z3585,Z3585⟩⟩,⟨⟨Z776,(R Z4914 u78 78),Z776,Z776⟩,⟨(R u63 Z1591 63),Z5654,(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R Z2483 u80 80),Z6960,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3998,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z933 u84 84),(R Z4946 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1731,Z5720,Z1731,Z1731⟩,⟨(R u49 Z2525 49),(R Z7007 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4206,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1125,(R Z5091 u78 78),Z1125,Z1125⟩,⟨Z1963,Z6126,Z1963,Z1963⟩,⟨(R (R Z2834 u120 120) u127 127),(R (R Z7316 u16 16) u80 80),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨Z365,Z4558,Z365,Z365⟩,⟨Z1305,Z5241,Z1305,Z1305⟩,⟨(R Z2098 u120 120),Z6386,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z3325,Z7430,Z3325,Z3325⟩⟩,⟨⟨(R u107 Z557 107),Z4803,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1471,(R Z5392 u84 84),Z1471,Z1471⟩,⟨(R u45 Z2307 45),Z6789,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3671,(R Z7679 u55 55),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4052 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z996,Z4991,Z996,Z996⟩,⟨(R u43 Z1789 43),Z5791,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2558 113),(R Z7115 u55 55),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z262,(R Z4262 u84 84),Z262,Z262⟩,⟨(R u23 Z1153 23),(R Z5128 u78 78),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1994,Z6218,Z1994,Z1994⟩,⟨(R u113 Z2928 113),(R (R Z7338 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z398,Z4676,Z398,Z398⟩,⟨(R u28 Z1323 28),Z5269,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨Z2178,(R Z6570 u94 94),Z2178,Z2178⟩,⟨Z3412,Z7479,Z3412,Z3412⟩⟩,⟨⟨(R u45 Z628 45),Z4849,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1521,Z5473,Z1521,Z1521⟩,⟨(R u109 Z2325 109),(R (R Z6901 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3735,(R (R Z7784 u55 55) u94 94),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4100,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u23 Z1057 23),Z5015,(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1867,Z5986,Z1867,Z1867⟩,⟨(R u60 (R u56 Z2639 56) 60),Z7215,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z296,Z4330,Z296,Z296⟩,⟨(R u23 Z1209 23),(R Z5157 u78 78),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2048,(R (R Z6270 u16 16) u80 80),Z2048,Z2048⟩,⟨(R u107 Z3045 107),(R (R Z7373 u16 16) u80 80),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z471,(R Z4753 u78 78),Z471,Z471⟩,⟨(R u28 Z1362 28),(R Z5320 u84 84),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u107 Z2228 107),(R Z6642 u55 55),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3495,Z7572,Z3495,Z3495⟩⟩,⟨⟨(R Z697 u16 16),Z4883,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u63 Z1579 63),Z5609,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z6930 u16 16) u80 80),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3813⟩⟩,⟨⟨⟨Z159,(R Z4154 u78 78),Z159,Z159⟩,⟨Z1102,(R Z5065 u78 78),Z1102,Z1102⟩,⟨(R u45 Z1892 45),(R Z6068 u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2718 113),(R (R Z7295 u16 16) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z333,Z4476,Z333,Z333⟩,⟨Z1255,(R Z5200 u84 84),Z1255,Z1255⟩,⟨Z2064,Z6318,Z2064,Z2064⟩,⟨(R u126 Z3189 126),(R Z7402 u94 94),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R Z507 u78 78),Z4775,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u28 Z1419 28),(R Z5363 u84 84),(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u43 Z2247 43),(R (R Z6764 u16 16) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3602,(R Z7609 u55 55),Z3602,Z3602⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4922,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1604,Z5663,Z1604,Z1604⟩,⟨(R u113 Z2506 113),Z6967,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4006,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z960,Z4955,Z960,Z960⟩,⟨Z1756,Z5753,Z1756,Z1756⟩,⟨(R u49 Z2529 49),Z7027,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z225 65),Z4210,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1133,(R Z5095 u78 78),Z1133,Z1133⟩,⟨Z1975,Z6152,Z1975,Z1975⟩,⟨(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R Z7321 u16 16) u80 80),(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R Z377 u16 16),Z4568,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u28 Z1309 28),Z5249,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z2102,(R Z6460 u94 94),Z2102,Z2102⟩,⟨Z3352,(R Z7453 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u28 Z579 28),Z4808,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1489,Z5433,Z1489,Z1489⟩,⟨(R (R u45 Z2312 45) u47 47),Z6801,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3680,(R Z7700 u94 94),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4060 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z1000 28),Z4995,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R u107 Z1827 107),Z5818,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2602 113),(R (R Z7175 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z270,(R Z4269 u84 84),Z270,Z270⟩,⟨(R u23 Z1162 23),(R Z5133 u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R Z2018 u47 47),(R (R Z6236 u16 16) u80 80),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u60 Z2949 60),(R (R Z7345 u16 16) u80 80),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R Z404 u80 80),Z4736,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1327,Z5279,Z1327,Z1327⟩,⟨Z2203,(R Z6582 u94 94),Z2203,Z2203⟩,⟨Z3452,Z7493,Z3452,Z3452⟩⟩,⟨⟨(R u109 Z660 109),Z4859,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1527,Z5483,Z1527,Z1527⟩,⟨Z2329,(R (R Z6917 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3758,(R (R Z7791 u55 55) u94 94),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4128 u78 78) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1089 u87 87),Z5030,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1876,Z6012,Z1876,Z1876⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7257 u94 94),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z300,Z4424,Z300,Z300⟩,⟨(R u56 Z1216 56),(R Z5165 u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u56 Z2052 56),(R (R Z6278 u16 16) u80 80),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z3105,(R (R Z7378 u16 16) u80 80),Z3105,Z3105⟩⟩,⟨⟨Z478,(R Z4758 u78 78),Z478,Z478⟩,⟨Z1399,(R Z5341 u84 84),Z1399,Z1399⟩,⟨(R u107 Z2233 107),Z6666,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3517,(R Z7579 u94 94),Z3517,Z3517⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R (R Z4905 u78 78) u84 84),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u23 Z1583 23),Z5617,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨Z2435,Z6935,Z2435,Z2435⟩,Z3826⟩⟩,⟨⟨⟨Z172,(R Z4166 u78 78),Z172,Z172⟩,⟨Z1106,(R (R Z5073 u78 78) u84 84),Z1106,Z1106⟩,⟨(R u109 Z1930 109),Z6086,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2726 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z347 u87 87),Z4494,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1279,Z5209,Z1279,Z1279⟩,⟨(R u56 Z2068 56),Z6334,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u126 (R Z3209 u94 94) 126),(R Z7408 u55 55),(R u126 (R Z3209 u94 94) 126),(R u126 (R Z3209 u94 94) 126)⟩⟩,⟨⟨Z512,Z4779,Z512,Z512⟩,⟨(R u60 (R u28 Z1423 28) 60),(R Z5367 u84 84),(R u60 (R u28 Z1423 28) 60),(R u60 (R u28 Z1423 28) 60)⟩,⟨(R u43 Z2251 43),(R (R (R Z6770 u16 16) u80 80) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3615,(R Z7653 u94 94),Z3615,Z3615⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4927,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1623 u87 87) u127 127),Z5667,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u113 Z2510 113),Z6976,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29889 ok29889)
