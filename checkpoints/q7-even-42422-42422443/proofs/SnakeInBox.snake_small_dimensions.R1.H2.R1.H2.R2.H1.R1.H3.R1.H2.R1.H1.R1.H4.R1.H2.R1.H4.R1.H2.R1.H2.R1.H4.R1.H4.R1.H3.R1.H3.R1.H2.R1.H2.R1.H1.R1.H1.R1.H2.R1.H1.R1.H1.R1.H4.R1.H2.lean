import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s38398 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3408183) (lf 1044956071641022512) (lf 90119)) (node (lf 55528357404707) (lf 138547525812310) (lf 55528357404707) (lf 55528357404707)) (node (lf 56630687948871) (lf 8412697184591615311930) (lf 56630687948871) (lf 56630687948871)) (node (lf 8855486620552901755048) (lf 6051198665889813790732) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11476787339) (lf 3424615) (lf 8560226107782356140102) (lf 11476787339)) (node (lf 103915728511147) (lf 102265185288250) (lf 103915728511147) (lf 103915728511147)) (node (lf 121509793800333) (lf 9371927887421373104206) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114734831) (lf 120960775733262) (lf 17114734831) (lf 17114734831))) (node (node (lf 14161207443) (lf 119857371365383) (lf 14161207443) (lf 14161207443)) (node (lf 12282388627) (lf 837764094328520748) (lf 12282388627) (lf 12282388627)) (node (lf 6107619411) (lf 1022398488668962828) (lf 6107619411) (lf 6107619411)) (node (lf 8389566549) (lf 7010555466210603302938) (lf 8389566549) (lf 8389566549))) (node (node (lf 10805797013) (lf 1135009369000722437) (lf 10805797013) (lf 10805797013)) (node (lf 9224218816401005428890) (lf 927841584434233398) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610177917086) (lf 124809335144496) (lf 122610177917086) (lf 122610177917086)) (node (lf 9408965512754617893054) (lf 6789194543922755797030) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597587) (lf 3547567) (lf 990900782021263416) (lf 1597587)) (node (lf 127004935774371) (lf 1135032459349426276) (lf 127004935774371) (lf 127004935774371)) (node (lf 13490512069) (lf 927853679196356684) (lf 13490512069) (lf 13490512069)) (node (lf 1958125) (lf 1153018271025725452) (lf 1958125) (lf 1958125))) (node (node (lf 13758734477) (lf 3506545) (lf 8560289163674697580624) (lf 13758734477)) (node (lf 8707709976289488437388) (lf 113260301549646) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364644900102929465414) (lf 1035947767908483156) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 141303419363505) (lf 972874286467776532) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10256777044238822162438) (lf 837764097616855084) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 846777896962130068) (lf 8043708252224643252268) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 12618104422856248573974) (lf 1022418280415428628) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17114783975) (lf 8560036935707285307424) (lf 17114783975) (lf 17114783975))) (node (node (lf 12684796045) (lf 1026932871938015239) (lf 12684796045) (lf 12684796045)) (node (lf 516151) (lf 1035927976699150390) (lf 516151) (lf 516151)) (node (lf 1859779) (lf 14497054819) (lf 1859779) (lf 1859779)) (node (lf 3547567) (lf 7674701309857208188966) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1171591) (lf 3260753) (lf 999906882033008708) (lf 1171591)) (node (lf 3825606697) (lf 1135039056419192944) (lf 3825606697) (lf 3825606697)) (node (lf 6107553867) (lf 1135019264605601868) (lf 6107553867) (lf 6107553867)) (node (lf 7584194661) (lf 6493974567954688507918) (lf 7584194661) (lf 7584194661))) (node (node (lf 2214731791) (lf 3391869) (lf 2214731791) (lf 2214731791)) (node (lf 11142328850567259275278) (lf 125354929586262) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 8191291231262545068174) (lf 1080983764853276758) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9445818463007429755056) (lf 8191048005539336503318) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10805780631) (lf 918834384642424839) (lf 10805780631) (lf 10805780631)) (node (lf 105015777091751) (lf 1144008871808516140) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610379350227) (lf 1044959918455324698) (lf 122610379350227) (lf 122610379350227)) (node (lf 2056379) (lf 140750106132512) (lf 2056379) (lf 2056379))) (node (node (lf 105014166282383) (lf 1080977169192976462) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228259873) (lf 9298239977124063477814) (lf 4228259873) (lf 4228259873)) (node (lf 108203214782563847118798918) (lf 1044959921273897028) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244303) (lf 972878686393401392) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1253521) (lf 3490139) (lf 120960776126526) (lf 1253521)) (node (lf 352291) (lf 1135001674701570092) (lf 352291) (lf 352291)) (node (lf 44535388872717) (lf 9372081008709192351820) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676909) (lf 1153018271159943182) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879587985) (lf 94568604295212) (lf 11879587985) (lf 11879587985)) (node (lf 1080961228892078224) (lf 1135039058096914544) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 101553901283135817486237712) (lf 8855473103149164445786) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007251) (lf 118759873495062) (lf 2007251) (lf 2007251))) (node (node (lf 10671579275) (lf 1135007169977434119) (lf 10671579275) (lf 10671579275)) (node (lf 12416639145) (lf 837769592020877366) (lf 12416639145) (lf 12416639145)) (node (lf 1826911) (lf 140752723410980) (lf 1826911) (lf 1826911)) (node (lf 14093884496544902529118) (lf 140752253616160) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8191210140627843072142) (lf 131950321729620) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 55530505150531) (lf 8486430117691059191866) (lf 55530505150531) (lf 55530505150531)) (node (lf 7047274537) (lf 122060287008862) (lf 7047274537) (lf 7047274537)) (node (lf 3195173) (lf 990899681972748336) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138821) (lf 3522871) (lf 855787295641944120) (lf 1138821)) (node (lf 10773348921001831055364) (lf 1035947770123173978) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 927851487757353094) (lf 9371927876426256826426) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 909421) (lf 8191048000041778364428) (lf 909421) (lf 909421))) (node (node (lf 7453250302387237781643) (lf 3359083) (lf 1044953874094161990) (lf 7453250302387237781643)) (node (lf 103915728511141) (lf 1080966175754420282) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707800064226900869260) (lf 8855473096552094679118) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718415) (lf 140752253468686) (lf 17114718415) (lf 17114718415))) (node (node (lf 1220629) (lf 126454441500774) (lf 1220629) (lf 1220629)) (node (lf 12416606373) (lf 8855274919476792344620) (lf 12416606373) (lf 12416606373)) (node (lf 14698569875) (lf 1022418279878557708) (lf 14698569875) (lf 14698569875)) (node (lf 2007269) (lf 972891879056736282) (lf 2007269) (lf 2007269))) (node (node (lf 10403094669) (lf 1144016568994218042) (lf 10403094669) (lf 10403094669)) (node (lf 16980091067) (lf 8855364996966898057270) (lf 16980091067) (lf 16980091067)) (node (lf 6376005665) (lf 140752723509296) (lf 6376005665) (lf 6376005665)) (node (lf 17249059068) (lf 8560081975002093977638) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 172037) (lf 3375437) (lf 120960776077368) (lf 172037)) (node (lf 1035920284480454790) (lf 1144039658604183652) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14027399365) (lf 9298086866831360507980) (lf 14027399365) (lf 14027399365)) (node (lf 1941675) (lf 999902480765272076) (lf 1941675) (lf 1941675))) (node (node (lf 5301723147) (lf 3506547) (lf 127558114541672) (lf 5301723147)) (node (lf 4228259855) (lf 1035941174596911182) (lf 4228259855) (lf 4228259855)) (node (lf 122609573945547) (lf 1035953265466703956) (lf 122609573945547) (lf 122609573945547)) (node (lf 141303419347153) (lf 1153022669609173012) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 711652314142883974) (lf 981879285827190828) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1098981675118133396) (lf 94563772039212) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1777816) (lf 1044959918052671508) (lf 1777816) (lf 1777816)) (node (lf 206716105818216) (lf 972874287273082912) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 846764701211852940) (lf 1135019264605519879) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 8523341883) (lf 8412697182392592056374) (lf 8523341883) (lf 8523341883)) (node (lf 57731139018789) (lf 127558584074344) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227913) (lf 972891879862042662) (lf 3227913) (lf 3227913)))) (node (node (node (lf 204807) (lf 3424597) (lf 14765719740) (lf 204807)) (node (lf 11879653543) (lf 1144052852743716988) (lf 11879653543) (lf 11879653543)) (node (lf 13893214411) (lf 8855419052257054507084) (lf 13893214411) (lf 13893214411)) (node (lf 8389501029) (lf 990879888481452046) (lf 8389501029) (lf 8389501029))) (node (node (lf 3288473613) (lf 3506557) (lf 3288473613) (lf 3288473613)) (node (lf 401449) (lf 139648580960342) (lf 401449) (lf 401449)) (node (lf 8781650092016033906830) (lf 1135032458745249878) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 958515) (lf 7674593214670058078230) (lf 958515) (lf 958515))) (node (node (lf 12416393365) (lf 100064618512438) (lf 12416393365) (lf 12416393365)) (node (lf 135802102669463) (lf 8486529189186280128556) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245066907) (lf 1022424878290599968) (lf 122610245066907) (lf 122610245066907)) (node (lf 208915598884980) (lf 7305793446681575456800) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 122606218076311) (lf 1135020364117164039) (lf 122606218076311) (lf 122606218076311)) (node (lf 175926021586976) (lf 918836584202731578) (lf 175926021586976) (lf 175926021586976)) (node (lf 128108608413863) (lf 1022439174492110918) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227925) (lf 855787295105073200) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1646745) (lf 3408225) (lf 999920076306759742) (lf 1646745)) (node (lf 11611234467) (lf 927841589400289334) (lf 11611234467) (lf 11611234467)) (node (lf 12249124496039062568972) (lf 1035941170838667342) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1957999) (lf 120958896685070) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 112160789856261) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 7527091331768779194412) (lf 1466419) (lf 1466419)) (node (lf 132505178595473) (lf 9372026973210245202010) (lf 132505178595473) (lf 132505178595473)) (node (lf 2023603) (lf 1153025968278323222) (lf 2023603) (lf 2023603))) (node (node (lf 14698111123) (lf 918836587491065914) (lf 14698111123) (lf 14698111123)) (node (lf 11585104751532957909034) (lf 8855274924974350483510) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6376054863) (lf 1022424878693253158) (lf 6376054863) (lf 6376054863)) (node (lf 115457101795695841518534718) (lf 972874287541518372) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 270353) (lf 139646433132549) (lf 270353) (lf 270353)) (node (lf 97926681079912863791333380) (lf 981886979388637242) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258153) (lf 17181925592) (lf 7047258153) (lf 7047258153)) (node (lf 3309863) (lf 8560181059691454447664) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138823) (lf 3473723) (lf 140750106329144) (lf 1138823)) (node (lf 11611218085) (lf 1135026961925505114) (lf 11611218085) (lf 11611218085)) (node (lf 1035941177349128326) (lf 9371972912422530613306) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 909411) (lf 7674566187574735667212) (lf 909411) (lf 909411))) (node (node (lf 81000834017446539126980612) (lf 3506539) (lf 8560289158177139441734) (lf 81000834017446539126980612)) (node (lf 130304812916909) (lf 112160789921868) (lf 130304812916909) (lf 130304812916909)) (node (lf 1695823) (lf 9372026966613175435342) (lf 1695823) (lf 1695823)) (node (lf 13577312605488510992432) (lf 972859992816402452) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10268876947) (lf 131951999639664) (lf 10268876947) (lf 10268876947)) (node (lf 12685090981) (lf 918828887755554860) (lf 12685090981) (lf 12685090981)) (node (lf 1531287650685304852) (lf 124809066414092) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 974935) (lf 140751985131546) (lf 974935) (lf 974935))) (node (node (lf 14832328845) (lf 112159112200268) (lf 14832328845) (lf 14832328845)) (node (lf 1548461) (lf 981884780365381686) (lf 1548461) (lf 1548461)) (node (lf 193520355377184) (lf 124809066774584) (lf 193520355377184) (lf 193520355377184)) (node (lf 3162371) (lf 990893084231794726) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1220741) (lf 3490125) (lf 999920075904106552) (lf 1220741)) (node (lf 1384489) (lf 1135033558256893957) (lf 1384489) (lf 1384489)) (node (lf 15638077641) (lf 1035940071327039564) (lf 15638077641) (lf 15638077641)) (node (lf 1958059) (lf 972891878117212172) (lf 1958059) (lf 1958059))) (node (node (lf 113810124955787) (lf 3424633) (lf 140752388325470) (lf 113810124955787)) (node (lf 4228177935) (lf 10603905108) (lf 4228177935) (lf 4228177935)) (node (lf 131406606508239) (lf 1080990361923141716) (lf 131406606508239) (lf 131406606508239)) (node (lf 141303419314353) (lf 1153029266679037972) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1253401) (lf 1080958477629521964) (lf 1253401) (lf 1253401)) (node (lf 34638441930791) (lf 1080958476085788716) (lf 34638441930791) (lf 34638441930791)) (node (lf 1794139) (lf 124809066496022) (lf 1794139) (lf 1794139)) (node (lf 206715971502136) (lf 846777895753285664) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 990895282450497676) (lf 1144026464598868044) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 140200551866527) (lf 9371927874227233570870) (lf 140200551866527) (lf 140200551866527)) (node (lf 128108474179749) (lf 118760007295038) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178765) (lf 999917875672891430) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1187975) (lf 3408215) (lf 17181671612) (lf 1187975)) (node (lf 12416524453) (lf 918828892587393068) (lf 12416524453) (lf 12416524453)) (node (lf 13893198019) (lf 8855464088253328293964) (lf 13893198019) (lf 13893198019)) (node (lf 8389500973) (lf 8191102044336818536462) (lf 8389500973) (lf 8389500973))) (node (node (lf 5436219409) (lf 3408255) (lf 5436219409) (lf 5436219409)) (node (lf 7583703057) (lf 1135026963469008986) (lf 7583703057) (lf 7583703057)) (node (lf 7583965263) (lf 1144040757645852758) (lf 7583965263) (lf 7583965263)) (node (lf 1007667) (lf 990888685111476246) (lf 1007667) (lf 1007667))) (node (node (lf 14564139161) (lf 1026920777309929479) (lf 14564139161) (lf 14564139161)) (node (lf 9076653869361651925142) (lf 8855473077860397006892) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029609626) (lf 124809335013408) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224653533) (lf 972886381901168672) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 105014031999119) (lf 9060401236) (lf 105014031999119) (lf 105014031999119)) (node (lf 13356277955) (lf 8486421110491804434490) (lf 13356277955) (lf 13356277955)) (node (lf 8781695141208057757862) (lf 124809066971216) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3211543) (lf 999902483181191216) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1006739467) (lf 3514795) (lf 120960776175684) (lf 1006739467)) (node (lf 12550758539) (lf 1026920781202620470) (lf 12550758539) (lf 12550758539)) (node (lf 121509793849541) (lf 981897974504931406) (lf 121509793849541) (lf 121509793849541)) (node (lf 925807) (lf 1153025967741452302) (lf 925807) (lf 925807))) (node (node (lf 1812127763) (lf 113260301967438) (lf 1812127763) (lf 1812127763)) (node (lf 3959840803) (lf 8043600165833586163756) (lf 3959840803) (lf 3959840803)) (node (lf 941365585509941392) (lf 9371981942711529554020) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1859763) (lf 1153035863883120662) (lf 1859763) (lf 1859763))) (node (node (lf 102815008776339) (lf 102263507550266) (lf 102815008776339) (lf 102815008776339)) (node (lf 105016045559979) (lf 918834385179476022) (lf 105016045559979) (lf 105016045559979)) (node (lf 69825364451415) (lf 140752723427366) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304358887647) (lf 972881984123027492) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 2617548835) (lf 119852807929861) (lf 2617548835) (lf 2617548835)) (node (lf 918844288368394372) (lf 1135009369000935482) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108608659657) (lf 140754334498910) (lf 128108608659657) (lf 128108608659657)) (node (lf 3457325) (lf 8191291214212866113584) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 990896383974686776) (lf 1204363)) (node (lf 1368103) (lf 1080989263820882020) (lf 1368103) (lf 1368103)) (node (lf 7047028807) (lf 9298239979323086733370) (lf 7047028807) (lf 7047028807)) (node (lf 811083) (lf 7010555458514021908492) (lf 811083) (lf 811083))) (node (node (lf 13758472331) (lf 3408241) (lf 1044953874765250640) (lf 13758472331)) (node (lf 8707709976289488486564) (lf 1035940075085283404) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232238784527) (lf 131948912230484) (lf 52232238784527) (lf 52232238784527)) (node (lf 141303419363561) (lf 7305631310497920057364) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 47832446984211) (lf 138549069406332) (lf 47832446984211) (lf 47832446984211)) (node (lf 16443187365) (lf 8855355984270085161004) (lf 16443187365) (lf 16443187365)) (node (lf 52232641372183) (lf 124807187382286) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800631) (lf 1153011675298037792) (lf 8523800631) (lf 8523800631))) (node (node (lf 14832378005) (lf 112159246434380) (lf 14832378005) (lf 14832378005)) (node (lf 1564735) (lf 1135007169977679926) (lf 1564735) (lf 1564735)) (node (lf 811075) (lf 124807321976894) (lf 811075) (lf 811075)) (node (lf 3293443) (lf 855787294433984550) (lf 3293443) (lf 3293443)))) (node (node (node (lf 122887) (lf 3457359) (lf 118760008024126) (lf 122887)) (node (lf 7046766631) (lf 1144040757645852677) (lf 7046766631) (lf 7046766631)) (node (lf 5167996995) (lf 981896874993303628) (lf 5167996995) (lf 5167996995)) (node (lf 2056363) (lf 140752253452300) (lf 2056363) (lf 2056363))) (node (node (lf 927828394321764486) (lf 3539321) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11142328850567661961254) (lf 131951999451220) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 113813078204559) (lf 1144046255204073556) (lf 113813078204559) (lf 113813078204559)) (node (lf 9445818464107210014896) (lf 140751985082388) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 2214797333) (lf 1144008872412823596) (lf 2214797333) (lf 2214797333)) (node (lf 93696104730989123407855654) (lf 1026915279752052780) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12765696389844703002650) (lf 124807187480602) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1007675) (lf 1153022670414479392) (lf 1007675) (lf 1007675))) (node (node (lf 122606352326811) (lf 113258758062158) (lf 122606352326811) (lf 122606352326811)) (node (lf 139650796044446) (lf 9371972910223507357750) (lf 139650796044446) (lf 139650796044446)) (node (lf 9003056068993060733092) (lf 1022431477776384068) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3293453) (lf 140752253665318) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1187973) (lf 3359067) (lf 1153030369009254462) (lf 1187973)) (node (lf 15637881001) (lf 981879287370694700) (lf 15637881001) (lf 15637881001)) (node (lf 14698504331) (lf 9298194953222417596492) (lf 14698504331) (lf 14698504331)) (node (lf 16175177933) (lf 7674638246268285353998) (lf 16175177933) (lf 16175177933))) (node (node (lf 14026940559) (lf 3539327) (lf 14026940559) (lf 14026940559)) (node (lf 132503030833321) (lf 1135032461027147876) (lf 132503030833321) (lf 132503030833321)) (node (lf 7583965261) (lf 8486529214475047567450) (lf 7583965261) (lf 7583965261)) (node (lf 111830139851395718072385586) (lf 972878684648570902) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 50031738707979) (lf 1080963975053443126) (lf 50031738707979) (lf 50031738707979)) (node (lf 1515577) (lf 9372080991117006307372) (lf 1515577) (lf 1515577)) (node (lf 14832853197) (lf 1022413883442593828) (lf 14832853197) (lf 14832853197)) (node (lf 9445872513900345000124) (lf 8191291205416773091360) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7010483411371519295630) (lf 125351037140997) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 14161600707) (lf 927843783457488954) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243941) (lf 140751447810128) (lf 62129454243941) (lf 62129454243941)) (node (lf 3162395) (lf 972881984928333872) (lf 3162395) (lf 3162395)))) (node (node (node (lf 9597722763) (lf 3506533) (lf 140752253911108) (lf 9597722763)) (node (lf 11068532859376786292772) (lf 1144014371514466358) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 114912724033677) (lf 1144027563506188366) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735119) (lf 990906276760911886) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013707411) (lf 10603905029) (lf 12013707411) (lf 12013707411)) (node (lf 1466531) (lf 9297978762848117375020) (lf 1466531) (lf 1466531)) (node (lf 1728595) (lf 9298240003512342544486) (lf 1728595) (lf 1728595)) (node (lf 1024117) (lf 140751985098774) (lf 1024117) (lf 1024117))) (node (node (lf 120409073901723) (lf 981886982408585274) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911211163) (lf 8486421108292781178934) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245034143) (lf 1022424879364341808) (lf 122610245034143) (lf 122610245034143)) (node (lf 9445881521099734106334) (lf 120960775913508) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12013854883) (lf 126452897726550) (lf 12013854883) (lf 12013854883)) (node (lf 1026932878649892996) (lf 1035930175722405946) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 132506789388489) (lf 846754804666581004) (lf 132506789388489) (lf 132506789388489)) (node (lf 3440943) (lf 999917876343980080) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 548871) (lf 3424567) (lf 140752253747248) (lf 548871)) (node (lf 55528357437477) (lf 139647037456470) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217785703672605851654) (lf 8486484160886587736122) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1049465172316979368) (lf 7231790286609372577804) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13624270987) (lf 3457383) (lf 1153035867104346182) (lf 13624270987)) (node (lf 97318390292621) (lf 981886983952089146) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306960629901) (lf 8855464089352839921742) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175194319) (lf 999917874062278670) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013756563) (lf 119857371734106) (lf 12013756563) (lf 12013756563)) (node (lf 12550824099) (lf 8043618180232095678508) (lf 12550824099) (lf 12550824099)) (node (lf 6107586627) (lf 1022401787203895308) (lf 6107586627) (lf 6107586627)) (node (lf 7852564565) (lf 972874286870429722) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805797005) (lf 1135009369605242938) (lf 10805797005) (lf 10805797005)) (node (lf 9224227823600260169882) (lf 927841584568451126) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139652943790238) (lf 138003474677808) (lf 139652943790238) (lf 139652943790238)) (node (lf 141304359002353) (lf 846773498109362214) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1597603) (lf 3260741) (lf 1153030368606601272) (lf 1597603)) (node (lf 127005875314855) (lf 1135032458745249799) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027399367) (lf 8043708269816829296716) (lf 14027399367) (lf 14027399367)) (node (lf 1941731) (lf 846777894411108364) (lf 1941731) (lf 1941731))) (node (node (lf 7527046280383705464964) (lf 3359091) (lf 1153043564356943952) (lf 7527046280383705464964)) (node (lf 3288686607) (lf 113260301566030) (lf 3288686607) (lf 3288686607)) (node (lf 100949364644900102929465358) (lf 1080983764853276756) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507191877809) (lf 972878684514353172) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 100615985504407) (lf 927836090298646572) (lf 100615985504407) (lf 100615985504407)) (node (lf 1098981675520901284) (lf 8412643133699505373228) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 103367511432038389123694614) (lf 124807187431444) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17114783927) (lf 1153012774809681952) (lf 17114783927) (lf 17114783927))) (node (node (lf 14832279693) (lf 1035940073541779532) (lf 14832279693) (lf 14832279693)) (node (lf 8523341879) (lf 1080963973643943990) (lf 8523341879) (lf 8523341879)) (node (lf 1859747) (lf 15235481788) (lf 1859747) (lf 1859747)) (node (lf 3383707) (lf 990896382766727206) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1237127) (lf 3342673) (lf 118760544895046) (lf 1237127)) (node (lf 7046832169) (lf 1135039056553410672) (lf 7046832169) (lf 7046832169)) (node (lf 5302214667) (lf 1144026463994560588) (lf 5302214667) (lf 5302214667)) (node (lf 8389533805) (lf 7305631307199385174030) (lf 8389533805) (lf 8389533805))) (node (node (lf 3288473615) (lf 3416479) (lf 3288473615) (lf 3288473615)) (node (lf 1450033) (lf 126454441230422) (lf 1450033) (lf 1450033)) (node (lf 8781587041621250719886) (lf 1135026961187029078) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974965) (lf 972865490508840982) (lf 974965) (lf 974965))) (node (node (lf 12416393367) (lf 918834388602028086) (lf 12416393367) (lf 12416393367)) (node (lf 105015777091735) (lf 8412697176895033917484) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610379350171) (lf 1022407286104293408) (lf 122610379350171) (lf 122610379350171)) (node (lf 2072701) (lf 972881983854592032) (lf 2072701) (lf 2072701))) (node (node (lf 122606352326799) (lf 1080977169327194190) (lf 122606352326799) (lf 122606352326799)) (node (lf 3825606689) (lf 9372026953419035902006) (lf 3825606689) (lf 3825606689)) (node (lf 108203214782563847118798886) (lf 140752723673156) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260687) (lf 990893084902883376) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1384593) (lf 3539291) (lf 999917877283504190) (lf 1384593)) (node (lf 483371) (lf 1144008873956327468) (lf 483371) (lf 483371)) (node (lf 59928820162573) (lf 113255469711438) (lf 59928820162573) (lf 59928820162573)) (node (lf 16980484301) (lf 7010591488410552565774) (lf 16980484301) (lf 16980484301))) (node (node (lf 14027071633) (lf 100066162434102) (lf 14027071633) (lf 14027071633)) (node (lf 131953275011216) (lf 1144046257351671920) (lf 131953275011216) (lf 131953275011216)) (node (lf 132505178595533) (lf 9298194960918998990938) (lf 132505178595533) (lf 132505178595533)) (node (lf 2007219) (lf 7674701301061115166742) (lf 2007219) (lf 2007219))) (node (node (lf 12550660251) (lf 1135007170716205110) (lf 12550660251) (lf 12550660251)) (node (lf 12416639129) (lf 8043618185729653817398) (lf 12416639129) (lf 12416639129)) (node (lf 6376087639) (lf 1022413883576811558) (lf 6376087639) (lf 6376087639)) (node (lf 14093884496544902529086) (lf 8560036937906308562980) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8191210140077751713934) (lf 131950455947348) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 55531042021443) (lf 8855364999165921312826) (lf 55531042021443) (lf 55531042021443)) (node (lf 7584161893) (lf 124809469689950) (lf 7584161893) (lf 7584161893)) (node (lf 3227941) (lf 8560172052492199690288) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 936852088934760504) (lf 1204357)) (node (lf 11342749859) (lf 1080983766262743130) (lf 11342749859) (lf 11342749859)) (node (lf 8486430125394151096454) (lf 8486529196882861523002) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 893027) (lf 1153006176397639692) (lf 893027) (lf 893027))) (node (node (lf 1155085) (lf 3391851) (lf 140751985492038) (lf 1155085)) (node (lf 97318390243469) (lf 1135009371282964538) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132620) (lf 9298194954321929224270) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1974385) (lf 8560289127390813863950) (lf 1974385) (lf 1974385))) (node (node (lf 1243006692703223812) (lf 131951999451141) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12685041829) (lf 9297996777246626889772) (lf 12685041829) (lf 12685041829)) (node (lf 119860928987282) (lf 124807187365900) (lf 119860928987282) (lf 119860928987282)) (node (lf 2023543) (lf 8191291202118238208026) (lf 2023543) (lf 2023543))) (node (node (lf 12684845205) (lf 927853678659469317) (lf 12684845205) (lf 12684845205)) (node (lf 12685107373) (lf 9298086854736732602422) (lf 12685107373) (lf 12685107373)) (node (lf 23623090256) (lf 140754334122032) (lf 23623090256) (lf 23623090256)) (node (lf 141304291885296) (lf 1153018272770555942) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 303109) (lf 3391821) (lf 999917876880851000) (lf 303109)) (node (lf 8486322021408760414342) (lf 1144039658134208519) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14564270277) (lf 112155958083660) (lf 14564270277) (lf 14564270277)) (node (lf 1958115) (lf 140750105968652) (lf 1958115) (lf 1958115))) (node (node (lf 9961593089371192508422) (lf 3252619) (lf 17181671640) (lf 9961593089371192508422)) (node (lf 4228210727) (lf 1080977170870698062) (lf 4228210727) (lf 4228210727)) (node (lf 114912858300559) (lf 1080989262411497556) (lf 114912858300559) (lf 114912858300559)) (node (lf 141303419347121) (lf 118759873478676) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 819738705199775878) (lf 1026915281966759980) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1098981675520786580) (lf 981879282807242796) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 14564262040) (lf 124807187447830) (lf 14564262040) (lf 14564262040)) (node (lf 1693418338862825528) (lf 990888685782564896) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 990879889287708812) (lf 1144026463994478597) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 8523341879) (lf 8486484158687564480566) (lf 8523341879) (lf 8523341879)) (node (lf 107598678076773038304280644) (lf 17181728956) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260681) (lf 8191291208715307974694) (lf 3260681) (lf 3260681)))) (node (node (node (lf 204817) (lf 3473749) (lf 122060287737950) (lf 204817)) (node (lf 12416524455) (lf 1144052852877934716) (lf 12416524455) (lf 12416524455)) (node (lf 13758980291) (lf 9298140910026889052236) (lf 13758980291) (lf 13758980291)) (node (lf 7315693645) (lf 8191075022739054264334) (lf 7315693645) (lf 7315693645))) (node (node (lf 5435957261) (lf 3539325) (lf 5435957261) (lf 5435957261)) (node (lf 7583703081) (lf 1026940572411920474) (lf 7583703081) (lf 7583703081)) (node (lf 1712209) (lf 1144039658134208598) (lf 1712209) (lf 1712209)) (node (lf 974947) (lf 990883187553255446) (lf 974947) (lf 974947))) (node (node (lf 14563877013) (lf 100064618528822) (lf 14563877013) (lf 14563877013)) (node (lf 105015642841239) (lf 8855464070661142249516) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410684874907) (lf 1022425977802244128) (lf 120410684874907) (lf 120410684874907)) (node (lf 208915598884972) (lf 972885282389524512) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 105014032031887) (lf 1135020364855738446) (lf 105014032031887) (lf 105014032031887)) (node (lf 1441185969377509408) (lf 918836584336949306) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 131407143297191) (lf 1044959921408114758) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277077) (lf 936852088397889584) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1646761) (lf 3440993) (lf 140752253861950) (lf 1646761)) (node (lf 12550774955) (lf 100066162016310) (lf 12550774955) (lf 12550774955)) (node (lf 114912724082885) (lf 1080977167783460942) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584211047) (lf 999902480899489806) (lf 7584211047) (lf 7584211047))) (node (node (lf 1543675923) (lf 112160790339660) (lf 1543675923) (lf 1543675923)) (node (lf 3959873587) (lf 7600878308063751618604) (lf 3959873587) (lf 3959873587)) (node (lf 132505178579145) (lf 9372081016405773746266) (lf 132505178579145) (lf 132505178579145)) (node (lf 2056419) (lf 972886381230080022) (lf 2056419) (lf 2056419))) (node (node (lf 12550627467) (lf 918836587625283642) (lf 12550627467) (lf 12550627467)) (node (lf 11585104751532957909018) (lf 9297996782744185028662) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8523604055) (lf 1022425978204897318) (lf 8523604055) (lf 8523604055)) (node (lf 141304358953199) (lf 972878685588095012) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10805829785) (lf 139646903238740) (lf 10805829785) (lf 10805829785)) (node (lf 112713432342723) (lf 1026922976333430842) (lf 112713432342723) (lf 112713432342723)) (node (lf 7584161865) (lf 127558584336488) (lf 7584161865) (lf 7584161865)) (node (lf 3375405) (lf 1153030368069730352) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204359) (lf 3506491) (lf 7305766438277950718008) (lf 1204359)) (node (lf 15369314469) (lf 1144034160575987719) (lf 15369314469) (lf 15369314469)) (node (lf 1646665) (lf 8855473085556978401338) (lf 1646665) (lf 1646665)) (node (lf 1007727) (lf 972865489837752332) (lf 1007727) (lf 1007727))) (node (node (lf 9887797121270128132100) (lf 3539307) (lf 1153043563685855302) (lf 9887797121270128132100)) (node (lf 130304007577741) (lf 112160789938252) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535523139599) (lf 9372081009808703979598) (lf 44535523139599) (lf 44535523139599)) (node (lf 13577312605488510795824) (lf 8191048004439824875540) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1220755) (lf 138549069316101) (lf 1220755) (lf 1220755)) (node (lf 12685090965) (lf 8043699245025388494892) (lf 12685090965) (lf 12685090965)) (node (lf 12544308434414017740820) (lf 124809334849548) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 974903) (lf 140752253567002) (lf 974903) (lf 974903))) (node (node (lf 14832607387) (lf 112155823800327) (lf 14832607387) (lf 14832607387)) (node (lf 16980091053) (lf 1026920777310175286) (lf 16980091053) (lf 16980091053)) (node (lf 23622975520) (lf 124809335210040) (lf 23622975520) (lf 23622975520)) (node (lf 3195139) (lf 8191183122324250886182) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1351813) (lf 3359055) (lf 140752253812792) (lf 1351813)) (node (lf 2751782949) (lf 1135033558861054054) (lf 2751782949) (lf 2751782949)) (node (lf 15638143177) (lf 1080976068271833164) (lf 15638143177) (lf 15638143177)) (node (lf 1859787) (lf 1153035863212032012) (lf 1859787) (lf 1859787))) (node (node (lf 711647915559436422) (lf 3449251) (lf 140753059414120) (lf 711647915559436422)) (node (lf 7449600039) (lf 119857371365460) (lf 7449600039) (lf 7449600039)) (node (lf 122609573945487) (lf 1135033558256894036) (lf 122609573945487) (lf 122609573945487)) (node (lf 132506789224625) (lf 972891878654083092) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1677910037) (lf 1135001673023848492) (lf 1677910037) (lf 1677910037)) (node (lf 34638441930775) (lf 1135001672419541036) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232909905947) (lf 1044959918186889238) (lf 52232909905947) (lf 52232909905947)) (node (lf 1024123) (lf 972878685319659552) (lf 1024123) (lf 1024123))) (node (node (lf 990895282853150860) (lf 113255335444485) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 140200551833759) (lf 8486529194683838267446) (lf 140200551833759) (lf 140200551833759)) (node (lf 9003074085041039229124) (lf 124809066823742) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195149) (lf 1044953871946678310) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1253511) (lf 3424599) (lf 1044957171957956702) (lf 1253511)) (node (lf 15637749925) (lf 927836091842150444) (lf 15637749925) (lf 15637749925)) (node (lf 14698537163) (lf 9298185946023162839116) (lf 14698537163) (lf 14698537163)) (node (lf 7315497005) (lf 1153012773601722382) (lf 7315497005) (lf 7315497005))) (node (node (lf 9731956877) (lf 3441023) (lf 9731956877) (lf 9731956877)) (node (lf 3288703017) (lf 1144034162723766362) (lf 3288703017) (lf 3288703017)) (node (lf 5436465169) (lf 1135039055815114838) (lf 5436465169) (lf 5436465169)) (node (lf 811091) (lf 8191147084731138834454) (lf 811091) (lf 811091))) (node (node (lf 7969822190145161576596) (lf 1026920779659116598) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9076626847213796245654) (lf 9371981911925203976236) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224362949183415074970) (lf 1044959918857977888) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 141304224522429) (lf 8191246169420499304480) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 122606218043535) (lf 119852807913477) (lf 122606218043535) (lf 122606218043535)) (node (lf 13624713411) (lf 8855355991966666555450) (lf 13624713411) (lf 13624713411)) (node (lf 9076843046387410583718) (lf 999913473130086480) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227927) (lf 1044938479454978096) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1812045835) (lf 3391845) (lf 999917877686157380) (lf 1812045835)) (node (lf 837764100167843978) (lf 1035927980457377846) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 121509793849485) (lf 1035941170838683726) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523735143) (lf 990900779202691086) (lf 8523735143) (lf 8523735143))) (node (node (lf 3422773267) (lf 10603888645) (lf 3422773267) (lf 3422773267)) (node (lf 3959840787) (lf 8412535047308448284716) (lf 3959840787) (lf 3959840787)) (node (lf 1080978823360118928) (lf 9298240002412830916708) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1728691) (lf 120960775798806) (lf 1728691) (lf 1728691))) (node (node (lf 120407194820755) (lf 102263641767994) (lf 120407194820755) (lf 120407194820755)) (node (lf 105016045559963) (lf 918834385313693750) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364451407) (lf 103365904982064) (lf 69825364451407) (lf 69825364451407)) (node (lf 141304358887615) (lf 1153030367264423972) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 11208532131) (lf 119852807929863) (lf 11208532131) (lf 11208532131)) (node (lf 8412634141899923931268) (lf 1144016568389894202) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108608659625) (lf 140753059471464) (lf 128108608659625) (lf 128108608659625)) (node (lf 3522861) (lf 8560226095687728234544) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1335435) (lf 3408193) (lf 8191210153817619808312) (lf 1335435)) (node (lf 3691307043) (lf 1080989262411497479) (lf 3691307043) (lf 3691307043)) (node (lf 5436416069) (lf 9372026955618059157562) (lf 5436416069) (lf 5436416069)) (node (lf 811051) (lf 7674638245168773726220) (lf 811051) (lf 811051))) (node (node (lf 112711552835723) (lf 3441009) (lf 140751985573968) (lf 112711552835723)) (node (lf 8707655931444491223180) (lf 1080976071359070284) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 43435743043599) (lf 138546787303508) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192074449) (lf 972865490374623252) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10256632912558071889926) (lf 139648581017726) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 16443187349) (lf 9298077842039919706156) (lf 16443187349) (lf 16443187349)) (node (lf 12618104422856248672326) (lf 1022424877082640398) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7986798679) (lf 6789149504627947126816) (lf 7986798679) (lf 7986798679))) (node (node (lf 12684894349) (lf 981896877879017548) (lf 12684894349) (lf 12684894349)) (node (lf 4228341815) (lf 1144014369366638646) (lf 4228341815) (lf 4228341815)) (node (lf 811043) (lf 124807724630084) (lf 811043) (lf 811043)) (node (lf 3416479) (lf 118759873626150) (lf 3416479) (lf 3416479)))) (node (node (node (lf 188423) (lf 3178833) (lf 999903583498125374) (lf 188423)) (node (lf 3288670245) (lf 1144040758115811430) (lf 3288670245) (lf 3288670245)) (node (lf 6107537483) (lf 1026932871938097228) (lf 6107537483) (lf 6107537483)) (node (lf 1663147) (lf 1153049057351761932) (lf 1663147) (lf 1663147))) (node (node (lf 927828394254614662) (lf 3187075) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11142328842870677880846) (lf 138549069316180) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 122609439662223) (lf 1144052852273938516) (lf 122609439662223) (lf 122609439662223)) (node (lf 8892402629997261095088) (lf 140752253517844) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3825410069) (lf 837769595174993974) (lf 3825410069) (lf 3825410069)) (node (lf 93696104730989123407855638) (lf 1035922479141011500) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12765696389844702937114) (lf 1022421579353014298) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2072827) (lf 855787294031331360) (lf 2072827) (lf 2072827))) (node (node (lf 88521357582479) (lf 981897977524863054) (lf 88521357582479) (lf 88521357582479)) (node (lf 139650796011678) (lf 8855473083357955145782) (lf 139650796011678) (lf 139650796011678)) (node (lf 9003074083391570215076) (lf 124809066872900) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326221) (lf 1153043561538371622) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1253509) (lf 3391835) (lf 972891881472655422) (lf 1253509)) (node (lf 1400875) (lf 1026915283644481580) (lf 1400875) (lf 1400875)) (node (lf 8043708269824413548682) (lf 9371981929517390020684) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175177901) (lf 972874286065123342) (lf 16175177901) (lf 16175177901))) (node (node (lf 10805715085) (lf 125353386082309) (lf 10805715085) (lf 10805715085)) (node (lf 132503030833297) (lf 1144039660281905252) (lf 132503030833297) (lf 132503030833297)) (node (lf 5436448785) (lf 8855464095949909688410) (lf 5436448785) (lf 5436448785)) (node (lf 2023669) (lf 990893083158052886) (lf 2023669) (lf 2023669))) (node (node (lf 1270046982567772170) (lf 1080963975187660854) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 466999) (lf 7527109351664846848054) (lf 466999) (lf 466999)) (node (lf 16980353243) (lf 124807187562532) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513899808129212) (lf 1153035864554209312) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8191075032088930599054) (lf 125353251864660) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 14161633475) (lf 927843783591706682) (lf 14161633475) (lf 14161633475)) (node (lf 7047274597) (lf 140752723771472) (lf 7047274597) (lf 7047274597)) (node (lf 3195163) (lf 990896383437815856) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11476770955) (lf 3539301) (lf 972891882009526342) (lf 11476770955)) (node (lf 11068532859376786292748) (lf 918836589168787514) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 130306960662733) (lf 8412697195586731589710) (lf 130306960662733) (lf 130306960662733)) (node (lf 1040495) (lf 8191291195521168441358) (lf 1040495) (lf 1040495))) (node (node (lf 14161191059) (lf 10603905031) (lf 14161191059) (lf 14161191059)) (node (lf 1466515) (lf 9371765739143089799212) (lf 1466515) (lf 1466515)) (node (lf 5839167571) (lf 9372026979807314968678) (lf 5839167571) (lf 5839167571)) (node (lf 958565) (lf 140752253534230) (lf 958565) (lf 958565))) (node (node (lf 120409073868947) (lf 1026922978548154426) (lf 120409073868947) (lf 120409073868947)) (node (lf 9224227824150620029098) (lf 8855355989767643299894) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140202699612319) (lf 936845486160740400) (lf 140202699612319) (lf 140202699612319)) (node (lf 9445881521099734106302) (lf 999917875538673700) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12013887651) (lf 131950321729622) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 1080966172667199546) (lf 1630279) (lf 1630279)) (node (lf 132506789388457) (lf 972855594232954892) (lf 132506789388457) (lf 132506789388457)) (node (lf 3457327) (lf 1044953872617766960) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 155659) (lf 3473719) (lf 1153043562209460272) (lf 155659)) (node (lf 10773096719422698307588) (lf 1026940570734198874) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 127007486189767) (lf 8855419042361449857082) (lf 127007486189767) (lf 127007486189767)) (node (lf 1080992019110232232) (lf 1153002877862707212) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 11476885643) (lf 3539303) (lf 120960776192070) (lf 11476885643)) (node (lf 95119232770189) (lf 1026922980225876026) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132676) (lf 9298185947122674466894) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718439) (lf 140751985033230) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161240211) (lf 125354929856612) (lf 14161240211) (lf 14161240211)) (node (lf 12550824083) (lf 8412553061706957799468) (lf 12550824083) (lf 12550824083)) (node (lf 6107586579) (lf 1022405085738827788) (lf 6107586579) (lf 6107586579)) (node (lf 16980549861) (lf 1153018271965249562) (lf 16980549861) (lf 16980549861))) (node (node (lf 12684894363) (lf 1135009369000722439) (lf 12684894363) (lf 12684894363)) (node (lf 12685107373) (lf 8043708257722201391158) (lf 12685107373) (lf 12685107373)) (node (lf 1144036915530023070) (lf 1044959919931719728) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 141304291885296) (lf 7674638259462424887334) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 972891881070002232) (lf 7158066364012550996100)) (node (lf 127005875298467) (lf 1135032459483644004) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564270279) (lf 8486430127586663841868) (lf 14564270279) (lf 14564270279)) (node (lf 2056429) (lf 972878683977482252) (lf 2056429) (lf 2056429))) (node (node (lf 1171471) (lf 3391859) (lf 1153049061915164752) (lf 1171471)) (node (lf 4228259879) (lf 981897979068366926) (lf 4228259879) (lf 4228259879)) (node (lf 100949364644899552838074382) (lf 1135026961187029076) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 141303419347177) (lf 990893083023835156) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 100615985488019) (lf 94566926155820) (lf 100615985488019) (lf 100615985488019)) (node (lf 1098981675520901268) (lf 8855364991469339918380) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1777864) (lf 1022424877485293588) (lf 1777864) (lf 1777864)) (node (lf 16577781943) (lf 846773497706709024) (lf 16577781943) (lf 16577781943))) (node (node (lf 14832607381) (lf 1080976069815566412) (lf 14832607381) (lf 14832607381)) (node (lf 1040447) (lf 1135007169977696310) (lf 1040447) (lf 1040447)) (node (lf 1876069) (lf 15235514556) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 1153025969352065062) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1368199) (lf 3375445) (lf 118761215983696) (lf 1368199)) (node (lf 7046897705) (lf 1144046255673950320) (lf 7046897705) (lf 7046897705)) (node (lf 6107521091) (lf 8412697194487219961932) (lf 6107521091) (lf 6107521091)) (node (lf 7584194637) (lf 7674566188674247294990) (lf 7584194637) (lf 7584194637))) (node (node (lf 5435957263) (lf 3441021) (lf 5435957263) (lf 5435957263)) (node (lf 401453) (lf 131951999451222) (lf 401453) (lf 401453)) (node (lf 8781650092566125297806) (lf 1144034160575987798) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 958563) (lf 7674584207470803320854) (lf 958563) (lf 958563))) (node (node (lf 14563877015) (lf 927841587856785462) (lf 14563877015) (lf 14563877015)) (node (lf 135802505339063) (lf 8855419034664868462636) (lf 135802505339063) (lf 135802505339063)) (node (lf 121510733439179) (lf 1022413883174158368) (lf 121510733439179) (lf 121510733439179)) (node (lf 1711436586065756268) (lf 990896382364074016) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 122608365609119) (lf 1135020364117164037) (lf 122608365609119) (lf 122608365609119)) (node (lf 175926021652528) (lf 9372080996614564446262) (lf 175926021652528) (lf 175926021652528)) (node (lf 108203214782563297027211302) (lf 1022431477910601798) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178773) (lf 8560118009296671146032) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1646737) (lf 3318163) (lf 1044953873557291070) (lf 1646737)) (node (lf 352267) (lf 837769596852715574) (lf 352267) (lf 352267)) (node (lf 12249124497688531386436) (lf 981897974504915022) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16980484269) (lf 855787292823371790) (lf 16980484269) (lf 16980484269))) (node (node (lf 14027202705) (lf 102265185673274) (lf 14027202705) (lf 14027202705)) (node (lf 131953274978448) (lf 1144052854421438588) (lf 131953274978448) (lf 131953274978448)) (node (lf 114912858316945) (lf 9371981937213971415130) (lf 114912858316945) (lf 114912858316945)) (node (lf 2023651) (lf 972881983183503382) (lf 2023651) (lf 2023651))) (node (node (lf 14698143899) (lf 1144014369836744758) (lf 14698143899) (lf 14698143899)) (node (lf 101717040758936) (lf 8412553067204515938358) (lf 101717040758936) (lf 101717040758936)) (node (lf 6376087631) (lf 124807187578918) (lf 6376087631) (lf 6376087631)) (node (lf 14093884496544902398014) (lf 1153012775078117412) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1318945) (lf 138547391594580) (lf 1318945) (lf 1318945)) (node (lf 55531042054213) (lf 9298086856935755857978) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129454227529) (lf 127558584303720) (lf 62129454227529) (lf 62129454227529)) (node (lf 3309861) (lf 1153029268558086192) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 118759873773624) (lf 1335429)) (node (lf 11611185315) (lf 1080983766396960858) (lf 11611185315) (lf 11611185315)) (node (lf 1035937878814244998) (lf 8855464078357723643962) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 893003) (lf 6493974566855176880140) (lf 893003) (lf 893003))) (node (node (lf 9887652990688889487364) (lf 3441003) (lf 999920076843630662) (lf 9887652990688889487364)) (node (lf 130304007577765) (lf 1144016570537721914) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854107422429315212) (lf 9371981930616901648462) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129454063665) (lf 1153043559927758862) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10182981044251920580612) (lf 131951999623280) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12685041813) (lf 7600977387255553949740) (lf 12685041813) (lf 12685041813)) (node (lf 1531287650685304900) (lf 1022421578413490188) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1040503) (lf 120960775831578) (lf 1040503) (lf 1040503))) (node (node (lf 14832328853) (lf 927853678659469319) (lf 14832328853) (lf 14832328853)) (node (lf 139100906021037) (lf 9371873831031705026614) (lf 139100906021037) (lf 139100906021037)) (node (lf 23623090208) (lf 124807187726392) (lf 23623090208) (lf 23623090208)) (node (lf 17249059056) (lf 7674674288259443916838) (lf 17249059056) (lf 17249059056)))) (node (node (node (lf 565253) (lf 3440973) (lf 1044953873154637880) (lf 565253)) (node (lf 1035927981128999046) (lf 1144039658738401380) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 15638012101) (lf 981896874993287244) (lf 15638012101) (lf 15638012101)) (node (lf 2056431) (lf 990896381021896716) (lf 2056431) (lf 2056431))) (node (node (lf 87420906365067) (lf 3375481) (lf 140752388292702) (lf 87420906365067)) (node (lf 2886000655) (lf 1135020366399242318) (lf 2886000655) (lf 2886000655)) (node (lf 122609573945543) (lf 1135032458745249876) (lf 122609573945543) (lf 122609573945543)) (node (lf 132507057660081) (lf 140750106034196) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 819742003801809030) (lf 1026915282100977708) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1499191) (lf 1026915279752036396) (lf 1499191) (lf 1499191)) (node (lf 14564262040) (lf 1022424877619511318) (lf 14564262040) (lf 14564262040)) (node (lf 206716105818168) (lf 8191147090228696973344) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 990895282853200020) (lf 1144026464464650316) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 105015911309471) (lf 8855419040162426601526) (lf 105015911309471) (lf 105015911309471)) (node (lf 107598678076773038304280612) (lf 1022424880303865918) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293449) (lf 1153035864956862502) (lf 3293449) (lf 3293449)))) (node (node (node (lf 79791760605869320014184452) (lf 3490133) (lf 17181638844) (lf 79791760605869320014184452)) (node (lf 15637749927) (lf 819749700785061932) (lf 15637749927) (lf 15637749927)) (node (lf 14698520779) (lf 9371927886321861476428) (lf 14698520779) (lf 14698520779)) (node (lf 7315693613) (lf 1153009475066789902) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288604689) (lf 3359103) (lf 3288604689) (lf 3288604689)) (node (lf 401425) (lf 1035947771666677850) (lf 401425) (lf 401425)) (node (lf 5436465229) (lf 1080990361923141718) (lf 5436465229) (lf 5436465229)) (node (lf 974931) (lf 1153012774138593302) (lf 974931) (lf 974931))) (node (node (lf 12416458905) (lf 981884783385329718) (lf 12416458905) (lf 12416458905)) (node (lf 7010591510958326464662) (lf 9298185928430976794668) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675210) (lf 1022431475360464928) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1711436586065756268) (lf 8560172043696106668064) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 122606218076303) (lf 1144027564110495822) (lf 122606218076303) (lf 122606218076303)) (node (lf 4765294659) (lf 8043699252721969889338) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394310) (lf 140752723689542) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3326229) (lf 118759873708080) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7379454317793767374980) (lf 3473761) (lf 1153049060707205182) (lf 7379454317793767374980)) (node (lf 11611234443) (lf 100066162032694) (lf 11611234443) (lf 11611234443)) (node (lf 121510062301387) (lf 1135020364117213262) (lf 121510062301387) (lf 121510062301387)) (node (lf 8523751535) (lf 140750105985038) (lf 8523751535) (lf 8523751535))) (node (node (lf 1812111379) (lf 113260301500421) (lf 1812111379) (lf 1812111379)) (node (lf 3691405347) (lf 819749695819005996) (lf 3691405347) (lf 3691405347)) (node (lf 132505178579089) (lf 8855473108646722584676) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056403) (lf 1153030366324899862) (lf 2056403) (lf 2056403))) (node (node (lf 14698111115) (lf 927843786745823290) (lf 14698111115) (lf 14698111115)) (node (lf 11585104751532957843482) (lf 9371783759039157452854) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8523604047) (lf 124809066627110) (lf 8523604047) (lf 8523604047)) (node (lf 141304358953183) (lf 118759873609764) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 10805829777) (lf 139646433132551) (lf 10805829777) (lf 10805829777)) (node (lf 125907840311491) (lf 1035930175722389562) (lf 125907840311491) (lf 125907840311491)) (node (lf 108807456308923179341512744) (lf 17181925596) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3391789) (lf 972891880533131312) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335431) (lf 3522875) (lf 7674701319752812838968) (lf 1335431)) (node (lf 15369347237) (lf 1144034161180262490) (lf 15369347237) (lf 15369347237)) (node (lf 4899528773) (lf 9298194943326812946490) (lf 4899528773) (lf 4899528773)) (node (lf 909387) (lf 1153009474932572172) (lf 909387) (lf 909387))) (node (node (lf 9887797121270329483268) (lf 3285391) (lf 120960776274000) (lf 9887797121270329483268)) (node (lf 130303739076749) (lf 981896879556739148) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232238784583) (lf 119852807929940) (lf 52232238784583) (lf 52232238784583)) (node (lf 13577312605488242360368) (lf 6051252713483388846100) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1253525) (lf 138549069389948) (lf 1253525) (lf 1253525)) (node (lf 16443220153) (lf 8412634126500250615852) (lf 16443220153) (lf 16443220153)) (node (lf 12544308434414017740820) (lf 140752723214348) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8523800679) (lf 8560289133987883630618) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805747853) (lf 112159246417996) (lf 10805747853) (lf 10805747853)) (node (lf 2072765) (lf 1035927976699134006) (lf 2072765) (lf 2072765)) (node (lf 827491) (lf 1044959920468590648) (lf 827491) (lf 827491)) (node (lf 3227907) (lf 8560118003799113007142) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1613957) (lf 3408207) (lf 1153043562746331192) (lf 1613957)) (node (lf 3288670247) (lf 1135033558256893959) (lf 3288670247) (lf 3288670247)) (node (lf 1663051) (lf 1135019264605585484) (lf 1663051) (lf 1663051)) (node (lf 1859755) (lf 120960775716876) (lf 1859755) (lf 1859755))) (node (node (lf 7600770206283894702214) (lf 3473785) (lf 1153049062854688862) (lf 7600770206283894702214)) (node (lf 7449600015) (lf 125354929586260) (lf 7449600015) (lf 7449600015)) (node (lf 131405666967695) (lf 1144040757645852756) (lf 131405666967695) (lf 131405666967695)) (node (lf 141303419117745) (lf 120960775782420) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 2214797335) (lf 1135001673158066220) (lf 2214797335) (lf 2214797335)) (node (lf 31339772698647) (lf 1144008871808499756) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232909840411) (lf 1022407285701640218) (lf 52232909840411) (lf 52232909840411)) (node (lf 1040507) (lf 990893083829141536) (lf 1040507) (lf 1040507))) (node (node (lf 88521357615247) (lf 113255335444487) (lf 88521357615247) (lf 88521357615247)) (node (lf 105015844192414) (lf 8855464076158700388406) (lf 105015844192414) (lf 105015844192414)) (node (lf 9003074085041039229092) (lf 140752723623998) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244301) (lf 140751985229862) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1384583) (lf 3473751) (lf 140752388063326) (lf 1384583)) (node (lf 12416589993) (lf 94568603877420) (lf 12416589993) (lf 12416589993)) (node (lf 13893197963) (lf 9371972922318135263308) (lf 13893197963) (lf 13893197963)) (node (lf 16175177957) (lf 846773496498749454) (lf 16175177957) (lf 16175177957))) (node (node (lf 10805715087) (lf 3473791) (lf 10805715087) (lf 10805715087)) (node (lf 7583703085) (lf 1035953269224816740) (lf 7583703085) (lf 7583703085)) (node (lf 62127843434513) (lf 1144046255204073558) (lf 62127843434513) (lf 62127843434513)) (node (lf 811059) (lf 1153018271696814102) (lf 811059) (lf 811059))) (node (node (lf 1269787) (lf 1035927978779656246) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651826838) (lf 9298239971626505338924) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956382669815962) (lf 140752723378208) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513900345131228) (lf 8560181050895361425440) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 122608365592727) (lf 119852807913479) (lf 122608365592727) (lf 122608365592727)) (node (lf 14161584323) (lf 9298077849736501100602) (lf 14161584323) (lf 14161584323)) (node (lf 9076870067985174806694) (lf 1022439175163199568) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277079) (lf 140750106263600) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1812062219) (lf 3424613) (lf 1044953873959944260) (lf 1812062219)) (node (lf 1417261) (lf 1080963976731164726) (lf 1417261) (lf 1417261)) (node (lf 121510062301381) (lf 1080977167783477326) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449927759) (lf 1153030365788028942) (lf 7449927759) (lf 7449927759))) (node (node (lf 10134659219) (lf 10603888647) (lf 10134659219) (lf 10134659219)) (node (lf 1499315) (lf 8486322023603420708908) (lf 1499315) (lf 1499315)) (node (lf 1080978823360086160) (lf 9372026978707803340900) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 9224480056518695862450) (lf 999917874599149590) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 102815008776331) (lf 102263641784378) (lf 102815008776331) (lf 102815008776331)) (node (lf 105015911276715) (lf 8043699250522946633782) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825364418639) (lf 124807187660848) (lf 69825364418639) (lf 69825364418639)) (node (lf 141304358756543) (lf 972891879727824932) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 11476967587) (lf 119855827861590) (lf 11476967587) (lf 11476967587)) (node (lf 1026930679425286276) (lf 981886979388653626) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789404873) (lf 5903597691702104670220) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359023) (lf 1153035865627951152) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597579) (lf 3440961) (lf 1153025970560024632) (lf 1597579)) (node (lf 6912663591) (lf 1080989263955099748) (lf 6912663591) (lf 6912663591)) (node (lf 7047028805) (lf 9372080998813587701818) (lf 7047028805) (lf 7047028805)) (node (lf 614443) (lf 990888684440387596) (lf 614443) (lf 614443))) (node (node (lf 11611021453) (lf 3457393) (lf 999920077514719312) (lf 11611021453)) (node (lf 8707709976289488486540) (lf 1135019266887614540) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232104534031) (lf 139646433149012) (lf 52232104534031) (lf 52232104534031)) (node (lf 132507192074417) (lf 8191075026037589147668) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10256777027746147745798) (lf 139648581034110) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16443220133) (lf 9371864818334892130348) (lf 16443220133) (lf 16443220133)) (node (lf 12618104422856248672278) (lf 124809334865934) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986798647) (lf 7305658338692754096160) (lf 7986798647) (lf 7986798647))) (node (node (lf 14832377997) (lf 981896878013235276) (lf 14832377997) (lf 14832377997)) (node (lf 516155) (lf 981884780365398070) (lf 516155) (lf 516155)) (node (lf 1876195) (lf 124807858847814) (lf 1876195) (lf 1876195)) (node (lf 3482023) (lf 120958896881702) (lf 3482023) (lf 3482023)))) (node (node (node (lf 319495) (lf 3211601) (lf 140750240579646) (lf 319495)) (node (lf 3825541157) (lf 1144040757645852679) (lf 3825541157) (lf 3825541157)) (node (lf 5167996939) (lf 1035940071327055948) (lf 5167996939) (lf 5167996939)) (node (lf 9224444023323630321834) (lf 5903624714399380570126) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1187857) (lf 3219847) (lf 1187857) (lf 1187857)) (node (lf 11142328850567661961230) (lf 139648580960340) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 131405532684431) (lf 1026940568519524438) (lf 131405532684431) (lf 131405532684431)) (node (lf 9445818464107209818288) (lf 5903651740395191353366) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 3825475609) (lf 837769595309211702) (lf 3825475609) (lf 3825475609)) (node (lf 105015777091763) (lf 1080958476085805100) (lf 105015777091763) (lf 105015777091763)) (node (lf 12765696388194831515674) (lf 1022424877887946778) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2089211) (lf 936852087324147744) (lf 2089211) (lf 2089211))) (node (node (lf 105014166282391) (lf 1026933973798649934) (lf 105014166282391) (lf 105014166282391)) (node (lf 4228325425) (lf 9298194941127789690934) (lf 4228325425) (lf 4228325425)) (node (lf 1892455) (lf 124809335308356) (lf 1892455) (lf 1892455)) (node (lf 3162383) (lf 1153049059096592422) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1384581) (lf 3440987) (lf 990906279982137406) (lf 1384581)) (node (lf 368683) (lf 1035922482899238956) (lf 368683) (lf 368683)) (node (lf 1679437) (lf 9298239989218691383372) (lf 1679437) (lf 1679437)) (node (lf 16980484325) (lf 990888684574605326) (lf 16980484325) (lf 16980484325))) (node (node (lf 11879456909) (lf 94568603549701) (lf 11879456909) (lf 11879456909)) (node (lf 97318323159184) (lf 1080990365010231398) (lf 97318323159184) (lf 97318323159184)) (node (lf 7583965257) (lf 9298185953719744233562) (lf 7583965257) (lf 7583965257)) (node (lf 2056437) (lf 8191183113528157863958) (lf 2056437) (lf 2056437))) (node (node (lf 1270064574753816586) (lf 1135007169977434117) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 466985) (lf 7600896327959819272246) (lf 466985) (lf 466985)) (node (lf 16980353229) (lf 1022424878559035428) (lf 16980353229) (lf 16980353229)) (node (lf 9335178535360133824700) (lf 120960775880736) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8191210140627843104918) (lf 125353386082388) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8338874188302428700867) (lf 8043708259921224646714) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7584161895) (lf 140754334384208) (lf 7584161895) (lf 7584161895)) (node (lf 3244315) (lf 1153025970023153712) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13624254603) (lf 3359079) (lf 990906280519008326) (lf 13624254603)) (node (lf 11068532857727317475340) (lf 927843788423544890) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121510062301325) (lf 8855419053356566134862) (lf 121510062301325) (lf 121510062301325)) (node (lf 909391) (lf 8560226076996030562318) (lf 909391) (lf 909391))) (node (node (lf 10403111059) (lf 10604306518) (lf 10403111059) (lf 10403111059)) (node (lf 12550856883) (lf 7527109346167288709164) (lf 12550856883) (lf 12550856883)) (node (lf 6107603027) (lf 9372081023002843512934) (lf 6107603027) (lf 6107603027)) (node (lf 958549) (lf 1153049058022850582) (lf 958549) (lf 958549))) (node (node (lf 120409073868939) (lf 1080966174076698682) (lf 120409073868939) (lf 120409073868939)) (node (lf 9224227824150620029082) (lf 9298077847537477845046) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202699514015) (lf 124809066709040) (lf 140202699514015) (lf 140202699514015)) (node (lf 9445881521099733975230) (lf 140751985213476) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8338730055520019054755) (lf 131950455947350) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 47834058006599) (lf 1135009369000951866) (lf 47834058006599) (lf 47834058006599)) (node (lf 1080992019110461640) (lf 1152999579327774732) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3522863) (lf 140751985311792) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506487) (lf 1153049059767681072) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 1026940570868416602) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127007486173379) (lf 9298140900131284402234) (lf 127007486173379) (lf 127007486173379)) (node (lf 1080992018976014504) (lf 7674521151578461880332) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 13624369291) (lf 3260777) (lf 999917877820375110) (lf 13624369291)) (node (lf 103915460059277) (lf 1035930179480633402) (lf 103915460059277) (lf 103915460059277)) (node (lf 8117504253868195217548) (lf 9371972923417646891086) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911055) (lf 999920073085534222) (lf 16040911055) (lf 16040911055))) (node (node (lf 7748434236364146507923) (lf 125354929872996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685090995) (lf 8486340038001930223660) (lf 12685090995) (lf 12685090995)) (node (lf 14698569923) (lf 1022407284762116108) (lf 14698569923) (lf 14698569923)) (node (lf 2072821) (lf 118759873527834) (lf 2072821) (lf 2072821))) (node (node (lf 14832378011) (lf 1144016568860000314) (lf 14832378011) (lf 14832378011)) (node (lf 1548475) (lf 8412643139197063512118) (lf 1548475) (lf 1548475)) (node (lf 139652943691934) (lf 140749300326448) (lf 139652943691934) (lf 139652943691934)) (node (lf 141304291885296) (lf 8191147093527231856678) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 106501) (lf 3342663) (lf 1153035866164822072) (lf 106501)) (node (lf 819747502366670982) (lf 1144039658134208517) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 15638012103) (lf 8855365009061525962828) (lf 15638012103) (lf 15638012103)) (node (lf 1941707) (lf 118759873413132) (lf 1941707) (lf 1941707))) (node (node (lf 5301739535) (lf 3424627) (lf 122060556402782) (lf 5301739535)) (node (lf 3288653839) (lf 1026933975342153806) (lf 3288653839) (lf 3288653839)) (node (lf 114912858300615) (lf 1144034160575987796) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507057856721) (lf 8191183112428646236180) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 6715326495144419672198) (lf 94567060373548) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1098979476094877844) (lf 9298086849239174463532) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 14564262040) (lf 124809066479636) (lf 14564262040) (lf 14564262040)) (node (lf 139654554501302) (lf 7674638256163890004000) (lf 139654554501302) (lf 139654554501302))) (node (node (lf 14832607373) (lf 1135019265209892940) (lf 14832607373) (lf 14832607373)) (node (lf 4228341815) (lf 1144014369366655030) (lf 4228341815) (lf 4228341815)) (node (lf 59930430971973) (lf 124809469460574) (lf 59930430971973) (lf 59930430971973)) (node (lf 3211529) (lf 1153030367398641702) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1630343) (lf 3391829) (lf 1044949475376562256) (lf 1630343)) (node (lf 11342766245) (lf 1144046255808168048) (lf 11342766245) (lf 11342766245)) (node (lf 6107521035) (lf 8486484170782192386124) (lf 6107521035) (lf 6107521035)) (node (lf 7584194605) (lf 972865489971970062) (lf 7584194605) (lf 7584194605))) (node (node (lf 2214731789) (lf 3473789) (lf 2214731789) (lf 2214731789)) (node (lf 7583703085) (lf 138549069316182) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092566125265038) (lf 1080989262411497558) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 958547) (lf 7305658333195195957270) (lf 958547) (lf 958547))) (node (node (lf 10805780629) (lf 100061195714565) (lf 10805780629) (lf 10805780629)) (node (lf 101717107859607) (lf 9371927868729675431980) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733373595) (lf 124807187529760) (lf 121510733373595) (lf 121510733373595)) (node (lf 1711436586065756268) (lf 1153025968949411872) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 105014032031895) (lf 1135020364721520718) (lf 105014032031895) (lf 105014032031895)) (node (lf 175926021652512) (lf 7600977394952135344186) (lf 175926021652512) (lf 175926021652512)) (node (lf 131407277777095) (lf 124809066889286) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195157) (lf 1153022671488221232) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1384601) (lf 3375457) (lf 140751985426494) (lf 1384601)) (node (lf 3959775243) (lf 918834390145531958) (lf 3959775243) (lf 3959775243)) (node (lf 12249124497688531386380) (lf 1026933971449708622) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15906480301) (lf 118759873429518) (lf 15906480301) (lf 15906480301))) (node (node (lf 7674638256168252850316) (lf 102265185689658) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1080961228892078224) (lf 6863008545114027376684) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132505178595529) (lf 9298239996915272777818) (lf 132505178595529) (lf 132505178595529)) (node (lf 2023635) (lf 990896381692985366) (lf 2023635) (lf 2023635))) (node (node (lf 12550627475) (lf 1144014369970962486) (lf 12550627475) (lf 12550627475)) (node (lf 1531963) (lf 8486340043499488362550) (lf 1531963) (lf 1531963)) (node (lf 8523604059) (lf 1022421580158320678) (lf 8523604059) (lf 8523604059)) (node (lf 14093884496544365527102) (lf 7674638258362913259556) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 270361) (lf 138547525812308) (lf 270361) (lf 270361)) (node (lf 55531042086981) (lf 102260353433658) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258185) (lf 17181728984) (lf 7047258185) (lf 7047258185)) (node (lf 3211559) (lf 8191246178216592326704) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597573) (lf 3440955) (lf 999902483718062136) (lf 1597573)) (node (lf 15369281699) (lf 1135026961791287386) (lf 15369281699) (lf 15369281699)) (node (lf 1035941177416278150) (lf 9298185936127558189114) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 892971) (lf 846764700271378444) (lf 892971) (lf 892971))) (node (node (lf 9887797105876965343236) (lf 3457387) (lf 140752253927494) (lf 9887797105876965343236)) (node (lf 103915728511117) (lf 927853684028194892) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898083468) (lf 9298239990318203011150) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13577312605488510992464) (lf 1153049057485979662) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1243039678253408260) (lf 131951999451143) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 12013838485) (lf 918828887621337132) (lf 12013838485) (lf 12013838485)) (node (lf 1531270608053633044) (lf 1022424876948422668) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 974951) (lf 999917874867585050) (lf 974951) (lf 974951))) (node (node (lf 12684845197) (lf 927853682484691020) (lf 12684845197) (lf 12684845197)) (node (lf 16980091067) (lf 100061330178102) (lf 16980091067) (lf 16980091067)) (node (lf 193520355377184) (lf 1022424879901212728) (lf 193520355377184) (lf 193520355377184)) (node (lf 17249042672) (lf 972878685722312742) (lf 17249042672) (lf 17249042672)))) (node (node (node (lf 1155205) (lf 3457357) (lf 140751985377336) (lf 1155205)) (node (lf 1035927981061849222) (lf 1080990363466727526) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14564335817) (lf 1026932871938080844) (lf 14564335817) (lf 14564335817)) (node (lf 1958091) (lf 1153030365653811212) (lf 1958091) (lf 1958091))) (node (node (lf 113810124972175) (lf 3408249) (lf 140753059381352) (lf 113810124972175)) (node (lf 4228210703) (lf 1144027565653999694) (lf 4228210703) (lf 4228210703)) (node (lf 114912858267791) (lf 1144039658134208596) (lf 114912858267791) (lf 114912858267791)) (node (lf 141303419314385) (lf 990896381558767636) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 819742003734659206) (lf 1035922481355735084) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 31339772796951) (lf 1035922479140995116) (lf 31339772796951) (lf 31339772796951)) (node (lf 14564262040) (lf 1022425977131155478) (lf 14564262040) (lf 14564262040)) (node (lf 206716105719864) (lf 1153018272367902752) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 990895282853200012) (lf 1144026463994478599) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 140200551866551) (lf 9298140897932261146678) (lf 140200551866551) (lf 140200551866551)) (node (lf 107598678076771388835266596) (lf 936853182742134846) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326217) (lf 120960775929894) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1106053) (lf 3359063) (lf 122060556173406) (lf 1106053)) (node (lf 11879653541) (lf 837764099294576684) (lf 11879653541) (lf 11879653541)) (node (lf 13758980235) (lf 8486529206778466173004) (lf 13758980235) (lf 13758980235)) (node (lf 8389501005) (lf 7305658328797149446158) (lf 8389501005) (lf 8389501005))) (node (node (lf 5436088337) (lf 3383707) (lf 5436088337) (lf 5436088337)) (node (lf 925745) (lf 1080983767940464730) (lf 925745) (lf 925745)) (node (lf 62127843434573) (lf 1135033558256894038) (lf 62127843434573) (lf 62127843434573)) (node (lf 974899) (lf 846773497035620374) (lf 974899) (lf 974899))) (node (node (lf 14563942553) (lf 1026920777309929477) (lf 14563942553) (lf 14563942553)) (node (lf 9076653869361651925158) (lf 9371972904725949218860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675162) (lf 124809066577952) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719069) (lf 7674737335355692335136) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 122608365592731) (lf 8926183508) (lf 122608365592731) (lf 122608365592731)) (node (lf 5033730115) (lf 8412634134196832010298) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266394278) (lf 118761215254608) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162391) (lf 120958896963632) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1138699) (lf 3490145) (lf 972891881875308612) (lf 1138699)) (node (lf 12550758563) (lf 981884784928833590) (lf 12550758563) (lf 12550758563)) (node (lf 114912724082829) (lf 1144027563506171982) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211023) (lf 990896381156114446) (lf 7584211023) (lf 7584211023))) (node (node (lf 3422724115) (lf 113260301500423) (lf 3422724115) (lf 3422724115)) (node (lf 3691405331) (lf 819749695953223724) (lf 3691405331) (lf 3691405331)) (node (lf 1080978823360118984) (lf 9298194966416557129828) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1859795) (lf 972891878788300822) (lf 1859795) (lf 1859795))) (node (node (lf 14698373275) (lf 927843786880041018) (lf 14698373275) (lf 14698373275)) (node (lf 94905178124557991190806554) (lf 7600977392753112088630) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52232909938767) (lf 1044959919260631078) (lf 52232909938767) (lf 52232909938767)) (node (lf 141304358953151) (lf 999902482375884836) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 88521290481808) (lf 139647037456468) (lf 88521290481808) (lf 88521290481808)) (node (lf 125907840344261) (lf 1080966172667183162) (lf 125907840344261) (lf 125907840344261)) (node (lf 132506789404901) (lf 140752723886174) (lf 132506789404901) (lf 132506789404901)) (node (lf 3440941) (lf 990906279042613296) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 972881985465204792) (lf 1597575)) (node (lf 8412490009117514285188) (lf 1035953267681312868) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436416071) (lf 9371981919621785370682) (lf 5436416071) (lf 5436416071)) (node (lf 909355) (lf 846773496364531724) (lf 909355) (lf 909355))) (node (node (lf 11610988683) (lf 3375473) (lf 999917878491463760) (lf 11610988683)) (node (lf 6936768500368374268044) (lf 1026932875830526028) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535523106831) (lf 125351037157460) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312604388730732592) (lf 6493974571253223391252) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1237015) (lf 138549069316103) (lf 1237015) (lf 1237015)) (node (lf 12416491669) (lf 8486421102795223040044) (lf 12416491669) (lf 12416491669)) (node (lf 1531287650685190164) (lf 1022408384407977998) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 8523800663) (lf 7674584212968361459744) (lf 8523800663) (lf 8523800663))) (node (node (lf 12684894357) (lf 112159112216652) (lf 12684894357) (lf 12684894357)) (node (lf 16980091053) (lf 1080963973643927606) (lf 16980091053) (lf 16980091053)) (node (lf 843875) (lf 140752723574840) (lf 843875) (lf 843875)) (node (lf 3260675) (lf 1153022670817132582) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1105927) (lf 3440975) (lf 936853188714823742) (lf 1105927)) (node (lf 3825541159) (lf 1135033558995271782) (lf 3825541159) (lf 3825541159)) (node (lf 5302231115) (lf 1144026463994544204) (lf 5302231115) (lf 5302231115)) (node (lf 2056395) (lf 140751985016844) (lf 2056395) (lf 2056395))) (node (node (lf 927820697673220230) (lf 3506553) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11142112670088564097038) (lf 126454441230420) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 122609439695047) (lf 1135039055815114836) (lf 122609439695047) (lf 122609439695047)) (node (lf 9445818464107210014928) (lf 999917874464931860) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 3825410071) (lf 1144008872278605868) (lf 3825410071) (lf 3825410071)) (node (lf 34638307581975) (lf 981879282807259180) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696389844703002698) (lf 1022413882771505178) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1007707) (lf 8560118000500578123808) (lf 1007707) (lf 1007707))) (node (node (lf 105014166282395) (lf 113258758045774) (lf 105014166282395) (lf 105014166282395)) (node (lf 139650796044470) (lf 9298185933928534933558) (lf 139650796044470) (lf 139650796044470)) (node (lf 8707908163813707907236) (lf 1022425980218163268) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3260685) (lf 999920074696146982) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1646727) (lf 3490135) (lf 990900782423916606) (lf 1646727)) (node (lf 15637815465) (lf 94568603893804) (lf 15637815465) (lf 15637815465)) (node (lf 14698504387) (lf 8855473095452583051340) (lf 14698504387) (lf 14698504387)) (node (lf 16980517101) (lf 7010555459613533536270) (lf 16980517101) (lf 16980517101))) (node (node (lf 11879456911) (lf 3506559) (lf 11879456911) (lf 11879456911)) (node (lf 7583703057) (lf 1080989265498603620) (lf 7583703057) (lf 7583703057)) (node (lf 5436448841) (lf 1144052852273938518) (lf 5436448841) (lf 5436448841)) (node (lf 679987) (lf 7674674279463350894614) (lf 679987) (lf 679987))) (node (node (lf 50031738707987) (lf 1035927978913873974) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076653868811560468630) (lf 9372026947921477763116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053766861) (lf 140754333990944) (lf 139103053766861) (lf 139103053766861)) (node (lf 9445872513900345131196) (lf 972891879459389472) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 122608365592719) (lf 119855827861588) (lf 122608365592719) (lf 122608365592719)) (node (lf 13624729795) (lf 9371864826031473524794) (lf 13624729795) (lf 13624729795)) (node (lf 1908841) (lf 1044959922079203408) (lf 1908841) (lf 1908841)) (node (lf 3326231) (lf 7674701315354766327856) (lf 3326231) (lf 3326231)))) (node (node (node (lf 5033385995) (lf 3457381) (lf 140751985475652) (lf 5033385995)) (node (lf 26941055082509) (lf 1135007172259708982) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323589) (lf 1135020364117229646) (lf 130306155323589) (lf 130306155323589)) (node (lf 909415) (lf 972891878251429902) (lf 909415) (lf 909415))) (node (node (lf 10403094675) (lf 10604306516) (lf 10403094675) (lf 10403094675)) (node (lf 1532083) (lf 8855256905078282829868) (lf 1532083) (lf 1532083)) (node (lf 1080978823225868432) (lf 9372081021903331885156) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2007157) (lf 1044953870872936470) (lf 2007157) (lf 2007157))) (node (node (lf 120407194820747) (lf 981886982274367546) (lf 120407194820747) (lf 120407194820747)) (node (lf 105015911276699) (lf 8412634131997808754742) (lf 105015911276699) (lf 105015911276699)) (node (lf 140202699612367) (lf 138001327194160) (lf 140202699612367) (lf 140202699612367)) (node (lf 140204310257855) (lf 1153035864822644772) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 11476983971) (lf 125353386082390) (lf 11476983971) (lf 11476983971)) (node (lf 1026932878448541828) (lf 1026922976333447226) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132506789404841) (lf 6493893502061884063756) (lf 132506789404841) (lf 132506789404841)) (node (lf 3408175) (lf 120960776011824) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1335443) (lf 3522881) (lf 972886383511781432) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 1135032458745249797) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047094345) (lf 927853679062138956) (lf 7047094345) (lf 7047094345)) (node (lf 109412288176133264657432618) (lf 8191147079233580695564) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13758505101) (lf 3482023) (lf 140752254009424) (lf 13758505101)) (node (lf 8707709974640019669132) (lf 1144026466142371916) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232104501263) (lf 1026940568519524436) (lf 52232104501263) (lf 52232104501263)) (node (lf 141303419363537) (lf 1153009475469443092) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10256777044238889312262) (lf 819749699107340332) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 16443023509) (lf 927836087010312236) (lf 16443023509) (lf 16443023509)) (node (lf 12618104419007622332438) (lf 140752723230734) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7986667575) (lf 990883188224344096) (lf 7986667575) (lf 7986667575))) (node (node (lf 14832607393) (lf 1026932871938015237) (lf 14832607393) (lf 14832607393)) (node (lf 8523341883) (lf 1026920777310191670) (lf 8523341883) (lf 8523341883)) (node (lf 1892579) (lf 124808529936464) (lf 1892579) (lf 1892579)) (node (lf 3514795) (lf 999902482510102566) (lf 3514795) (lf 3514795)))) (node (node (node (lf 581639) (lf 3244369) (lf 936856487249707076) (lf 581639)) (node (lf 7046766629) (lf 1144040758250029158) (lf 7046766629) (lf 7046766629)) (node (lf 5302214723) (lf 1080976068271849548) (lf 5302214723) (lf 5302214723)) (node (lf 1941613) (lf 1153003977508569102) (lf 1941613) (lf 1941613))) (node (node (lf 1140973581) (lf 3375485) (lf 1140973581) (lf 1140973581)) (node (lf 11142328850567661928462) (lf 119857371365462) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 8781650092566125297862) (lf 1035947767908483158) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9445818464106941382832) (lf 7674539171474529533974) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10268893333) (lf 918834384642424837) (lf 10268893333) (lf 10268893333)) (node (lf 101717107957911) (lf 1135001672419557420) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825607806998102042) (lf 124809066528794) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2056411) (lf 118759873576992) (lf 2056411) (lf 2056411))) (node (node (lf 122606352326807) (lf 1035941173053407310) (lf 122606352326807) (lf 122606352326807)) (node (lf 4228325409) (lf 9371981917422762115126) (lf 4228325409) (lf 4228325409)) (node (lf 57731273252903) (lf 1022439174357893188) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211535) (lf 846777896827027504) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1646725) (lf 3473755) (lf 1153035866567475262) (lf 1646725)) (node (lf 3959791659) (lf 1080958479173025836) (lf 3959791659) (lf 3959791659)) (node (lf 44535388921869) (lf 9372026965513663807564) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906676941) (lf 8191147080333092323342) (lf 15906676941) (lf 15906676941))) (node (node (lf 14026940557) (lf 94568603549703) (lf 14026940557) (lf 14026940557)) (node (lf 131953275011240) (lf 1135033560538775654) (lf 131953275011240) (lf 131953275011240)) (node (lf 7583965201) (lf 9371972930014716657754) (lf 7583965201) (lf 7583965201)) (node (lf 2007267) (lf 1153022669743390742) (lf 2007267) (lf 2007267))) (node (node (lf 10671579283) (lf 1135007170581987382) (lf 10671579283) (lf 10671579283)) (node (lf 466969) (lf 837769591886659638) (lf 466969) (lf 466969)) (node (lf 138553297944780) (lf 124809335046180) (lf 138553297944780) (lf 138553297944780)) (node (lf 2089087) (lf 140751985180704) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140627843104910) (lf 126452897726548) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1613893) (lf 8412643141396086767674) (lf 1613893) (lf 1613893)) (node (lf 7047274569) (lf 15235514584) (lf 7047274569) (lf 7047274569)) (node (lf 3277083) (lf 7305793455477668479024) (lf 3277083) (lf 3277083)))) (node (node (node (lf 10403045515) (lf 3408231) (lf 8191291226307494019142) (lf 10403045515)) (node (lf 97318390292645) (lf 102265185271866) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323533) (lf 9298140911126400680014) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175194343) (lf 1153035863346249742) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013723795) (lf 119857371365381) (lf 12013723795) (lf 12013723795)) (node (lf 12282388643) (lf 7600896322462261133356) (lf 12282388643) (lf 12282388643)) (node (lf 5704933395) (lf 9372081028500401651824) (lf 5704933395) (lf 5704933395)) (node (lf 8389566565) (lf 972865490777276442) (lf 8389566565) (lf 8389566565))) (node (node (lf 8043618172539877081226) (lf 1080966174210916410) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9224227824150619963546) (lf 9371864823832450269238) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139652943790286) (lf 120958091026480) (lf 139652943790286) (lf 139652943790286)) (node (lf 9445881521099197104318) (lf 1153049058962374692) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1351717) (lf 138546787303431) (lf 1351717) (lf 1351717)) (node (lf 56630151028807) (lf 1144016568389910586) (lf 56630151028807) (lf 56630151028807)) (node (lf 1080992019110461608) (lf 5903624713299868942348) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3359031) (lf 999920075367235632) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p38398 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x473e20085c0a39b138c26151cb858a0f228e4c4490909471e216806ca38b132c2eb86b6a3871d0485f838121820c0c1829184a383195c3c647d991761f623d5c7ab009942fe3a0863b04de09c485f488b886601b241ac88b118620d28dfc5010a3946f62e48602a377196435b51b98dd20dea8dbc66d0ec1223e447861ea36b1a043bc51838e821bcc1818305230615528d9c7410a9e1bcc1c1479b8f3623028d8c1630a5146be33380a1053946b646788588ecf1cd43b351ab8e8209c40be8380a35319e43b351078e82441a8d3c6810efd46963998651058a1d2c1e491a39182230c40d4833a18620ca437c7190ec91e7e3cf886ea34303f409745298e820bf41d6837c8a4b14940348528a33f1d041d88780a33b02bc16e42e384ae0b7216fc2e300c60b7a8cdc0a509891e8e42c87a3112e1a4a8ccc67b0e6a1c641d58762a32f1a0c31e519588aa114401247458e6a1d143fe91938e6a1c5433987628b8b165c2e251638892458a8c8c24d048e16d2414c467228620a4369918f8f46222430f518d8c3e0ae444588c30fed462e30f88bf119e22228c4c59f0b4608a2430c79f10c1461e2b984410cf21cd436186c70ec213cc29b485b9186216a8c2c4592307115c0125181889e112c012517f8ec213ce279885aa2fb1bd48bdc08707b604140125179871a199414c517785aa1a428bad15911a545ce2d085a3004945c638b85750ec120be44f882ea2df132c262516d8d2245ae46088c3113145a68648896a2cf1fd48b2c8cf112d458e333911ca2c319b48afc7350ec5457616a8692a2b71674382865d0b691ff689c88cc8f431e843fe479d8e6a1e728acc8b31101455e13182b8a1a7434c30f5155880217128a9c883113e21528a8c0dd05c91e7612e83a50f391fee30f885f113e223a3cec76911aa1e743fd82c50571453e050829ea29b0bac1b442a38c1e187434982a30945452e13182eb06dd452632191478e661d128a2c42b0a5d1d8639a8760a28714dc233914190b2233c414513f89a21a4a89ec263059e0ae289dc8592273233c45f5137913e1fea89ac73504c60ea416087690ff6227c46a4227808a089a3d5c8950f5544ce18086f502020d42195c3d108150c8619086e3065544c60228249044d44be1a2836481f303ec07c86f4a25b0bdc1bd512b85ea0d427a8cf51082e3d5a894c031029201b22e5c59f0b9618f2893c1f3042e1c24192512583e6085a891c04707ae11242044f55808a09a41144f4d8492091c14c4f499e923d5420a8f4c9e93106420e8f48a2430de40fb8272896f12dc88f840f081a12b41e88484a23f10842118484896f12dc85d511d8e8209ac31e511b8d0e112431e5119808a092c0365117889a18f288ac6af09ed444e023842700d944462cf873d0e421bd2887c181030a0ca23f0c8bd0fc1442e123910aa21b05340f7510b808a07cc1155109808a092411650fd8f461d3645f874ca1f718343a650f784d60a7c0c88380a1e71cec32e87050ead43c6218806c8c17182c3a688bf0f46202c45183690c361b62305c60b0c1e1b641b488a71166203a876c0610a4d2246418861f0f3e22420bbc4fb0a3505ce0b98177004943ae467880aa18b43bc2c550c3919e219a279c79b11a113be277806509e542f6266843708cd414685e855499131cd41d4867b04c61d9c873836c96a333ec5a888bf0f46233487e4b5196a233e467d8735191232c2676c2f706513226380874896a333ec5a8873b0cca0e5c64486f70e0a33b465890510f1a1d6a828c55b0aba43146708c5710b213f41f387a3108a1432644cb5119f61cd4332873b072e43c43ae90c510b61e6c46890f696a32d448758cf921f61e8c4338cfb15ba43c48288ce10ab6059439d90c30af232242ad858b099a315c1ca90eca1871544226845318ae4384644505196a243ac67c8add19f61cd42b3839520a2431442d879b11a2430c1cc867b0ecd430e862885b0f36234439d90c31826097c430879f1026216c3cd88d121e516ce2ce85b2a0a341445a8510786fa0dfc37186290eb941468758cf9072a1e3482850ff8fa622ac3e050c38e6a430c87f50f3873e43ca882c1ff058609e2881c2c304f543ae3288cfb21f61e8c45f873521d61d1a880c73f089a154a87dccfb119a43c487d50ff82c60df287ed0f121f143ee67d90f98e6a43de33d83a50ecd43d639a867908821d843668536a1e71cd41b486cf0eca43c62b58ccca1db1cec331844d0eba1b842a950c58e6a156c6708567218a43b240fc7a1103d43be8648866a1db156c2ae8ce118ae10ec29b50eb8e0232c2874c74b0c1e0da2871c3ed0049203639a90e30f4622fc86f880d0f3623443b287670d8618243a350df86d61b2486f50e791a24396461880ca1c71cd440588cd06d61b3c3b250e1899a162a86fc36d0c1e1d1a86ec42d0c09436e39a885910b61e8c3cd88bf11a21d143048760a1b309ac1bf50d78e6a1d94468879b10b610ec32990d70da614da86bc7350cf609743b190d58c3e2344869c8c31115434637c864f0e8d433e39b84fd0a6d4336162867b074a0f143b190cb9032432646788cca18f19443a550c589fa32c2861c2fd17761c641d58764a183154c3798380a17f154c85ec5070a12009285dc3d7082142e63918780a16f15a421b8401094117fe030806705cd17f62fe806b0bfd) (ReplayFast.packedGroup 6 0xe9c8a5486f8e6a21ba1b6c73906d916ae2ca85aa821700a408545c18b2e1702103c02b040d08260158208840b00ac10243e9805a0fa2048c0270121024e0138092811b009c046408f804e023a04ac0270129047601d811c824300ec090411f8076047a08dc03b023502ae01c80aa843f00f410f410f8052043a086c0290219100e01f84028ecb1cd43b245c38b2e170a3f6c8c30fd920ae461882a908f230c4234873918621ca3d7c8cf0f5d21c6467887c909f233c42747ff919e1ffa003c895000d208e44a88228f6f22543db4841912a221a3e1c8950f85208644a88408f2b22ac3ca47d391561f4a3e4c8ab0f91202641088088fe720843f9485790e2215a426c871109920c64388830911b227c4474875913e2272432c8b3116121264598848904b22cc43a4817902e2092421c8171085209e40b88268fd321943f447e590ca1f923c9c8bd0f251f6e45e87da8f2322ec3c846d991521b623d7c8a30db1187e449861e8f5b223430f404d8f5e01323d3c7ad00991e963d3804c8f2f1e9402640078f2e001a3ccc799000d1e563ca80068f271e4c003527f87ce192c381846901160a7c0ff85aea3531cd48d443698e720da21b7c73906dd0dae39c836a8e971ccc3a550d18e6643423b4c7350ed114ee39b853a8a7f1cdc29f45378e6e14da29cc7370a7114f639b853c8b5b16542d645af8b2a16ba90ac043242948ce39e9232a463167c918526389c6498a92ec65924b943663a090d8a34f1cf48d351b58e7a46d28f9c57723e549f61238226a32316748c8432b808e0caa8bcc26b22f1468602191a0a2e319e48b8512d8e8244b2892c24722494486042912084530114114422b808a08aa117c045045d1036023840c8823011c208440b808e102a204c0470811103e023840ea177011c85d477d8e7a1df23bdc73d0ef51dfe39e877e8ef31cf43bc47818e7a1e0285cc73d217108b6022822c842f00cc10b45518e7e15422a7c73f0a9d0e0e3a083828aab1cfc2aa454d8e7e15322a9c73f0aa51d6639d875883fb168c0fe43dd8b420f7205bc041016d02ee02080ba8bab167c2ea4129808604a2095c043025504be021812e825b010c09640b9808202e2059c041016502d602080b4814700bc05141278086049a2dac59d0b6916e62ce85b88ba7167c2e945d18b3e17422e7c59f0b9d17362cf85cc87e700d41f943f1806a0fc21fbc03507ed0fd601a83f487f300d41fc437b8e820dea1bec74106f90dfe3a0837e87031d041c045b78b3a16da2ddc59d0b751d7639d875c8eb71cec3ad47578e761d5a3aac73b0ea949ae399926aa3a31cfc8e85189808a462241ac8350c3d1e463c88006a4f702cc04080830c7949e6026810b0f8e1e9a93bc2cf058a2d5293ac40d0b420f6437a52738dea041c938c6350c6602248b95011869e07541a94f419e8240441e18fd4a4df0064285526d8ce6170a935c7370e72301a934caad0aea2b1a251c437099a128a738ce71054e3e92933c56d0ad631da909c01d08aa484a932c45501620222931c68324c31124262525f808601141ab525d8d06138c35e480b8e66202a92cc5970cee1c7492c525b8dfe495e13191d58752495a3f8c89f0fe209e2460d1d51181496610e85c2a4af19ec3a3c7330e8d1d36399874ca4ab1bfc3249146a4a7227c3f852518882433a927c359064149363ec815aa497098c8a647498e661d22924c2810c79491e10c82c3057144e633f86b8919b14042b885388e8f1d1c89c88cc9073227c41c50fd8ae21d82405d0fd10154916465881f0789490e33e82b8a48300c4019923f85ee0e1c194523d84be4532916c2c5245948ee31886bca47344dc40847f5919e1fd290fd21f009948de026921f012948d602c805d05b948ce340877aa46319fc2e7522fa1d62062916c25d0571216642c88cf10ce162a8a0d14108c9220644088b3106d48ae1c5829e90ef227c43b52298ce617023d4c8ab0f520132904d2090099482e026920b0409489e37f86490b2a0c9c0ff85ad0e8e489643a88b31189488e0a1806c8f9f22ec3e75211829a4842452c8c3114a1b623e3c8bd0f8d4886026808d243f1ecc3d3521d81d6047290dc5630aca159c63c5219a42e33142b48c80a42f15ac2b68c70a42b05140935213881a1322401c8b31005229e45988a70db11ef645d87bca3f7484c8fd8cc2a42715c42ba8c7ea2a71c6c28d91530b811ece45e87b2a4230384036520f80761f4408e520d8ace32f2503c3df0a1928165038a0500d9482e3f087a6a4131ea4455883ea40f0b6c036520584aa0b723f1c8ab0fc5480e5148a2d00d9480639e91ff8e820ee2865d0cb078947f60a8806ca3f715cc63b51f984be0db28fbc1370a3943ee867870121f547d61ab834f01fa050c09451f38e7e1a2422987810dce15328f1c73f0aa2153c31791e2a1b3058c1c590d8a3e30c141819180a3df1cf439086850ef5430e8618858a37303840f75165a3721dea429c8b310a5222630f868f22ca222240ac821102947b64028883913e220a8f5c525215947a616282bc919b233440587638e6a1d8c3678368a3cf21a42c651e5a1d622fa8f1c6e70f01453639c839b2299478628085630a6d477e07284f723bb01ac17351db90ce163a8ecd1730c79475e41591d5918621a28aac59722a9474e38a86730ec1474631986ef0aa5)) (q (ReplayFast.packedGroup 6 0x4fa426287750f121bc49f280470dca1bac93a53e588924f9488f53eb82920ca29f4c59f0892035c059916500f212229b7c2550892130c25f80d7277a1dd41dc92c326dd4f9e3ba82590c0610b4242878927cb155c2c151ffa3fe09640eb87750c7a020405983bb00ca034c1a2833d0c06122c38486f50a82160a900c0d7240243ea9f1c7e50f4d4f861a1812ca7b34f6430153df8aba1e229eec50109f6329a9e3c255278d4f6e1a1814306c94f5604083ad0166034c9ea53c18e2a464c8ba88a28e4f112438491650e4e16ec18493c10f114f6622487750f121c149eb91650e4e16ec18493c0a7af0d149eb512f86ca44bc9ebc33d27814f568b28488a7a7098c15e53d184aa112439e8775098a4ef48b28489050601e431e80b327720ecc9e7c06906c945962109164a79b219446953cb876e447416e420583e208129e4c28b042d4f1e14193bca78b1d3c38293c387ea12129e0c73b008e49d48b2874f09094efe0508488a41b483466553bd81ae0b729ddc035005e12229dcc5a108194ede21b91e0a76b13ec28853b3828204b29d8c10b275f1f1c3e853ad8d0e18f29d5c70707120bdc3ab862907014ea62668c3ea72f4e5c9a4423f847e1eaa9d3c6f90e914e9638092a0a7470bf41d7938d271d4e861be837f0dd218c43bd539f85fa0ebc1be539d8c964dda3dbc7b70f954e6e03082e4a7330f6428553978b1a213c43353958d9a185429b539384d60e2c1bd539197c613345e9538f8e460ebc3bd538d8c620e0a9c5c6650ead4e2617e86f4a70f1c1c676538583fe16b29c1c4330c0d4e0633d8766a6ff1c043a4533d8e0e1d5a99dd33b267a1d5a9bec7090de94dee324865116954de627e8538a6ef0f9c2d75375842a0ca29b9c3bb26e144b61c3912ca6e30e1c9ad536f871609ac333911d0de20e029b6c35b0e594dae8ca863ca54b1c249525369a28e1ff43b251d98efa1dfc37491d8a6cf197c9b2c7090b654d8e30c8536824f04fc0935361842a16d29afc21d05714d768ba9258a3db087492c91ed06714d6e17b837ca3c319f48f053598bae173a9abc8650e594d5609791a101fe0df29a9c7af117d4d463d487c0a69f01ac9a6c0670a5d4d2e10e8fa48a430fec290534989f614729a3c63b05394d1628084fd19314d0e0a2812ca68311242c0533f849608b299ec6210c52230a99dc6db0dc61dec8ecc63106f505f60be817b06f247628bec7730ede45f488e5339858a0f1299bc14d06c94cd62038024a667018427b533185ee0c92958d2b10f014ae61c592b8a65f085433085baa65b1c04946913b229d4cae1c4875ca65305bc8e15327889a4bfa992c16f262d4c8e33283970eb9441e0b79106a6432194407531f86b21cb298ec4fb0a194c6e38b876521de163298cc26b06f54c5e22685590aa54c5617b86f4a6271c043a488c10b194c4620f824524134824270530f90c2235c3b2530d8dfe451a985c55d0eb9441e1c79106a613020405d530784d644b2982c20d05314bce27e92f2a6071c0438b92fb0b194c0639086850ef14bfe33380a10915436e86d85370c1a185497ed1470ffa1d82979c701253a436c29b88d125e54bee43488670f36432497cd14725ef18243b052f5a19214dc979c6150ec14bc61fd851aa5df0f9c32592ed8e0613ec286884b108a21dc42785ab0a364bae2eb92e987f61732973c8610a714b862e685d30c4246449708226a5cb1ff48a352e3909a2322970c1f30b694b7e1e88408a5bb4a3426692dba50e2322963c64b0e0613ec1f3850d08ca20bc42552ad8df21c4495690cf07f6217496385cca5b31bec28092a6a5af10cc2e652d58d0a1c842ea85cd049a181a969c24d044d4b4642d8536a59f1c0494652cd8cba1c143aa52cb919a1ca4964c87111594b1e43285d70e510fbe32f83ef0b654b161ac8322a533197494c52a787ce4a9a961c07f01654b063cd88aea57f054429752bd84b2180295dc6fb0bb61caa95cc26b07014ade12c8604a3cf4a748f352b590ca2172959c38707014ac6318837ea55f1be494e88af0e594ab628090cf2557146c429885ca553176c908c64b24214a9e914914ea54b085419152a391a2216c8a752a18ca2451a455c245046e22aa83cc3e720f14a7e2ac8484a53b216c3cd90c6a5370f9c27d87030a194a6638285b2a52f01fc05a52958876224a861d0c30b194a4e2d592918a1a4a3e4268878a51b193c8a3528ba2761d22458c4cd11614a0e37c864f250644ec8a352899072217a943c79f0b154a16331855d0ea94a0e2809281887614da93dc3f5091149b612b8600a46f110429b52298a1a489e424885ca43b1bf439452138c9e1d12908c3e70b5547e612b8604a3eb1a243bc51e184ba2232260c62f0981473e7da85bf211545961e8840ca2a7176c394514f8876433a414c7371051452e0139236a2871ccc91342a38cfa0a8a89ac737228543de3a090f6a24f1ccc30550e98e6643a287dc04124f543d60089212a1bf165c8a950cda4be47d2863c73321f5414639f9050a18300cc89350b78e66437a467c7352199233638d91ce91871cf48b2479d8cf61e7245ec67b226912de02384b691771d0486048b38ae643d2458c675216d22ae2cb926c915300ec90e48a38b2e48a244fc2552421227639a88cc912b1ce48fc48938e6e4782447c733218d221e333914e90fb) (q (ReplayFast.packedGroup 6 0x226aa36c2d504f151ae17e837aa2ef191c8bb54698bc61a42a33c5ef0cfe1adaa32d3cd22bd518e43b885ea8c310b41fc545f8cda51761cf9402a8b70e7c12f9400a8b30f7c2325457a46e515643088c90e95514e20090dea8a30d6c1cd923d245f48bc1e2544f8e7a1c8ca26c2f50de9512e336864509b21a3aa24c25f06d1511e39286f4a88b2354469887710ca16b439592c583fe4b12a21c6e9064550cea1988d490e721cc44c54418bc616b4a1e872aa87f178c2d5543d90e622ba9c2c877270950ee07181eea87343248af543785f6044c192543585420a74106826d004950ce43a8690a85f43243b0542ba1de1d828b4d1690ec150962df90b2a73705541b753618cc24d829a6c701228d473e27784f701b2132285ac40d0812448c9d64feb82561e5e08080ff0de9123e7f58796890f188431784888907123c313848688e7120c239863ca00b0c0c1378380911709644454feb8f9e046a445c015001a0544445469b886213dc353869b0c793dde32a86028faf1c242dd44c7904e1f5a260c4c1098d39b6342878096db0e941ce83a116d902460488e6d059e4012736ce6d1eb701ac032868b05c939b604893010d163d6c8568e6d0a5a42d4033806128553d6e048868b059e401407282e500ce14b48564e6da69a1812048c2cf012138ce292909a9a3f01ac9e740918d16024426891cf01221244980868b081e347c27a80e501b23fac24f8e609a3f02442688491284a1a2c7ad8ff5210607a424f8e7f01ae02dc17282df1cda01bc118824f049209d4719808d1eee3eb4102c2050f690246345809108ba13648e78d1f1fea426c3df85269a3f3c8c68f51cf80ca01ac1728ff5085e3ff2791c0e509ed347e7fa84f721da3ff2048d4250d16024468f85891cd93c668e790ae9cdb39b478c806500d610bc1728ff49e33149c033806105ca400c7fa847d09ed39b67fe909b1bce39b268fcf2f01ba347a736c0dd0e7a0b7c172941d050601ac344835509ed0246a12868b012202f40f48f2f1a3f0b9403580670a5a3d7a048d4250d1650b478c8d1f1c2a024472647bf80ce4e6a048c07101561efc3d9809104ea0b7a68fcf190d16162439e942f280e347c73f8e851d123c8c736542f8e7a34547198e371c7238ac791c0e5085e13dc27a846d08f61a2431e852d050217fa78cd4250e7a1a2c16f8f191c2a34542c48e2b1c660a44140941d09561a2431e4f1981ae1a2c1728249049e08c416f8275284a02543da942f1e323c8c102c7e3040950be06b868b05ca019c03581e70b1250bca0e94318a4e426aa17c02701ae4c0434591f50e46442416f82e504ea01ac033823104ae093c04a852d1efa1ed47da90af03e21f8c01e82070bca1ea2a16c5251ff950ae1729004a29708e48a553278ab24c9aa14c427081d49863449260a84b1494a1254278ad242b2a12d04d033e42aaa11c14f0a5942d6851868d21695086321916ca83f10643d4541d81ca13d4a0dc06b05c95066313863b053111fe332846f8e0e1d721aac46f08fe18f21a6c3550dd20d329c1c259270544be069912e8207040c37a431f863e03e2002c10b000a023219fc349067e1bd23dcc7e50f71505e2d883f4a82b11d41f8410d81da0432a09c081016d50462568408a81f0014047540d81d604343e287cf1151501e0389406a8171ecc3df53af80c213c208ec10b275e0472a03c0ab280e1efaa04c0f102ba04743e987dca80f1ecc04747b180e602340ae87d90f6102d603c80d301691d8e86490eb0ec5501637886e506a5500e39c9403111a204446a8762a8071b2c36a9401a2be4ffe8738368a7fb114c2bc8554a2db45b48a353fb86524fe61288216a7e307149e1c0e122194dbe09a93e501e249ee3e087d30239471e01a91c6a25f01e40514727a3fe1a0c2718449225e131432c936f0c7a12fc9e186bb04b2109c93d86030e4e02048b2840d0912008c0508272a7ab143442388aea7770d143b783b68e4f011c22493d506ea1c9c384876f24e949ee34184e3089244bc2628659097e4f0c35d842704b24eec20385ef24f6034c88983f527e212129fbc857116d4fc60a693f0a7eb140427d8ca4a7e71c442b1851aa7e3069c9f7d04b208a162479f53ed8c12457a9efc5631ff14f66389871117494f463d788aca7970bac89353c78d9e0da29e1c68309c6112489784c5097e4dbc32c86b104aa035c9de91ff0c7a4f1c134848927864f2c898876f0b9e4f429e1c68309c6112425f93d722c947fe39d873d0f1144be9b7865909c61a0c8ff86bb225e075c900512f89c61a0c22484c309c61a0c32c91ff0d7609543ba936f089244bc9eb93c306c94f5e1a28341246144be12a877508921e2439d863d225e019421082dd05061222897c4490eea1e2412a93d7225e4f0e03093caa3ff112432c84e30d0609648ff84c3084e4f6427184490d0647fc26184270eea196420385ef27be4f0a9f4c0f102354f9e06180c11e4d4f9603a80aaa77f033c0628e40a3ff1dd434184bb03ae47fc9df85d50e4a0eea9dfc341077547fe0eb877526de138c32c84490d0647fa9b7c4490cb2138c341859f0b3a4dbc12c8603084e130c25f81d727cd4dbe2cf84e30cb2112434186bb04aa4dbc9f293bd03ae12fc8b293bea7cb1a0c27186590b3e112426184c527721dd49ef911ea6df4dbc36f859f0892) (ReplayFast.packedGroup 6 0x4dbc2b29408aaab10bc036555382965512aa8c42908f20fc2150c68b09dd0a5e14b86290541553e87f811aaa9b14947e65447803e089c1148301288d552e2d88602a823108ca085549885a0fd2aa3cfcd2a8b10cc295537d85ea4df2aa1c3d108420fc2aa0c073011d54fe03880bf015554f63cb8128aa7705441b2553981ea0744094433d868a0cf437a491d8e461df248dc91d123601b2a9bc6890efd507e01f941eaa6b0024008806caa670c6418486f4800b1ecc0025531914a21fc2e2483d907e20f43e487b3281f503c085511588624452a97c2590c05043634385ce80fb04e4086407b80f601f431e5417885a505a961c1cb258512d625584b50c7954b621784f6aa571a243c055298766089aa93c39f04be1d8a23fc39308fd54961ea83f6aa47157c0c990f2897b12e425e863c840b0814049552181da042aa8fc023080e08a2a8ec1450251546e0808128a42b03f490a5519881e1044032801d016d545e11981f10411545612c82510b695036099940caa270184032852aaa2313d4278950f8cb21232878c0e521e150562149414a9eb0f046ba4f4d9e9a08a26c6cd7507863632a48c07f22e54fc60218045280936fe27e94909a833504546839b14f135061cf83a314c934a63468d4c9a47177465440e99a5203a46914d3380ae014c2974d2981d2199436f83970eba157431a95050eae1b9437786f10b3a167c2d1873b030e06740cc829f053a093c1618d1701c20c948868359029a4cdc196822905ca34e43c186b51bae0e649ed93f124e6015c297859d0b420fdc6a08d290faa3794a7a8d0f1b72346c6df8073019612643e180aa9a5316742d083f72a2253d4694950f1a6554466928d2d2a1f03b4099811a9a8316742d083f71a8253d469e550d826603ac08d54f58b3a167ca7a88d9103e0f2aa7ad4f50bb6268c1f389dea9eb285c8c98a2c9baf1b94378835724be04949384d398dca1bc40e081bb06ad348e2928d4e81d3167433286df072e1d742ae85a107ee18d43ab859f0b4609d40748d171bae0a7c1278d23031a0c5c6d48d391b36342c6c6802d083a031ca81813d048a1ed43d4803d045235928a5c7b503ce1ea2691c6f10dbe0c942cf859d1a2e16841fb85a304ea36a46918d9b1a16107409c80c729ea1ad46cf822908c2452c6b254f58b3a16841fb8d9b0b3e53d4a868c4f08c2367c6d1842f1e4554362ce85a107ee366ca7a85dd18a211846d18d9f29fb0544a7bc42f0a5d53d62cf85e30bb6315c1f38cb09baf199436f839701d21d7437881a305160ca2695d4fd1b82106c6eb4d178d6217f2074c59d0cca1b7c1cb875d0aba16841fb86352a0a1bbc378859f053a0a640c8809d012e068ca7b8d2b04a60c94301805700d2104c219917306ca03a408381250166345ca858d751a463594066823529e9542e09c8d269a57542c69554f78c6a541437786f10b3e168c36f80451e9a08ac8b98325068e041a695d4f70b3e168c6d48d751b1a34e46918d9b04860334128813901da107408587cb0f5600f401d8d651a560d1c115550b8de21b7c1ac8324aa1314bc6d1550781a601e40595505806600bc14f5503818e5406039808ca9ff052c29753eba7d60d92a7ec41f083a36e2905c1f1241553eea7d87a4a29700f48a540058f8e0012a7dc7c7021d53e624083f6a9ef00a40168d24a9eb00a493c4d17807a00e468b54f380f202da6b7d46f0d21358e6b18d85046a35ba6b1c2430472358aa78cd4f1ba216246f154ef8b523522697c03f007634baa76c4330c0553ae05784c4a9d31dd43c652938c960f9c94954e78ac653962808538a9c716742d083f4a773167c9dc54e186b20f12a6fc47508520fcaa6ec42907e936566ca83c31b09364e6a88d9307863602a6dc0df09e1365e6aa8d9707863622234c24904510f8632583e1087211a2a6cc7832369535e07284f4a9ab0e5ca69c7050eb905a60b6816900495346344857d2171533e336870d22bd4d863849360a99715ac5fa51bd884e46f271fc03b299638fa8dec24d237953361e883f4a99700fc73a8e8529930514a63c4250a55531622984c4a987092c11553f38a024fca181c30304de0deaa60c5d525a61732a5fc5bb04a616caa5ec65f07da16eaa1fc6fb287d38a67148f6f04ee3f42a5dc0dd01ca12221f5c65909d60fac24451c382de15648e1542b8e1a50ac2c654b981aa4b0a356c6ad0d4618f2a5bc0430082078aa59c179230652caa5ad4b1070152ce0bc94b10705460e3799182a96318ec137827120a152be280853ea95b0e8c437835b26ae234aa55c3af217152a638c915ea85f50bc45654a7889a1532a52c1450a5d51c61249470a94719242ed9444a9431f0c3ef549f8cae0e2499e549d915a1cb286dc7170a02436aa4dc53f10c2235c8b854998a0244ea360c3bf0e591afe36086210d7d23362cb88cc8a43045c2905497828204a2a4ac6f30a82152485f8382a277451c89d9236a9271a242be919ea923216491b548fa54245ac8bb548d8e22522e8a39489a5821ca2965c66f0b2e17749655487828604b2a42d2c10e59520e43888bea307155422c9182a1fb1c5c87e54818a92470aa3fc5e30e51446e2cf911aa7131d049c4547d91a62194394547b8f061d5aa3cc24f05b951dea1e8728a8eb1ca496485c0a8e70bec07c8328a8e3039416e546f90ca)))) (q (q (ReplayFast.packedGroup 6 0x52f4b395689888214f2b2cc43b2cb107f613481fcad0f189c31d829ead0b0f54b37568385aa5142b0dd61b02fd5a06019802f052d57ce37e83e72be650f4a1f567f82fe03dc0d9567d813e0264059567b8d0a173ab3cc2190b9d59de2628435111959d622f8692acdb1f5cb3685b4ace74cbc9b0937d07aa59b2b38c7110a3959be99793612cdb10b41f8566b8892122aa34c64128d159a633885e322ed599e1ce8a8aaccb00840bf5663820605fa9bac70926e9598614b8189064121ce1f38872acbf189c35d51178cb2445ab2ed5430b6d596e033806105b959663fd9644acaf062414f56558ca62232b29c2cf15c14c1e1c29306aca3018c0308364ac9f52c48c18380a1c71c24871564d85aa2982b25ccf30bb633e2b1bc25d0c8e19c4b1b5649870618c431d87812c8f1b9c2aa564589fa5912a20c6412881591621d853c90e719042f1943f10e61a42b21c3d307ed590612a8364a8c71c0c32085e309fa0f9c21d85ab28c614f2b1fc6710d21438e32f85b321c616d2b1ec20f00495166a2c85b2ac7716d42dc842107a2197c1f854c78e221cb296bc2c5059e2d5a295c52b298e4b5ab1cc62f0aa958de2ee960a90e321c444b563584ae0b9ab18d631077a0efc794501fa0563b6428c901eac67177467856319f820f04799562f89fa14f2b16c04300820782b13d5430b66109cb13562b87b6142a8d9d1b30c761542b14c0650165589ea5f86050b6558960b1837eac47058c1be546ba8d618c485c5621874229dab0fc64704f558768bb946f2b7d586e00e850aac331cdc27e88a4ac2f16d486e85baac2b51bc394561382c65832b08d4b123060e0aa98c71f0b2e1004a9886d9066e215c29150e3841e438ab07c8830b89583617e83ad07054b4687e85010ae24b44468560ba2ee58268c78896a867178c320887724a621d4a1f827b08c21a5a9c2c5e30df61904a1994cf058623549c28298ac0f109c30356058cb61af2402c339057244dc40252478cfe1aec9239230a8871b6ca21530584d24c12094c1430251580e2eb8690ac030b3ca1955ff815e1302a5ac179296957f607a8128a7c34f84096813f064957ee37f958128de57caac0c5e32b0157e638c90c921d6457c30b914c82fb113432c817cabef0b0c35f55f58c921bfc2d655f38bc656faaf8c44d0aa1461637982fb230a1552ac0c6712b0157beaf681690a9e15442848459004957b628384570a9957ae22680a10cce1232adfc7132b7d57a6019805d0062016c1b28320a7d74fac19155e7804a011cae155e580460f64ae141fd841a07f2af1c3bb076e57860b195df85ee4ae2aeed0052572085aaedc2590c0d50ce3368641299e178ca1955d9a71e18c4ae055d784c649548f2914cabab176c92c55d384be51b2addc8bf0c2e56eaae8c4270811573e325864d161d57363f988caa5cb4b948af55cb800e1f7c0ae4d238bc6348aad6c2fd2b5954c62cb953082fb1d040be4829887620a286ac73521a952a632194a8840b08cc10254ad8e1a52b2a2bc56528ad4f1633193c4a63715ac98d5275808e49d289ac43b226952f61c894bcab931c0498e55858c865612ac0c6432b01511e8c49446a5fb1c3497e54cb8ace532aa40c5412901571e2b191e6a54f1c0c95350c1848e4302ae1c6852b854df62ce937ca80f02fca0352bb8e1e4aea145c0dd05154d961299364ab270e54ac95575889e55d2a9cc13f2a710fae22583eaa87f1904a1f54d58cba5352466c6751199519e32a9466a793093c9e453e7818a4f9a9dfc0d1277d4f860a193e091571c54455537b8c864dea454c1331151228e38a88a290fb1ce443e55c581ae504a71fc0391c7d533621094cca9e7034ca7954d187665342215c42b29c539b63908e6ca65f1c2499752df88424b7a93ec1f324f90cae210832aa24b00cc89255c38e42530286ac59721aa464aae0c3af28d5567e17d959ea3e346048f88167070152a697294a8ab7f0d6c39555bd83da07ac03655bba1d60da21f7c5f907dd52f63848215110e52f41368269004a0bec0898328ab7311342ac8550a67b0e4c99e55b7aa861732adac6090c1e5002ad9c7250ba947f612a91fc8517093c14582e6ab6310c435995af84ae181aad6d2b905b9552e21184ad081d4d96216954aa52f4d9410b420783e2081a259c0d90966073494b55ab84aa1efc1b255a98cb61aeaad3c6310c761322ad2c6210c620a62ad1c0d9016d43c612b90f0810f021c042863c85c3039412b86b305c1568607184f6ab3f0be4012559d81ca0b82acdc023042d566606c84f0ab2f1a0c22486590c7905ee0bd8024a62b1d0498a559585f20bec8ca55938aba11baac8d2b9223a563e0b5816722e5563632c92632b17035c87d5589886e1192ac3c72d0d9a1432ac2c2d52542560e8b58692ab030b3c348557f8846102aaa7d3e501e2553aabec671057955ee1d69370a9a71974a6955798b0e1542965c71b259555de32c82570d66471c24252fd8df24bf2abac09b2ae709b404455719d06425c24b9086aadf19fc2e6556d8cfe1aea86fc4010bb6437aab5c57b0ef955a60ae87d90f89559e0db81c50aa155963d99540aac719542da556180ce018c0f7555f881204342064103820a040aaadc0712ab5557605f8e16aab702fc047555980d614ba142c2850c79555e016841b0f554dbe03a80c1026a) (q (ReplayFast.packedGroup 6 0x211c0aa9696a8b310ec37e864509b25b34a2c835906b6191427e82f726620c8c084818d03fe1444b7a93711096096c1d8925328da2932a2cc6fd10f61cc44169458998f0e3c37e8cc72be62eb45a28cdb0e260d6c32983e70e5a22d44578877108e4ddc28b938783fe04249c355f389b25cf41ad95f2ae7b19145788ba905aa5a7c2f1882511361a5aaf9c4d90c8a1bf438995f30e5a2d0c45a82d510ea5cae3388692998f1bf4b958cc7115e5cdcb9dc35b14ea0bdc1d89622ae6f1bf4b50872d0e262e8a663c4fd10b6211c94a850d07ce331ab95c4fd0dfa518cb66972b06b629c4b97c3b12e155cae37e96a10e5a1c4c5cf56cd89b2191421d84fd116a22bc45b882f10b6211c3cf84672c8a14442c9808b02aa5b2e08496bd83ca06a2b4bc2f7070209c437e85110a1a04241ef9331297e594499b80a30351518e37e9462a07f1e3c39e83972e565b2c391903f17a62f3427e97432d2e59cc5e756978bc61904ba0503fad961c8c39e96732d961e3cb95839701d25cfc81f83592d7a300438382f5289e0c9427c81092d2d5af627e86fd0e0e0bd419281092d2e144442291ad252a2fda81fd6cb0f1e5cac1cb80e90dfa1364ba58707289e13e481f8c0128c70f9c948969ea70713dc822503f89b20e5c0748707289e5494a3196bd29a213bcb9e9045207e162c9c183e70aca5b32b5ec4d90c8a1bf4b9d8a850b26178c0f296bd0e615b2e3c7972b072e1bf4b658bd3179a2d6c27e871306b61cb445788470a225cb4b9a8bceae5b042437e8595288258640ff82e92e6d5b2e3c7972b072e5cd4b61c6fd2e5a0554b65835b16d22d8cb618b6509fa21e41f3884d0a195b2e37e8a070c8a1364b9781e52e9a22d4b5e96caae9b1cc439685e30e262d92b5ec43b09fa22d4457882f108e119cb5e8510ae934de454a572b8f1e5cac3a783970cca5d22ba5d00d201643b6a96842f21d95d26aef826b0322063414e826b2b8256ac998574787624362ba2c56524a15d0e53d94d1178e13442b2858aae831bf4436886b10ee493e42488650b5a144439881ff0212493ab9fcc0d180a4a9c2b28be329a22a22b9ec86d2d9613f4436886910ee216cb4f92810aca2f7ab9dc86d10ee5a7c542573990f6217494a8bfaa8b3175ca2c57378e0e0ca2503c6fd181a2da41f387130e5a301445784fd140d21ee37e884910ca1cc439685d70d9a21eab9ac39708fe4cbc9b082152cde550c21680232b8647e495b9733852e5cc60d18320ae5f1bf426c859310da21ac43b88652d864db6389936ca54f13f4953572dae5e2d94b988b688f472a2453d87a31505518e3918155072e03a439e86fd0e0e11fc17a944f2ce60634192832909f20d640ff946317a62f3c5e587112881518eb96871117f62fd4a318bf6ae63518c5b1572f86b61c4cb9684fd180a57cc600572d8dfa1cb4457885b108e591428683e718011e8e322964509b20b3c33887a2ae5711fc3c7572987ce332ab38c4fb2ce15c9e17a92a4ae4b189c2aa5723889a122ab90c5d72d4d5a6e32892a1058a0974b4d88c6ae3f1c941a7571d843248c2882d1050b695c6eb539719adda1432b8bc5db18b55c561f3850ca7970e6c9e5533987424ce2b89c6e505fa0eb4b06817524be05c48b9571182161f2441f570f82c60eeab86d3610d625aaab85c16326e15c26aa185b2ae0f0b1458e460b8e660e6c175871f0c155c1631986f4adc70bac38096e2a30b0be48c257038d0e1732952c39125495c06acf86f4adff186c36a8368adfb114c2a856e389f65b8ab7dc11704320d5ab7cc56f24a13f0eb5c8fc2adef0e845d856f585ee4acab79c41f0f515bc62eb9210addf05e4b0656ed8bae0f7c2d956eb82aa5a22b74d1e525415b9e21b888c9417282c506968b19b55b9633e888cad834f9409e96c0adc71c7c89356e183fe09e2b6fc045008e17529e5c71327955b760358228adb70d6cb5056d9858a297ab6bc2c516895a2627e9688adab10ec23356d382de577ab5cd6b91fb55b460f98352ad9f07cc11445c38cd6177438785c2ad9b4d845ef56cb980221dcb4f56c9875e4c1ab63c3bd07863d12b62c65f0b654ec69d8811a8a2b00a40168514a71b0bf41d7938d29555b0e5ad969f16c95b0620f9350ad7f19c41ce825f0c8e20448759253226e21d440c82792c3e4f4c3498691078a0f2411e80bf2ab6107c09e921ead7b042404581a8ad77042428856b9877e3caab5bc39d04c60db21f7c70907dd5ad60918152ad63193443b92532d6209ec1ef808b09055ace3929246ad6319342d556af8cfe56a236cc50d109a1b62b56d0c106415aae1c88709265e4d8410a9375254a54542168297013a44a2b54c30100495a9e37e969cac2b58548bb56a58e4a174ab51c53d0c3a0db2b50c6fd298d5a7e1f3943e8fe7178c3f955938cc6564ab4ec7110e51281e423850c90f7281c2d947f38c8e16b443d88250fe6226c13c86170d215a6e929827aad330f7c2658484ad2f1bf41f3943f251e145286ec2f5265e4d84b3992a52a2a1c9486e56958bfe5902b47d68f2c89581e2e796070ba94d6689b887505721a4410c9358a45f098c167922f06d11e663f28798ad27175c9b041fd85f207f2b2cc4fd0ce2098c39c86452c8a596436586d52d1d5a4634287210b9d5a3e39c885d10c6229c40a861b06dd5a3637e9356ad17) (ReplayFast.packedGroup 6 0xb54aa38fd2962f0bd408a836306492c3616f8a51073a0b3c1d994d109de2c342688fd692831bf42eb85dd0b6616d41ef954303fe143442592531416250458b4b25859e191c13c4a0b8d0a173249fc78f1122197438284fd0dfa0e54b9a893e9283191cae9493f8e720b7c1ce8263059e19c45058b2506b6250449f8ae90c8e3f246b996bf0eea582c44a85351fa1282e2eb85dd0b6616d4aa1820f2b862de4b418b1691231e3c448839514161e3a627c8b510ea286a3a7c74f0a4a412250dc2cf2c7d282e39184fd0dfa1c1c17a8a0b073a098c167867114362c941ac83250212144442591370572086454b83b3069d2c9639888b5115e22e443a885b103e1a4434a83cb0c1a162429b4a1b8ce20b3c39185d70bba313c34285cd0b9e0fec10c82b90ff2214c9f98c3a94171bf42f1864114161cc41ac8323251e0c92505c8b5115e21dc42385ad0a2207fc0848328912313f450583951121282e27e86fd16ee0e6c175871306b64db413182cf116a22bc45688b9226e216c87296190ffe207cabe887d0c320cec1e5853711264dba448c6fd0bc6190416786710d22226c412924e90e721cc3d18a1b0f1e1cf41ce8b250e4622442d28a0b072a0b7cb6b8fc907662b3a448c2630e72336c2ca864b07ce224463e94d1159d224626684370cfa2244ac44b25873a1bf45d682eb0e260d6c9b688b5115e22b443b90e50ffe48f419c8b4504320874b9a8ce119b61a1439096f10b9d286e503878f1436331c16f8b2524fe297a592c39d0766534459282c51fb5331e39e86fd0cca0e5ca208723140e43b41d994d1241e320a50dc78f143640fc382865d05be331c57b927f858a0e54aa64cc78dfa0e6c175871306b6331c43d815702b2217494a8598a41f10ec27e83e7254e14342b0884b0f0221dc417863124fd43b6b0e8563158940feb9a8a1a8b3313f437e839b05d61c4c9b688af115a211cb0c87ff0a2a14442cc859b06720cec01e903e9437286c5da92a70ac62e8a50dc4fd0dfa0e6c175871306b64db466388af115a055c0ac885b108e58643ff92950a2a14442ca85990b360cec50d903f8f2604cc9074fdb9fb61d4c7e4487390e640fa860c87510d940fe3d190c10dfa0b7c81f82d509b21e3c1ca8fcd21da3f2a81fc4d90c8a4e0c81f889b086e2194590936d15e2534452c546b8cd617743879614a8c70e5417a832498f715f473648738f461e3c39e8665072e430443990cd18f6510638290dc98f713643228acb29a231ec21b903ea7070b3cb9550cd8dfa5a7c2f1946310ee1b3445a872890e71e8c860878f2e6a136432286fd059e19c4349887311362ea4432936ca1831364322843b207f1ce41ce8263059e19c434988991adf4394b7f90d2998f13f4b474aff9ade56fa450c7c502151e8e3c786fd207e331c3d18bd3179a2bf427e88a116b65d0c436886b10ea212428683df15fe19c48bb4aff8bae178c94c8bce914313f437e871306b61cb445788470a2214341ef88a1179e1c1432e85b30bae5102450c35b0e260e54b9647a3a07e331c3c787a3180a2a2445094d117c6281e2668565271122866028b6906b6281c382865d2e711e8e81f8cc70f1e191426c87a316060b5457f8b632e56226c45088250f3e5a7c2c98c010e0a197443d8a83077e0b7c1d994d109de3f5a57fc4d90c8a1bf4389835b0e5a22d445b88b910ea1e7c40f86930b160f143358561073239b460147a389b240fc663878f0dfa1cdc27e843b271215842b290c10f460ecca688e6d15fe2f842cb96368f470b7c26c8645149e1e8c16a825d0ce20554349889b11322284424882b21a61e7c28884671afe164c084808b0ea65af25efca8529a22f7a860d03f198e4304866878f072a10ec39b84d90c8a4e0a9c4c859229d4e0e16a82df04ba19c434988991ae6434a866c78f15ce0d6c1ca9382a1831e3c1ca96c2998f1e3c1c78cc70e4657049cf83af0c5218d4137827102aa058ca3585612be64304b1e8a9aa1830bf492f816702c605541c7870529a64e249c3818d004a43341ea85bb21820d6443d885d2e9158f654a937910be21d454b966914a157ce2b082fd24be059c0b18155071e57cc38294d327124e1c0c68025219a0f542dd90c106b221ec42e886b2c8a162c26c8aceabe71584af98acf2c3b4a9c56b55f38c8a13642c5886d10d221dc43a885b2d3e59145a182c52e554e1e01a80330b75331e3c7838f0dfa331c9c387050cba57cc5bd8c490e260d6c27e872d115e211c54d81632d2d57ceaf9972f152957ce1c7865d0e0a57ccb978a66abe713f437e871306b61cb443d88af10ba211c28683df0b66175cb4b815502c614f452886152c394e1e9c3972f15354e1e37e938716262dd462285e3288319c4b0e5387871e1bf427e938706b20d6c5748b770e0e0bdc99886470bc60c8c947c10903fe144494785aca70f13f41c786fd28822ba45bb86470bc61cc445a88af10ee211c2d693870a21510627e838f0dfa1c4c39688af108e14440848707288151b62b08536a8830bdc9988ced04a207fcaee944102c62a5aa2cd63d2cd9331e3c7838f198e1c1432e94d328b251b4b978acea8db1e3c1c78cc70e0a1974a69945927060d641ad9331031a4dc41d88a6ea70713643c7865d0e0a5d2cb28951506ca01a40a89382a8b35164b9d84fd10f65cdc42e88af2c8a))) (q (ReplayFast.packedGroup 6 0x5fd62b38ca4afe748948a357f190ca1bdc9b643f387a20fcabf7c52520cd5fb63898cad06b65fae37e872cafd31bf49b657e7aca24432bf2c0af01cd5f8e34184c2afc31b4c94057df8d8e4a02beec5d724395f6e26c86450d25595633c9654afb3096c14e57d78ad616329eac67f27a94fb645788ad0f3643249f657d58996162a9b5c68326d55f4e2b393688f3300ac3cc9516904f209c20156e78c9e5b9abe8c5950c965f32be7d5d519655f3639c867b04c622323acc7070eb15f2e389872ca8ff1beca3f57c18cf215b4a1556bfaf8215ccb5f57098cfe5c2299ec66526795f2608b835b06755f1e40a88d91026218428085710ed214fe30a853eaf8b159c94057c385d61c4ca0050e18ada4382be0c6790ae61da2bdfc6790aea1da2146c6270c5e1ae213fc27f051a18f236cc67f0ba1166e2ca83e70db10bb62cd82ed0f5d5ef604c844f09155eee1fd851eaf735a7c2f196a718855ede09f812aae371bf4b8d57b584d60b72bd9c77502de593aa2cc6550e125162bd8d5b525c95ebe131880aaf5b1ff492a56478aee114cb23961c9017202c1b457838cfe5e0abd5c2152e6550fe37e83e7287d59ee2eb82192cf559e634287212cf159a62ac9668af5319fcbb757a78dfa4ed29aac1c926a94c2e331930aaf4b216c27e853d0c3258629a9c59526a64952bd1c0d921f55c2632a85ef2e11597693e965caf1b10d4bc64803843a203c4018338ae135c242e852eb886e1a3c97584a0a6c7231445f88a7235a4d8aa98c6752a611e5e3cb812eac1f583c42a57a1a51a1ff48b844b382ca5d7205ac0b50966122abcfc14302555e0e32a9782af3b10c427854a98cda52a2bcdc155262d5e661319780af2f097c9d291e506d150fe2f19477287d58961c79624acab10dcb2a5795ad264962954c6fd2551170e10e85c2af2715eca5957918e1a46da44ec89d09e643f2b9bc7370ec2234cb9b88d0af1f4b2495d57038e4a5c0ab8dc4fb2e355bb643288490dfa145cb768728af1b05542aa55f7899657dabc5c67f0e4a5dbaa00c3a90cf6098ca005789872a11babc3c8a710ba14da913c511244e14dabc2c707072a1d5aac5d58b09855e0e2f786b8af0319f421b918eadcb1104b72577f8d121602bbec6310539529e2ac94a6a5fb19ec97e45b38caa16cabbdc65b05355de646288490a214fb69f69146aeef0fb41ee416d82da11642aa57758cb60a728eac25f0ca24752bb9d76f10b95dc6462976f8e2213ec42988650a364bacb5355eb8ab257aabb6c7232ea55dae0b792b8ad530bfcb545769ac8654942aa480d873e20329bbc64b26ed5d9e31d845708b2541401257658ab611fabb1d5270fd55d76229975caec3195c3c18754aebf0f0c7fe575d8af21542badd631202d51669c3945886170c2c37a5759885212fababc78f0ef15d562a681930aa95d4e3be97410f014d7e12e82c526bd5d46386973eae9f0e9433d96bcad1b5a34469574d806600c4194574b8e0e5132ba4c7070ab6470299cd1a3267151461629450ae8715dca9557418d021e3a9bbc35907ce1bf4412884926ee07fc19081090a2d57f609f95fcae7f0e94b9552a3a5461d92adbc67f2b6d46362cb8677043a46328e0c75923821d72b9ec2c504f145fe8bf914eab6f17bcadb85b2ae7721848a7573984aa4cdab87d70f25715cde453885b26c55cd634184e30d75510627d9440ac7f0e3c8d8515d8c8e4572a20d63f0e724394a20572d8ae24bca987c571261e2272b95c67b22bd5bc63929230ad9b05bcadc56c38cda190c97256bf89e648dab5ec65125c955ee0b1957aad2f10b4a71568f838a073c0d4568b853e07cc7a6566b8786400ab34c0a1035d592612482dcac7f22bcb50563d82de4dc2b1bc57b241d506e032941aac3b15dc8fa556b8e460eccab5560b8cc6582ab0ac02304e5582e2ae838f0eb557ce8d183c6a17f05bc85f55d387665536391877aaa8f1c8c1d99232a8c715ec1d881792c915106b7f88a4a7ab17bc35d53d1a6fa156499085772cfa498a9d8c16f075e4dc29bec57b26df0594adc53218cb2138cb3552c586b64ce2947c6fd27aa4db293fc4e308921222927c5252071430e08b90c2a3e3138c22492fe910f0e4417b826b2b22221c10691f0a41f0ecc85c50ed88520fe286ec74925824db2861c35922553f6e1ad839b1fb64db20ecc1d90eea076a81fc56521865d127edc8b9103e0f1a6dfc0eb02664ec2670c57d2a55331e4cd887c984f0f7c9974b0d871a4c624cdd32126d90dbe3c7959306dd250607593b09123134443dc5651b7d21ce95a97448f470e841e2461b8c82286a1b7c78f0dfa1e8c4398891189213f454d894118a21c1432e836f16f65344613974510ba212443d851106b20424a31436f89fa1bf41cd82eb06b624fc43d861b0c32203c42e836f0b33224c0ab81590b31250654d84fd0dfa165449f8b7b29a2309cba2885d10922194288810912820d64383946292835a8461f493f8e720bac38993d126d922463d1878f112224fc58687230cba1c144cd899d0e7a0e54b45937d162e13e44a04b0d96ea5a0cb9a8b12927f1e8c3c78891188a24fc5ba8c450c82178c37e8707072a0bd4586889b14352c3641288650b5a4b14398493f8c82178c37e8c4f26d922463c78891127e197438284fd0e7a0e5486e8b1712831c8c16f8941161a) (q (ReplayFast.packedGroup 6 0x2b5e2b091b50122286666d8a1d14323034bc98ad68fb3320c50f87090dee1b8436d839d04c64dfc46288bf1192232c424886521d61e7c40f836906da1b5c36782f302aa1454288850d243a1cb409d8245083a00042c683c90ac20b3c3bc91b50c5e155466d400183d2042c3e287cb0fb21eac000815c9907287c38486f70db661c46419873b0e60e741e74c838ac2159404891f5190561ce50f86f723ce079c86758718dee1b6c91991b5073215848f381e7079e433e9bf84fd118a22fc42491ad0a224de486780ed021601dc996d24d0f890f3e94e88690b16479c0f3932d09fa098c9bf88c5117e21248d690eb0a221434867836901de042c20d83cf30df1f2c41183e8a06b40d499f8fbaaff72a141338a70afdb0e7cbb0d15f29af1ff49bf50af8cb2196c58a4cc98e1e190c2ee948a94475dccba24a1f8e121c1c50f8cf7195a1b6c6648a2323de1dec9198cef0d1233cc2fe8c85059e177426890af214a401c21794d699931c243838a1f19ee1e3c3408cad14461c243838cad143e33dc36d878115b215ec2be8cc919ba32145db9745256a5fb2963d65b237133263848707143e33dc36d8781258e32b42bd857d19ba332464284fd0e225d14861885c9447288c56c52c78e121c1c2b08ad90e121c1c50f8cf7195a1b6cba98a2387660ec49634a1f8e121c1c50f856b1991287e384870715b21c2438386f7195a1c34b9f88d310ca1cb41af921d048a5fb45db88d70f3e212433d8a1f144650ac2c581e9083e1e94abd87c7181e500436b82f302161442861c6f70db6214c432851d21861cb2b31c0d5016550fe33c85730ec12d9e2208b66a58f2edc1338c0ea36f0d641a9516b9772099c6084c17980e2fc460792a717a9304e2668437258d300e34484be950f2c1c5434bf988a615dc2a64be190d2219c42d90c92f8a1b343b24bd1810e598a0bfd16b270501fe03f817e96cf19e49684b0797f22f448db8be1160e15f42bc8c171816300a583cb0717f22d9c60b856b1826300c292855b214d304e5fc8b67182e2f44605c43b17db19ec9684b6797f22d9c583878329b21b6cbb08bed1806158c8f54bed8ab62c1a5b3d1b717c22c1c5fc8c13181621ac43390c9182a305ca688bed16ce13ec38f97fa98172f4460984d9236e2f8422e8b0717f261bc60184530af22fb42c5856b182e1a24a688b670e3e50fc605865d0e0a589c25f91cf085210c494c586f97a213645fc85630b15619626685690b1546de5e88437099a2fe42b48b0717da4b1c2c58c0b10d619743829816982b15ac38b91b697a330545e852f3888e001a60ad593160f2fe460a9865182e15ac38b8bed09f61c049798c0330de211445f850d111e4a341ef8b072bd62f42c37d865182e2fe438b856b30db4324c35c67b0ec161a6373986782ca4ff2c32cc1530ca619c5b3976d87665db2c33c6f926da22bc3cd91470df22fe49b688af10b618343278bd126fa224c60158658df22fe42be857b17c2300cc31d28b307561861d9891cb0bf1c343b0585d8ace4bca8bfc56722fd616e2b38767253a2342bfdc6fd10922194286947f0e520f7cbfd8c0ab0b34324b9f585789fa1442c2ac6bb0d7e195c3c458538d0e1b6c36e85cf22366146124984f83ee089a905c233241561361e0901cb0971964c24c7890d71611e27e850cb08b23149bf5843918a610643297e8b07f11242718484a17f033c90448bb9176156c85f4007800e1f7c0ad570fae1e4e4ac1ec4e30d0646eac1dc5010ade48dac08d5f5244a49528e2c5690b16471439451eda43e540a882c6552f0617bc882499bb066266c37d835b07365f0c17582670e2632bcc0891ed28a22cd24cdc99b249547b69b085d70bde47b465a56e9add248f2c1cc43b111960de280860ab06b4d846655811af86099c65d878d302160ce37c9829a6da22bc8a6d0e50f3645343079146b0234cf4c14579387625e4aba5c73b2e95445e39f9116ac030e94b0050db8ace436a9eac65527a95efe38b97bea73b1c0c9ce527f8cb249fab89c6352e25484638192109177156c1c7816f07021b8cc0888baa2fb1d048be54a38dfe528aa22c6fb288960c62eb85db0b9a33f2c17c5d70bb6173467d582d80c6181ac15c6590d7160a613397c319725a0c59a480385d6200c92558278db65362978c5d725e1282e3908a0ab04b138c25f58238996122ab1dd27d2c7560860fb822ea5e31c849808a0b0ac24bc2c0fd27d0b9d607626584e30b1615a4649581b90b6224abd2c6fd114a5e92c0cc03f0076147ac0bc84910ca5c6ac01d80324a960562f19808b0270f9cac4543d8bb64aa4a1e921cb007176cc015589899a5622c08c6270eb9603e320980d8bc651fca379808b017479492558098cde134434758078cd61a3a41ac4371069601603a9408b0074b0490e5483a4aa520caea52c9a5924872c00c0a1052d5ffe32e87052ffb1bf442488652e315fee2eb9298aff32b7c2ee8ae0afef13f437e96192f49205e8d697448f9b205c3e6810aaf4b1ebc45788452e335c6490e411d82660472a20c16503b50476075811c9fb715842c54cc7a1ca1ffe13183688b334cf45a3433b86de1e32133c59905d61c4c1cd835b2fd222b43ff833b115e439437e94411fb6331c1b4813504ce50222ccd7e9115e216c1ad86fd0e260bacb0c97a50c321662a20c6fd2881) (ReplayFast.packedGroup 6 0x1c4c1ad83a10f0a32bc4828beb05d645344018801115e32a419c967b2b7d241638480030dee287c3078b9306b627744828b2c93bb4ce495049058e12000c3c28caf260e0ec455a478580061c243078b930742287c38986f70dc61d7cbe1867b17d65af4b878b2c8c1f1c24001878517d6183c657972f1569183e1d280030e121c344828c9f0c1e287c37b97d2920b000c384878517d627744ed8ab52f2632bc1d280030e12287c37b86e30e1a19ecb5e976b16591e1630780030e12287c37b878524ae32ba3c2c0030e12183c50f86f70f0a327c55a94d118ce451c45f91ad3076325a3c2c78502aa000c38486e1156a58dc2bd96388fb30594b1c4785943e183c3b1d6b723ca1d2a307c7090006287c37b86e10c1e22fc3a4460f8ca22cb4864860f17d65b24ba88cae8c1f43ac3278c2f0c8632ac304860f073a5adc3b18caf0d025e6c64f90eb0c1e0da436b91ad0c1a14dc2b0920f1569000e50f80030cf61c34bb083a5000517b622985548a57109c1298606879f1bdc36d92ad2ede18344629146800714ac3848003079e17b42bb857d159517b61e785610006287c2f6852b0d0a1c2436d8785197a5dbcc2247858ac21a1437b86db0af62b04553976f25ba21ac4628a970b164a84265932714b50fa6321934c879f1e1438483cf150a1bdc3848a1f0a56000c2f68e6d079e0fa456583990dc21d2446388bf21d65bfc3998aa704c619f4b5b96e702aa2a5c3e6c44d0aa90fa61e7852b0bda000c38483e915964c043838e6d0f1e1b6c34296df0dc21b7c36e8bf908a6155429287cd1416173c20382250fb21aa435a863d2242064cb4081688fb3114c26292c300b205a23e6c4530d5e131496180d503264fba1f4c3cf0f0a1c24bfd43cf8bda14ac0018a1f0d0a1c2437b86e1241e0f3c1338ba90e9222fc1f490eb27fa0554b5b43e9943e1bdc3848749118a099c2f6852b0d0a1b6c5c38b9f0ad25dba1e7c0030f0a287c2f6852b0d0a1c245e78a1880071e142f6852b0d0a287c38487cd0006571c560920f17ee099c5cf4003943e4dfc37b8a1f07d214ac2f687cd26021a14383878f0d16000c1e747cd943e1bdc2b0987287d322fc8d683e88f0b14acb978a1f0f0a22fc9a6863f0dee4a8496786db0bda14ac34296df0e12241454b888714b51e1638487850ac21f342b18ac08f9b14ac1b397b314311e168d68a1f0a561c2437b87850f9a479c2c6886b10d221943cd936d25422ea4b648b428f9b287c38486f715960fa627e929d218e4de48a7853710d22314222858b10921434288841b01da04e43e683e88f0b287c36d85ed0a561a1438486f70fb25dbc46287848fb31c245604785a59e4a843ec452b8e121e1429586f7143e2ee4bf488af0f364a84af18b4e8f7349f410896068f0b14ac50f87090e0e1e2456d83ad18221e140aa96b7102a232c9bf4785943e098c3848adb0a560e6439986f70dc21e1432792cf101622fc36a9781190e4ff466f843b231e19c40014785943e1c2429583990dee1b8462a8785262e337a3c2cc5504c613f43a488c7117e232c92991ad21d6207cb51836902b20bc43c28b4f0ca25a6c8d282c504f2031c1e2823d04121ee404747858e9222fc8d688c7226e098c1c880a11c56000cba282cf280e55f2295c70915b617b4384852b0cfe33d45ef8c110f0a0b3c1ce8fdd207a0e4416f47858e0e1e125efc52b0c6244b2295d70b0e1245ac608852b0e0e1b6c8958315073a1e2481e452b8e1230448b585ed0e0e1b6c09187890a560e7483345ed8bda287c38487070dee1b8c3c48bdf199233645138cf519b6304486792a1169e42bcb8750cf8bda336438486f7143e1c1c3c48bdf144e332467a8cdb18222314432936d177242beabd8ada99b73324387826300060e749bf88c5117e2324465884910ca43ac3cf881f243a1cb41b683690bae17842ef835f01e61b5c28880010b2657dc1e44cd98e12287c2f68bdf0e1e535cb9f47d98dc61b843ec4bdf8dee1b8c678870d0cf60e94c2e97ed2d7a3364543976b16912b5e2b094a6908300a401685168fb35dac9928b148bdb287c38487070dee1b6c3ec878f0d161a0466d80030bda079c86783cf943e1c2436d85610aca0f3cbf488af10471e6c9bf45ed8f1e1a048f3903f0ac25d4c1cc91a5079e5fa41ad88b5115e22dc45c88830f361e7c40f92cf0b260f2c85784cb05861aec2eb9259150e467c56a43cf95ae2f7c5b2400389fa1ccc1ce8263079e4dfc46388c5117e232c424886521d6207c28a85110a1a5bfc1b4836d01da1b3c29a921d0e5a10741ae835f02161f2c42088230bda19dc446864f07d2000c3d581e9059a0f2266dc7d9143e1c1c3c786810e121bdc3708cdb073a098c9bf88c5117e2324465884910ca43ac3cf881f06d20db436b86cf05e6055428a85110a1a4874396841d0bae0d741af8001234a16342c983c90ac2132c16195a90d765c945a14cdb99b62862bd9c6e30dc20e1c0b783810c76155266dc7070fb21e3c3408a1f0e121b6c5e78c83120a241cb1e83872f65320e2bd919e979f2a14b1b937d16ca2f3cbf492c1259d2b5ea55919f14e128663848c012e5e2b2a3ecca1f0e121bdc36d8c830fb22b5c66d8a19246661c460083b1159561c636d91b5143e1c2437b961d0af614948558aa70ab24b7454b4cdb9992024466c857b15a9))))) (q (q (q (ReplayFast.packedGroup 6 0x288c9e388c5117e192439985950dc24cd453d8a9529921d8c13181550aaa10d4229918f0cfa2a3aa64c6850ac25dbc54953358d0a483cb1b85612ede30e2511ca310e0e30d45ea826716fa288c1d98a9c94471c1c61a86db14622f541338b7d0d0a39b42b0933518962a74a688c41144630a299ace6d0e0e15ec54e4a318a261c1c5188c612e5e2a72518c51314622a7ca648513146230dc00186f70dbe0eb45bf95fb06b6495462f89dd117e19fc58e91ad2bbe4cd40b78c4ca9935c2c5188513153d28c651883b1075e5322ae4c5d707f6282aa64c0030dee4954462886526da299aa30d84324a928c6a30963d1461518637b9461185a5324b1e48c191824952a64c3af16e20d6c4ee96d3161d5186001946128eb0ec454854619cda158492a88bf235a51840aa9370a8c314e42808c2a9463000c36d86851cda158492a88c5117e5dbc8d68a9329263084ba28c388a27144c51887072c1e15ac5634a318a2615b4b078a310dc2619ca30870718ed51862b585129147176c451543f8d0e1c2437086db080e0f74a3085cca79b234c432921ca5c70f9c96792e32b914ede0918352a023176ca3a4a35822e5eea518ca310a26000c38385670ad628d49e38cc294631c340018a310a2615b480887070dc22aecc338c6ca023144c383960f2fe928d6386979094635eb4b9f49ff8d0612fa289d7610a25174e2f3858b0b1a033c27045138dee52b4289870d00061c1c37b973f11a621942e991531779174e386973f11a61c1c28980032c022f044ff86db276d144e51886db0e0e000c4ff93cd073e4e04469870d2bee219433d884911aa44dc3af86f70dc61ca439685d70bce17a41ac835f0a26086491885d320220d4c3c394c92159144e1cf88bd22ae00e41668c89280203cc03a86d705e214543d587a50f96144c3c94a31a87e1c1c5188cce8a270f8c085851294631c1ca1f8a31146a4f341cf938111a6219442988d5226e27fc38687350006165437b86e30db613ecb5396a12ce2229c8fb85e70bd20d6408b82f30cf60d4c08d826304321f5415c82cd0f5550fe9e6839f2702234c432870d00061bdc8a953cd8e1a000c37b93cd2ed62a1c2ed947d23a54f36afb957b074a4e0446989ff00061c1c36d960118325ea45fe49ff8e1a5cfc4ff93cd2bee1c343af80030e0e1b6c46a88d9226e207ca1f85d70bb632cc33f92313096086416195cf173259561d1835b0789573e33d83a50f3a455c5998bf1075a4c1aa1fc8d310ca1c3437b8728a79b000c3839601196d4edebd48ba4a5eb46b497a51d78b2a5c5459f44f3ae8a13cca1f4c178dc2619a4ffd7612e4a57dc386873500061c1c37086db13fe305c0bc95df27fa19ec3b088d523ae4f349db957b16f94ede386867b0ec2235443b859524225a7c95485d7276d4f360bc95df2af62be29dbc7350f3a097410c9655191648c464751d78b2a30d4ae78b33276e31b260bc9ff2ec25c94afb8707182e55ec5cc4c17aec25c940018707182e2df49538bae982f5dac4ffd7610e121c1c4ff8c1723ae27fcbb0870d00061c1c36d839f0eca234c43293cd2f3631642ed921caf371c1cbb086db000627fc8eb839f0e1a4f34b008c5d0eca234cbd48c40a79b1c343b288d510ee234cb4f92a92546339c9e697a92546330a9e6cc592546338a8ebc9ff2ec21c3400185950e0e30d45f88ca50c9610ec1cf87652f9a23524ffd1d70e1a0e7c3b288d52ec257dc00185950e0e1b84c3389ff186a31b432584372f9927fe37095f730ce1bdc386839f0eca234c432872d06be000c90e85e90bb6179c2eb93cd11ae1e7c46a91372ec21c1c36d858b0b1a07a41e189ff18ba316461492310cf25a8a4ffc8d310922354417864b07ce604c98e89fea3af5d84afb80030e0e1b845ea8bf10c96619c5f291d730255e4e8688bc8af23616445f576baaf657dabb0c0030c921c3437b83a526d15cb61ad89dcae4b1bdca5651d7a3ae4382b8ac64d23c15bee21b97d0add71c1c54e56cb89f6430a974c67f25d15a8e10c9156acfb037417153cd8e1a5e449e6947e93ff21044ff87a524121f1c1f397150a2e13fc085567b8f1260f2afbd5f72c1f000cbd69750abef1c34afb960791a65cfaafbc70715761c3400186db10ca4874a3f85db15c22b7c33f976f158d21be1d1886eabc70e7c92b54d7822e07729e3c64926994d463709316a6731c5cb9f53358cb6577c88e8155086a58ba92bc7670eca185c9e34523adf6148a8f2c16f0aa9469613196e4a2d74954462884909fa5c528a0c56304c613f4324839d24aa4a74ae3860b1016231442881e70d9e21249a489410a21433e27e85112d961632863c4e308921a0c93184bf2cfa533493f50af87be49fa715c165262d336e2928ef899b303b4179836a9953583c2914c978c820f9c21d914f09b24502643c7172e59319e336876697f35bacaef4bf789fa44ea5efc4d125b64d325e7c55917f105fe0bf928c956b5fcc90845d98bb2601a2f2c2cf0ce21ccc3208595073a098c92a88c7117e232c89b8875111a43ac40f915727a64e0c50d96b7078a0f2411c80c5092617949f2813d26a12a5e39985952dca231c92a4a1f89fa192489d490589fa241250cc57d23e924162b2913a8fb31a1c11284c5097e02c499a47858fb21e02307c5770bd9000e50f87090dee1b6c001860f1726) (ReplayFast.packedGroup 6 0x1e7c08788c710ee484437b88c51092210443287312bea08f42d583df07ca1ca4366851103fe0d64084832109fe28c432c87070f121b7c36e90b3156a18f423686b6956b043c3838789106242cc4f683150dee000c324934d118a219439488c710ee57d40ff873106b22124366851102120c8427f86590b560f7c31786a3152f069c24449ed862a1bdc418810f000619249a688c510ca1ca427f86590e0e1e2438796a711921e7c28989ed0b26132c35e867f19a127b641880030c924d3408786f7118a21944f6873094631c1c3c48659021e1c2431d8a31090a42cc26595b12cd6164a518c63b0e0e1e2448286590276043c0d384890996164c4f695c50d6638fc71d8e8f2ab6031c90f49ed8e0e1e244f5c5252ebd241632c84e3089249fc460c1a7090920c6289870711822f141338c1d106233ac08780030dee13f49498c61062a1b7c3c4936d115e216c482974519261a0c92e983d22c659f2460c3150a261c1c4188ceb021e000c37b84fd2526318432c89eb116a22bc929885b108e2414ba2850d19261a0c46083df307d230628987072af630740508b5904be000c326808b0cb211f488188c093d71c1c289810f2d4e335a482c4fd10b6211cba2850d215e324a418c6e10e0e000c289810f10620c5437b8cd72d4e22bc45b88470f3e4c741ef981d089a196494f48c18e0e21e63c486bc90633184c33864b24220f9c64988791062562227fc0030c92043c28986f7156a0b3462d874b0e1e522218ac00309fe0c54087851319aa230446388750c92286a460c003278e13fe18a85130e0e335a18ac0030e0e144c08796a7115e1e6c18a8641189d0c569e38cfe821f000c2f18513062a47140878c5f19724b8c66a431d8876224c64e4315821e000c8e285db0a260c5462d8cb525c6334218ac7070f121c2436d867f0bae1734a6680030a4a41dc2d48f7d063a4132087c003238a19242ed85d70a261c1c27f810f062a23046538ce50cfe4d34464879f0f1227aa460c0030a26175c8e2810f062a27b42ed8cb50cfe241432c983d0d6e31bc26585651182163a4f6c315000647142ed851313da1a0c33f8c8d0c92495454b88bf04ba098c8d68b5317f22a1a4f6c5d7021e0c548e2800324aa23243cf890513d7196435b84cb0b25241638387888bcb196436f86dd09c6565c93f86bb03ee01ec1418272862b000c2f185131972471408784ff19d2571c66a410f89fe000c8e286490e66176c2f185130b2a1b6c0878b51197233a49e388c7118a22fc42991ad16ae60bc1fd93f319a9043e27f8003238a19242ed85d70a261c1c37b810f0f1260f42f28315196a24146464315821e0d6c2eb87070f120cb432c81e50dbe1b7436d867f2462612c35b98510c7a0d542369033062a0c6c0d945e5a8c2329a087c4ff0006471432485db0bae144c383810f19ca32d49a688bf235a5d14b3d8c8c821f1b6c33f96df0bae48c432c84ff0006471432485e90bce144c38386f70f12612cc1e86b70586092426584eb09da17945188c9113d227ac4f681e903ce1e9403687c72cb6045408783911d59324600193c711921e7c7ed8a34946308646408ca718124f1c1ce88c70cfa44dc8ab45e5992228c45d8957b0bc932465cd957b157928c64828a310bc92d5e3438c9108825a248d291e102aa306caef8b56a2030924172454d80ca448ca5d44ff8dc2529c00191c50c92176c289854d196a4d34464879f118a219442491010bc633ec32c8a39147a11342f485e70dee15842c584cb019e4d442a1848507be561c2868517027a13fc93c51018006144c2ed854d196a471432486e1269a23243cf8ad70b191536370931702aa144c00185e30db6175c2a685cd0cfe471432486e1264a1d8c60d454d8006178c28986e10a9a4402ae7c71102ed440698b816515c5153638494cd089a196494f86e10ab2138c22691010a9a05942c351c58e0e1e248e254c9983a099c5e251c58a261c1c65d80030bc633fc2ed8cfd0cfe175c8e28ceb2992324c2b29745254e46b416688670cb25f5435b54c9b07a335c630856325b1471628987070dc24714649986715c9471628987070db6000c5c685e319fe176c67e83fb0db619fc28987071976000c37b8cd70e2213ec2b4851b2992214c42782cd10d622b432c91c4a9931c44977514181ae59225c6c5db0bc633fc67e867f306128d63838789243647aa518d57b171917965698905155d0b3628983cf186e28c45eb8267135626bc3838c6100061b6c9e388c7118a22fc465913710a62194875881f146a0e6413185e506d2317c36b86cf05e619fc62196a72d42175c2f385e906be173c2e6821907f6147c08d87d50f560b341e480c1056d28d60018513079e30dc3838c61278e28c45eb826716fe1b6c62184fb0e22231c462887710a62194bdc96a72d42317c2eb83590cfe173451a912a94471c44b6543cf9462000c37b8a230c920f3c5e48a912282575c5b851418d0a483ca6896370ac230ac60f949918590f3e0018a230c921a1437b94c92b9e450490794d10ac20f3a8a0ca232992000c51886f714f6450454943cf97ee0f3c61055cf800653245119255118a219451886f72fd22d6c8a08b72a993000c51186490e6628c42ca86e1278e231c46288652fd253245338b7516b6619c2bd8b6f0cfa1d8c131978d1119532636d80031462)) (q (ReplayFast.packedGroup 6 0x43c00187070dee0c6c1b5864924aa2fdc28988c486d70ecc563435da18e1e3a18dc3cb10920c6c36784a306ba0c64ba291ad10ce218c40a885f08821bdc0018a1f254e1cdc08787071882475cb9780a107222ff4867839d04c64e6a1aec31909465d14431881510be110437b8003143e0f2c18d86cf0e6e043c383835d146a2984b648a8b2cce0daa1aec319094640fcba291ad10ce162c27e86f70796212428881390006287c28688650e0e03b408587cb019e245caab85e906ba1cc2251c3cb0632000c37b8513094a128a289c4fd109214341f2851110ca4a9c324925523ce4a7445f813910d222648d6858b26f214dc06780ed0c2a042c3e5882109c2178c34883c30e61128e3838ac687970c64001870710ba2314ba293c7094a2b1a18dc3190e6e043c00187070dee0c6c1e58a1f2e8a110442f8bfd2d92475a1e5c6e30db61bdc18c88650e5a0d641a78003243a175c39b859509fa229c424851101de042428683df28fe4a9c0878707079631dc2518cd318825b2422484e30cb249fc46096ac894b043c38394d118ed0c6e37186db0dee0c64432872d06b20d3c001921d0bae1cdc2ca84fd114e212428880ef0a1a169c1ef947f254e1c1c1b3831b079631dc251c10f0e0e1a2466985e518810f2e27e851102764a9c94e88692e22174a18dc3190e6e000c2ca9745234a217a18cc10f0006165428983190e6619241e584a524aa231c45f91ad063653442518521234a318a290c707021e1b6c252831b07665d4c2b0831900060f2c92a88c50e22140486144a397b260ec5f3431b8632000c92a88c510ca144c37b831b26da2d7a18dc31b0e261c445c7431b8632000c1e5925511921e7c45f91ad118a2194429831b0c921ccc37b85210ac6140494a983b291a128c2c5858d0e5a60648fb85e70bd2251c85f4521863260cc5c744a58796000c18c810f0dee2ac492a88c510a61924a4693f30bae176c1fd8a0b156d128e462886510a61c4c28091bf0e5a0cbc9b143cb89460c6c0878707079621f4290868119210f2e2c884a506320f2c00186490b2a2a44550883524a921f62c884a509460f2c00183190c92043c2ca85212c6e2e0443e8b708b23000c18c86f724aa23144328c8d15625a742518707021e0c6c2908c91191a0f2c55083190006129492a88bf21d6231443286df0d02445c12d86f70b221cb4367839d06d1324655c878f2ad62e5a2c8c0030bb6175c18c84a524aa23243cf88c7226e14843248733021e165436f86db0d02445c12d8c8d156e173c10c867d073a0b0415c888d0786124c24e8590991b148408786e10af6529a290c4a306320f2c18d810f00061bdc37186db19462acc6328b910d020ecc9079255192a1584462871118be214c432872d0e5232841ac85d706a214845054b5987226002252c4a30636144c0878bef17d22d7c340963714fd128e18c83cb0636000c3248513021e1bdc37086db065a128c2528bef17d22f642bd835b13ba2c049be816507222f24bc98555118e2314a41882f10ca2a1c85e95bf0116175cb43927d246121f68688835946222fa30fd6390f011296c19831889470c64c19851314fd0f2e18c83cb0006043c25195d71722534455944a38632000c324810f0dc215dc229855502aa1d8a1e5c5130dc22fa4c338a7e86370c64001925500060c6446388752b010c663838abb021e1c1c18c8c6d0a262fc400185950dee1b84a688b9930ce326c9fa893e86331c1c36d8c8d021e2aec2898bf12ea60ecc5cc831b28a20c6218dc7070ad2326a18cc707191a043c00186db15765d4c1d98b9906b62d64980878f1666196c2898bf1073a19f413187390b2a1bdc37084a3194a110418d861f103a20dc3d683cb0c9630d4161867d021e0e4498280a12b860a5c1fd831924fa12941538f928c3f2194be5431b8e0e1b84001851317e2323455d86db021e5d4c1d98b99094632942208b330636055443e881310c214ea18dc39103ca0d6c30f80a103520c6c807461f8e0e157c818831b0359128e1758713073a19f413187390b2a20d40f294a702ca30d432584370946187c05288092f92076a41ac595294e30d43258a31099a476a251c5950c9620d42514c8d8e0e043c646857d1575323638380030b2a326c2898bf10dee32349fa893f17321c446528561021e160463683b321862174c1d4c8d8e0e043c2bd8aba98bf1c44200867520212d5e1bc94b08a27043cb9787071576043cb97851327622d5a289c10f2e5e144c5594bf9a542468c8e54513821e5cbc383851315752d66659978f2f9d144e08785130006495445f91ad070e5cbc5ac939f02aa14e42808ab096b3043cb978b5794d6000c5a8d2552fe22312289c10f062b5cbc2b18ab0821f144c38383151976000c324810f0dee523464e400181da000255ac67f29812a5e33b85c0946b1654b8a4a318e725e6218ac3150a261c1c5728003278e043c46288652d4e0c542898ac893db0e641a749058e1e600a418d21110ee22d490e86cd25251a760fa827289ff2a5c24243158dba0c5437b8831021e000c324934d118a219439488c710ee57d40ff873106b22124366851102120c8427f86590dbe23243cf921110825a9c11e85ab07be0f9451889ed156a1a7431e8435120a445c45f91ad16a251b451a4b518a26331255ac3151062000c324934d1192) (q (ReplayFast.packedGroup 6 0xc38386e106ba1e445e785128f230d7418c826705a6000c3838513021e15dc00087110632000c38397b3150e2414a1e8bd486bb0c64133800109f6043c00187070dc20d741e783e7251d0d765e7932510810b36169870715a21b6c08782cd0b7a02d418c800105a6000c384870725c61e4434293c7118a5dbc2b0835d15490b361698acd06320b4c0018707120a2b4205ac0030632000405a86f709f61c442b493c7118a5184424885310ca14449a4872d0276250205ac4910632000416980030e121c1c37b86e10db6317c3c985250ad22b4456f97a910d661941668659089a529c98b8559016a162c74084cb092e1214a6690848f27000c000871105a61c1cc078ae08c3b47bc9198cf8859b1c1c1668c5889a719d486f40498f921e54024810a85a71e4c18c8001021e000c38487070dee1b6c16992e30f9a21f43449493143215f4292878f278e2414462884910ca4c74b5383df0bae518430e84d3175617942e7487d8f9a0b4c3c980010632000c9e388c510925e9c43296a10276214c27d871128c221f44a0851c90fb158c2b48b848f9b043c38386db07665d4c08783b305a6000418c80030ac2288c46293c685a71e4c18c8001021e1c2438386db0a4a1f3434082d3292653442be861d0dc7301c1338bae8c3b158c853855f0cb2112427184bf299a13fc82542d38f26000400187070dee0b4c30e8ce318be31fa30ec2d300020c6408780030e0e1bdc30e82672e5e2c1c62f8be48c3b1874169870700021e4c405831909f61c4408780030dee317cba28bbd10ba0ecc861461d85a61c1c000879310160c6427d8711021e000c37b8c8b1716176c1d9969d144622bc456886b108e213c2c697a70a3a079c4a042d38e0e00043c9880b021e1f34340868b063213ec38880030db65ea43f7885d10d61b8cba292d90a6e162c2c68c291392271430e860d086a132c06781e70cb24bb41ef83e50912482404580a1164e0b4c13d46e380020c643838793101613ec388810f18fe1b8c45788ad108e213c28e97a702662504133972f180d1b8e3e6810f06321b6c00097a910d661941e786590e0e1e4c50787f90d025b7c37b86e30dba5a9cb50936d0bae0d645d78a0b0b9e0ecc1a88225024a460433e85cb04b6162c2c684cb077e491a405c5630ad231fa3e6c79300021c4418c810f00061c1c37b86db0f1e286443e8c8f0f9a339c40585650d0a5dca43ec6410bc6313ca3f487380ee001a405cc8f2e8a339a3c9c10f0dc6518c3c947cd99f2317c6474793821e15ec40586890f261c1c3e6878f2ad51f36000831900061c1c37085250f1e509c3e6480b8f26043c2bd87070db65d5a3c9c10f0af61b6c18c800100061c2438386f70dc21a04907852530ce1f342b48c5f1016304c18c86e10f262a1c13394a716f11e4e08786810dbe1b6c55a85d50f260f3a405c3fb299a202a3e6c7cd04ce2106a308be48f9b2d745c5864925c61d8c5b781550f99202e388907302ee2144427879b115a4f1cb5385d70b525fa47bd981f17791e4e0fb91168f23043c1e78c468ba71e3c980459188926092290c7130bb64b24aea451590e65fa2160c70f0e262ef2000c52100062d44160810f0a2a1a0429080010632000c36d9255117e46b42c88c8329262e74ba28b828b23000453642c18006148418c86db0b2a043c00086490a2a4f1c45f90eb118a219442488c7226e51845b08263120a2e8429286810e661bdc1ce83690dae1b3c286921d07be0f9c2d485d70f2248c42f2821924fa2e0c7be8f710cfa1dd444682c1093a3dea28ac001063216442e9851517451e465b98267179516462c885d38006148433885e30dee0b3ca104591821e16441d88ac48b2314840008003260e495446388cb10ea207cac08ba3258a2cf2290c707063200041b58ba5021e14941d085910a424c1c7ec82c5167d16463838001174a0c64bf488b9103e0e841ad82c3078914861d88ac68a2b099c5fd44d3859a2de2221ca8304ce29ba1b5c36b174910fe5e0826718310dae1338bfc863700f4905400186d60c6c18c810f00061b6c00094d1087e19249e38905118e231445f88c9226e21d443290eb0f3e110c2b0857b0b1631c465f84cb09a2133433e933519821964b978bf504c60e7492383690bae1b3c90e4443a17239b43408c73302a333221fc36b0636043c38386db198615ecba940018e0e2b1c087831b087e4ec4000839d150110fe18d8abe86d70c6c087870707320ebc1d98ac70003145454080030632241432493c7118e20bcc09836b0dee1b843b18155262e4f1c46385950e66192433e8263111a10fc22188c51092210443b84a511921e7c45f90eb10ca24043ff86d70d9e03cc17885110e521cb43c985e902761e9400084d30b2514560018319278e22fc87588c51092241408787090e0e1bdc36d851506d60f9c28686d70ffe2a0228acaa306ba15dc55f44a587ca179c2d543cb8d0246ea18dc319021e000c38386db063615842b283cb1cda54ac28984a5120a31ca289caad120a2aa21e5c10f063615842b2870707320ebc1d983cb158d128e2ed8ade87970c6427e810f00061c2438386f70db61924482916b24aa231445f884910ca43ac28685110a2a0f8c1b5835d14fa23bc1318cd90ec6202c0ac86cf05e21cb43c8835f11410d761ae91f486d70b3454c431b8632) (ReplayFast.packedGroup 6 0x17f462f8d8d1be534566b08d8904ee34527b8c1bd03dd3ab637286ef0de21bac36f81bd036e49ca300c59d0b3e019403186009b2b36546a94e3f8ac6337a6c6c5e30b3a167cb194d298de21b7c1934cfb8dca1bc42cf85a304520d3c56b83b899b30a740ca8ccd9b1a351a144c59d0b460a24648c24f042d31ce6a98d291a89317e6398c9118be0e543c54c5f8b3a33d42cf8c5f19f532462ce859f0bf93236319859d0c4616842148c8b89160fda641cd491a1e34f4063813923d931ce2ce8cf50b3e33ec2ed85fd1b5103f607e949098bf176c6f94c4f88622302623c6290c621ae2612c0e124091fb63f687f6981b0b3c7ee4bf79ec2427c2c490b083c302bcaff80e303c12da638685670dfa4bd4a4e4b07a13a3a1c24b908c953339fc24f908293f71be466449c1a146424c24b8e8c921b41fc7d585bf0c0a428243fc4531531209e344844909911e163418047008211248e6477d8e1e454a3b5c67930bd155e34287212dbd12a6341862709521ada212c425085e12fa23dc56b0ace33021aec25d23d105ce0b9847b06ba155c3b5856b19a51dae1c7816f0ac215ac4fd89fd2c9d155e2ab8cfe8b8b1c3ca1e4557948e291445d452193862704012435d82e60d74571856b15890d7623d81730a4215845238179148a0d72290c47b02f2158429094b7296615ac4fd452188f60eb42ab88d10f3614822abc56b23322e8a290c1790e921d2c38086512bbe2cc223dc173183615ac5fd417382e61dac1d88bf702e61dac1d8856108a61a244bf897d07662da439f85c5097e13244a081cb015e41449fe96472eba168c27c86e717de148454385cd0baa44540fb847b096914863448453099202bc25f878f0a424a3c2ab8c0d07be445494c45c582e61dac2b0877d260217123bec76b104e12ca2e2c3fb07620ecc5b48bfb0e3e1a241cc8a8722ca19dc10e85c510fe22143cd87a1245a2c249978c0d0efa5d74af681cb081a108ca62477da4aa30642ab8bef287a2f4a3b5ca8902e61584488890d16ae05bcb7a417382e61dac3be856915891df655585612a56114c37391e48ed72a240b9c561184a1e142b0861f1cda2c1c4bf897d184a1cfc36d870b0dca1c8c5fd8b690ad21df45f1876b0f1e47cc22993fd0aae1d445f78bd30c7a13eca1e928f181a0f7c2dd962707ba07d40b94c258ac2187c373952b17ef2fec2b48be28c3f05e4a3186e90de6187a3bec77d0efe1b9c31786890aaa2aac0bc8be2824f03d40934bcf843a179443f90e52495166e381859a975712442b484cd09de425a413c55b0f1d185e1cd9062857f0e7c9c0404d904e013215bc2bf0c2e0ada3e4c6770f912d7612f83a90e8f19ec3a34b518e2e5f1a59fc67304be194c86a4b27858a3f7256bc34f038e0d4a566c5012a612a6634484c8919b175c4664a238d92451a2f2c71b0bc9287e000873f0c661164b8049478e7e5c142aa4803844a56ca3acc3950eb11c7638e88029283115405884c88dab1654324918b24a91b2e36986c50d961b5489348c18b3e167430148a7a59e48949ce47478e8e229c36493fe914f457c36187469143192c986487d8cae5e12420c86111ae218c40a95e28f9b17542e783d72ba11f261d3924b043a48e415c4795800249f4113824b06451e4e12982168f2319fc2cf86552f464f52383c67b23962fe440c86c328711b760008329064a094499b46cd84ba0b148c6461b8a7614e430a86cd0ed114fe86491ad0a0215c429f90fc8bcb19d48aa454d8d161e32289c6d70d9a1b1c1cf95b52f6256ec8a344c7800200cc018832689471394a75440382c65bd21e7c001286e044c9fc8cec86bb52c4b7a432f9502099c53643199506158c54042ef8b12416a087c5ef25c258ec2e740b58caa605a001c6612d55000637b800300020c6438884fb016a1cdc087864924aa4d4c46388c5117e21dc424885310ca46b4252850d0a221cb439496f907c603bc09d85db0ac60b4e28d91bf08060cbc263811a821f0b4c0018707021e0bbc2f18ae085df043c000871105a6000c38386f70e5222d443a861b15c10b361338a76821f0bbc18c80b5021e0b3400180010ac64b643ca86df0dba1b6c38382d30e221bdc340835d155a138c32c8709079e1ca42eb85db0d762b7cac68a0b0b9e1dd4a6684e30cb2043c34086bb0a9a17949839648879f158c27d8711115e22b4423884f0a2236fc8df42ef863202d400085630e6e13ec38880030b2a1bdc133928f26da00b41f188af115a216cb0c884f05da14e429b82ef30324bca1aec56309f65d14269885d2ede2b7a166c10f0d0202d400082d30e0e1bdc36f86db236a48cc29887110a4a1604855855f0cb260f492e844909c6175c9008729098622b41fd884f27e502d605a82cd0632000427d82d3021e000c38386f70dc21b6c1ae85130f221a242bb84530aaa128cb6f83cf287e4b8c94985d70b9e245453b822502d1128e18c800109f60b4c00187070dee1e4c3ca84a325251e5616996ea8f271c4432492e3228e231443287290bb62a623c8c5130632000438880030e0e1bdc3c8879325c624146124793991630a42ed947725511e4618c800105a6043c0018707079e4b8c556451386320004169810f00061c1c37086db179e144c5568685278e231456b976e8a270c6408786e10e0e0b4c5e7851300050d7618c82d3021e)))) (q (q (ReplayFast.packedGroup 6 0x52437885a30dbe33d45e280e90f260c8a67ac5d7027e16745dc981103fe33d26a1c13f0b3e0dcc5df859d1772176c09f83731aa6350c5e24d5386e636a46a9813f0b3a2ee40a486f10dbe450a67ac14914771bc436f83228d23074408346018c0258d2335c66b0d210dce09f8373076e36642cf85a3027e08bc1b983b71ace087451d839519f928ee2cf813f0b4608bc1b983b71ace167410e8cf12bae36521b9c6f10c6a4acc2cf85a3027e08bc51d8d6706e6359251dc13f0b3e33d410e8a3b2b1d0eee20183ba9b2b08745434d89a99232ea0a4c149027e347ca714d5f9bca107c6e84d358b3a1684a6f4cfb8b3a16842ac83f690f336246f9422b80d2538a0a4c22b02921e222f0c59f0b46530a0a4c1490c461d4cbc4422b8456379a0a4c5e11bce1bc42ce85a30dbe1e2407493fb1a6a1e2409f86230dbe1d740a483170346590467d88788bc3054409f8d5e8457054411585e1027e18ac31196410d7136266b885bf1b9934d609f8d351b0305446afd55906c9354e0d28dea9a6b17846f24d1397e6266c5cd4cf592ce087451f422b8b4616741158251042e03a4188878b1b5508ae3c6822a8eab37cc6e185a91ac108ae3aa859f027e168c12a822b0bc216746f98dc31ac235c42d48cf1043a2ee262fcf7b1aa51d562f0859d1be6370c6b08d890b520b3c67a417582e205d48b945e18b3e04fc12c859d279e180a0a7cb7f186e099c5eb413f827e317c31186df1a6a053c3ab8755033e344a0a7cd350bc2053c6af84332a8a019c4604d5f827e377c6acc7531b45053e315862318be1aec6f2842f0a5e05440a78d949a6b178409f8c5f1a6a1ac46a1c3951b5134de2198ad690631c0c4184d358c465e1409f4d138c56188c35c86bd1b2e336612c8c4e95af095c46045e1827e33642f08ad70a4a377a56bc0e91a061bc436f81a71a25178609f80e919b2340c2f08c5f0c461b7c56b86b50eae1d540d292051a512b5e09f80e919b2178416e8c5f0bae188c31586b7027e03a466c8d030dca1bc436f805500ba09541248fdb069e34d43ae838f07722b5c7be4d358de21b7c3a983229a0716742d18c9099b3175c09f8c5f0c56188c35c8cd91a061d4c67dc59f0b3a16842ae971721260fdc1f38d9a99b304fc62f85d70c4618ac35c86f10dbe33ec66c8d030ea6344e0d183289a0704fc31186df072a1d7267dc59d027e178407486e50de2168c10b912500ce09441a783531ee20e546664cd98c56188c2eb8c5f027e1ae443cc8791ab61d4c6af487981d216745a788791a161d4c689487984ee36046ba45e1827e018403283952a1104fe3c485e1027e37ca2f0c5e118be16742cf82590c0610cc43c8d171bcd21e612c8c4f0c56188c43c4adb81ba0a3c90249ed9a0a351413b8d428bc327b42f087891b2d28e666681a51b25289e69a8d3704ee340a2f0c13f18be28e4513838b0de2317c51385e1098e33ea513cfdb0bc24fc437286f10dbe0e1c26383270316044c0d0927122823e4c1a749ed8b3e168c4f68469144d28e66d486b11b55289e4f68fdb01c24fc4372862b0c6618d43788623069e06f45138a3907720b74a82959094733f6c0de80e1030a56b41dc4a278c6a01741dc958f2de927b63c48c5f0dca18ac37886230d7a038c51389ed06a605047b84a278dca1bc41a789ed8c561674311859f0d7a1ae4218824d0c05178601986e50de227b412791890bc20d3a4f6c6f10dbe27b4192813f0c6a167431185a31b5233643c949ed98be18ac2ce86230b460a241c8879330911fa66ac85a91af117a62ce85a30066093c90382168bc3167c2d184691fb64fc437286f10b3a1b7c14493c9064a03d4afe953915ae49c2100c59f0b4611a209fc5d718be430c09f87891bcd04fe2ce813f0b3e317c2eb90b31fb633c42f085df201e1b94378814504021fa490182db231227b42f447e98c56188c21787890d6d17a62cf859d19e219dc16186f91456289c5a782dd0ca24a8412e80bd15b6231c1af9253226e1e9c13c922d0fca545a100c2c30b3e1674678870f0df228ac5138c5f0dca1bc416c8249169e0d3c32892a12d36097433b8399118e23145fc9253226e21940638279245a1cb4a8b835f27c504fe859900f18be0cb437286f10b3e192437f90cf0586176c51c8a3d0bce17a43a588c71196494c40f813f05b2092485f834f2d3609741cc8279211a0f242d4820106be031c3d387e9043e35a42158d6c827f167c62f85d72166435486793f11fb6437c31586230f121adc6948de701ca04fcaaa50df85121e246d54cfba7e21b9437882d9051e462467d834ea19f433c62f50d58bb628ea867c5d72187188c3159848a17f176c5a950b38bae188c62f862b30921e248598c5f0bae188c31586b71b560a246b085a91b8642f621494e2a167317c2eb86230c561e2435b82550b3a167c2d18cf1215e37342df82291ae142be37286f10dd6167c36f90a3884649d256dc59d14520b0c62f82db169e4a84465881f078a0e7456d50938bb632d2846d24524a92b6e608971315b5403e2ce859f19ee176c67e4fdb8b3e168c23494049f2707441dc4f7ba9de350a67dc6e50c6a1bc4311829b1ef60b641a983b919f63df609281d124e13dee31a862305360b648c445abafe616aa62fc78d18bd36063a98d809b1b188c36f819b033a1d7262fc59d0b3e) (q (ReplayFast.packedGroup 6 0x16742cf85e30bba285a3ddc03f007a35aa335c8c10009180609e8d90851f075c25f4079800a2b5c147860129c601e40ca8c8c84571ad43c7407981aa00d411594e3191a01e40f7460195ae0014215828f030e06740cc860129c601a406a8041006a1b9431586350b4616843dd81ef004a07040e192650f0219ac6f1428f95ae0a3c68e819f1a312b5e002842b1a9d28e612c912880f3168c2d0804100f2009437786f1037606d408347bb80821bbc37881ef184a06ec08346918c561674311859f0bfa2b5c35e460199f64742147c0050d221eec00294e30852167c248832b051e18042d0859d2a9201a4032805707ee029451c8dcd092e376a51cc005147200d4372862b0dde1bc437586230dbe336435d8c8b2371336600280350dca1bbc37886eb0dbe07bc612878f037e36349394c8b984a06fc9398107013245ca641c391042d31ce326925a984b05240f747bb8b3e12441958d4b092e31ca348c0050b3a1eec34894cd1a9505260af81488d2300143488c2503363672612cc2511811eee00287bb190528e60ca81991471320e85e842b1ba12b6e2ce859f15b531ce85e8d4c95b71acc9364843868e17823ddc005082e2b6c6a89697099603142ce85a129c60fdc22e84811a0a01c404787bb10861384345941b18e52b6e002859d0b422b6c1fb8c2588561174a038d1095b706740cd8da4947318cc2ce86230b42322a460c59d0b420fda3f3c7750b091a462ce94cc8cd704fc90d92168c03375424b8dc88b571bfc32485aa8bd3378c209cdc70a3234c2147c499093e371210fd40b011905d602a8057118100166de80051a4a06946cd40d38d5e17f205cc14b29ed001605c80051b1e0424120823d1af22f146ae40b9800a363c09d80b90f96042437886df064a042c0768a391a7902e605c866b017236e406980051b1e04ec01487ab007a35a40ba806b231105d601480b91b72034c0028d8f02761eac01f8cf481a7104c20b8cf48173001408486f10dbe0c9c1928bc51af202e468d859d07220a9c8928d688173001408486f10dbe0c9c5e28d79064a363c2ce85a301b20f0c1de8d491b5a07040f7839100ce085a002c0051472366a002c0051a9202e43d98d3d01a6343c0ba8d7901da1f1c085804b2a0209d46124175819205d4a8040059a7a034c687800501721ecca81827502ea35e412a80e505ce1ad46e140d39b36034c56d8d7881a7034c68d82a7055235a46d683410bc1034e017800502121bbc37885a30b42010403c8025020e050ca7b8dba800b042437786f10b4616842f48d69000a35e41478d49078236b41538d1b0082180410f802f01a601e401286910165087e300828f0bd235a40028d79046a00f410f80291a1e05d46414601800a35e42f48d69051e35241e08dad054e346c961806500c214bc6dd428f800a35e405c866b0f6618040ba95011a7a061c6de41758b3a168c13a827727f23572002c0050fce3522002c0051a360a3c6878071017217a46b4866b007a087c6dc87b3005204e40ba8d5d2ab608cc3d487c106e71334055428f84aa03746cd828f05b903f60768372800b00146cd86330c460a3c0d38485225d001601485e91ad219ac0028d5d0466087c01e87e71b3603f413a8c831473064c6de40fd81ae4812002c04104aa02e43d9859d0b4600cc10b93c904ea343c0029501026634f407e8d2c8fcf366c0cf8dbc8cd736e406580cf0cd517a61259188843f104c2f440b98fa202e46b285e0817300a46b4803d0172087c696813314721f9c3d28cd91a0636e266cccd9085e36ea681c0d1019e35e4b9c8d4899b34afc6dd47e78b3e168420985e919b2370420c840d1b6d17a62ce859f0fcd087e2f4821f1af117a62f48dad1a0602f406480cd0186343c6a48d1b00f206f40594d039ad208d42f48dad017235a401e80290b3a167c68b87a50826340a68bc635027235246dd81bd242a5bd41da47e7aa5e34aa2f4c143017235a415296411af112ee0dd81ee843f095405c953b1b7502e66b48d53068602e46d686e50c561e041d2813e81730d0c6d680b9027235246dd81bf2a3a006415896631a3502e61a18dad065a1f9c01485e91472345c6e080b903e235741888d9a81730ac410f8d1b0b7e074c05c84bb1b6d345e2f483431b5a050c01e82590562346c15281d3016635e400480792a6a343c2098d170f4928e611a82391af228e46e045e98286010c2ce859f00ca359c1198235047235746bc8dc10bd24af26b3c0bd00ca00f42ce859f0f4a340e681952f1b81354e19687d11aa535961a3832d1aa754346964d43807a08e43d24d17819602fc6dc8d1b008243c2681c413083233d69dc8db6978b1bc436f828906492f0e0759278947316742cf8d171b8519ae6a486019a1e066c6cd43738272042a0bacd0304ea02320a4c16122e504fe09f83a1029104fe09f896512ce05241cc86350de22db41c1817514f105260a48dab029204fc6da8387076d052609f859f06e62efc2ce8bb91a86175c6a98bc50c924954463887502920b0c358866b1785052631a8623027e16741b98bb91aa62f146a185d719ea495446388772bea07fc300829b0292066c0d38d928c0304fc2ce83731772354c5e28d430bae33d492a88c710ee57d40ff81490de21b7c3008327032e28e26a9c39519e91806358860099eb350c09f83730b3a) (ReplayFast.packedGroup 6 0x8fa027c38919d900d628b86c70a1d00ce409881510c2232c29e80318c1a1d2a017c4092abe10342e384c4801f00240219222801b007422797bd29ba1232005c78f2ba500260048d5d001635ac49040099ad600340048033006a18fc3eb892a801b002437c839d04c61d2c46288bf10ca43ac1b482e90d9e4c7c263400b84ba0024328800b1aba1ccc006800f073a0e84472897b127653442ca925512da231c45f97812dca21d4ac0896912ee34f44be400f801a0b140048d5d001e25ec8468359098e0bd41ad893a801f097416280090ca21d2c45f88cb21d6207c1b483c505d20d64263400d801e0e74006400f806600d400087d70caa0b1400486511aba25f433888cf11321e6c3a5400d806600d43eb8655058a0024328800d001e5ba48a3895911960bd440f94e1098d003e37c8008801b00cc01a80010b72175c16280310011002e6ae80090002013c0198035130e0e74007845d005e24dc162800d1452002c2dc8a450bae00c633888cf291e22643648cc6805f013c02d8059006a017402f932f24060034161891e801f013c000805b00b200cc02e805f135a3544901800d05860b145ac8936801b013c6ae8987073a00240068d531a0100360048d5d009e261caeb8964801300040188033247e1d144c180091a0e2792004c74505ea322c263839d06b200241e282c5058d00263a28009073a00340058a210df60bd4263835904c6207440d886521ca0da4367872c801b1d140068009134e016402f8a4109ee1e3c26c82cf1fe900366b59234801334944e7803316b21d140008d511442013c524895f1482196467d800f0c9a1a0435d8d250e7a00240068933005e18f41c382728c9b00cc01a87e91b0900be3a280011aa22884326825d0996257c520802f006a49fc4e38595089a283c39b85652dca02a6436858a801f1d140008d5112be29040078659005e00d493f89c7144200cc3578489086a18ec226829b141e24cc39b8a3510be5d144f2400f8e8a013c52480011aa2257c520802f006a49fc006800f00ba017c05486030e422454aa384091569273e1c8923481531d140008d511442013c524895f148219644e78a330bb600bc01a927f001a017411486810d72271c0048059016e117401992351efe3a3c71d8fbd04ea02a41024cfb8e8a00cc16182c516b224ca4afc2cf0e8a2884345805900ba017c30382e50f1e257a639ce8f20da0ac47de49e18c7612224edc79b0e91273e006805d23de5a4411383411a011f2613187c8932f0bf41ab4971843a17924afc5e3200d1fee22087fb2e8925561f38fe4923f0e44b4048cf806600d49c385b90c7e580a243c00119d9013e243804f058a1c34b9f88d9103e1d14b2a88cf1a6a257a3a2c3951a49121e692804f072a0b1e1c88932809f013c4b88387191505feac19148809f0b1c027864302fe264449d417f82fe121c4e742c782fe121c027868b132e0b1c4e7891e890f1bdc38086ff1aa2276a163c04f058e09740bf86430cda00bc01a89cf074a4a84ac296bd0e8a231c265870b12aa121c9ac49cf809e0eaca54499780b200bc019805d0cce09ac172829a92e3013c321866d132225c438083a51ad926461d48d6882ff013c336817f0c8600cc01a88d511a221d43cd83e91322136494688a10d1e1bdc67d417f809e305432189cf132e1c0426c817e924b09acb0647478e2e3592027c9e10e8e359c22e8d5f0016357449289db18e625c2005c04f0016002400794589af31c343964747806200cc0008747070a33b23a3c035265e196c6b3864f0e8e25ec33d83a50dfe35b23a3cd670c9e0e941c8950504b61d1a6b6c70d25c9359e6b38d5f124a35ae1c88d249ad3098c3a34d679abe00044c88d5113b61bfc16283a523aa42344b8835905ee131a4f0cd5f13c135962b587609abf0e949bf88bf21921c34b954d5d800249026a9c3592119354601980350cbe16ea6a6d0cb0ecd352e2b388412f89352633691769a7b00bc01a844d0ab2543a69ac3591a0134c621d92d08ed74384877876a9a5f19542dd4d2d8a02515a695c6430e95349664595e897bf190c5ef4d1d827a3a8a68dc559214d3466200908a9a2f1c04c1b4d0f89a2426a5efc56917bd342620081769a0f257c13389829a071c3c2ee921c9a030bd42634cfb8bae16e44ed492b8c9219444954cf58df2523266cc6fb2021323638192929917000417a974c8ae7011402186f30dce0d5a210c8f10ae6240a1f9c42107e5102e05b801d0036020404185cb2dba102a56dc56101212b5e25684808f6f08ac6f3466b895e12062cf85a12afd10ae2188ada81a716742cf80d280fb031c03e83f78f6e550203cc4190f550016002842b000a5a5c2cf85a300f208c46f28239045235b203cc0050b3a53341fb835909022b5c6888079000a377c69a8dd1019e357c3e3866b08ba322c69f914b2a81322e6ef81931b453096ab287a495af00a4015802715ae34023e3c7bb108634ba240c0051bbe16742d094f887ef00146ef87c70b3a16841fb84811a211f1e03c8601000a377c69a8d5f0b3a37946128d271b221f1ca668dc68f8f091403c80c7004e001401f941f0f6a009c3d287c70b3a16841fb845d281d309603c80c7004e18040028ddf0b3a16841fb94cd08ba063469f8073011e1ed4612941f1b8d30961228d9095af341c18b8d089183))) (q (ReplayFast.packedGroup 6 0x5b7c2e486af005e02bc058806d1b2237021fac30118861a1c32d83f50d725e0c34a43f5827e196c25c86870be21e2439d863d04d209b41fa45f1844617dcb7843f58e4a1a1cb6f81e1080e00946c8840506020fd4ad493d50bae17c21fac4e900da04461b1839302220c92180c7250d3612e40f08407080a0c0411296f10d6600bc0fe919c86031c9434d84b903c2101c34396df0602009405884c509d20b74136809702c24992180c3010e4a1a6c62181e1080a1a1cb6f81250d560fd403646ab815e200a34dc257049248c21fac12503c2101439286872dbe019cb2d8dcd0cb612bc35b94670d290c0609f84b903c2101439286872dbe1ac435a86ab246213143ec8223014a02bc8a0830100da44745ff87f719ae1cec31e83f5135912e60f084050e4a1a1cb6f84b90d3648c4112822319da04946e6c15f1b5a076a401c0e10d4f057c0ed45f1988617c4665469b988617bc34acccb0bae17c20f0c6872e06175c0f085ef1996164462185f1906232720f0d7030d0e56cc10c85d719aa078422484a3099212fc05284cb0d2a17c4131874117fd17c626585d70d36096c34a41e1993a335462184d90d4e5c0c34395b3049a175c40187252dbe13f40f080af0dee374403685f11b99374666a87bf059e29263c68ff48def10c427b41e19886335412684c9098218dc6768431024a511c27b86f701c607840ed8399075a0554b2c8bfe8d4f1a1c40197030e4a5b7c29884f9193a1a9c26484c119f658ac2248431024a310c0ed8dd12b411a9e3438c9d0dda13e4b8195b30432175c05286a7149212fc082863b089258346218bff04c6374466a84d90d2937462eb85ef1b9b323466546a7815e0294b8186872b6608642eb84cb09561a6c12d869519aa17bc1e88ccb191a310a34ac2cf0ce20aec8b386948d37132c09f863d0d36198c32f86a70cce335c6658cd516821bfc33895849b930e14aef826b05ee4dd433082152cad37162c590c10d1d1b2e36582630e66190c33882cf0e96231c45f88cb226e21d444690eb103e55f415c938314365adc1e483c5018a124c11c96c09b871124a5d80d722ca130a1fac28105b90f4622484e324c602c40528683097e128c32c8a03027e101c20287251b220f445a0911d17fe1fdc66b873b2b2e09a4012812507ea17242fb835306c601b21fac73b2b2e138c22486590d061adc35d93c504fe0a0cab183f524fd1fde1ce8dc30432172435d82c3056e1fdc3cd92553069370e3a18725140648c43c485ef0bee1af4665806d0586423409191b687a3370c1e88cd69b8709d493180b114061a0c22484e3097e101c6c88725080a128c09f873b2b2e58fc1398225246217dc0368dc182460d8c1a943d1a4c602c4341844909c612fc12e82c5140604fc328888f118e232c9299137103e09ec045932124fe45941e892c5174e1c946c88dc3073a2ffc3a08dc12b2e09bc0124dc3814a0f1415b835904320d4c0e8834e9b8305c41d681250a52067c0ee4dbd8e6e60e26ddc44b07b90526015802d0c9205226dccf7f1ee616fc7b24db7873e457c46890e50f361d2436490e88b5f0e7491741498dfe16ba004c009029136d60048eac943f002450f4dad801256f26d2c0092c213676004932896af00245ab47d980121f6245dc0091175366e004936a9b2b0024a594d938012593a6c8c0092d51221e00488869b1f00248714d8d801257ba6c2c009230905f6004817c9adb0024af34d6b801252d26b4c0092b29359e00494bc9acb0024acf4d5f801247f26aec009238505a600481689aa700246eb4d518012525269ec009286934d600491829a4b0024a404d07801245f2680c00924e533ee004917a913f002444f4ced80124652663c0092301322e0049050984b002488c4be18012444a012c009004901b6004806c975738747f784611fc12c5e1628b10956b17948ba97be949358ac28583d9097d1e5e37786e70dda1b843cb4a458cf21c5c2b4876121de6192520c685045128ce09b811a945311745d54a218ac65262024c0290091043e33f810e8dab1ccc36a431b80560c6a1e7c01f079d283e2b38be083e300f40f849778dfe25da0bdc08502f51f3631787cc894b1bf425249e58dfa4c72251c44909451c761d3871c939f15ac98149c78002443a40ec1331039013e000804e8c3f0ec430f487f8aee21fa4d6c001162d269e0009330930f000498a4983800250da4bec001289d0c8e000832286530004194432580020c920dac1b5297125ee00094a28f330004a2241f183e21e624bbc73326a525b639b936292d31954b8647f38df61fca4b2c00127c1257e341958c92b300048a1493b8e665b9a49bc3912f5524ce313976692571cdcb7249218caa56da48fc6f927951c26384966c922b0e44b3048e5ad8e5ae2467c3a32bf122060009472903b03ac085412986ae0d3c08081288fd3188431384c28e8b1974bc4464d827a1cb22e3c05300a207ba2e0cf591c96125c7a945b9a52a4a24458453d87d21ff460a417b801209bc0bd432780020c9a19fc1432a360cfc09645178bee44e2287c0271849052e0a59144899f10049f944a18e2219bc20085dd0b82220425044c7818e5502246c6410e226032163c71128fd08fe33788751072133c975405f89b24a542b1885880bb01747a383bd1e7101761e1984c80b704dc81440598056) (q (ReplayFast.packedGroup 6 0x1dc452d8b050cae04c45a7870d0cf62cb452d8131169e564cbc48b150ab62022582c13116960b7c1678af38f1a50b252dc131169e1c345968b4d02622d3c33d97ec900f296c5a68131169e201c3868af3160a2c8e33d8db695e71be40988b4f104a35fa52dcd8b165a04c45a7876716462bcc5a1855b167214942b590a70af2296a579c131169e24b6386867b22fd22e617c8216901345fc5a1480795e6201cb858a5a900f04c45a797c316091a362b1969d0d1a162a3b8cb05125a22ea098ca5b02625cbc58241318ee2296c403813116921a149078d828ee3296c403876d0ee215842bd857d16722d0c591983b10ba214c2678b492ede2cb2403cd8714b615f45918b39181a2bcc6c88b0510122f3c4038b489013361c2be8b23167230345798809179e2d22404cc0d15e6361c59c871f0af62d0c39086852d2217542eb83fb06b64fcc9fb872e900f47bc6068af30742361c10c871306b6364458283b505d615ec19c8b391686201c404850110ae22e4978872e9b23303457983a106b6296c1d891ef203a2d2499f934a981b30341d98a5a981b1c8c60687230ef618c41ce8a5b2c262c126c3cd87160a36446c1cd8315e536469808b490e4646d45a585fd05be177416790069b0f02445a58d87234d36361c7900486db098c1d4836c943f2ce499c88d10f364dfc59645c988ae287a098c1311b1a2d2c2de85dd0bfa36445a68b4b05be0b3c2e44d91a6f61d2a098cd8d1696231c43a81309b1b1e0c5a686f90e9222fc8758a5b2eda492c57941318bba04c45a688fb1b17564c58a41318d1604c2606d23316960b7c6064d878762296a6c1c267165935fe4968a5b075a2ce486d917116862c8c2bc8d94904b23443cd93a68b5b1bec41288650b5a1cac6bdc1ff06b20c8a34bc64509b21a5a6bbc3e725224e726b9d191044d233e336825f05aa0e7ca9381512806225cb3a471987461c6417588cf2b6a22fc3a54c6980d24cca5d5c25304b20c9a524c7e90d7925561ac832691f7191426c980691f3193ca2a929483c7077c0f181eb025520ae2f785b2900709dca8147f784aa094414b47ed87a20c8c17c82268ed71c342b387608ecf15b43b546cb8702401437883051b351ace2ad93228d57033c39687290c9a4c42308c6150c225e1a353c0f102b91a6e0b78da48a6701140f98d8c8973087c2b392e688cb087c2b3973a87eb159c10f87650ece21849ca43d185ea0c8a180c24f0645088e21184af2b31087e2b388d72701054612f866d05aa5d8cb0f41318e861e3a017c5610aca00bc39181310d0a4c04736920f29560e640a88a7d11de23b410f8aad006604942998aab00020bd42f88aa10dfa4dfc46288bf1092219487585110a1a1ffc08483df0d9e487439685d706b248c42d98325064e0894641421f8e4614c4a6c836f154105462b093010d0a483c39185630a62054456394d906de2ac20a8c5630ac21a1490794ab1502098c47c8e6d11f60e6498085570a621d0c01981250a662b1417a86f902a2295c4b483910a4a431c2af904882a31d24465881f118a21244639253058a194413c83c503fe0d6419381090a222ac2098c561005e1c8c2b281310d1247d4a9594d129560e64543826302a21e0c56f80330df21d2429988c7118a22fc465925310922194875881f05ea1ffc367821f07222974162865104f20f140ff8359064e04242888ab6843f0bd455b81e18a221cb4084835906490546a68872323ea14c41b78ab6826314c4554920f30c21a041b78c68824b0e74365402f805e158c2b38cd0823f091cb67402f805e486a088c66501271e34bc24033ad6e205401988cb0d8e1d22017c5670aca158c2b0802f01263354621864509b210ec3388737059e4e0c44c88970f36044413a825d111e0b7c8c78d7319ae361c3a98d7e8223310c66a84d90c8a4e0c44c882b2daa022c21d846507be0b3c3388ac903c2101c20287250d0e5b7c39b8b41023e13dc08882230b9e095c524411f9682310c66a84d90c8a4e0c44c882b2daa022c21d846507be2b2439b80bd015e047c791878d1cfe048ea9f8071043d047e0578cd50c8a13649c18899059e19c408f8d871cc2434c13182af17fe0eb47ee411f99aa0b3c09f878b0e76199408f863d053a129c3a98baa823f02bc31d826904da131401280e3024a1a9a088c4f705ca3fd45d58d7b0f161d4c86987512fb1024e2b08567027e158c2b2802f19aa2b240f08407080a1c9434396df065a448c25182cf07a201b41728131024605441fa8b410cce44745ff80930f161cec88d826904da3644088802481272d04333845d15921a1cb6f8d8b1daa446c08f826904da1f4401287b302be3c140ac8093014238820a8c15106010fd62b18567159209740918cd5059e19c439282f522560fd41a9839903fe086415c87ed16490fd617a8115064d0f4666a82cf0e4a019c11185cf04ae14b4180c78d1ff900be56483d11592078425c853106020fd45a082c50d36360c01790028d372d04162869b1aee00bc7ea469b8d361d4c2af469b98865e0c64e8ccb07e6255234ac4e929d500be09f8ac916820b142f884050e4a1a1cb6f832d0f12195c01786bb095e13a403681310246028c34d87531caa3b3c34a8e168d3739747688e1d0d2b047c87f953e814701ec05145c9a0021d4c7e9402f8be2101c20287250d0e) (ReplayFast.packedGroup 6 0x41aa7dcd08f284a3ee285fcced09892cfe21d8b3ea17b015402882dc85b70b6416d806ca16b2b3c2b28aaa900f1d2c4038748a1671a0cb2f84be908311b435e4513985a193c4c840318a260e7c2b383f51082234429b879b0061424e32c9734a0fb43ac836c39d0ffd414627e92292e8922ce8c38749117e46b486488b2a06f2084270501da5ea219a80ac8d107e940463248130a01f2a6c2668aaa90f321e450b500b889213fa738c5ff2a2647742974e43893212547214e538c86560c695463789fe157a154ce71054a0aa472946258c4a18dc24450078722449278bc449180538467088f171e4d003604c800c82531bcc0944db5838236d266cc70f19b13f8e6f493549d234cfc7f14d1d8272347234ac6830d29233e32288ce9a0f190cc044707874a1c1a1e7c387079d08ce09c8e90840f08cc1034a4188965dda2c8c6830b2125ee1238a408c3f15ec30f42d38dae0b4a486c5bd12190dde1bb8d0686e703041b947b9842a1ee2287c70f12f5031e063850e99931bf466446cd87421b32443c667110d400e1d0839d14c940060368d6517553fd63a587012ef13cbe27e8c8c80bb01747974ecba16a07dcaaf46a780ea1a9a198c33306623b2a71fd20d0ad638fa7f7d7c317513f8e93e822f05f20c8a73cd1690d253976320864702612a6673c907c9383397454c89c09a2f345c4dc4df79fc63e9a0bfc64302fd37d66fa8df69cf3127c73c4fe9a4724f4a7f2cd65065137f606080c71bf93f8e19a8eec8a931524b0d404d89a213740264fe1abca142a7efc3d50a153f6e22693409d8b1b7c37886ef1a0137d60668df4917322e4aba8d649cb339647624fd5866e0cd480e4edf9dd23b341988ede9d530b3cabe4e9f9d3e0f0c7544fd38ab22f427e5d29d10d13f1e345878e9f8b114c224855e9e2f09dc78b4fc3a4fa0c9a4f0c62913c13ef605b81da9e4b150c2af4089889e02221dec3bd1e493e8619288b991720c827cac26919153e366b2832481eb03d4bdb4ba18e221c4c3878ba09eb31be49654f3d85f20c9a763cfc311ca0f0480c4a4183e62902148c2912491388e1e18e229c9f3b1c79e429f9c9e3cf2149c6230c6a0a7a141c283052618f27a7c6230c6a0a72771c97d2ca11cc631393468e5f1884bbe43d78e7a5a4450583d70b950a5639786c30e610a1614a82849c9f3b8c8054e459eb2391424f8f4e99df17742f18cee9c1b00fc01e80391c9d380e014802d004e380a700ce0d1c013b8e1df90369daf08c411682369c1b03347064e019c1a03440648e10805700a401580271c01317e00e966493db317c4f6813095ab178c2ee8ad49d933b2480a8ee3066a3e82764cf8d1dae0cc47644f8d86660cdc7c64f9186660cdc7c84f93aa0e15f4a794ec79d8e402a7c4c4c50982114420644bb807612ea72cc0cd1cb13b1672c80d11d893e067c08fe3082a3fa27c0c41d08323f7a763c3c31f950f5e1eb8408897700fc01e8ec6828303540a084ba9eff1b9ca954f7d89b213444c74f7b8b123fe2582cb0521593b4601494fa9d9f3b4476740d78082035a720c04500d9386e12782550641383670680c7019e386a706ce0d01963c9a6fbcdf71c8202fc7064f7389b213445474f7184160c9a72cd3e7277e39627b2c24f04aa0c9a6fbc0c7018237da7a9c3331b7d3d1e32186f922d93cbe7e38f2f077e3f726b6c73d0d0a021c6b64f3782723cda762c0c31c893afe302855700d9381e20b90889007094419441cd9c0e3b144018ebe80ff073403f4f3984ee2d0a6fac0c3019237d279bc1331d853a4609a8e9080f300fc03c4de381b2378a6f8c0df09ed37a60e391a09aaf1c8c17a834e8c5b1cec39e862d0f12355a316d1ff1be21cfc39e86370c5a2c5450f8de903d610942934f2188ba157a1d5c3a907562d8a6eecc0907362ec26abcddd1aae16246f84f1d8eea1e2278dc6230c661222782c001061e1bd276ac03f007a3c7211bc2371daa090c11a8f949dab08dc7c082391f8908de11b824504823e22768c239048a3c6a767cf21046e3cda756c3432f3d3a8e0de94969d1f0914b794b6989fa2da273fc4fd097139d63bc81c50ef539764e08499092a39d2725c4cd0aca162c435886910ca216cbef872c90b3159442c983a9c771ce413186712c124e0a713c6112e6d3886328825d0e66110433e8e21111a217c46392370d8e4a82710c6d30d8a44ea70ec67528a537ae139801d0811378e21484f69baf1404955983a9447097c3288a2306d13756000859f0e4a5132185c00106152d763288b5c9ba34d748cc4dcd8e6e136421d86931132216cbf090d29b831e0c99e4da58abe142cb1581a307aa1222140c281052212f26cac001265536461cf931a9b171bf4b8c4d87a3ee0f1c09a851c9b07162c355858c9aff007c00c8272982b30542b590c4981b30342b3856b166d30365a3856316812d3e5ff85631811035e06b806c969b112434384c2869b010c022834c9697219c2c643f387e65d641fc4b498a0213f45944b438b5204c259cd39109b213445e34b2d84ee389a58acb1515a6158c5644b158ad6159c55f4b058b12426a52dc56d0ad62a8a50fd21b2431202600e9614900f183436385368ee31a0ca624131965a04c45a7880707321dc45a18465162a13f42b3821f10c214dc30a985b2b262d323b8c131169e1dc450f8b4c8ee3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bac0e181bf1d891d5600283df0b3a167c3aa88789a43168c2d0855f02d206a2641c59d0b46320a09cc139027a348268ac6350c460a6c00283df0b3a3452513ca271ae9342e12a86b52b39289e002859d1a16356c79c8da88f8f53d46cc4095800a00b43e38dc70f4a1ecc6888095018e289a682c1e91a8a03246824f259e4a064478d511b800a0f7c3198623223548d68018db2a45f46bc2af5229800a0f7c31185a304a24a5a913c0050b3a26644e883e713ed371e6e380048c0318046a75125aa16353a88dc7530c6d444e02b805109ed0a16142911aa0a707541be4e178cae51ea707ce171c1d34563aa8d1502610a36226828c9dd71c8c8954edf859e5b6219bc03f00763baa199cedf06660cda5a6c73d0d022102303c5fd20f6181c5f084311699210632c88410c79410653a83a715113cf634e8f3d04e53ffe31481f70a2d3ede00d8011003209b46cd46a19f4a3f5477442918d420a427c8c47d29b53e2e126984e9eef1afc7bb86bc9b8f10546e34f718cb25c8a7b7d11318c1381e20f8e069db33b648928f329e57167c39f845327593c7e93f844922ca3d8a397c72f0e62130a758c70d28ca1cb254cc71315313936014802d1d610cde19b8f969bfb37f47268e149cc30aa47ee8f8b05623982743c06b00c613c2739d5131609145e28b82269c9318a491d428d9ee25e7414645178a2e08ba722ce871ffe0a9c7db43319f220cc476d4bbfa5a65abc117432ba126196423a956d06552d0e8298f6f208238a45a14a998e1e2efa02dc05b018a553a24ac495153112667248f1f054e3caa24ac495093239ca721ce431c89488e06c9222a0eb41d484c841d20dd48967ab841b1e95347668e9224a44712bc91144bd816e09cc25e52259e6604ec09e8e9aa0eb106c20f90749f373f3473382a71f3512062408f1a846b08d43d5443f887e32da911c42309e9487e2928f5ea41304dc904521d9892133463e52198846568290bc3a117594856c3288331161483642d9294a2b31c5c2c6986d10cd2c9e16f8b269a131c6c68445238de613e4200871b10a645642914b4ba5ea2d2a905d20b1842136463a520b89a24ea2903c4d118294806268885899eb5a7467a88af0c1a606a8ffd5c92d3947f62eb83fb14162a1a586c3b129261ba4586496d8a02158c4b651f38ac62e427e7c6f929113e7628c8ee09cd339a47e782a71f3947b60208047219d2a5e4418a96a3d30b1459e51e785c61ada3d1c35b0f452c9e1d28b269b7b165c33b8dbca3cb0e8433b935e9ad70b1412e82789a6b05e469a8d6aa3bb2e741338c94a3b75f0c5c84b2fad062cba5c2c2671709475ea2f8693011610d4c1151d5a67a2caa8e8c26328b9473626084270c5d471688082572d210dae1b58c9aa3870bd41934cef99de592a8ddc1012c553aa6131839d1d5146de615826716e50fceb2183f2880b17d420251a58df21ca28d1c1431fd5465e9b08c00a32b175c54b5191986e099c5bf511fa23e103a518d0eb073a5bfc518487185aa394a2d7c2eb06b616ba2f2d27f22ca1642291c5230bc91a3e438868ea1cf0ea4873423f8c8a08fa8c7c5d703fe558a8c5d255228e19440984405880a5c0a8c4c2f506ad461e37c9489274d46162368eeca1cf5cac873836ca15f18ac85784c88c5f189c31786b6895312a4bf14f37817e553a119c2331e6e3a6a726cdfd017e3932013c0270f561f2ca9051839a5646069bf8ab89e3700141ef8f1a8a9335442a94105820a15227a7cf4f1e0a0a5a8bdc6f31b75403e035806722f53dce7b9900ea2ff269c62f8f8ca2fb0c5c14b4b05960a3d7a2d5c5fb0bf201b21bac5e707ca16aa083d00506ea09c40838024a2f73094aaf51758c4e18bc35d517381c64432891d2df2246543a3adc6570eb53f4617a83249f3f5d6cb188f4307863f62735cfd11cd60a9c7cf516d80220054050827306a945ae23e862d08e53cee39795a89e6318a431886ba9c4703b4ab49520869703fc1a5812e877b3cec1de8f309c2f388c70b51698d6a1e2a8aac0ed2ad203f28a9c0bf22971a9ca5093e4a1b740e41df900c9f2b1cfc2298f9521b537ee03a80731bf5451606780cd1fd93db66c283248f33178c3cc4ed9827a04d476c4b2d9eda2cb47e6514389ce13a48944b4fa9962d3a8a0c5010882526a83dc0653059106620c907aa2730004a264e5ba27203340608e5aa2733ca40618e46a24f099c5d3432f865e2ac2892c1371d85447634e827303f60c8a214c42908460f72105c20b064540463289010a23718f403d869c81cf027407351198496613a889cbd52f862df2887c70d285e1caa881c6fb0e5543fe9a490fd9b7e4ed2878c1092769288e872879b144542560b296fc9ebb3d748538589212943be27684eb00d943a603493aea1c31a7c87050e384d20092870c6a901bf037c05150dfa52a218410f4eed8d3e3bb286dc65b232d4356be1826719713dc6313862f0d79358600283df1ac235c43aa95169ec71a0c271958b24b93cd65d8899b18113b1e27680e684870be47b8423b848608ec11a8f6291cb23947638f348d2318ac31186910d6d389e2b384fd1c4d3bf634096049ddb1aa431e4ecd9dda3bf42df8ecc9d4b3b6c08e8ea48bef19fc2fb85cca19f1a0c2644dcb800a107420a8dcaa1971aac2c550c38082011c26050c189fa489a847d033077e) (ReplayFast.packedGroup 6 0x145e846df800a366a365c00522c51ab6002974a810f00140434691800a445a335c0052b2d18f6002895e8c6f00144c3407b800a01ea25ac0050969040e00281028c6b0014a99433d800a0cf2319c0050d5918ae00288808c4700144be4473800a11ca18fc005063d0d56002835486ef00141bb4613800a43ea07cc00501f1184600291328c03001431e45ff800a1bd22f4d1dd17e917861fd91948b471ff463345a18c5218c435b459f8d1242fa22bc01d0046115c645459d9a3e4ada2a4cb9721aa2fba28bd1310a2d150e8988bbe89cb158472144a980c64712240c56b215911a633d91d0885f12a4260441da176447a209d32122450d2e2a491b286870d2c4b242d3b0a23ffa091c0bf02450256338809482531b9c094429d8e1a2a6214dc6cf05a50a4e45c8324809b137c02642898c8a373211bc0fb1b49080602287d8827304e4b9b417589ca370a09fc7410d9504e6309861081d31c6c65440d38ade375a04ac39d227900263818d76800b14946ef800900ae0254a11809503ca00240238043000a379c2ae922701a6104c3c19159027d0016004809502ea015431a859d0c46168c6f3819d033e0014115829d042e289a002c0950dde00141ef8187033a379c00486330c4612242af85550b8e15ec3c440d382ea379446080d2812b002402980570a5e02546ac8de6812b002402980570a5e03a46f3822b001204e46f38691012904e6074800900aa069c6418139045605d404a800507be18d42ce8623053627b478e8d7c82730024022817500aa320c023875481d3002431a86f101d204e40c683811bce010404a80430dca1bc43c48f1d03b2497c91a41398c4618ac004817502721aec07480950de216742d18f2503524f2419441398f1e379a074c0091bce02540ba80530dca1bc469d8f1d0f4a497cb20409582ea011c021859d0b3e34cc2f489f7012a27e2069c1750b3a167c50e8a2f012b176c6f240098c461b7c11b8009012a06940cc80d302721d5a069c009012a034c05c87b681a700240d18200812b00240cc8009012a068c1444095812a002411b86230dbe554c0d2875701a653c204ac009033203a40048095051306946cf86350c460a7451340e9812a080406980e884031bc436f86ef046e1b94004818d128e3512074c623001206942ce859f0bfa18ac35e80b91b4502560d18009812a0024074819f030e08045e28a3a8403227c9e182011a3e36d469c8d52812b025431a862301d20a7414980950c6a188c074829d1b3103a60ce8008812b067c004c6230dbe025407480090eae08dc09cc6371ab5002611b8095068603a42d185a1035205a4004813904563c6c69041398c561b943bc8b151bdd03a631982370dde5d5404a8289085e03a42cf85a308d204e431b911a827300140168d551be635c46b081e9027210743f08d42885f0e4404a82370686064c68083950dca18ac3c087891aea10bc6f34343812a069c1a1442ba69e0b721a1c59d0b464f243e340e99a6e10aca7840958c6a188c2ff809501d20a74149c543144d03a604a85ff046e1b9437786350de21b7c0c88947052603a42a142938f8e02561a1859d0bfe401c6b18c83012a069c0c98633046e1bbcbaa82930ea61e3c2af934f08ba424c30084811b961eec6a78d11018e34fa1a1cd29012b069c68281930c4618ac2ff823705261d4c3c786bb000a0f7c37286330c6a16742d08311053627b43c49753070e178442193db1ac601ac031834303a2403c857934f09e2449422e809486870d0c1da45e18dca08dc37786230c5617fc14987530f1e1aec0c981a70dd63b1433580d90c665d542af852508ba13ac2f045ff8bfe21e42d1859d0c6a188c14e87930f8d21e62ff82370dca1bbc31a86f10b3a168c36f8191128e21e43c980e981d248ba43cc5ff0f8f1bc419445ff8526034c11b86330dde5d5488d42939b560a4c0d38d151b2d0a4e11b82930de22eac62742939bde376c2c48d54846f08dc14985ff0c6f1ad411580e90aba477a2ffc5251bcd0a4e2ff819f033a066411b818710f24f0c5e28293258d17fe2ff85251b4517fe11b862b0c4618dc07487530bfe379caa286b71ce11e960d282891a5118de292800507be18cc3118193034e06948928d270c6d10be072842f1abd08de29282371b451a4678e87c71a8d08de0d282368a871bc434842378a4a18d43788623046e379c2a18187033a0a7443c8ccd064a1bc43d28ad6999b18d4311829d0de20c9431586230f1e36648b986ba8a8708dc6668543046e1e9437880e915af48a419447a581d236622a1cde71e3a35f46a742379bce150c69d8ad71b8e069c0cf8d05224a064c3a98005005a167478e878f1b52157c22e84eb09da17846949007046e1eec3d287b32c6234322f0cd05224a00141ef86350b3a188c188829b13da02541188d6300da0d8c2f04da98f123c7437286ef262e5d0c6d48d291d0e320a6d4c635000a0f7c2ce862306220a6c4f68d7d9afa0f046d94d3b8ea618ac31186bb0f1d343668695411a75150e6f380d32236150c0d3819f224a349e2988d111a4e34fc6d3c0731c45367e18b8ccc9b331bc42ce85a30f260ca2680c2550dca1bbc37886eb0dbe4f6c9de8d009a2b0c4468a4691a4520c922ffc0690d2217fa6bad20505be01943484d5b9a8e367c2c48da69a8b3c6c2af48798dca)) (q (ReplayFast.packedGroup 6 0x46fc0ac841727e50826024817f074a01340ab856b0e2e1d9446b879f0b1a07a42c588d110b6234c43288530ab60d9c27d934902ee105c0ac8bab2c7e2a520acc56b0a722d9c44980f109c2111c926883a82af195c6ca404d86ce269445d8c490e2e15c43b288d70f3e234442d88d310a6140429c8b670a6e30cc223931b269205dc2c581e901e2105c0ad84e110421f7a024c209072a0e940bf8717009201340ab97650ab65e243a286270c7e195c0ac82390ec9056658c825f18a2234c46890e502b1055e02683a502fe1c5c2b5876511a6235c432879f0b1a07a40f381572d4e30b20abc56b0e2e1d9446b879f0b16234442d88d310a61d7c280853916ce46fc28d8157082e138441f87d31336046a0acc36905d216b2026c3a502fe175c026815908064d8438b856b26361d9446988d7047a21943cf8c451342267c216858a880713ec00087170806195c2b5931b0eca234c46b823d1092214c432879f3032162c6c58717188a267c216c6fd16ce1aaa201c71718922c642b8825f0eca234c468884910a6439491e840282b301341d297650ab65e243a286210c4e195c0ac82398ac215440b28a9a82b32c640bf871718a21d9446988d121ca22540aa85530dce176cbb78c56809b01342ad97890cae30ca026c395074a05fc38b8c2d0a4a14042b892f509722d9c10f97c31032412c81c885706722a440eb91bf1b0e07a4aa78e66809308241d2817f0e2e1d7c345916111aa234446c925310ea439440f82390092264c09e8111161d01260bf84fb0bae1c5c1d2916111b2207c46890e510b6234c42988d510ea44dc929875f0ad605dcc0c813d079201249b08c15263608f40f38c45133e224c222804d012901260bf87170ad6458446988532692234442d884911aa44dc58984f31cfe05640ab8893088a305498d823d09be079c098929907be3aa404a80350156553c10d80490f810f261ca9748847305fc38b83a522c2234c43288d510ea352411c96a7161d08e611c933c847b234c429856b0e2e4d2427d884911a21cd42ca8703114a0bac87e42398ebe1532026c2390b7e013209ec66d0c8e097c0a882d5112a2c941e28693079208f420f80c7827a031a201cd270d920da2104c17f0e2e5cfc469886510a621243af8001072a47045e4855b0dfa5b6c6938bcc824f1be438696c281ff04bc07f812682ff2a4c0bf8c4300020824620839523821c342ad973f187230ac469856709fa2da437e8849295a0d642888b7302123f42104c74304120e9420182f7070e578412d8b11162e194469f8d4282ff10b40bf82088fc713f419cc567169505fe4008c3f0ce20b3c51d817f13320ce487987e318762dcc32086fb0bc62bfa4ccc17f147630fc3c795d913322dca0bfca3b187e19c4167838f18821e3c32186f902fe1d2c90588cb0d12207c9c787a316e528ee1048395187e14941678a3b05be3f3251dcd4504110ce619c8a92933310b42d78bca90031e0c4009547152520066548783293d1f8e1c795d8885b5cbc54942099796310440082091876192437f874b1322231c62188752b0230fc3408c211525082662088011476310437c85a517960e74131842d1622223c328969b17f2231c45f88cb0ec6131c92990eb103e1ed413c906d078a1f8c11e82f1041110b662093610bae10b461e85ef187e19c47a3442da6c24cbc21685d705ea31044cc86771e8e30fc952800306c60b6a51dcc411796200416182cf162e30fc9b085d70bde30f43878a3b06b25c9a51dc6f913321cac45790e520da0ba40014801979660cc5b9433990020ce4b978bca900320045e5839d072a46dc1d9924e90031e0c30f8a3a8673310437c839d1a8e2dcc1ad871305d645342d795d70e3a200461f8c3b187a0ce42f796789a8f310437c97411843534461087230e7a58dc9078c390ac2110469484f90f6d351699e97651b8228ee1b78c2a81774c2451d80ba9a874dfc6154d3f9196207c463925304f235ec1e24d3b8e1a4f349c04d398cf63ac269bc861252922262ca85e3111134a694585369a4f158c28093491b7e1442611d21d09b213446114bc585f22f123f6d27d0fd90aa61548fdc8c5f31ec206447784da438a235c47708d61802221c6f9291510ce2218ab2884b10cc31784249a431a0c2624d1587365b8a688c7010dfe32aa686c6831f11341620080d29a0309ac1c592b903225dd2666c00127d532a68db8bca99232dc49418b8e824f049ca4383249907596c64896410645313e32a85ab0d6d2f4630186b68073049401c8ea8978b08341914bbf84b618c431d919b2af92eae61c96db16e92e165c28bdc969b0e1c4d348718ce221c256bd1db17d12a6616796d69477020c3004a279792266c5b849ed94f6099c53349878e0a1c94490497da0863e7482542cd95160b3455d4965859e323a4afcac129062b0a4a3cc1113362ee2002c0051f6d21060028840918300145a648b9800a3c7a440c00523090a460028290897b001425e4879800a468a421c00522d91ff60028f948fc300148b547d9800a3c123e3c0051ec50a0e002828281bf001406f47bb800a3bb23dbc00522710a1600282848f4b00148704793800a3b2a3aac0052a791bd60028fd28de300147f546ef800a3b8a375c0051ad90c2e002830a8503001414040a3800a028a19fc005067d09fe002827e8dcb) (q (ReplayFast.packedGroup 6 0x1694345849103ca3d747e289ff098a0504a6681cb03a216240678ef51e1e41cc35383e507ce40dc3ea41418b4a27fc26294cd039607448378f091dde0f941f3803b0d4e04d43e887d50f66131c71881410cb2196c89741418c020a147ba85a921321ac47c591451fda08d47d4405b8e4215f4a68873d09961abc35485932462282c0f28407094e12bc3dd81f7309e019c37881db02061baa01ac6c50b4a215c324860b269a23243cf88c510ca2124a688525006a132c35a84e321da164c0a090711fee0f9c1e196a116e500d636286490afa4d34464879f118a212446394d10a4a1ccc01a8f5d028215f4305852500b50506380855f30ce13e428683e7120a2de202dcf5d089219645e584ff27dd00d62be860b03ca164c2c68035030e06742f2855f27fa1dc437381c12ea500d6a68857d0a4a124401a81b7037a07047868ef31a1a3a0468f805a806b15f4292859520c200d46908e81086a0abc15a888c806b53442be852520c2430c2ca81b502823c3477982ab1b5a00d412b824d1fee0a947d742ab81e201ac68f822d20523ebc51982ab05661f4444687db0a6a01dc0ae40358afa14948549061218653446d6803521663fdc31782a5004608bc7d74035a0c2093c12a8f79205216a47a9803490af2864373857d2602182c29290ab30ce157c2f284e3033a215a362c7010c165cbca6886c516ca31045b184fd18862b9cc228849184e1432621c6550e020b14447825d09be23140ff88490a1a0f7c3eb4c418c161954a68972f127a15f438086890e7a114c5dd86010732096c4a98ae7058a223c26f88cb03fe207c1e2816530ce0d64b7e86f3058d254e0b280048f930b1426e918f09bd1b1630587010afa534413187c9073a4dfc46288bf1092219487583692d6e1b5c17486cf02aa31045d489530d8a5fac00293b506b204c40848327058a07fc26f4c418c164dfc45f90eb0002098c1ce83690d9e1b5c4628865109219546c54bbbb0d233823e4c2630e020e743a488bf21d60da436787010e9223144328853109213f430594d11a4e1b165cf86550002362a305c57d0ba62c9cb9794d1087e2c9cb97857d29a21b143e4860b17462046c05937e8c171c0427d860b17764dfc38d88bf187e43ac2b196b7175a05543c796468f932e5c65895d724961f246558811058a220cbca8b30987f1c049bf88c510924ed44298c219b7e4d22362cbfb18421e3c8f54417859e190c39c867104c60e7461f91470d8a1b2420b906d014a204443a888d270610d48b74c3f84c619c439c88c7117e44dc43a90eb2afa4e0cb7f80a5099659da593c57d164d12a625482e4987b00046b285fe9877199c1348600904f010402390c3104e444a61cc4d9087638ea611ce911f0530860b9856318093056c338bae9797459423a8f16858f0b1c1914bab808e115c20847fd8d021a42002c65b0e7e00143fe4b4b88a605942bc8c8a964f1e3c0484b258af24dba58ccf45030638b21fac3a507e92c5e42493b49627204446a92569623232c40341518cda191c16a825f2a4e054444b91d695ff0b5454ac2df2859036e0d681b101b607ba549c5fd15aa42a251dc73b0cae1b7a09ec66d073e04f48bb49a1a4ee50b24cfcd331d09171e0e285c688c70b94a16440b869a238a111c0d90446488c25786590815030609a80c1065a0ecc353954f0fa21244231430d861a17fa353c13527d1118e3ed857f0a621a9a22fc3a52ded01e61228078811b556ca9f807108be118c8f0808c933303049f249938cb60012452c4e7239921ce81585892049215e2928b048d1f1a8c1724305860a059c95c45c38ce2177434785c29077609c70b48218cae1e0cbc247878ebe1e1c5934805843a0b1412e88049033272c4a289bb12de345c4db48018a323bda3f6c26715411ebe1338ab68e07028c0d44693a506360a313c2490fd9188679184310c33108c50543c78c9a0d7c1e343ff87fe177c9e0455384be0e7c386915f2806234421e843921ca22541b4853985e20bccae544f3862e16d226fc6512542573413c44dd9f9e223a25fc681295510b62648de3097d105e1ce8fe920d90dde1c6866504d6000417b912d2bbe4cf423f8377041a43da09ec8cf0279100e2c395b8858f0694193423983fe5cf2104d49307621ba41c7962280fb2c6c574983315f900b60bf85250ab601240168c37185a1c442b1807d0ea6480460f810b209501f62ad90ad041230bc8799523034a067c0d38f111d723d7c03e8e368413603c60f810b8afa2a42016c68b0ab601240bf802d0ac2158c626836f012100b60bf85250d16156c024802d021631341b782cf1ffa4cf416f410b8dfa1c4427d820910a2214c427885b108e21ac45685390a6e5e9c4f2858d0b160b1c326844501da042c26e986e8413086c43488af0411086e38886fd108e349a104c58b09ba16340f387112692224439b86fd09f65fac6818d271b7e211486091ad0c32111429c87af01e20a6a016c6fd0e2213ec133928f2fd200b445788ad116e216c423884f0f3e5e9cc0c934902ee162c07583cd04121cdc29c853705da21ca104c68b189a2a54611836f0afa02420acc38f0f1a43ca0abc21b000d0126026868b00921d7c3c68525071e4132026c04906ce0e940bf8717009a055c2ad856b0eca234c46888d710a6216c3cf858d0b1607a41048c2d0a02) (ReplayFast.packedGroup 6 0x14bc020856d2ae108760238041043a3f9a251c047008a19fcad944638d16014402a82cf08c5125624a8cd7214e412c3a990ac892b1d0c3c490ac885b4b6c3a544078ab6101c53a90cd0e8a29c2203c55b04ce2a24866874515090f96337913e86bb110436486d70aca34a2195c565246d0b2624a8b06856b2a945478aa11e5e2a9a10ece5f092e3fc2104c2df25ae50b20a4c1492e5e06d42be803529a21a243bc86e730ce07ec1ad821d056a082210eca8717fa301c10e856320690ad6925871d1026333c69b8ce28413316438e8bd483f71be486e41b580fa02842be859124fe1cf403e8689089230eca6884e30a8653348b280e38bde5a4203ec57d0d121cf403e84a301a2498c32c866b0b2202c4b9784bd03f6038c03e80d10afa498c058873d0d12128c2c88659036a5cbc25e802329a2481468f8209212506d6068807d0afa4c040da42098c5e222c39340e38d3a0c8c79e81a1034a4c82068c60b2b2601f601a857d00fa0344164835b056a038c1048c7b07320ec45fd8bd3078a0aac40d920d1809082616482df056a01f4071803529a20824543821d072a308a164c2b50afa01f4071803529a21a243c193010efe0ec41ad8a87285a4424b2d9641043a3e5a15ac2b5006901f601a807d056b0e6c17580e306b60f1440d82afa1ca41b203ed72f006a534415786f926da22bc3cd888f21a201f2157c57d2e5e00d45ea8b0b056a54ac63d86e7150e619c329926b055d0ad6b978bd516160ad41cc876f0592305cb97803506b61c4c1958a870cee479440287f90d924d5a195d72f0c162f5401a986717e2248427c928f07ce303a164d72f17aa2c2c15a876f0c16194c01a926b180e10ec3668a8717fa2f5494a856310ba5ea45f842b58ca600d42be972f06b61c4c344877926021dfc3738a87073219dc40286d130ce0abe366843b180d038e16280e32e5e00d41578afd21a2231443297e916010abe07198330069038e16280e32e5e00d4585826716650a9600b801d0042008c1398a3a81c7038c0a4c57d0291038e30580d1006a08241628b0904ce2cc2068c68b0c160abc07182df0a4a0344167802d09b23fb2071c68b054a034416080d90afa1a2c30594d101a20a94160965101c631a463d83b10aae1c84344873d056a41ec382865d0de2076c0438103055e0aac0c68fe10bfe35a479e8600855f1a2c16f8525055d0ad62be868b0c16534406882a526020b0403187210a4a1a2439e85cf1416613c25385cb0ea20ad2160c4f70dee1862152c525054a0ad634582df055f0b3c7fb42a58d16182c068857d006a0aac104802d01221364322868b0b862a1c1b78b2e8507459421640d18d160a0a01ac0d1054a00d4305857d29a20aac04882af056a0dbc02f8b8e856b0dbc5b842b3856619043228b7685670abc1b78b5f16e22e4c2ca8c38855f0dbc5c840d1806a182c2be80d10557156c84a40d1a9a200d45cb860b072a15f40008bad06de4e2c5d182df15ee149406842a5806a0a0eac9860a846b162479441f1a83647e20a0c525072e412a068c2c527bd00d601a857d29a21a2439e80d1028206d43c1972f177a19dc2c883fb0cb211242f29165050a33643eb8bb6836b498c22486890e7a60f492e8257277a0a0c2f241418afa05040a4c395107505060a081490dce619c292855f21550526a68972f006a2dac1ce86e70ede619c292855f20c10506068857d006a5344344873d233e54aca6c839905822ef45be8141176e17145cc41418cee165c5b586550e722e64000814902825e920a4cb9909f213f460a414180022df45cc85a50dae0ba417985ff021e2be4bfe8653058a098c39c87ef0ff2203cb5b835d245a09e43d68075087207c2087d685265d0346a6886890e42034408786550bde1734b2e85ce821f53442be93010f0600d40688c7b07621c843448bb70df62df45b5873907e62e6441883e70bae173c5d293d90a4a49f494d84fb20e221342cd88b705d24c7c16340d18afa4c043c194d1006a31ec931859103960fec5d280d110a64fccadc8bae81a315f49808783006a534463d83b10e421a2439e8001021e2edc3fc926303820744052859109c611744b0895d07321a2c2488525299a2e6439381411eae06d47618f33244a03441649208806b1d0c01a41218ac64fcc449858b07f610d426589fe806b53442be860b006a5cbc5af839d0df204845c9864924aa1d8cbd788c502aa0ba4367885310ca2e3cb4e872d0bae176c1ac8b950e4248c4505927d07f60c9c19193f317220694b7e41218c16195401a94d10afa5cbc5af839d171e1494388812102921dbc1528563046a3244853904b0bde043cc2984e30b220cac80542a58df22d7c13189491722254c57680010f9108d65c785250ac63244853904b09c62f2c8054149a9a215f45c78525177647cc8314121806a53442be860b171e1c4429286f92e5e2d7c1318949143242b436d85630f922e444a98aec80b7176c95d835912b100d630586c50b4a215c2be80010c921c04b9794d10d121cf4292934d118e23144648877226e21243cf8149006a1c84736805b0282164c2c6812108a61124b218fc520e20f9c5ba856316e504861cc85a50d1612444ff84c5299a02940e081cb03a23d2c9128ec31dfe0f9c07881b501a2138441f87d3024254349da41b59e520adc358971c8283)))) (q (q (ReplayFast.packedGroup 6 0xdc1cc8041008e10bc2eb813727021c3410e947c826f010402380c58fd25e1201bc1e310fa00da046c1e300ae014c020899f008e023424b852f211502360298057286100de0f18041133e0e64022804300aa015c14e91a911aa234c468888310ca12f426d8037144a023424b8ef11f5a0cd44b184a30c0616a451b408d808e01140218df71146258c2518a36806f1c343cd81e3073200dc2a186790e6a01044cf8047008a1b6450b85950c9203148418fad09360232062c041133e011c022849709263e9c046c2ad21a500de37c88830e6a078c020899f008e011401b804300aa015c2de83ff1156180c76681370b52236c2d285c32106031474787a70f6a1f043f2918b03c601044cf8047210603140228fa70d7e165c00a8275040e36e49e4808d1c5d170e24b85bf1f5916962d293c08b53176c45185a5892e429226dc3992352234c432867907321c3426d86f9221e175c35f82c31a99136e0238045144a440c95d85d70db228da25ec3992352235444181e3097a136c10e85a489b7078ca338a3706b20d6c4b182f5254a136c4668a00897b078ca338399235223443cd84bd0df216941ac835b111e255cb93892e8b4b19e4020899f00a2011c88785270bae1afc9b092048a87175c8d244db80a2015416e86be897b0e648d488d310ca078c26d84bc8a4f409c24b902289b7011c02285d71a663c6225ec71523490a761cc89cb0df24e0438688d511a6234444188650f3649544de9467137e0a743958359111e248c92c972712890a76a3389bf11a21e6c4e586f9008e01142eb928d1f72263c2ac89bb097a272a0f1c29d0e86078c3c4440b8f36102c447892688171e6c380929d254224a21a6c2fd24bd078e0f1834d0af6011c020887f0815129e38d8d04869b078c14e84db08161dd439e876d0a860d342ab8561008a010c37c856d1d920d6c25390d90a4e277449144a7869a15b45d084a705d62a1c4bc89751a0a25ba2b6cba1129625144ab8d051299129e37c8733008a010c1ad8ec9094e25bc4dd98371371129e253839b150e25e4566897488171cf43ba876d0816150e029805506ca15cc3db440b91e20114021840b06b63b24293c3a1094d136e14e87430f1e078c2b0857d0f0a131e47e88eb2506240a19ec9cd25ba26c214ec1e3053a1e242ab8a370e1e131c50889190afa280468289ca853b078c2b08053008e010402b84db0cae1e0c297829d067a149c196834d0ae6564cbc483590d5a156c385857f2fc610d42a1856d0eca012446988d110ca216cbf589d1252a275a2b6c04313de285437e90c11b7e3b922a1c3a5073a26221d4ca15075225e2293c783067a2db43c1833d0cae158402380452b265e242ad857f0d06149c38585d51741149e293899b131225cc4bc92a312d5149e4b38949129a4a8c4a1433d867a011c02085830afe589431d97e2867b156c883429d83c6136c3c1833d071e0e6432b856100a6011400a801700aa015c00095932f120bdc1f8855b0a4e0d94666832502120634aef95dd252e5c242eb829d0a865bb469d87f9147e259c8f289388a8727bc4ef8dd11291149eb1f8582867b0e640f184db0f06195c39d8561008e004c00b8041072a0004ac997890ab6142c2bf97e3086a15b41db84a305ea0cf419281090a4e59bc2d289d713a214042a145a580a6014402a80570dfa4304502899d0b8a2822293c01700ae0fc400a8055252e175c29386fd218234ec50a456d8e760edc000833d07a1150e4f7899512e6352c4eb452793de26544ef8973124e2cfc4eb44db83c6564c3c684db1a66014c028805500ae3afc2ab801707e24a64293855b0af62a4a293c52706de265402f89d08a4f014c028805500ae28144eb90cd1339136e029805100aa015c3c685571d7e28bcac989a5002e015c4f183f10b8a4a6450e44c78af6246225ed29d136d129e02380412026125c731421d8df21bf44f341e38082011c26084bd11e2010402384c1097a08744e584a700a6010c02b89b9098e078c4b7854313764df40b28527131e425c7418f0f1dea136c8a545438a02150c0aa94e710c621848d688151192219c2b6962d03ca16322b6c399216d150ea5b83b3123e25120f1c01300820ec40b1938d03c5131e4e585631376059430f89b7296e25bc1d98d15128912f6253821d0ada12f42a18569098e165c4fa8a0126fa187c4e8817f12ea1c043278835251912f6023804111fa15a425e456d8aca150a25ecd332ae1129e10e84a70a8615b42d244a78082011c26089cb139a26dc02080431372321c4e789bb03ca5104478421d8082011c2608045094e12f43c189cd0b4a16a4358821d0c323eac1538e7a8b53010402384c1139a169402286d9147e16a42e1907f0c3313342e5d5931361170e02280410b7e394424b8faa8b53011c02090911d16125c85044bd8082011c260805300a2010c02a8057097a27344e185571d7e26fc2ee85a91a6626e440090888b53010402384c11386155c4df805500ae011448695931ef916962b48a02897b1e3425e854380a6015c02380410a5e55c225ec05300a2015402b8ebf0ad2131c4fe84d10bba12f2263c55713f112f602380412102127c73e44a78ebe010402384c1094e1e344db8053008e011402b852f0e1a1bf44dc856b1f62421ca568945094626fc8e985bf28f9129e023805300ae) (q (ReplayFast.packedGroup 6 0x27d20c4c567102a236440988610c3503161b68012811b1c5c98740138026023401b80c5147e1e340a5c047008a1abc36c40c58026023401b87890f1a1abc4f7801700ae031451692992b260fc2062c5db1062172a009c08d0296004c39e803700a2010402a805709ee13d4413845d09221a243ba857d05ca210c48888e7059e0e7470c94071cad004e3c180370d3e132c028804700220054020805700260314187887f09e209cc34840c5806e1e0c00980c503c6062403e800110320ab40f28207006e132c10e858e855b0154029836500a2015c03e84f10d6a1cf40088015055a1dd4472827311010ab602a805306ca014402b807d09e21e0c357869f0d6a1aa439e8047008a004400a8041008609cc440846b09323fdc94b85bb0786407c156430f9232238448188fd0ca2158c21640c580a653da009c0370d6a031402a805303120d941c881e300260c3c3578783099653dc19e85610b160876435886510a621a410e936d1292253410d894a861f1bcc37483910e7a0104021830f1e9e24540ca81d8867b078c02a805303120d949b08391006e014402b833d09e2157c01a835b008e010c80f8ea4867b00dc2718819055a15a482542ad940225d44a595d713ed081e2b485650bd1004e02a805303120d9439e8ccd064a004c3ec876d0ede52dc0c0962c8027004c00b850a83c700dc02880470082015c43f937d09e1062602280430e460ecc8c440c58722011c02180c50c4615cc3ba8d3312fa23f2062c0370d5e4d8406288e311ce575c483414b8e7a023401b8053002a01540a5972f05ee0e1c0f186a90d6a1a7c3578365199a2d34103929704d6577c0c49774840f0e1c029805103de00dc00b80572aa20fc42359415035e0de447241e380a200dc0238013002e010402b84f5104e21fc3b6850b0c6d03163c18918811b0314028803700ae078c278808d0ab23e442ab84cb00a614bc10382ad13a221644db42ad80a200dc02b84f108ba01044cf84cb10f6501c71b4207808e28244fa8d191375078e2ab805500ae078c0a482070c0634cc02380451e322422103c03703c6138c023804110fe023432a97850abd078e023804110fe02342ab803700a6014402a805709ee209c2ae85611a663afc0f180370996081c50489df1f96162a103c047008a3c620f1cd33008e011478c8a36818b023419e81e31496031450a80370996014402b84f7148e11d432189ef269a1c04463820710ea4d9c15685d7300e28fa19ec0c503c600dc50a84cb13de157c271887b13990ab60238045055a17bc36c42ad806e132c5239149140623242b19286840f031450a81e3149600dc2658053008e01140208055145a192492a88c7117e21d48d68f21136227bcba289cd0f0a291c2ec8a3f0d0e181c2e841e3806e1d642ae887d222503160628a4b0ab60232062c03703c6031427189b1040e158426589ef25b64b3a062c03700a2015c062420783c6114c01b805100ae47b4062c0c509ed078e01b805100ae13c4062c559011b34cc855403783c600dc0468463040e290c0238041018a081c52180470026004400a8017008214844e0857f0ab61d62103ca470026004400a8017040e14844598a0d13fa45c446888d70f361e7cc3289a5264e24c49d289e2840f430c52389fd0e2e24442bc8a0d30ba278a046c03703c602342318207138502360f18037055a02340238041133e0cf42ab83a7145e25fc48883b3069a27f21d3c4d11c650d365e7895a855b0d34b85855712120d34156808d008a4d2a1a6c3b108c62442156c14b08c6256a0a5c723075e0d32046c04500860e64046814b0742256c391899682970e642ab805500ae181415683a102950ab62b986228297155c02280410296255a103d0c30afa24420a5c5dd18e502361ce846312fd00de0f18037011a052c1ff842f08ba081c91991a70e460ea42b083a70aee0ab21d3c945074e25ba1d4d2330dd201542ab80570d023ddc9c990bc840f014c02880470082015402b84970d06292410383a9074a246a1d4c05100aa436416e42078082011c24b97e308a60ea410389890cf634c44ba4207892e430c2b0839f040d10be1ff808d085e124c24bc3a51399124e3c283a5136110be01b81e3234e10bc3c2857d11d510be01b81e324661c8c046894511e25c2c4b78267136d0ffe0f18037053b014c02b852d20cd052e046803703c621f414e89cb0082011c3f486830d7a10bc028805505ba0ffc4b184a320ce53b4997839105ea052c9ba43ff808a3e940218ee900a6015419683651fa90a761d083a514960a7448c433da0be125c82c413784ba36f201bc1e3006e011c02085611382130402980470086015c2978ef9211614644dc403783c604dc01b808d10fa272a14ed54712c500de01b8137053a01040f189cd008e27042bf86f900a6015c29690ab0ab20cf214ec13703c60a741ff857b1a6642b21ffc8f10aae014c023804100ae27042bd852d11fa3464484429d83c604dc1ff829d13761be4478954707622514c1b896e853b078c09b80550aae01044cf8053008e0a7402380410b0227021ffc8fd008e01044dc8557133e014c02a829daa8e0d942b6835b0a4d04de01b81e3008e010486187852fc6114c09b829d055b15f4263429d8f0a26c450a8207a506280a09bc041008e430c3f49785149615f448c403783c6) (ReplayFast.packedGroup 6 0x1a043c0919f097e015c3c1873d018a02ec93195070bc902ee00885250c6e000432c80bb169a03e4079982116ae0dc4824823704563e6a079c6590d2258ac30040c5810e1a043c08637097e0bdc39e95e501e619ac06240f380220bdc000827104de0dc401280f90649031600086590d021cf434886011fc21f3407c8fc2811b0bbc831408780ae1dbc89680570a4a021c3b78659011a02fe008826f04e24c1cb97963d26e20e1c0c6816722fe0644243802513c209441f68216811b18ec2458f5d03064dc2043c0570ede4c1c39086e70e7a138c275840f00e20044357800108ea11b444083dd0b6609c413783cf004901c629283872091015e1c3807100221a0492e86590d721af4218873d00ae469c91991ef2742230c18186e72852021c05f952f148205ec01281710b01015e008868124ba196435c86bd086213b417b938f00020ec41a18057222250a404680bf147254bc52090ab11820de408340bf80220bdc192832304a60454877408d9b0202e4192405780221a049c786e7236a349402b407180220bdc340938f0cb201c480295df0702145cb2d8c830c7659040718323049e0b7487794bb26ca1ada038c01100e20bdc00086590d021cf41bc817d0c02112c04687212222040c285408d80221cf4340865906f21804225808705ee4e3c44380110cb2596cb208325064603dc127802505ba43bc107806517a101c6340938f234e5cbcb1e80578cb21cf42c08fdb0f8e0e1c39e866b04de0b4cc1e84270d021b2c92e865900ae1c843bb88b9096e06449d0405785ee000439e927501c6320a02ac01114d629b40298a770d160154390805714ce433402f8a7114de19742bb97431e562d5c203405780a6564c53b405594d6149437e86890d1629cc2ee8d0328d622d4526887511f6299c3659003076a0b3c83281f11fb1014e53687430d16014c37c8643228e23243cf88bf235a231443288530e2212442b0857714de5a744b6889329ce17742f5858d0e5a03cc222864d0535014e4fd85d314e501460f3858c80873cb411a8f26806f1a0430040178cda39e200ad01d0b15004e44b915c8023010c008801300a615742ad808d2f86004c021801100a615742ad8037011a132c1d18015132a275c50785670b15005600980430022014c2ae855b011a0e8c00a896b08ca25e200ac011006e014c2ae91130cae005c02b83f1008601c4028801500aa0e3cbc282f72bbe333488a9296811b25244a1892d1299014e0468010808b198c0a840438022011401b80430026014c38a86730996240c2b3804680a7156c0464043806e01140218908808b00dc0218011002658fc0228a87073e0234ac9855b13be268c2328a08808b00440098037099619cc38a808d0ab60114023d0c50ec101162b5856713e9010e0288047008a015cad984a30d0e13d2020c70d16450046021803700e2004c3af80110f12246405f805329ee28040208f108087004c386801105ea052c022804306a60d6406280130df24fb4396414b818a004c008814b006e132c3738725031215ac8628764808301044cf8013008612042e38f5f03c7030477c4189802625d447e89f900621be44fa92131c5605fa05fc0c500261d7c3c4829c80230314008814b006e014402a818903c602fc35182e6817f004c3af8037008a010405f869f076e0aa205fc0130ebe1e2c05f942c83c700dc103839103c646ba103c05100ae13c4341911283c7014402a868e831300440a580130ebe0edc0f181891279078ebe18963006226444a686430c9e256c34889428023052c009875f006e0114020801107220e941db903d1f3239948b482a71f9106260298045008601543c483650d4100460a58011002a09ca0a5c0712dea18ec0a5937100aa0144bda82f725720e1c009875f006e015c0c484f1080615648d8956703c5062602a80512f6a011c02095a70af21e24a1682c511c1052e03896f500aa0144bda82f725720e1c009875f006e011c02081892b4e1584103893512320b1487c91b1285a23544b1878b029644dc8f28a36840f004c02380712dea0104ad3856121f2234417b92b90815062603882f72572004c0208043031215848fd842103b60794383856712510626009805100e24dc4b7a80552f6a0e1c3af81892362081c2e38789008a01044cf942d054e3eea103c75f03c7014c02a878906ca3d020c4c5850f124152046c08d006d02fe16782c5126102363ac95932f121aa4889407180e2158400980bf10de474c046816502aa1d7c01b84cb008e01142bf84b10b1621a442d985f0c2a14ec50495b3129902fe0388561006e132c862408d80e2004c3af85830ac20554009816f11ce0e7c4068919011a205446c9380811b2254bb288e080e3014c028808d03ca06040c380c500e206dc0f74071808e01040218b191d5e41a477390571cde01c405f80eb0266146424f927b015503161d28012811b004c1d2808d00261d7c062890302de078c1dc818883c700dc02880570ab2151c27891ed22250626023804320d23b9c82b851911f903160468155002639fc47b408d82aa004cb16816502c60e640628979011a25d2062d62d073205940aa801300a6011c0218057018a064c297818912fa27d20c4ce7f097214044e840c5ac5a0e64062881511b2004c01b8189232628240f18c672162052c50641e38ad6))) (q (ReplayFast.packedGroup 6 0x1a2c68f84f702921e3c178810b0a4a1a2c16780d12d2a307c2688fec869b042c3458c2b0a4a2a44a688c1f09de13442b490970af6480400542f1805a11fa0a4ca910216149434580910afa307c2778d0e8217042c6188c3305e21a040a48a912c6e5344615800b094e307a0a4cc3305e22dc40a48783186a60cc5e4972f152105260858c3116e20bc40a48c1f02fe25c45e7888517921e848f2834d161d052608582f118660524548434da8ea4c1a178c10b186e0e4c61a82f1179230c433b8715074a457c17b834d161e37241c2850f185d0d360858c37072630c433b8715074a30d48af88d10f36223a0bcc3870699042e619810b186a05e41c9c04d186d05e608588211869042e37c8c2b0e22042c1c98c37068a2f2454881792bbe5d3c5874393821619fc548861f2c6e2f24c198b70821730ac37c800100162a441c98c370e42248461785630c92042c5108c1e87271be41a28bc92af657845b8972d161d042e3a185250abe042c8534345809230d4178c9910c8619246178c33068a23441cf83670ebe464c61882f1000224821a2c79b00924e9c61a42f18e4a289a027c25f09bd01161c88b3080170e4c001c395009e002c652800308fe2caa001c00b194a013c0228ca70006328c3c1875a8007002c65282f10cc630b416a800317d2097c02794d3193e5a0c2f187f328662e440ff88b507a20d6414a42f1809e002c2378ca4808b002c652804f00062fa41788ca3119e011461642f1809e002c652865708dd013e0018be9068a329c33d870d1b6e32941d191d50f1a000c5f48345194e1c34a0082f305e2439c33d839d22be23440008db7194a1e6c260875707462cac56b82f511aa20bc4e989d50aba013c1698c2d03d2327c3d897d107c210f4ae543a38cf6000c5f4870d1b6e32944e989d50aba30b43298552868b000c5f489d313aa0e8c6518125068a32921d1c0011c2e0e4e0058ca480070e8c5c88393194e1234ac983872332234c432800326d90d161a28ab2891b12e424643a3870e0e8a246cca516560e1c162888f1196207c3d18b91074746c45594393ae5e2aca005cab30016329c37c83a307262e441ad8ad713ba57845954393994e2acc1c991b117d10e4e3a183928747002c6538743070e2fa41c9c4bd193e19244c8400b95660e4c34287210016208465283a3241e467c5c8983317d10e8e1c9800b1042329437c8c950e2215842be8c6525ba30b41d18c9f00ae2fa4c198b9124aa0ecc31188c509f2214c432851d0e5a045c1ac8eea87470e4c00585611042329437c857d18ca4b7461685ef14164b7c9b34393992a32842468ca507461be42b0857d0726319496e8c2d0932015c5f44499994a60cc5c883b30932131e46293a689331c8c2918622891b20841a243a3994a1be41c98681241e2e44c19936d17d222bc3cd92a109722caa1c9cca50df23254651860b25963192005c00b26020d143c7400b8d0a328c64a85610afa31942468c9f0726175c505969125be4a6465286f925ba30b432f85b7001649f21c9cc65194632543888345194a4694a378d06868b0d146518c950a4a0e4c03e8b0d006a16bc5f4439399460b3c24c8c64868b328c2be8c65192a14942468c9f072a1c146518c6509a24c2c277904480071bec64f90f300061e32027c70d2e7e235c3cf97d71929000e3828657074617bc2fd8ca12f0a1e0c3588ca70ce6131c3848d2f07aa000c1c4839317d2136c59540038e0a1d740278be915ae136c17a80031655013e17b804f0c6e0c8c666818d068a0df2263c3a30bde328432b97850f06329c33985d7042a2cac26d8be9098e37445c843a38cae5e14382915b07463284b8489210e4a49f21d1d36116561e0c65386730746136c2638be889b71b24361945a898f58fc55943a3994e19cc36486c317220e8c1ad88048983195c32a8659194a327c4508c2c897b32945ae8b2b053a144a25cd5e1156512c606c861289471be467a449b859e50b224cc4d10ad2425ca0e8ff8892f212c45a8d8a89271a2c57f4011802230f2002c0110009122e0088b4a86ef00441bb4477802211da243c011189d115e008845688c700447b6442f8022167a210c0111a69102e00885aa869700441a544078022450a1ffc01121dd0b6e00882da87db004480043a980223e32149c01105250e9e0088fe486f3004434d413f802204fa0bdc01102f50dc60088a3886db00442e44355802236b21a6c0111b390d0e00888ba867b004436f430f80225162177c0111b250b9e008893285a700444b442ad8022363a001c01100050aa60088d84853b00446b342358022359210ec0112aed081e0088d5c82d300440b441f1802235420c4c0111a79060e0088d2482fb00448e34171802233ea0a8c011113d052e0088cec81ef004466340bb8022322a043c01122510096008802480db004403640578022196439e800100ae021c3ba876d0c6e3544b979371225a160408184e3017502fe80894568177142c05f83d52391021e34080870f02052c8cf873d097e015c05d878301ed052e0088b570d2103de32c86372ca2443407b8d810c26498c0a5826b06f20dc490281af03520c5c11b8b2d0996295c529885914b1052e31b800101e6040cb7a40f79b02594488680f7020f1f841aa8f5c81ef3604b28910d06e2412423e93ee818b3dec7f640bb810e) (q (ReplayFast.packedGroup 6 0x996379868b0d1249d48e785610eea15f409482b30866099c16d40d98e760134ac983970d1609d43118011085213dcad08f232ca20364124ce0f02460b3c72a423f84da08fa070c6652f12564c070804c847f1154300409d8cca5e24ac9804d013a038626c802c813b01fc026868b01c208541458665013a5d94bc29593047e0b3c026423f8d1617f411f8ff32a5a3fea11fc68b03230dbc69140e18cca5e240d18397009a1a2c0708e1b22a1038633283972f12068c19482f506423604026868b00fe1674ac98d1f1be24d841fc90750de6025c1d3873b0c565d941bb82752b4a0a64a0c825b07ba03843c081a3033a00b475684d9046608fc0c882cf1ecd08fe1678f8483230c6c16b81e91e4d038668f808b0ac200b4207864509b215f42198671105101fe1cb86652f12564c026868b0e421a1403f96910baa550c213932f2bb656bc295973280ff1a1439083972eca1994bc49593009a1a2c39d80e1260a01fc3dc8227052e092cb98407f8cca0e5c39d804d0d16564cbb283491cda038410c85610e425e241bb87b72ce613e403f81e5033a0a5c0ff802d09b2163c436886910ee44dc42d928100164e7404a8c0080ff01341a4873b0e421edc29284f92b2659cc1cb838d135a1994345976500020384bc483772f0a09d412480650582064414b80f9005a01fc0d48317069901fe26c8e6d0ac21a14390807f047a10dc11f826510be14dc0054191ab261cec39087b709f20bd43328397009a5d941a48e6d0ac21a14bc483772f0a022c0c881a31f260ca47e8802d050a0d1c32284d9226a10d40ec846700162afcbb7882c84931c8403692d5013a0f6407c850a81c31c84000941b0f7e0924036915101c203e41e987b72ce64e6496a43d3ac82189a1d1c3171a3e05440d443938002009422d898301f215f49e143498d0a1c841cb86652f12564c026868b0e760d241c996910baa109caa1932f2bb656bcb99439387260e8c19183210c4e1bcc0d18f4e874756ac88c829887270d041e843498cca5e14026868b2f120e5ca7486850e42564c39d82150f721edc1a483411fa206641a691010c42544c9f7434d872e260c33297890332068c34287212b260134345818907b200b496a85cd09b210c472743498d0a5a4429595b2851359fc0d742658d160dba07cc0f9020606a2130c64509b24e0c44c885b059e19c421d8289250214ec13082650a06141400342db94f6325c5424111962a412a026d33d022201342928783072e1d3c3598b150d660e5c2c1904a847b39dc0918e30829f4f0c8b9985482833d54b45410d85ea0004afe875506920c92073c8731e6501360888dc12eca0134073810d2b26578479a814f1a26251c27e83e7254e4a3c2b18ba6821b039c6e0839729aa43ccaf093610d622db41db89371b0240e2073c10d02820d34b1f8dc1072e199443e82f505a6039c5f9839317ad039e1c682f505a626b40738c9d024e32bc38892950c96098c42f885d1b7a214c2d68cb527e6175c39292e881cf0cb407382db080a08f41c9c6fd065a04fc21d8ccb1c7e4a54860885d1b7e214cb38423d8dfa0e4c62a40e78dfa0cb4073823d00da04fc202839398b61c3c3be88af115a05fc423884f1a4d08f607386fd0d060cb411e8cf10e1e480c27386bb0bae1ca445788ad1996086e427821a871b0d8410883d081cf02bc27481ed01cd08f620285f106aa480c05784e901cd04360a0834d0d0637041cb8275001631342cc82f5135a0b4c66f85c5106233942eb8725080a04342f882db1c8213a4c2a41419b820e5c2928a1f0afe412a09fc5c5005e4a9a060c70d2d1a4e02026d7650182564c02695e10719030606081110a4a5d941cb8665028208f409f9593009104fe3b3839317ea04fc63843938ad6412a11ec56720950506bb281111b8208f450f80c1028108f61cf80c102221494bb28dc1072e0d340268465047a412c2b5870d0dfa19ecb9f8eb111a621f417a82d326ee32f211ec39f08ca0d9c29285e90ad60edc83140c182225d946e083970cca15842bf834d009a04fc1c68393073e1194060870d0bd21d9427d88d3047a5ffc7f740c18ac214941cb82bf11ae1e7c2c68561057e234c43288d5226e098c33d839f0e1a5fac1e18c8920720af40ea80c11dc10e4e49686fd074a19ec87c8d3b1d62234c2eb9377232d0e36005843b071a2fb45f3413f82c609ac09f438d80161c341cf821f10c25f1436b9400870b156c259434d8aba47c219dc525209904461cb833b02220d34292904d06de1acc2ad81650af61b842a7434d86760444ba38bef2b265d940058127070a3264292834d268a158c6f08a29195631ac37d893f00690e162be8c9918d6133442c434d824e32642b1929510ba46b4429886727e6162c1fd84cb099a4cbcb378c6b07a615f4601434588f633a42b18cd486770cecbb28ace86772ae499e853106750bc609382cf0d160b7c292855d1fed0aae1678a948293564c093c10b0d160344167812705be2bca093c1491792049c61a838d04d619940688c37074a042c1559385185d0aae0a48bc901a2042c0938c350d1605620a4c0d1068a30da093c10b01a230dc1d2812681a305240858c2b0a4a1a2c3c780d115220d345b8835b05e253a481585630ad2002c1558c1e85e30d345b8835b01a214941d0901681a32a441a696510216) (ReplayFast.packedGroup 6 0x45435a80b902b63b8417b837d03ae396c78380ab1ccd056e0b1814e81570d9c078807502b61f7c3e180ab09220d0c2bf414f81be04443c483430b05044608a86b5017204448068fcd07863cfa088c0df0172053c0bd9049031a0bbc088417b8d5e037c3c4814f062e456c35a917901720454824869f05ee10840bd83810a5209c407a81a303b6568c19883f31f9a0c6c1628c0c82f7053c05c836e829f037c3c480b9022a412435a82f700021d0468083c926161e940d481630221045635486af0d3e037c17b80010f121d740cc83250dba55ec0a740df82f6108c08a876f02de037a08ad63d0845037e0bd8723022a0bdc34080570e82577c1c08629082a311c06f84311e8259441b881a8822b05ec39182f703721b7408a943a884f04c42ed8b3a830729b44af8ac682f71d0400082f70bfe108c0c18507236a0bbc0bd86a90a9600da211c0011c2e015c2af80b92091105617b80e504aa5ed219ec741067a09c401240b985ee02e4a7e83248603092c123832284ab095418043f9849e4ef21f0c0e528f10f4e1b0836300d900ee01d802917850f3e0ff832887470d644d343a1918a234c97c4397908a212486488c525f10e4e3ba95790fcd0dde1ce8a8c86df063482443658ede0cea01bc73d006d02360468f42869b0d3463e856318e90d362b48565198107c60f88636821b045c27c851c81ff043407f42d18e2e140497a88bf0e96182430692d085970b2c16887aa86930b7c4d043478baa57442e743358a8202ea061d077082a422a01fc03f0186557201fce55019237e201ec03f007a3e9a199c2cf23d1014e01a8052805b1574016433189c6568a0dcc3b10371028e31480a286431bec3be40938722024a02ac03500a90c763458b26860b0c141e7431b852e2d0a18ac0230f250bc6373852285cf1cdc71342db86661a820dcd1d903724e82160c3310581033e09a80ce85af3ef40da860a85833e8c1988ee7066a40620d7c1ab062606ba143c2750925033e078803b019e123a129c2530b62566ca0b40a38c620a1c05142bd8a4a3682159c25702f90a6613f82e72c5502264f080888517142401242838d121b2a132c6410f31086e457821b1159092627186830cb2479c92e4149902e22fa068c7370ff5005e06881630006005c1c495df26b60e643868149043e21842b382492f89005e1c480d105ee0004132885f10ba44dc43280171c2e0a0caef8529200a2cd45cd879523ca32d4ac9970926da1bec657428382c6034200bc0d1002e0a0a132c0d1002e0994141d72f197109961c480011c2e0992068c3890002034470b82831579099603f82648507000c2b3828310c2235c87c42838006564c09392951561092686b8b4881a32ae400bc04d0006005c068972f06ce0c5447a88f304c1005e124801700050996ac98c36802f1a2c0ac8131195e052438682d50c8e159c26c801684930924345826504131e34104426585e2000c13285e30df6190439b84d908760b3c34b867111362224432825b2b7e2bb41c795c084cb0b54338825d05e219042ca873708765824bed40d1ab260342124c0030cda1d7c345878d0ed6178c46a88752896582c093423d8f060dba0c8c4cd116220cc2c5414b8df215a496e40e18ad61bf4a568711187d036637c9485254102763118d808137158c38892af06b630fa04bc09b0311024e00e8019012e062203fc31d00150136332804d0d16024c3329789072e0274374807f0422510c19481a30fed01fe1cb807f009a1a2c04e87230dd2333410a85fd0cca5e2429297850eda1dbc1bb80d9064a06340cc80f503ba400c56a906481b31994bc29789072e0274391976506ee013434595930dd2333410a82b3005a13643b796511a3e0b9427b814a813b01fc1cb86652f12027474882f5071a03644bd814103460ca206cc39700fe1cec332809d1d220e347aa87b72eca1804b15801f0451027603f8665072e5d94bc29593009a1a2c04e80e101b213bc11e85fd0322411a11fc49f024508f60009361042a585c12b829682970b3c1d08fd681b307f404e807f2eca0ddc1cb86652f125e14ac9804d0d161cec344823f005a19140a5860101b2096c0058737087608f41248ce12006015455b82cf2319092639d8665009a1a2cbc28397000201fc344823f2b2607f4bb2809d029608f406c86010a4a03841bb827529d20ed41418035265e17f469190991a461a2c2fe83b50a4a1cec63486f1049202bc27b8d1f0531092634584912b4e108c90c84f71e465944124423d8d12180400082f50f6e53441328129096253a485195a682971a2400096870e6211440a58393130603e40818781074605341d991b881b3013433297892b260e5c39d868b0d1208fc01686450a4a1244070809d00fe0ddcbc282750c020364132828b19c203fc11e80b32ca23b2402a428b8d120004345839929d20ed460184c5015e4b0c0e080f9035211dc1ec8f4f05864e0c8b38bbe84cb1a2400082f50f6e534409494e918061314b14927481b31a24332873b0c020134bc49593072e1a2c11f802d0c8a1244070809d00fe0004bb283772f0a31a406c86f3021e0994032806b08460a2ca6881290c2653a4ad3428b84b600043788365064a06340cc828b014a02cc6708399059e19c49c1916705790a668168fb3066a3bda145d5a703b2158456a86711b89))))) (q (q (q (ReplayFast.packedGroup 6 0x1a09cc1590092001c001892d17fe0e5412f82f50002194c27e8421238204e419d813f005e38fc3a8870f072d04e627e843b0a6e2174424885f24a6194c37e9389308e43042308109079e09f208dc2df061901260ac8049000e194c496843b0e6e000c66886cd174d0126003892d00920564001912717fd012600084fd00060e2417b804902364eac802878d0f2a2e9cb849729251d046e02481552c8a217443297e9174d012617b800108424444024865d060a3f82024c00105ee44441c48685009a108439d8049200a1e547f09691060a260c08985f3266e5944381404985ee0004888842102ce3f82021c4d908424e2411e8ada805b0314021400782fe000eac98049000614042b1804d0e2200b40008395000e4a5442e8863235a21244298865102a219c9f9851d0b1a162c02881e9099a03ac08d8e17157201f4635411b8842005c3888bf313d2266c08d906c81d71c4409c4007872a00042928049000601340938159163a470409386fd0ac6001c12f919113360bd410d96a106b20f4419281ff021206649da90c11e7e212c30683c30fe1001e54f89ab135e1bf438885010ac61cdc5eb957b16fe4db445788ad10b6211c42782ed11264de4bd3851d088a111c075800682b30e54210823d067504e637e97e91a4d00b6001868b00be00b409384210a4a42ac11e878c81831c4442a88b523fe146a001d59302b2000c09c878d0842030209cc4210f06313466f83950e220d0c0058c090e7204e20acc87d084201341b740038e0a10840019285259a43cca918525034a069c0cf8f111d7238dc90f807322a9000eac9842101821c440ac83670cba01342108b47189a3cd43c6825f0ca6000c9ee89872ffe33943f788371162320415282390e110566382865d009a1084388821f071e005c879930b09f608f4bff8b4702b21fe419c83e52c7e2ec46b9970923ca339219cc42115a5087e32e842118125e14060c23d0005012606087050cba1c5cac98049043e605cb03421f8842302c00140c1872a564c024804d043e0304098421f8e2e15ac39a84210df604e4001850125020ce497a8861115a1b0410f41398df613ec94d859b00122134174813886871bec1ca834305ee13ec94d8009109a04e60ff88b7263e0c8a060c7172b2601242b5842101820d0c27d86fd08b652b45d4957b15950306ac980490842030436386fd0006352c5f540c1ab26012432983950ad61084a56801302723004005839f04be36440608b1306b20f0c92996e107a104e62b594ad0e2e140410b833925ea115428d851d02722fac4ec81e703d222b408d445b96d211941df833888ab2144429885b11a6224c30a874688a33f341e08f3e877b0f04a1642d5877a0b541df83c31f910bce1d8931882371b24179969d0e5a046c03c87d488673754392867f2f52141c1a387f92d4510c684e877520b910a62a2836c8843156c2104423881a569a210c525072a412220ac10308ed0eae1d58ddc880743943cd906d0d921d221f9c75f0d161e3414343e582c636321e4c7372fed0e5e6de8496870b46c45694335866a29d21c0c2df1dbe50b21a0c341068e0f642ea437798c62f6c1338b8286e329f43f68a6886df0b7c54c942c84ab095466643438686005a081c01f0032040c05d43359512099c55c433384ce002a198c68b05bd0c36199942c860f0be40fe820d0646092c66642e786b62e7216ac3bd20120f047df42bf858a2cc2156c98305590a361c882dc84e30004186425d874a0dda123c001060e17fa10bc6fd0e1a159c17384fd16d20ba497a8359064a2114b5d420b85f2082a0f9c1f3048e047cbc182168373301c2b28be482f711640124053851a1552009cb9f00262edc00a817b177100565c98013176e1c0400a8a71006a2e1c96e8b7726fa618c5d440158ad229c401a8b868027004c5da801510422ee200aca71172606e45d48b690dfa13ec2b587110026253c4a8805304362d9c00a83bf08ca1aaa0dcc75f0791014e3f197c117520e145c340138026014c5db4013973e2e4c0098bb904ba1c8434281b90ac25dbc44d804d0262397416a83e500aa2e1a12ec1b90ac2004c5dc8bb314e200d42bd8b8717522e7c2688441094106e60298bb7009a004c5dc8053176e01545c384d10ce204c48ae88970fea226412e868b05be39740dc8b650e720e7475480951ade029410c8395093a39aa0dcc343175222445c9405380262ee40dc8053170d06e60098bb9129e25440dc8ba90aca29c40928e2116ca5d1c09841b994e2004c5dc894f12a2187c0928b6480272e4c0098bb7037222fc1f44013ab262ddc026813109b219b400981b9a1920e94a67417b82f606e45d4845304e22e7c5c9856b0e2e14f41d092fb0b162ed442984cb02ee0fec4ff857914e106e62b382d1173d05ee5c3817b11662ea20bdcb8703722d943af816f04e20afc5bb817b08050afebd08b9e83730afc5bb827103710afe538817b00622ea2138c701172506e694688bf21922e7c2b582be82f705942268b2526de156498b8b93170e15845cf84f9240e1c0433c8717176a0e5c28680470cb25a620adc78f23dd053e75b85891d35045634c86a50c0104461918259199900ee099803a81bf0bdc8d580010e820df41c0900505de18ec19a87770bfd02e619d80ab82220bdc0a7815b20a6053c06f81110f12) (q (ReplayFast.packedGroup 6 0x1c04093420394f60af437c8203179a15ec2908b5b26da22bc411812684070af40bf8203178e087e280832b10ba214c25193f3099e47f2101c57d04061a049078b5b057a1be40bf850126da22bc45688b710b6213c3cf812106562f1a101cbd30a8a2f1c15e86f9043d031e26d83851812031c5d882eb07560d0419d8391168e5e5c00540c786760e445a382c5018e33941a086f9111e231443283851812013c0ff870f08be000400582032ac60c8466f42038682223c46288652fb9031e1a086f9001609e4392845f0cfe0e14604825f068219440008a13285a4a8402788c7117e232c92990eb103e09ec8828cdf04060b842e694cd06ea0e74b5b91cb20f2031c84642e190ee0e14604825f04ea175c17092112d62313213cc3851812097c1a0865105ea4e9446388cb24a6207c13c81ff058e0d6409c445f8f1a0cec1ddc39104110e161dd838707090eee22f838705ee5c3c5a382c5068219441dd825b1a7e4e94005454b9de6429c28c908489ef13dc54a450b81da4cb4a9043bb877644b2177c6f30a16566c194428b870e0bba0d7c165035d06e639f828b0021000e00181b88a8f000c934415b8006056a16bc00305ad10fe001843e8a8b000c305431d80060c722a1c0030f0d14f600186e28a77000c4b242cd80060b3229cc0031edd14be001880a8a5b000c677436b80060daa295c0031b1108ae001822a8a53000cb26452780065fe2291c0031e3908de00182368a43000cbb6451b8006187228bc0031719144e00196528a1f000cb1045058006599a281c00327e913de001927689eb000c48b44ef8006244a26fc0031391136e0018788898b000c3c744c180061e2a25ec003138912e60018cf68967000c4d444b180062daa250c003175d127e0018ba4893b000c563449980062f9224ac00318ed124e0018aac891f000c53b448d80062ff223fc003130911ee001898088df000c56844698006301a232c0031985116e0018ce288ab000c65d443d80062aea21cc003171510860018a8a8833000c56f43f38006333a1f2c00319ad0f6e0018c1c87ab000c67e43d18006334a1e7c00317810e860018cf2872f000c64743958006324a1c7c00318c10e260018cfe8693000c60c4343800631fa1a0c00319d50ce60018ce6864b000c67c431f8006157a18bc00318510c360018c5c860b000c54e42ff8006312a164c00316f90af60018bd4856b000c62c42a580062c6a14cc00314c10a5e0018b548523000c66e428980062b62142c003190909560018c528493000c5cc423d800632b210ac003196d08360018cb283df000c64d419580062cca0c4c00317e106060018c6c82e30324910411f85225dea082c41f083103ee001926719ad03e62738d2081ab000c06a40db80060e4403d80d58f120cea03dc3910006188c06d81290e465d4cb6486810e7a083400089ad0eaa44ac18b807b0cb6000406a81b30352150437240d5842a50ec8dc81ef01aa3cec39891bd098604142c085410361036e00196c90d02188c391820d042a08441c889ad00f6036ca1d91b903de035477e8f3b023e1cc40328f1d1fa2180c690834081b7000c39e80010c461a04b6483910e4608344d6807b01f2084432d8299012606242838c5f07aa0a240d4855f07fe060203dc0030d021cf432d807b050a02841ed817102f6157c01280fb01b505ee1ed850902f5060600182370abe18943db4147800615ecbb6411f832e0654391873d052e0c7c39183b32bfa06540cb829722fa08f43988199028e060439e8215287607bc97f80d52ae61edc17a80250a0e0f641a9872f023e16042e682c90bae0ad211ec2ff2da108e60018ae0830727b408540e381c62bbc0018afb15f21c5c0c18a4d04722bea0c1caf130ba2bb2071c0e303062bda071c23d01c62bc211ec0030d022bbc57c8563047a2bac2208aed094e2bd439092ac81c7000c5778af901c62ba40a5824881c7038c124caeb047b01f452640e395de15a407185251a35038e577856901c6156411e40e380061a045778af90e42038c0098aed2ee24f1a071c7210ffa1a0457785ef01c62bb4c28976f1e6221acbea423d80062bbc57c814b15d2196457a84b708021494842423980062be42b5871702ca08e45758579164a2bb45748701139e0e8432781e510a64da49a4839929ad08e6576800315f245c446b879f11a21e6c46988490ad61c04522934d0b164c74574863f09960f7c226929e843f452446388751072190c2b284d122760a8c369892a83071a2c0c1821780063f1a0c1c2ab15ed05d612a829682b3000c0c1404d950e1ebc53940498006215a021c00315c9005e001878b0691001e32c868324ba05d41244003802e001c001804d08422cdc0248b3d2b2605fc0218b288093208400bc003009a001c2108b37002e0e5410b8b28802f001c02680031681001e00180070092005c64e4139873a0f1200bc0070006108400b8be70016564c1ca812710420af43298c391931012600384210016159c1f9959302161c341d290d6800f564c003800308420e54024817f13e62fd44f88653067608f4662870d08d2439ca008439087a14e2024c003000e108437e8049198a2afcb85963f07320b9c69c4049809a1084410823d06dd001e09c8049000e58fc1c78003084205641d7823d267505662928421162a160c24a4007925a) (ReplayFast.packedGroup 6 0x1062094c68100121a4429282cd0c460bd4283850908ee0a6428282c503221a7413981f702521dd42ac95b9138e3d7435a8ff683231a043488085089a19642ac97bd27a256e435a83931fb1002624e8525060a1a040c881590aee114c21e82cd09f61c8c85c80010c4600242838419057e171414c82890ca61954c0b87090fde0082004c723087a0c14000862305ea2484a928289191a0f9c00485d720e207fc9eb82c683230c142668569087a0b342c581910e4621acbd4841882b3124c0f88aa107d22314432868b04f6056455784c519925fa45548a69075e47ba0acc49303e22a841f488bf14b605620f8caab154607c455785870a4a136c24041f189262a845518681274e2314432827b000e124cb6d8a6901360ebca5581f1154909ee53e88ef11da124c550870126fe231c46288bf24a6212443290eb024a0e74c1487ff155629a436b86cf00025fac8c385110a1a0d642eb810907be470c2d981ff154e19246b580db14a505e606c90148277544c215410d958a158c56740ef87a60d4a071c863162102d652a8a57021a298c05a80e302f223e452840e3821a298c05a870114ae14048088131228e231c46288bf10ee21244298865235a5be438884a513ca5e9cb6d96a112ee087c1f180e3027603bc017829a82f3197c52b93a7118a0004c0b410d94ae29543af8c8714b2298c08680e302f21c64527417982de4dca086ca63021a297c0bc856b14ad05e652a83a505c504365318a570ad6043452e91d311a21e6c9bf8a54821b298c52b856b0e4a19fc13d976f14a902d6086830301be295c0bc86e109f22954380937f118a212443285110a1a04241ef833f14be0ccc05a8a50867f037c52788df11ba0492199c55914ae295429287110e525a8485585d706b21314b6287fd0cb2003479e41798c46038c06f8a4f14ae345452a40df82de05e41c380de860704340a381fb01c504361818a5907660ccc340920f166e158437c84c70e221c8c42988650e5a0d64311810d22550cce52c807d16422d14268866f1532394a181c0e306060ccc5814303ae5e2962176c431213d0b8e2d183e8816b4b3c97188c5016a04c2170c1a908fa06b216dc1b30dea06a2160c01d24dd025e3339305012e009215fc65b0e7a105401b422b85ea1cf40008d57067e0d5a10fd25525820c82101c5670ad611920c6c38b0675060e0ff804e82d715dc7bf860e82cf0e1c06a4159a19243e2097c32d06d5046602685250d161c4c1ad811903de06042b4812f0016140c725810b02b2015c0c441598d161c4c1ad8e4b021614941cd8db1127e1bec11e829d28a20652097c61f0af6185c0c44119809a5fa413388ad109e046430f857b06d61264736856907090466bf488ad109e22bc423885b04ce1bf4389812f09be12541a184bd0a5e140cae796710e6e224cc239379079a04640a5c2ed25e504bebf488b70f3e22bc42d974508ca04b4c32805705fd036642d879b100d013602681670eda16040f882cd065e0dc40b3858102b204bc532814b0df21c441ad820326da03647ed8559116e293c97f879f2fa904be097816702b20cbc1b885813066052c533816b0996400cc19818301c6061e1c8924e83071944216416b8ab21be47b8932701165a6c071416782b21e043738007065e059c247842106b60e6c8318d812035059e1b88167043e052c54194a70405059ec19814b0df2299cc3194a714dd05662b08781000e0cbc2b48370826f29d411c8ab9158a4104b71412f898a01368f7877b000e04bc19a804d065e0dc47ac82cc825f1dfc3bd800723de1a2c026832f06e21494200908b2a9650a484d83cb099a060a096c53d0015044612c9336820b08a473040b39c0e041484c409d898a0ebc04e891c81570b3c15f409d875e4e8caa6816302de5dfa00ace4905c61682003c00705c21c8c071972f026e1c8c390870b0db6123c53986510df21374447946b0bae176c4638a75002a494c32a85b5004307fc6b540078a4a1ba40ac80070ede0eaa003d72f000e1c8c39086e9013a54dc26280ab025a04bc8d0806900c2008400c83830166103431d90ce81575cbc39187210dd202acab097e7045a0b6c1be8187058102ae04e80072a6e0de4b9786e9070e0dec181837d02ce02ac7ae842f09120c7a055c0ab09890276003972f013a4dc40b3816b0e461c840c681111f3e55840c3822d0581044639187210dce1ba468f8387225a103c18191d90c5218c431d8025098a0f7405586bb2a5e16c4088418dae5e001c9b8872305be596c8d39641237208ac7ae80e7031a064c1d142db833e0b0204ec723276604b4a43806700c20b747cf4007813a1db43bb87210dd24e4c1ba972f063e16040038380813b0e1c3b687770e461c8437386e906060df47f1822f05b6027485544898c7618a4390950726122f2c24443ab870e0cea1bac7772c790bce1d890d9098a13da09bc1372e5e1272170c6e902b30e2c1b29318826f1ba41c3813705e63724391872102b104de37483870e42046c02b817f0c9e0b84447833b118e1dbc1be816f2e5e2afc09b8ac285c35cbc52b411b898a046a15ed2a1058a491213cc27904060dd45eb427984f2080c5eb870d05c109e613c82bc85c30af41018bd705c21d844ed88d0870b342454343758ad605fa170c2030cf62f5a13dc70d118a234c97b874a84f3))) (q (ReplayFast.packedGroup 6 0xd2a082c01718ea515c6604017802e04140ad8338820b050c08283d10ae205aa0a1c105028605ae0b583888287005c0aa814306920e7c1e881b906722d4444a8297020a4e0429f88d311a222b4429885b295e10ec112830c8373005c0adc1650471050e11c8163002d041600b815507a20e5c0a183890aea04148a08338820b04140b780168287050c1e7809d020b0e5c00b815507a20d2411c8105067215bc22094af10ba218446b81b90712050c1e783b307a2188c178815b064906e638b8679073e1da2082c165002f050c1e7801707121c8c1e88239076615141cb84c50a36149420081052115005e11c83d10e2e15ac1d2876511a621243af81b902860f3c14783390e7e619c59282150dce0c3494d80172ce60e82147c3d10e2e15ac1d2876511a6219442981b921be0c343af8017044b0a741d08143079e0f449f986fb2d3a0fec2eb97030a5906e63af839702860f3c1d2822505320d2414d83d10aea136c0fe81b904720e441c6828f03da0b94a1697ef054e07140e08e8c851f0e5c33c83d10aea1c5c1d2876905360e4446b879f051e59a4c32830c851f0e94147839685371d7c00b42998472050c1e783ad2c1a09ac2a18296844b086411c83d10aea1c5c0a183cf156a0c94112879d052e06e4492834883730f442ba87170f3a0a5c0a183cf156a0c9439286790ed2235445e80a5051e1cfc6ea8507037255d418696732df60e82147c3d10e2e0ce428096be82d7151411c414f8ac614043888357069e045c1ac851d27ee531a0a1c1430472053c1798388829f050c11c875f2bc2005a0a1c32d087d03a6200867501d101360a78eb2800f001c02681df03ba151429094f30535013600381dd0d0242e43c080f50dd21b9c026812182861bbc68f880300d90136292804d234d001e003868b0d02469c09090b92686521c026c2d50d6a4fba003c29f0242001c85c804d02d64d0c086904a800f001c14f8a8904c61a240ac86691cda2b742cb875f00860ae41ce88c7207624ec85a95b91535001e00392b082430774090804d0d0218c41bf82cc82430a3c14c816b03ba0cd414782990ebe010c19786f9274e231445f88c910a621948d6879f26da048453742cd866a131448e404da172013215cc75f00861a048c0429f8ebe010c1668689053e0b8c37c82b885c70d640ac8e6d0ebe010c32188c710ea602446288650df2531c2ee8ac2859b13143bf429f85aa1a240ac84d1283a0a7a15cc75f2292010a156c2ad1f410a6e07a81a8820b47bca8c8411081e008c035941b02090a66003952a851f1a2485c42838f561f2ca908efe84db0a3cbf1425b87565cbc26d422989b2134418b41f1900e002a0c8c68309ce109458240e581ca39ca0abcf0b1e2a3b047498e090196107c01d40ab815650b209fc39d074a0f6a094c4c52859010e0048042821f02d414c40dd8d5e1312054d24f0a4a1142027c651009e35ac364907d0fd502563278a310e99024620095cf087900260048513012221d411c8671012a51a414440958012144c262942d09ee024489b82390ce2198405485d70a4e5a4434291ef095208641cc80dd012a0ae4210825b271e49f491540a98012131427b809110ea08e450d8645053a0c12048c8b5001208e4054843d059a188c27c84c51a061bf404884190ac2030424e40a9801208e405484d102b213641828283013a043c2928009047214a416f850f1fb1043e0878009013a123c11c80a909a2056426c830505060a64294800706ce132c42f84ef09ea13dc16f877524c25b341c386372a0e11bc21e8e290f2e13e470f937924fa3b4c29b80731f0e03c42228156821f002411c80a909a205640038561098a47d2054c0a9021e064406f846e821f02a40f88009059a1c8c24e856902b20346262961c80131274004846f01a20c1494a885d1092214c43280eb0879034608782290a0a034419680090b021274237845d09c604a43ba810f01a21274388868b065a00242c084910ac211bc27784f5087a149437e821b2d42416c1ac86ab1dd6045c9cb4129b07a175c21e821b2d4d043e11482cc81a310f4000873d001211bc11482cd0e4604fc06885251bc1034639e8229059a1c8c004846f027e04a42108263021e1064136815901a21c4424e426d84da1494137c31f214d09b639e92610c7a1e4486340d18dfa13f482892370cfa03441ef885d1056219414485a70e51043e004846f04520b3439e8723027e04a4210826309fa1c3c33b810f060a09b4863828902b20c8495a923684db196438784fd092e220c1368159246e5ff442e426d8e7a3c5c31e85e1212504fe210826309fa159401781590b2e1c3c33b8001021e0c1432c863d0b22431c849849707f6175c54b410f827e0a2432a843b08ba13f439b83c9092e0ba444685ff0ca6043c14c4229801211bc0c88229091e015c182843d001211bc8a7822bb0822172114c057060a0bdc21e8007001211bc34084bf075e1584115912d229e0e1c24e830104de5dcc11441f188de06462b1849c8253132c9c4887b060a138c0ac400981be04a421e849d0d020024348865908421cf42828525059a07c43918623003a09b4b0e91b5053205642b085412f7a0b1433e9411086606420f8c129093a1a0400486910cb2149416687230c4658748da85070a1205642a0802503ee0d1c25b81919a32) (q (ReplayFast.packedGroup 6 0x2412f8651009e1be444796e9118e29ac89b872305ea0e741628763057a2fe40218d3f06b20d7c0f481a50a4a57f41a9821922ae0adc33e954f1de5013e004865126fe013c1ce804302123fd2027c00906ce13e436b862320065e5a023c6d705d21b3c0f0404384be0b1402781ff008500860049255118e494c37f8651298e0d6401091c28087232c40f88bf21d60da41e282e912a90026021867b01fe1274021870d04da0cb427a84ef001205642a3917111aa234c89b883910ea214c4328047083210f427d96712b9e5a84b53839701e20fec1fe91f71466175cb5287d504320b2c03c80a709aa0a8c15d404780861274004815922e2234c42985470121002607f849d00861c34136832d09de0024182843d0ad61d1c023942b11a6135c429886526925a84b538245019d002624e80430e1a09b4004843d0ad61d1c469885310ca05dcb5383fb0bae5c0c19a84db05c903fe07f842100861c3487340ff801203fc0b784db0a4a3c4207fc49d01fe010c20c8673113a11ba07fc49d008615ac13682fd0e820e8c4698865093a010c3868387135a03fc1d6810f1b920a2421e8265072d0eb613680430e4a0bf4386879d04320d4c1ac96a108790e8e021870d30d6010c2b5849c84db10f4247826d3082234a136d1990085040e3458102820b1a2c08240318d1600c200bc26d002d06460c88016802b005400b43a1ad66005a15fc2bf002d046608c801681f303e400b407b80f6005a06dc0db002d047e08f8016817302e400b4115822a005a19ec33d002d00de01b801683e707cc00b405380a6005a02bc057002d01160228016800b001400b40ab8156005a1cbd78b002d0e4e243801687131a2c29d43839326005a1c0c841002d0dfe7bb801686fb220400b437b880a005a1bcd56f002d0dd6209801686e3102c00b436f8ee2005a1a7d175002d0d3676380168697101c00b43498f76005a1a2cd2f002d0cfe1ff8016867317dc00b43358d16149a199c695002d0cbe2c88016865717c400b43259056005a190d6f1002d0c3eab18016861b16cc00b43038d1628a2180d82b002d0bde1e5801685e75ea400b42e5b07a005a171d855002d0b7e187801685b3431c00b42d59242005a169c2d3002d0b4693f8016859b4c8400b42b987de005a10ec21d002d0aae3198016854f0fac00b429fa8ce005a14dc68b1e450a669188016852f498c00b428fa4ba005a145d1a7002d09ee2f78016847317e400b42258bea005a10ac6b1002d08263578016840f1aa400b41b98d3e005a0dac683002d0636340801682f3196c00b41738cb2005a0b5c655002d058e35a801682ab13b400b414b89d2005a0a4c4e7002d051e271801682870b6400b413789d6005a094c6bd002d046e35d8016821b1ae400b410b8d6e005a082c1050c3e113410396cd0ab205bc1c5857702860e4c1c04105898a063400b82df06de13dc09486f92292231446488650f3e1a3408d4103898a005c0c682aa81e71bf4c2340d18e7e040a055c8a501f1028e0b7828a813b18e40514095836a1512022c6ed01e500c6262833a802f00c455c8031193202542a2803118d6005c02288f90062618c69686511662005c0188d11053a042a04ac0450a620d1400b809519aa0e940bc4095808a14c41a2801705a200c465c40458062002c00b86f9008a2ae404a83670c3e05cca568cb8812b00c455c85251932002c022832d0a9215142bd8c6b14524df40854045808a00c4005404580622e5c02280311972051c55c4045806232640188ab90062131419d80452dde09ac16f80aa808b00c400b8bef073e4ce44688a23008901062c6939710d636fc58b4031820a005c01893a7117e43ac4628853109202741b38701158a04dc68a93b5008241b43678c2080831c8c5628367021a15a4068827a8063027400b8095029200c40208ce88063052404e84c1002e0cec01883ba8293052c00b937f117e43ac4628853109205241968545012a0274380906d0d9e33041a690fe8297005c9bf88bf21d646b44628853109205241968545013a1c0427e832b20da1b3c6938c748293151404a801726fe22fc8d6814904122eb20a4c0171022027204ac017013a04140a385450e024df4c198017171202545bd4105813a117c0208016813b02740aa8105029205cc0a58a89002e460c464879f118a2124380828b0aee2b1498993b50b1607940848f73070e15640d6414b8292058c0824149820a005c380814b151230142a2874902922f8a0a5c105013a05540a5838707624d6a0a5c105013a005c5679183118a22fc42484c5002e13f48d6890b121e05543808733274629d456293b511261c7c07684450295041600b870109821d2419d88bf219204140b584c103720e2c1fa836e841313f41958b8882d7301460d856702d5041600b87010e9222fc864817302d6005c3808749117e432426082090675027600b8701013a05cc08284c10e920cec45f90c902d6082687c81b9871608220b5d0f918350416082809d02c705cc00b87010a8a187c3a488c90f3e162c9be8b38820b02740b980171512460c45f90c921f2037c571409d813a058c27e80170e021d2445f91ad29ce4de4b17860d068a15140824163802e02748c188bf235a539c562409d959e30140b195e105be0dbc54c84c10762027490b8f0082b718249b4414382de) (ReplayFast.packedGroup 6 0x4e0446c881f11a2439446988d510ea494c38684b3027a049c3ce80c990ca214cae796a7072e16fc15a40b982e611b430040b78002083c18740b396da0edc83340a789b6042a046c08d26fa0022046c007008e001c26c84d1062e040c0194079863e0a84176404f89b6085c003402b9d3a37fc71e8e991d2e09dc11f4007800e15ec0044007800e0022007c029244a0a0a003c0b9014e14940c6963701b2003c3c08e6d23c6077c3738bab02da001cb2880b6800f001c736818d0f021ba4145804f01ea34740d382c722163e7c10a81630166039c046804d077e3b547ab8e131dfe3b3c0658026801f0634b1b80a7001e00ac03c80f508c501e6015800f014e02e429280790dce1dbc06680e51e8101e60ed80d9031a1cf43bc93ef007701e4ad18081069100ae00780a701b202e4292818d0e7a00ac0ed803b00f2568c2aa80810dce0d243bc403b81b2076ca798ed9031a58dc22b8f5d160a039c3b78001055210a415f81a5058e013493e83f9068e00b47008bab04820cdc1e18f511c2600ec0138ebc818b13942e0402b8a4a0634b1b80a701b2074401586e70dc21cf437880b9001e03d468e8531018a391c77f8e9b00ea388a062c06100ce56e487480e707860a34062402b801e02e405385250aaa00ac1b6876f01ca40bc029c9eb1ebd00ae053855506da029c2aa844d01b202e4292876f160a014c278806b0519003e05380d9031a58dc39e96511a3e000415480c9062600ac7568879001e04043b78f6500a500ae0c6963706260c4468f80a708ae0364204965101721494298873d03b603347de823329e61b9c00d806f0106020401587792982047c1a48115267e481419b804d016600b47008e230476055c14187a9007616243da81cc8193029c0c696370552036406480ce81b3001403e40cf831a029c05c96372ca20334373877903b6149439e8fbd010602041a493ee819b183c0b68fbc819303d47568101024102e605380b901925bf42a895f1001214840e080cd019e0534b288d1f02225904278834e819f07b42a8854f02f61bcc1058323060e0b742998e68819b02e429280a70192153c2848ea300120704298819b032e3c3477990a71d6a38d47408dfb026650242b491528193067c064819901721bcc05d86dc819302e405384570e7a155422c8365002102ee1d980088173029c0c687812172478c3748199033e1b72053c1650011024642e88c526fe07c2043c1a90fee021a03dc31f007101e604184ab2b4500860109747001101c613596130011015e31d80f9084501561c8817480a303240668e148093052c0a483d300ae01440048049076d014626d80510a420022028c217040e058c0a380510012136c10b807d07221cf403e8383260a089c02a4051842e014402bc3870171014610b84db040e1cf40dc81471b02015c25784ab076a12d44a081cb00fa09a405d839100a1015e10b81b90292136c3b780dd04960a6487a8147001201566c0807d03fa0e442458051863e4122027c1dd0011011e18e80088073136c855403384f2262c4c68124805f0cc410b849a80430e2c06a4013828e402a004c0090042190c3a588c710ea085c009802f050e043cac08a1b2d262a12010c009002600bc0108a8d1502038453f4021802600bc53f8013005e002437c80330e9623144328a8126da299431184f905ea5a742eb94c706b2212400085110a1a04241ef8327061a01ec5428021021d00ce0178013001219243278651150a09e414e810e805f01c401c802f002600240198a81150603644348051274e29fc46288bf0e0221248d693b529ca224c223850a80670e1c18f803301a900e601780010ab200e41c380df01a900e600493a711921e7c46288651092004c540827914fe162c94d84d9150a05acb8d402f805e004c2ac8b15063200ce0828056805f15840008013001200bc0878651111e231c462925310920c7c0518a8104f229fc94d8701150a4c741ef969b1ad611840ff8871068900be2b0831f002600240518a8104f229fc9d38701118a4b8c4248a85184e4c72009c01309b60152009c039001200bc47f8901024a00bc02a80390026013c08780090df20bd41ce839105a62b2c9d3800b0c92100c46297af115e2124023402f80aa0024017856101c620543ba80390026013c08783910c4626b4a8d8eeb042e00cc0ac835d20d900ce0bc8391071a188c17a807b065214941a58237209100be02a80130072013c087802f05ea00241c8904f01c620541ce906d20760d743b98159082e0b4c16c831e805f15940ac86890ac600bc00482f504c600cc33b84170a6a0b4c36a8ac080ab0cec0278391021d00e6009804f021e00e40bc82f50722036c19480d50a4a044c39186230a0e11dc01b8429209100e60048d2b118e21d489b8643009e043c9c180390996136499388e880630e44018401380f2013c0878367001200040488a6b014e1cf43a488c5117e212442991ad002629bc536983b02b21a2402a81792b8e4a549da8d2703ca299c08483910e16028416d4013812229b40048079009e043c0488749118a2124535931d07be4cbc009929b2bd6299a053c09114d601e41b380091a8229e453687170ad6056cbf64091801260a403cc6f90011013e027800906ce097403c8b5d157901e6004937f118a212438086511322010c8788ac8809f)))) (q (q (ReplayFast.packedGroup 6 0xea4a1480451481003e00a80330a4a003405d8043007a00cc1d88525001a010c39e802f031a02ec04a8015007e08b40b98233035201940eb93bd2a32013c25d805f00765944056804d005a039c79e8241078600dc238800e80cb076477c8f111d7238dc1fb881c809f00040b98129060204dc23a833f0c06054c18885ba80870254017818d0e7a0674a7981d9008500fe05e82dd007e067423e94f31cb100fe05e82dd005e013c0e0819f007d013e05e8e011bea504c05c403d805e0d540e0819f266e0a9c15c8292802b02ec1d88033012a1494006802f0e7a01ac0318067081e013c1ac8243000208bc00a87750ede1bc401e805f0382067c70d8f9a80bf05cc0ec82d70106020401b403d82be058405840158462019c031802f006605cc01e805f003201bc0b0844f013200dc00a808108ea030c7268085025608cc6fe8064810b00bc0c6819f1cea1ba436e40658f521eac3da87cb011e382ca908e0480bf090c0c6873d04e602c41c082fb1ec9013e017818d009e148c8178063005e481412c8300809f0254035840f00ce018c00683b1005e05cc05d818d000e1cf4027920504a20964000810d02360c3c3b7837d1f2211d401d86f1004607640cf897d0636015e2f4856506ed008e0b08193004609ca027c06b081e019c017804f037a04ac0738d7f0171013e80f808d0bd20ddc5d085651dba3a9c957940c801b02541d880bb005e001c1cc805f00ca4b7c04281c5037a07ac0f681b706aa07040518057009e0544159824f02e60004193830f05f60034058404fa5be015c027402380460e9a027c1e5005e05cc000804f06b254542a5808d0df257cc8c5404f848608bc2a5804f05ce02dc1ad849e816f39149d3856511962c7c40f91ca80af028402b40a38e420ce2042c09500ca4b7c1d8802f031a1cf403c847908d606cc0d581cf038e42ac042802f00f202ec0c6839122423cf413983592776342c06e80b70baa3fdc2a58ba1011a1be48c588c510ca1cac1628426811b12341f9871d093d01e603c8f5c80cb019403cc52321550196032805f012a0ec401781730176063439e8f5d215600ec3b7820900f200049b3800d011a06ac0ec810710f23cf2046c095076200bc0b980070e7a057c0e3808d0146107418a9529053102360b99367001a0554033808d016210746128298811b0554003873d01620944046832922f60e9a058c17304863cf407b8036814700bc0aa806d03b6054c0af816126ce02341778dbb002102360c7824700f758aca88407981420e440d9406580be02541d8802f02e602ec0e281bd03d607b40db835500ca06c41ba84832a22112c2278391017600bc0c680070e7a000411a83ed297e3d94086876f002213e42a585e906ee02fc1b54065805e05cc050809903361b7417d82f901ee09cc01b405f805e05cc05d818d00ca01ac68f813700be120c24280a105ba04a41a7877504723d740cd8fa080bf01940178173026e01ac034818d02fa0bdc08d877505ba3d7405081b700af0e440d8404fa0423b6c81885191d49010e0d380a1034600bc0d481ad05c2027c00a84728063342422d402f806200ba001c009008601ec229873f000606d40b298670af21b8437385070a12013c0b582d50c02015c05882de809f115401984b92ed20f9c0279076808f013c14f404387ca0e542b4803300061154c32921510d60f541cb852a8007000c292803309b21534167909b285a3d6c14d4003801200cc021831d04520a84023857b0006028c2b08645073a01e2023c3b3063a14940238499073a416a023ce6d0a4a011c2468a8700be16e42344047886e39b4292864506060fcc2cb8e3a8087010c2928033008e1234004805f863a15ec1818498808f010c046852500120c742bd81650542115c01986451b9e011c24a84371c75011e39c8033060610e40c0838905d61c7c27d8fed0b360cc4b3782848087002402f8465008e00cc26c84a108d20c7402140799c7637646d787751ba5011e023852e80bf017c2b18565008e125202fc05f091a127c01984d90736002418e807880bf017c0194003863a000a051c43708760d0a001c47f08f611a4001826080870e6c03c403382fe00cc051838f0086002418e8317018215ec17f8891024d030601980a3071e010c004831d062e15a415082290a4a425a021c0090066028c1c780432e5e09e2021c03301460e3c06080430069030601980a3071e001c17f83170182129c15a40c18066028c1c78711062e001c17f80c104aa09ec50583fb01a503060518033071e001c17f8317088214042b187370b2a1bec49f80c105920ecc1ce8a35030e0a92021c267024d00ce019804302ce09e2021c03301461be41ce80d509b60e4458e97072542010ca1681a5027642aa019c1270e021d2446288652fd200cc0938701000e1d2445f91ad118a219418f818d001200d406483b3241e15840bf8525262641841df96a081932dbcba28b7480670024081831d0066049c5ef817e81470324468879b0196028a064c0c92e7d032e37c87490145032638b817e814703243af853901920b24065886f0ac2159c05182fe8197032416488d310ca5fa409340c9819209e4abd8008819305fc2b5875f09b60e7c9c088d310ca032c1528391071a00c40bc81270a4a5a841cb80c91f6a0d647aa8bc51e99032e0bf856b073e) (q (ReplayFast.packedGroup 6 0x3e017818d001a007405d954d2172158400a8007001601c42818179002211a400787f910d66194019801f08b60cac1ce82630cfa0e444d6833f0742089410a83550151007e70e84d30bae4d84148400f805e0634006801d017642e42b080150e46001c429976f0061003600e800b002a00bc0038021025a007c006843900220922006c02308ba00240058015004200740178007025a158c292802b00520034007904a8053008c014802b802a007c017818d023100a622e80090a4a00343ba800f2099008e011800b002a00841cd801d005e001c09685630a4a0c7c83090a70eea42aa00fc009003a005401780070016008409685630a4a007a011c00900160054010801d005e001c09685630a4a12c40c48023003f15f404a826e803b00540f78009003a217400a802f000e007c0058021002a04ba00fc03508ca5d1424a401d80160e4443297e9002a002400580210a4a127c24683b300330e7481c400b802a00bc003801f0012534400c800b003a119424684950dfa40fcba28a0710f62174431803310ca205401583590e5a1b3c836401d803a00bc00f80090e22002c37e818d241e15841968040803b00540178007003e0024a6880290686002c0c6920f0ac20ecc3918623003a0bcc178845a803b00a44358015005e001c00f800929a20d0c0c698650066483c2b0858b005e007c004800b031a483c2b0832d00560d64b5088af115a211c427801d2f4d00ae00f86230002132c0178173001214941d98723000e1cf477590db0c2246ec7ef84fe8053002c017818d003e00249078561002a53441968029097a137c37e8711004a086c42e886b0082453c865402980160046ba2802510b9002e00c801f00120ecca688723002a06540c4818105ea002c08b801106ae0864014400b805e007c004802b0d92005400c8007031a07bc38881890016483c2b0802c802300bc00f8009005600440b582f5000214941d98723065a045c6df835106b20a542eb84f3061e0c44755402da37e0abc428402b803e00540178019000e00240c681ef0a060bd431180010e2253440c0818900160654907856107661c8c39e814f043200a4396969d06b2175c7758611022e4e640748379041900a612f88b5226e0e741629242804b2194429884901d5008e28a8498803f0054004801f00fa0094011819528a20622012c015005e06341d881188047007c004807d004a08ac1338022804b005401780072e5e04b2011c0152e8a096c24c401f801201f400a802f000e128412484392e8a2174424885310ca03ac24f4015802a00240fd8034802b005400dc25b00110066b978008802b00540178007031a1be400c801b00162e14133862309f24e9c00488c5241e21244298c710ac2007a00dc01500321be4017818d003626cc4da93a73066002446288c91702483c432879f18c6158438886928037005400d809b06ed006e27e802f0df206349d38009118a22fc464920f109246b43cf856101e614449bc914f0b1a162c07e81e9083640dc3e54019805e001c5ee8bd901362f6a00ac019001200bc00393a7117e46b400a809110a62124c1986f90036008cc1d9251171d008e00585e909f6007e288801d9b7e59c200dc02f0df24b740198173000e4e9c464879f0b1a079c45f90eb235a02444328853109260cc000862309f248dc005850d0a220f7c6df9671003632fc387821f1b1632f200dc001005e001c1928cbd0cfa098cb5b86d500ee388a00cc6f9005e001c0048015274e024445f885310ca46b49b680190c4613e491b800b17ea0e5c1c2401996be2d8404d8b62802b00bc0c680070ac215942b4920f0bd1004637d86f90479003e05d80f5012a00bc0cb81a5031601e40aa8137001e017c855400f805e06940cb80790342001c39e877704e2044c7ef807a801b1494019800f002200641c880a1002a5a3c0064015814200bc0b9801502810036017800d2d220854980400d812a00bc0c6873d001a02ec05081fd003600f40d4401b814200bc0af8161036e03dc012827f054e015420786f31b7611d49f74019802200cc00780a10a4a02541d8802f02e602ec0c6873d003200041c8829d0126006cb288d1f266e4f6c043830902be073c04b801d0c6a44443b7860306010076017800707b2412c4be805680370ea415383550352071c0e58153069a01b200cc00f16b200ca008c033001e00bc0a1821116b1003e0198095076200bc0b9800f00220054126806b014608846f583d6802b02ec0178173000e613ca9481f9006e007cb15800122210046390818d0f9a0d1c4048036801f00cc292800d076200bc0b9818d000e1cf400a800f03aa06f49ed80191e7a02e401b8b05089646ec3b78010803300cc292800d005e06341d88095002a02ec0078de9037a4f6c0ea8023034e1cf401f81d1045a05cc003801d0036006403782c1082204ac70680692cb600a423a802b205e1dbc1858f6b1f820b1471282051f1d00ae017802b252e0824029402b845a383468e87d70c063b5c01583c31ed23a847fd8f8100b21f2ca908f028057380c7a4828300563a52014c06f1a3a00cc0b9804d01ce0224016811b005209041e182531c263d44062883d02e2138470840238352260c04c803a801f00cc292800d076200bc0c6873d001e05840db81cf03264fbc05c869d004500ee1568fa1223a) (ReplayFast.packedGroup 6 0x4e9c464879f118a21940d2819f07220014001800d000e0dec0c88011002a00242bc803d0136017a008c56105ea1be4387805b005204c4011858d2fd60d641e18183064d003e010800d001e065c0c28ebb00220024bae81bd037e41ac02c90b0802300141968dbf1df5003e0068005065a0e440078e3909223d840088efb026a004c78981ab1e6e0c4c0048e89206602bc4f5828d269e007a009cefb031636fc75d4011805e00340008005065a0e4400793a7117e46b4462884900061be4008800903920644a5290aa802300bc166803303560424004975d00be615c02b400f8922066c0d0818f1ec23aec78980fd0f8a1ef43e786a71df6003c89789991d11003e017828f05ca112404f821d028a42aa002c00904b614940334003801a124401080030ace15ac0048005032e066c0c2819f1d7638e4789807301da05743ee87df0fa61f0c454953f1df606ec7444005805e000437c800d000a0b94019928d118e20bc32780030ac2008438680111ec22fdc6f685890296003c71c8467013a10d430a82ab077a4b92007c02f00021be4006800505ca00cc94688c510ca000c0088d790ac242ac0c8856b29fe3d84045800903560efc00781c720d5004601780010df2003400282e500664a3446288650006159c010870d032606940d3921f0c9a149400c4005800600242b080210e1a003400085d7000a002c0194005805e0a3c0a38297065e095c31682812339000e386800100061824412876080074bf4000c3ab00ca000c000820300120014008852520ce3d7c85681cf03ae075478881e31d0900461d58525003a419a002c009001a000c034800109220014008906b036e07140de81c11e2642c477d8e890ad66014025914a802300041cc839f2e1611a2002c567216207141d2906a80070034004825b000614940329066800700bc12d84530af20cccc3385090de60594bae8005036a007400182c71d5a01241b18361240a005c5f0804e800700bc22985790666619c37386f3000a000c0e883f9038207cc0c880ee800700bc22985790666619c37386f30dc200140da873f015613241b783d324ea0f8419581f3276e01b2000c00100360152000c039002200b40008c170011000600880010a0e00c2000c02f002200b4009800100821494003873f036a114c0b5860107e216ec01881f50a120cf40014007805e05ac0da81490472001a018c011005a619c0044001800200d400985c5006500060178011005a004c22981b500661cfc195872506f600dc27d87110062010400092ef253632342b088450bae014c0688009109e0c841fd83550a3e08041118117288100c601787250656114c0da873f02d6011c16a827b0c021b84190837903ee12b4a8f81690bd900b601780370062004c01980110e7e304c0209215006a1c9416a86e11ba9004e0048011164a0032008c0370dfa1494008831f003d0046017802d0ac605cc00990a70022051c0da91c907be4c7442688b72e42001a009c02d00d606941c8806f238600bc0b9800d00860b94129801280df0cb41ac821b298d01ae021904c80d30c7c0178069028e0032034c069033a00bc0f681eb008600340da832f05a20e4ca664069833a00bc0f681eb03860c7c0b98011036a051c22482d1098653341b8800680b30e7402c4049805e01240ee819f0041001e00380a68007001c0014067800e02ca032c007027d017e00380c680b3001c5a74057800e01fa02ac0070a55014e0038516809f001c171404d800e28f2022c0071455010e00384da8083001c25c403f800e2ffa01ec00719a100ee00383b88073001c22a4037800e0f9201ac00707a900c60038394805b001c1a0402b800e2d4a014c007182100960038cf08047001c6574015800e32d2006c007001a005200ec007076d00360038023001a002426d921b143e4dbc0198525003a03ec86880d5117e4324ba8800726de00cc86888c90f3e059463c84cd21563c442c981a500e6455475c401d800e00240068a1f0a4a4dbc01981652436008c26d85690ad60e5463790ab1e22193c27d807301aa3fd40cf91550039008e00384db0046149471b4015801a0052011c00709b6149406a81a72155007600384db243d003e0078efa802b136c8f5400f823a3aea006c007001a003c0d280d4801f001c006857f00120594298800f022e0054292823309b603540d380199e223ae46d38e36801f001c00784db19b6001c00a800909b6075400c801d004615fc0d7908e8047001c26d85250042069475c4021800e035200ec00709b6005490f4019800e136c29280192092068475d4019800e069c06a400f8032007400384db0012074c007401d800e136c66d4019800e002426d801903923bec0c980d48033001c06a8019003a149400381a70071007e0038038803b1494003801509b63d7c0038109002a06ac26d8f11000e136c05280151bfa38dc00380ed00ea136c00885310ab21ec40ae803304ea1f7c83387c307820ac41b9942d1f6a51c484d4019800e002426d81d519b50056003800d033e0352008c0070afd003e2928e84801b001c2928038800b05942bc80048017193c2214007801200540068007001601c40c480bb0a4a0e4400c4007801a5344017818d003a02ec85c8561002a0cb400385030dfa1c4400784bd09be0d0c10d802510ba21ac02092812195))) (q (ReplayFast.packedGroup 3 0x1417a81b5064e07fc00897e506fe00ec0f9971e8023002c0308063000e003c0008021274e231c92981a701ae004400684912a2638dc0918e848017001c00283d3001601b40078021034a0bd419381ff00024e9c4639253033e00440008391000a02d429296b4802319446b5400b805e003c01081a5000a0bd419381ff00024e9c465881f117e43ac4628865118e494c0d3819f0722000c00686f904620cac7b28213285a0a3c02e901100a23a7c019839900221c3c02d83c700520114098825f112a002c13e85df004d004619381ff0df200ac5438025009a51244ac88a70d9e179c1e38ed0800f00bc00780010042) (q (ReplayFast.packedGroup 1 0x69c9d388c51196219440f800b000a0d64a638007058604e401f4007805e052cbf28008800b00bc006800b0296018c003800f0042069c0d2819f0722) (ReplayFast.packedGroup 0 0x86006c001800d00021be40078021033e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38398 : (runProg 6 (evenMask 217) (s38398,get4 s38398 0) p38398).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h30 h32 h44 h46 h48 h60 h64 h78 h87 h90 h96 h106 h107 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u26 := (R u90 Z1288 90)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38398 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3574,(R Z7683 u46 46),(R u1 Z8 1)⟩,⟨Z871,(R Z4616 u107 107),Z871,Z871⟩,⟨Z1782,Z5560,Z1782,Z1782⟩,⟨Z2715,Z6734,Z2715,Z2715⟩⟩,⟨⟨(R u65 Z213 65),Z3787,Z7821,(R u65 Z213 65)⟩,⟨Z1104,(R (R Z4970 u15 15) u107 107),Z1104,Z1104⟩,⟨Z1968,Z5731,Z1968,Z1968⟩,⟨(R u117 Z2834 117),(R (R Z7027 u44 44) u46 46),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4091 u15 15),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1277 121),(R Z5105 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2095 57),Z5958,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2952 57),Z7334,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4413,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1498,(R Z5454 u106 106),Z1498,Z1498⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z6478 u46 46),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3263,Z7567,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R Z7714 u46 46),(R u65 Z32 65)⟩,⟨Z947,Z4686,Z947,Z947⟩,⟨(R u68 Z1848 68),(R Z5654 u107 107),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2737 117),(R Z6828 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z274 78),Z3831,Z7840,(R u78 Z274 78)⟩,⟨Z1128,(R (R Z5002 u15 15) u106 106),Z1128,Z1128⟩,⟨Z1998,(R Z5763 u106 106),Z1998,Z1998⟩,⟨Z2894,(R Z7113 u44 44),Z2894,Z2894⟩⟩,⟨⟨(R Z519 u15 15),Z4134,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u90 Z1335 90),Z5140,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2214 u44 44),Z6126,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u121 Z3036 121),Z7421,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z695 78),Z4491,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 (R u23 Z1558 23) 32),(R Z5476 u107 107),(R u32 (R u23 Z1558 23) 32),(R u32 (R u23 Z1558 23) 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6549 u30 30) u44 44),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3339,Z7599,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3692,(R Z7745 u30 30),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z987 4),Z4714,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1885 53),(R Z5678 u107 107),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2754 53),Z6934,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3874,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u23 Z1155 23),(R (R Z5023 u15 15) u107 107),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2025,(R Z5792 u107 107),Z2025,Z2025⟩,⟨Z2911,Z7185,Z2911,Z2911⟩⟩,⟨⟨(R u68 Z577 68),Z4323,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1372,(R Z5164 u107 107),Z1372,Z1372⟩,⟨Z2322,Z6286,Z2322,Z2322⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7452 u30 30) u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z739,Z4538,Z739,Z739⟩,⟨(R u32 Z1614 32),Z5504,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2634,Z6622,Z2634,Z2634⟩,⟨Z3385,(R Z7638 u44 44),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3739,(R (R Z7787 u44 44) u46 46),(R u68 Z168 68)⟩,⟨(R u53 (R u23 Z1036 23) 53),(R Z4919 u15 15),(R u53 (R u23 Z1036 23) 53),(R u53 (R u23 Z1036 23) 53)⟩,⟨Z1937,Z5707,Z1937,Z1937⟩,⟨(R u117 Z2786 117),(R Z6981 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4052 u15 15),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1231 u87 87),(R Z5052 u15 15),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2053,Z5828,Z2053,Z2053⟩,⟨(R u121 Z2933 121),(R (R Z7252 u30 30) u44 44),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z627 78),Z4363,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u90 Z1422 90),(R Z5422 u107 107),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2401,(R Z6398 u64 64),Z2401,Z2401⟩,⟨(R Z3232 u64 64),(R (R Z7485 u46 46) u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z756,(R Z4574 u106 106),Z756,Z756⟩,⟨Z1718,Z5537,Z1718,Z1718⟩,⟨(R u60 Z2675 60),(R Z6677 u44 44),(R u60 Z2675 60),(R u60 Z2675 60)⟩,⟨Z3489,(R Z7663 u46 46),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3579,(R Z7688 u30 30),(R u65 Z20 65)⟩,⟨(R Z888 u26 26),Z4632,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1813 u107 107),Z5565,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u53 Z2721 53),Z6776,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z225,Z3801,(R Z7825 u44 44),Z225⟩,⟨Z1113,(R Z4975 u15 15),Z1113,Z1113⟩,⟨Z1973,Z5743,Z1973,Z1973⟩,⟨(R u117 Z2846 117),(R (R Z7033 u46 46) u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z440,(R Z4104 u15 15),Z440,Z440⟩,⟨(R u90 Z1316 90),Z5111,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u121 Z2128 121),Z5986,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u90 Z2981 90) 121),(R Z7383 u44 44),(R u121 (R u90 Z2981 90) 121),(R u121 (R u90 Z2981 90) 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4420,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u90 Z1533 90),Z5460,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u48 Z2463 48),(R Z6490 u64 64),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),Z7576,(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3671,(R (R Z7723 u44 44) u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z966 u87 87),Z4690,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u68 Z1857 68),Z5661,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2741 117),(R Z6845 u30 30),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u23 Z297 23),Z3840,(R (R Z7844 u44 44) u46 46),(R u23 Z297 23)⟩,⟨(R u23 Z1137 23),(R Z5007 u15 15),(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨Z2005,(R Z5774 u106 106),Z2005,Z2005⟩,⟨Z2899,(R Z7127 u64 64),Z2899,Z2899⟩⟩,⟨⟨(R Z541 u107 107),Z4160,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u90 Z1339 90),(R (R Z5148 u106 106) u107 107),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R (R (R (R Z2291 u106 106) u107 107) u112 112) u124 124),Z6162,(R (R (R (R Z2291 u106 106) u107 107) u112 112) u124 124),(R (R (R (R Z2291 u106 106) u107 107) u112 112) u124 124)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R Z7429 u44 44),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u78 Z699 78),Z4507,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u23 Z1568 23),Z5482,(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2576,(R Z6562 u30 30),Z2576,Z2576⟩,⟨Z3353,(R Z7618 u44 44),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3710,(R (R (R Z7759 u30 30) u44 44) u46 46),(R u4 Z145 4)⟩,⟨(R u68 Z1002 68),Z4730,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1900 117),Z5683,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2758 53),(R Z6942 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3878,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 (R u23 Z1187 23) 32),(R (R Z5028 u15 15) u107 107),(R u32 (R u23 Z1187 23) 32),(R u32 (R u23 Z1187 23) 32)⟩,⟨Z2029,(R Z5805 u107 107),Z2029,Z2029⟩,⟨(R u57 Z2918 57),Z7221,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4332 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1377,Z5178,Z1377,Z1377⟩,⟨Z2334,Z6318,Z2334,Z2334⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),Z7461,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z744,Z4547,Z744,Z744⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5522 u106 106),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2649,Z6642,Z2649,Z2649⟩,⟨Z3415,(R Z7643 u30 30),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3759,(R Z7791 u46 46),(R u68 Z172 68)⟩,⟨(R u117 Z1056 117),(R Z4955 u15 15),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1949 u46 46),(R Z5712 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2806,(R (R Z6997 u30 30) u46 46),Z2806,Z2806⟩⟩,⟨⟨Z387,(R Z4073 u15 15),Z387,Z387⟩,⟨Z1235,Z5090,Z1235,Z1235⟩,⟨Z2066,Z5834,Z2066,Z2066⟩,⟨(R u121 Z2938 121),(R Z7264 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4374,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1469 u30 30),Z5427,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u48 Z2406 48),Z6418,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3237,(R Z7507 u44 44),Z3237,Z3237⟩⟩,⟨⟨(R u48 (R u32 Z778 32) 48),(R Z4585 u106 106),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨Z1735,(R Z5543 u106 106),Z1735,Z1735⟩,⟨(R u60 Z2681 60),(R (R Z6688 u44 44) u64 64),(R u60 Z2681 60),(R u60 Z2681 60)⟩,⟨Z3505,Z7671,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3594,(R (R Z7696 u30 30) u64 64),(R u65 Z24 65)⟩,⟨(R u90 Z901 90),Z4644,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R Z1817 u107 107),Z5576,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u53 Z2726 53),Z6787,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z251,Z3808,Z7830,Z251⟩,⟨Z1117,(R (R Z4992 u15 15) u106 106),Z1117,Z1117⟩,⟨Z1977,Z5749,Z1977,Z1977⟩,⟨(R Z2881 u64 64),(R Z7048 u44 44),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u90 Z469 90),(R Z4108 u15 15),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R u90 Z1325 90),(R Z5129 u107 107),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z6010 u44 44),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u60 (R u57 Z3002 57) 60),(R (R Z7391 u44 44) u64 64),(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4474 u106 106),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u90 (R u78 Z1543 78) 90),(R Z5465 u106 106),(R u90 (R u78 Z1543 78) 90),(R u90 (R u78 Z1543 78) 90)⟩,⟨(R (R u48 (R Z2479 u44 44) 48) u64 64),(R Z6514 u44 44),(R (R u48 (R Z2479 u44 44) 48) u64 64),(R (R u48 (R Z2479 u44 44) 48) u64 64)⟩,⟨Z3317,(R Z7584 u46 46),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3677,(R Z7727 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨Z970,Z4701,Z970,Z970⟩,⟨(R u68 Z1863 68),(R Z5667 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2745 117),(R Z6869 u44 44),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z322,Z3860,(R (R Z7850 u46 46) u64 64),Z322⟩,⟨(R u23 Z1146 23),(R (R (R Z5012 u15 15) u106 106) u107 107),(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨Z2011,(R Z5779 u106 106),Z2011,Z2011⟩,⟨Z2903,(R Z7151 u64 64),Z2903,Z2903⟩⟩,⟨⟨Z546,Z4176,Z546,Z546⟩,⟨Z1346,(R Z5153 u106 106),Z1346,Z1346⟩,⟨Z2295,(R Z6214 u44 44),Z2295,Z2295⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z7434 u30 30),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u78 Z703 78),Z4512,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1595,Z5487,Z1595,Z1595⟩,⟨Z2602,(R Z6581 u44 44),Z2602,Z2602⟩,⟨Z3372,(R Z7624 u44 44),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3718,(R (R (R Z7765 u30 30) u46 46) u64 64),(R u68 Z160 68)⟩,⟨(R u68 Z1010 68),(R Z4909 u15 15),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1909 117),Z5694,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2762 53),Z6968,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3882,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u23 Z1192 23),(R Z5034 u15 15),(R u23 Z1192 23),(R u23 Z1192 23)⟩,⟨(R u48 Z2038 48),(R Z5810 u107 107),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 Z2925 57),(R Z7234 u46 46),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4347,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1390,Z5183,Z1390,Z1390⟩,⟨Z2345,(R Z6334 u46 46),Z2345,Z2345⟩,⟨Z3198,(R Z7469 u44 44),Z3198,Z3198⟩⟩,⟨⟨Z748,(R (R Z4556 u106 106) u107 107),Z748,Z748⟩,⟨(R u65 Z1689 65),Z5527,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2662,(R Z6654 u44 44),Z2662,Z2662⟩,⟨Z3424,(R Z7649 u30 30),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3763,(R (R Z7808 u44 44) u46 46),(R u1 Z176 1)⟩,⟨(R u117 Z1069 117),(R Z4960 u15 15),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1955,(R Z5717 u107 107),Z1955,Z1955⟩,⟨(R u53 (R u23 Z2810 23) 53),(R Z7008 u64 64),(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4080 u15 15),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1253 57),Z5094,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2078 u112 112),Z5856,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2943 121),(R Z7282 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z637,(R Z4382 u106 106),Z637,Z637⟩,⟨Z1475,(R Z5444 u106 106),Z1475,Z1475⟩,⟨Z2413,(R Z6446 u64 64),Z2413,Z2413⟩,⟨Z3245,(R Z7534 u44 44),Z3245,Z3245⟩⟩,⟨⟨(R u1 Z814 1),(R Z4589 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1760 u106 106),(R Z5549 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2695,(R Z6708 u64 64),Z2695,Z2695⟩,⟨Z3531,Z7675,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,(R Z7701 u46 46),(R u65 Z28 65)⟩,⟨Z917,Z4678,Z917,Z917⟩,⟨(R u4 Z1828 4),Z5582,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2731 53),Z6820,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3827,(R Z7835 u44 44),(R u78 Z263 78)⟩,⟨Z1124,(R Z4997 u15 15),Z1124,Z1124⟩,⟨Z1986,(R (R Z5757 u106 106) u107 107),Z1986,Z1986⟩,⟨Z2890,Z7075,Z2890,Z2890⟩⟩,⟨⟨Z509,(R Z4116 u15 15),Z509,Z509⟩,⟨(R u90 Z1329 90),Z5134,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2207,(R Z6062 u30 30),Z2207,Z2207⟩,⟨(R u57 Z3012 57),(R Z7410 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4480 u107 107),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1553,(R Z5471 u106 106),Z1553,Z1553⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6534 u30 30),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3325,(R Z7588 u30 30),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3684,(R (R Z7736 u30 30) u44 44),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z980 4),Z4705,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1877 53),(R Z5672 u107 107),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2750 117),(R (R Z6880 u46 46) u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z332 u87 87),Z3864,(R Z332 u87 87),(R Z332 u87 87)⟩,⟨(R u23 Z1151 23),(R (R Z5017 u15 15) u106 106),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2016,(R Z5785 u106 106),Z2016,Z2016⟩,⟨Z2907,(R (R Z7166 u44 44) u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u4 Z557 4),Z4188,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1363,(R Z5159 u107 107),Z1363,Z1363⟩,⟨(R Z2318 u46 46),(R Z6254 u30 30),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7443 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z735,(R Z4520 u107 107),Z735,Z735⟩,⟨(R (R Z1603 u87 87) u96 96),Z5498,(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2610,Z6606,Z2610,Z2610⟩,⟨Z3378,(R (R Z7629 u46 46) u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3733,(R Z7781 u64 64),(R u68 Z164 68)⟩,⟨(R u68 Z1016 68),(R Z4913 u15 15),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1917 117),Z5700,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2782 117),Z6976,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3886,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1221,(R Z5045 u15 15),Z1221,Z1221⟩,⟨(R u48 Z2044 48),Z5823,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 Z2929 57),(R Z7243 u44 44),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z619,Z4354,Z619,Z619⟩,⟨Z1394,Z5192,Z1394,Z1394⟩,⟨(R u78 Z2383 78),Z6354,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3207,Z7476,Z3207,Z3207⟩⟩,⟨⟨Z752,(R Z4565 u106 106),Z752,Z752⟩,⟨(R u65 Z1700 65),(R Z5532 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2667,(R Z6669 u64 64),Z2667,Z2667⟩,⟨Z3441,(R Z7655 u44 44),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3782,(R (R Z7814 u46 46) u64 64),(R u65 Z202 65)⟩,⟨(R Z1098 u30 30),(R Z4965 u15 15),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1963,(R Z5724 u107 107),Z1963,Z1963⟩,⟨(R u53 Z2820 53),(R Z7023 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4085 u15 15) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5100,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2083,Z5864,Z2083,Z2083⟩,⟨(R u60 (R u57 Z2947 57) 60),(R (R Z7286 u44 44) u64 64),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨Z641,Z4392,Z641,Z641⟩,⟨Z1487,Z5449,Z1487,Z1487⟩,⟨Z2442,Z6462,Z2442,Z2442⟩,⟨Z3258,(R (R Z7557 u44 44) u46 46),Z3258,Z3258⟩⟩,⟨⟨(R u65 Z851 65),(R Z4604 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1764 u106 106),(R Z5554 u107 107),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2704,(R Z6721 u30 30),Z2704,Z2704⟩,⟨Z3539,(R Z7679 u44 44),Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3575,(R (R Z7684 u46 46) u64 64),(R u1 Z11 1)⟩,⟨Z877,(R Z4620 u107 107),Z877,Z877⟩,⟨Z1788,Z5561,Z1788,Z1788⟩,⟨(R Z2716 u124 124),Z6740,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u65 Z214 65),Z3789,(R Z7822 u64 64),(R u65 Z214 65)⟩,⟨Z1105,(R Z4971 u15 15),Z1105,Z1105⟩,⟨Z1970,Z5739,Z1970,Z1970⟩,⟨(R u117 Z2835 117),(R Z7028 u44 44),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4092 u15 15),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),Z5107,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2100 57),Z5966,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2954 57),(R Z7338 u44 44),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4414,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1499,(R Z5455 u107 107),Z1499,Z1499⟩,⟨(R (R Z2450 u107 107) u112 112),(R Z6480 u46 46),(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,⟨Z3292,(R Z7568 u30 30),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3637,(R Z7717 u64 64),(R u65 Z33 65)⟩,⟨Z952,Z4687,Z952,Z952⟩,⟨(R u68 Z1851 68),Z5655,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2738 117),(R Z6829 u30 30),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z277,Z3833,(R Z7841 u64 64),Z277⟩,⟨(R u23 Z1132 23),(R (R Z5003 u15 15) u107 107),(R u23 Z1132 23),(R u23 Z1132 23)⟩,⟨Z2001,(R Z5764 u106 106),Z2001,Z2001⟩,⟨Z2895,(R Z7123 u44 44),Z2895,Z2895⟩⟩,⟨⟨Z525,Z4148,Z525,Z525⟩,⟨(R u90 Z1336 90),Z5142,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2215,(R Z6130 u30 30),Z2215,Z2215⟩,⟨(R u121 Z3038 121),(R Z7422 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z696 78),Z4496,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u32 Z1560 32),(R Z5477 u107 107),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6550 u30 30) u44 44),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3341,(R Z7601 u46 46),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3696,(R (R Z7749 u30 30) u44 44),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z989 4),Z4716,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1887 53),(R Z5679 u107 107),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2755 53),Z6939,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3875,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1182,(R (R Z5024 u15 15) u107 107),Z1182,Z1182⟩,⟨Z2026,(R Z5794 u107 107),Z2026,Z2026⟩,⟨(R u57 Z2914 57),(R Z7197 u44 44),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4324,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1373,Z5166,Z1373,Z1373⟩,⟨Z2325,Z6294,Z2325,Z2325⟩,⟨Z3158,(R Z7456 u44 44),Z3158,Z3158⟩⟩,⟨⟨Z740,Z4540,Z740,Z740⟩,⟨(R u32 Z1623 32),Z5505,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2635,(R Z6626 u64 64),Z2635,Z2635⟩,⟨Z3386,(R Z7639 u46 46),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3741,(R Z7788 u44 44),(R u68 Z169 68)⟩,⟨(R u53 (R u23 Z1038 23) 53),(R Z4920 u15 15),(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨Z1940,(R (R Z5708 u106 106) u107 107),Z1940,Z1940⟩,⟨(R u117 Z2787 117),Z6983,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4064 u15 15),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R Z1232 u87 87) u96 96),(R Z5053 u15 15),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2059,Z5830,Z2059,Z2059⟩,⟨(R u121 Z2934 121),Z7259,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z628 78),Z4364,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u90 Z1423 90),Z5423,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u48 Z2402 48),Z6402,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R Z3233 u64 64),Z7499,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z757,(R Z4576 u106 106),Z757,Z757⟩,⟨Z1720,Z5538,Z1720,Z1720⟩,⟨(R u60 Z2677 60),(R Z6678 u44 44),(R u60 Z2677 60),(R u60 Z2677 60)⟩,⟨Z3491,Z7665,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R Z7691 u30 30),(R u65 Z21 65)⟩,⟨(R u90 Z892 90),Z4634,(R u90 Z892 90),(R u90 Z892 90)⟩,⟨Z1814,Z5572,Z1814,Z1814⟩,⟨(R u53 Z2722 53),(R Z6778 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z228,Z3803,(R (R Z7826 u44 44) u64 64),Z228⟩,⟨Z1114,(R Z4977 u15 15),Z1114,Z1114⟩,⟨Z1974,Z5745,Z1974,Z1974⟩,⟨Z2859,Z7034,Z2859,Z2859⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z4105 u15 15),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R u90 Z1319 90),Z5113,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5990 u30 30),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z2999,Z7385,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z684 78),Z4469,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u78 Z1534 78),Z5462,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),(R Z6492 u64 64),(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64)⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7577 u64 64),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3672,(R Z7724 u44 44),(R u4 (R u1 Z38 1) 4)⟩,⟨Z967,Z4691,Z967,Z967⟩,⟨(R u68 Z1859 68),(R (R Z5663 u106 106) u107 107),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2742 117),(R (R Z6847 u30 30) u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z303 u15 15),Z3854,(R (R (R Z7845 u44 44) u46 46) u64 64),(R Z303 u15 15)⟩,⟨(R u23 Z1140 23),(R Z5008 u15 15),(R u23 Z1140 23),(R u23 Z1140 23)⟩,⟨Z2007,(R Z5775 u106 106),Z2007,Z2007⟩,⟨Z2900,(R (R Z7132 u30 30) u44 44),Z2900,Z2900⟩⟩,⟨⟨(R Z543 u107 107),Z4166,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u90 Z1340 90),(R Z5149 u106 106),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R (R (R Z2292 u106 106) u107 107) u124 124),(R Z6194 u30 30),(R (R (R Z2292 u106 106) u107 107) u124 124),(R (R (R Z2292 u106 106) u107 107) u124 124)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7430 u46 46),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u78 Z700 78),Z4509,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u23 Z1571 23),Z5483,(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨Z2581,(R (R Z6566 u30 30) u64 64),Z2581,Z2581⟩,⟨Z3355,Z7620,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3712,(R (R Z7760 u30 30) u44 44),(R u4 Z152 4)⟩,⟨(R u68 Z1004 68),Z4732,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1903 117),Z5685,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2759 53),Z6943,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3879,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u23 Z1189 23),(R Z5030 u15 15),(R u23 Z1189 23),(R u23 Z1189 23)⟩,⟨Z2030,(R Z5806 u107 107),Z2030,Z2030⟩,⟨(R u57 Z2920 57),(R Z7223 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4336 u107 107),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1379,Z5179,Z1379,Z1379⟩,⟨Z2339,Z6322,Z2339,Z2339⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7463 u44 44),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z745,Z4548,Z745,Z745⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5523 u107 107),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2658,Z6646,Z2658,Z2658⟩,⟨Z3417,(R Z7646 u30 30),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3760,(R (R Z7793 u46 46) u64 64),(R u68 Z173 68)⟩,⟨(R u117 Z1058 117),(R (R Z4956 u15 15) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1951,(R Z5713 u106 106),Z1951,Z1951⟩,⟨(R u53 Z2807 53),(R Z6998 u30 30),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4076 u15 15),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),Z5091,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2068,Z5837,Z2068,Z2068⟩,⟨(R u121 Z2939 121),(R Z7273 u44 44),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4376,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1470 u30 30),Z5429,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u48 Z2407 48),Z6422,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3242,(R Z7517 u44 44),Z3242,Z3242⟩⟩,⟨⟨(R u78 Z785 78),(R Z4586 u106 106),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1739,(R Z5545 u106 106),Z1739,Z1739⟩,⟨(R u60 Z2683 60),(R Z6694 u46 46),(R u60 Z2683 60),(R u60 Z2683 60)⟩,⟨Z3527,(R Z7672 u64 64),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3595,Z7698,(R u65 Z25 65)⟩,⟨(R u90 Z905 90),Z4647,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1818,Z5577,Z1818,Z1818⟩,⟨(R u53 Z2727 53),(R Z6788 u44 44),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R Z253 u14 14),Z3809,(R Z7831 u64 64),(R Z253 u14 14)⟩,⟨Z1118,(R (R Z4993 u15 15) u107 107),Z1118,Z1118⟩,⟨Z1981,Z5752,Z1981,Z1981⟩,⟨(R Z2883 u64 64),Z7065,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u90 (R u78 Z472 78) 90),(R Z4113 u15 15),(R u90 (R u78 Z472 78) 90),(R u90 (R u78 Z472 78) 90)⟩,⟨(R u90 Z1326 90),Z5130,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R Z2160 u44 44),(R Z6014 u46 46),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u60 (R u57 Z3003 57) 60),(R (R Z7394 u46 46) u64 64),(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨(R u78 Z688 78),(R Z4475 u106 106),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u90 Z1544 90),(R Z5467 u106 106),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R Z6518 u46 46),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64)⟩,⟨Z3319,Z7585,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3680,(R (R Z7729 u46 46) u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z973 4),Z4702,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1864 68),(R Z5668 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2747 117),(R Z6873 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z328 u87 87),Z3861,(R (R Z7851 u46 46) u64 64),(R Z328 u87 87)⟩,⟨(R u23 Z1147 23),(R (R Z5013 u15 15) u106 106),(R u23 Z1147 23),(R u23 Z1147 23)⟩,⟨Z2012,(R Z5781 u106 106),Z2012,Z2012⟩,⟨Z2904,(R Z7158 u44 44),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z548 4),Z4182,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1347,(R Z5155 u106 106),Z1347,Z1347⟩,⟨Z2308,Z6226,Z2308,Z2308⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7439 u44 44),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z704 78),(R Z4513 u106 106),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1598,Z5494,Z1598,Z1598⟩,⟨Z2607,(R Z6582 u44 44),Z2607,Z2607⟩,⟨Z3373,(R Z7625 u44 44),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3719,(R Z7766 u30 30),(R u68 Z161 68)⟩,⟨(R u68 Z1012 68),(R Z4910 u15 15),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1911 117),Z5696,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2763 53),(R Z6970 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3883,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1193 32),(R Z5035 u15 15),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u48 Z2039 48),(R Z5812 u107 107),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u57 Z2926 57),Z7235,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z595,Z4348,Z595,Z595⟩,⟨Z1391,Z5186,Z1391,Z1391⟩,⟨Z2346,Z6342,Z2346,Z2346⟩,⟨Z3200,Z7471,Z3200,Z3200⟩⟩,⟨⟨Z749,(R Z4557 u106 106),Z749,Z749⟩,⟨(R u65 Z1692 65),Z5528,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2663,Z6661,Z2663,Z2663⟩,⟨Z3425,(R Z7650 u30 30),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3776,(R Z7809 u44 44),(R u1 Z180 1)⟩,⟨(R Z1070 u87 87),(R Z4961 u15 15),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1959,(R Z5720 u107 107),Z1959,Z1959⟩,⟨(R u53 Z2817 53),(R Z7018 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4081 u15 15) u106 106),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u57 Z1254 57),Z5096,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2080 u112 112),Z5858,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u121 Z2944 121),(R (R Z7283 u44 44) u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z638,(R Z4384 u106 106),Z638,Z638⟩,⟨Z1476,(R Z5445 u107 107),Z1476,Z1476⟩,⟨Z2415,(R Z6453 u30 30),Z2415,Z2415⟩,⟨Z3246,(R Z7551 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u65 Z840 65),(R Z4591 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1761,(R Z5550 u106 106),Z1761,Z1761⟩,⟨Z2696,(R Z6710 u64 64),Z2696,Z2696⟩,⟨Z3534,Z7676,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3615,Z7702,(R u65 Z29 65)⟩,⟨(R u23 Z928 23),Z4679,(R u23 Z928 23),(R u23 Z928 23)⟩,⟨(R u4 Z1831 4),Z5583,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2732 53),Z6823,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z264,Z3828,(R (R Z7836 u44 44) u64 64),Z264⟩,⟨Z1125,(R Z4998 u15 15),Z1125,Z1125⟩,⟨Z1990,(R (R Z5759 u106 106) u107 107),Z1990,Z1990⟩,⟨Z2891,(R Z7077 u44 44),Z2891,Z2891⟩⟩,⟨⟨(R Z514 u15 15),(R Z4118 u15 15),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u90 Z1330 90),Z5136,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R Z2210 u44 44),Z6070,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u57 Z3013 57),Z7412,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z692 78),Z4482,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u32 Z1554 32),(R Z5472 u106 106),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6538 u30 30),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3331,(R (R Z7592 u30 30) u44 44),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3689,(R Z7738 u30 30),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z982 4),Z4706,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1879 53),(R Z5674 u107 107),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2751 117),(R Z6883 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z333 u87 87),Z3866,(R Z333 u87 87),(R Z333 u87 87)⟩,⟨(R u23 Z1152 23),(R (R Z5019 u15 15) u106 106),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2021,(R Z5788 u106 106),Z2021,Z2021⟩,⟨Z2908,(R (R Z7169 u46 46) u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z560 4),Z4314,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1364,(R Z5160 u107 107),Z1364,Z1364⟩,⟨(R Z2319 u46 46),Z6258,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7444 u30 30),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z736,Z4524,Z736,Z736⟩,⟨(R (R Z1604 u87 87) u96 96),Z5499,(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨Z2611,(R Z6610 u44 44),Z2611,Z2611⟩,⟨Z3380,(R Z7631 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3735,(R Z7782 u44 44),(R u68 Z165 68)⟩,⟨Z1023,(R Z4915 u15 15),Z1023,Z1023⟩,⟨Z1919,Z5701,Z1919,Z1919⟩,⟨(R u117 Z2783 117),(R Z6977 u44 44),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3950,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1224,(R Z5046 u15 15),Z1224,Z1224⟩,⟨(R u48 Z2045 48),Z5824,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u121 Z2930 121),(R Z7244 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4356,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u60 (R u32 Z1401 32) 60),Z5419,(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,⟨(R u78 Z2384 78),(R Z6362 u30 30),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3208,(R Z7478 u64 64),Z3208,Z3208⟩⟩,⟨⟨Z753,(R Z4566 u106 106),Z753,Z753⟩,⟨(R u65 Z1703 65),(R Z5533 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u60 Z2668 60),(R Z6670 u64 64),(R u60 Z2668 60),(R u60 Z2668 60)⟩,⟨Z3443,(R Z7656 u46 46),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3783,(R Z7818 u44 44),(R u65 Z207 65)⟩,⟨(R Z1100 u30 30),(R Z4967 u15 15),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1964,Z5726,Z1964,Z1964⟩,⟨(R u53 (R u23 Z2821 23) 53),Z7024,(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4087 u15 15) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5101,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u57 Z2086 57),Z5865,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u60 (R u57 Z2948 57) 60),(R (R Z7289 u46 46) u64 64),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨Z644,Z4398,Z644,Z644⟩,⟨Z1495,Z5450,Z1495,Z1495⟩,⟨Z2443,Z6469,Z2443,Z2443⟩,⟨Z3259,(R Z7558 u44 44),Z3259,Z3259⟩⟩,⟨⟨(R u65 Z854 65),(R Z4606 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,(R Z5555 u107 107),Z1765,Z1765⟩,⟨Z2705,(R Z6726 u44 44),Z2705,Z2705⟩,⟨Z3540,(R Z7680 u44 44),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3577,(R Z7686 u64 64),(R u1 Z12 1)⟩,⟨(R Z885 u26 26),Z4626,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1797,Z5562,Z1797,Z1797⟩,⟨(R Z2717 u124 124),(R Z6747 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u65 Z218 65),Z3792,(R (R Z7823 u44 44) u46 46),(R u65 Z218 65)⟩,⟨Z1108,(R Z4973 u15 15),Z1108,Z1108⟩,⟨Z1971,Z5741,Z1971,Z1971⟩,⟨(R u117 Z2843 117),(R (R Z7030 u44 44) u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4098 u15 15),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),Z5109,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2102 57),Z5970,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2977 121),(R Z7342 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z681 78),Z4415,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u90 Z1531 90),Z5456,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R Z2451 u112 112),Z6486,(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨(R (R Z3311 u112 112) u124 124),Z7572,(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R Z7718 u44 44),(R u65 Z34 65)⟩,⟨Z958,Z4688,Z958,Z958⟩,⟨(R u68 Z1853 68),Z5658,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2739 117),(R Z6834 u44 44),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z281,Z3835,(R Z7842 u64 64),Z281⟩,⟨(R u23 Z1134 23),(R Z5004 u15 15),(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨Z2003,(R Z5766 u106 106),Z2003,Z2003⟩,⟨Z2896,(R Z7124 u46 46),Z2896,Z2896⟩⟩,⟨⟨Z531,(R Z4150 u106 106),Z531,Z531⟩,⟨(R u90 Z1337 90),Z5144,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R (R (R (R Z2289 u106 106) u107 107) u112 112) u124 124),Z6138,(R (R (R (R Z2289 u106 106) u107 107) u112 112) u124 124),(R (R (R (R Z2289 u106 106) u107 107) u112 112) u124 124)⟩,⟨(R u121 Z3040 121),(R Z7424 u30 30),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z697 78),Z4500,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u32 (R u23 Z1562 23) 32),(R Z5479 u107 107),(R u32 (R u23 Z1562 23) 32),(R u32 (R u23 Z1562 23) 32)⟩,⟨Z2560,(R (R Z6554 u30 30) u46 46),Z2560,Z2560⟩,⟨Z3351,(R Z7604 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3707,(R (R Z7754 u30 30) u44 44),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z990 4),Z4718,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1888 53),Z5681,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2756 53),Z6940,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3876,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 (R u23 Z1184 23) 32),(R (R Z5025 u15 15) u107 107),(R u32 (R u23 Z1184 23) 32),(R u32 (R u23 Z1184 23) 32)⟩,⟨Z2027,(R Z5795 u107 107),Z2027,Z2027⟩,⟨(R u57 Z2916 57),Z7209,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4328,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1374,Z5168,Z1374,Z1374⟩,⟨Z2326,Z6302,Z2326,Z2326⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7457 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z741,Z4545,Z741,Z741⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5508,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2639,Z6630,Z2639,Z2639⟩,⟨Z3412,Z7641,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3756,(R Z7789 u44 44),(R u68 Z170 68)⟩,⟨(R u53 (R u23 Z1039 23) 53),(R Z4952 u15 15),(R u53 (R u23 Z1039 23) 53),(R u53 (R u23 Z1039 23) 53)⟩,⟨(R Z1945 u46 46),(R Z5709 u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2788 117),(R Z6992 u30 30),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4066 u15 15),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z5056 u15 15),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2060,Z5831,Z2060,Z2060⟩,⟨(R u121 Z2936 121),(R Z7260 u44 44),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z629 78),Z4366,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5425,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u48 Z2403 48),(R Z6410 u30 30),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R Z3234 u64 64),(R Z7500 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z758,(R Z4582 u106 106),Z758,Z758⟩,⟨Z1726,Z5540,Z1726,Z1726⟩,⟨Z2678,(R Z6682 u44 44),Z2678,Z2678⟩,⟨Z3495,(R Z7666 u64 64),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R (R Z7692 u30 30) u44 44),(R u65 Z22 65)⟩,⟨(R u90 Z895 90),Z4636,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z1815 u107 107),Z5573,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u53 Z2724 53),Z6781,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3805,(R Z7827 u46 46),(R Z249 u14 14)⟩,⟨Z1115,(R Z4978 u15 15),Z1115,Z1115⟩,⟨Z1975,Z5746,Z1975,Z1975⟩,⟨Z2878,(R Z7035 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R Z462 u14 14),(R Z4106 u15 15),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u90 Z1320 90),Z5127,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R (R Z2157 u44 44) u46 46),Z5994,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u60 (R u57 Z3000 57) 60),(R (R Z7388 u44 44) u46 46),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨(R u78 Z685 78),Z4471,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1535,Z5463,Z1535,Z1535⟩,⟨(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),(R Z6494 u30 30),(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),Z7582,(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3674,(R Z7725 u44 44),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z968 u87 87),Z4692,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u68 Z1860 68),(R Z5664 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2743 117),(R Z6852 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z309,Z3858,(R (R Z7847 u44 44) u64 64),Z309⟩,⟨(R u23 Z1141 23),(R Z5010 u15 15),(R u23 Z1141 23),(R u23 Z1141 23)⟩,⟨Z2008,(R Z5777 u106 106),Z2008,Z2008⟩,⟨Z2901,(R (R Z7136 u30 30) u64 64),Z2901,Z2901⟩⟩,⟨⟨(R Z544 u107 107),Z4168,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1341,(R Z5151 u106 106),Z1341,Z1341⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),Z6202,(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z7431,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u78 Z701 78),Z4510,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1591,Z5484,Z1591,Z1591⟩,⟨Z2582,Z6570,Z2582,Z2582⟩,⟨Z3357,(R Z7622 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3713,(R (R (R Z7762 u30 30) u44 44) u64 64),(R u4 Z158 4)⟩,⟨(R u68 Z1006 68),(R Z4906 u15 15),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1905 117),Z5686,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2760 53),(R Z6945 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3880,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u32 (R u23 Z1190 23) 32),(R Z5031 u15 15),(R u32 (R u23 Z1190 23) 32),(R u32 (R u23 Z1190 23) 32)⟩,⟨(R u48 Z2032 48),(R Z5807 u107 107),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 Z2921 57),(R Z7226 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4340,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1388,Z5181,Z1388,Z1388⟩,⟨Z2342,Z6326,Z2342,Z2342⟩,⟨(R (R Z3183 u30 30) u46 46),Z7466,(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨Z746,Z4552,Z746,Z746⟩,⟨(R u1 Z1663 1),Z5524,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2660,(R Z6650 u64 64),Z2660,Z2660⟩,⟨Z3420,(R (R Z7647 u30 30) u44 44),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3761,(R Z7796 u64 64),(R u68 Z174 68)⟩,⟨(R u117 Z1059 117),(R (R Z4957 u15 15) u107 107),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1952,(R Z5715 u106 106),Z1952,Z1952⟩,⟨(R u53 Z2808 53),(R (R Z7000 u30 30) u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4077 u15 15),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1250 57),(R Z5092 u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2072,Z5853,Z2072,Z2072⟩,⟨(R u121 Z2940 121),(R Z7277 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4378,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1471 u30 30),Z5430,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u48 Z2409 48),(R Z6430 u44 44),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3243,(R (R Z7526 u30 30) u44 44),Z3243,Z3243⟩⟩,⟨⟨(R u78 Z786 78),(R Z4587 u106 106),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1744,(R Z5546 u106 106),Z1744,Z1744⟩,⟨Z2689,(R (R Z6700 u46 46) u64 64),Z2689,Z2689⟩,⟨Z3528,(R Z7673 u44 44),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3596,Z7699,(R u65 Z26 65)⟩,⟨(R u90 Z908 90),Z4648,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u4 Z1822 4),Z5579,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2728 53),(R Z6792 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3823,(R (R Z7833 u44 44) u46 46),(R Z254 u14 14)⟩,⟨Z1121,(R Z4994 u15 15),Z1121,Z1121⟩,⟨Z1982,(R (R Z5753 u106 106) u107 107),Z1982,Z1982⟩,⟨(R Z2884 u64 64),Z7068,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u90 (R u78 Z478 78) 90),(R Z4114 u15 15),(R u90 (R u78 Z478 78) 90),(R u90 (R u78 Z478 78) 90)⟩,⟨(R u90 Z1327 90),Z5132,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R Z2161 u46 46),(R Z6026 u64 64),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3010 57),Z7395,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4476 u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u90 (R u78 Z1545 78) 90),(R Z5468 u106 106),(R u90 (R u78 Z1545 78) 90),(R u90 (R u78 Z1545 78) 90)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6526,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3321,Z7586,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3682,(R Z7731 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z976 4),Z4703,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1871,(R Z5670 u106 106),Z1871,Z1871⟩,⟨(R u117 Z2748 117),(R (R Z6874 u44 44) u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z329,Z3862,(R Z7852 u64 64),Z329⟩,⟨(R u23 Z1149 23),(R (R Z5015 u15 15) u106 106),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2013,(R Z5782 u106 106),Z2013,Z2013⟩,⟨Z2905,(R (R Z7163 u44 44) u46 46),Z2905,Z2905⟩⟩,⟨⟨(R u4 Z551 4),Z4184,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1349,(R Z5156 u106 106),Z1349,Z1349⟩,⟨Z2310,Z6238,Z2310,Z2310⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7440 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z733,(R Z4515 u106 106),Z733,Z733⟩,⟨(R (R Z1600 u87 87) u96 96),Z5495,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2608,(R Z6598 u64 64),Z2608,Z2608⟩,⟨Z3375,(R (R Z7626 u44 44) u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3721,(R (R Z7767 u30 30) u64 64),(R u68 Z162 68)⟩,⟨(R u68 Z1013 68),(R (R Z4911 u15 15) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1913 117),Z5697,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2780 117),(R Z6972 u30 30),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3884,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u32 Z1197 32),(R Z5042 u15 15),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2040,(R Z5813 u107 107),Z2040,Z2040⟩,⟨(R u57 Z2927 57),(R Z7237 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z599,Z4350,Z599,Z599⟩,⟨Z1392,Z5188,Z1392,Z1392⟩,⟨Z2347,(R Z6346 u64 64),Z2347,Z2347⟩,⟨Z3205,Z7472,Z3205,Z3205⟩⟩,⟨⟨Z750,(R Z4559 u106 106),Z750,Z750⟩,⟨(R u65 Z1694 65),Z5530,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2665,Z6662,Z2665,Z2665⟩,⟨Z3427,(R (R Z7651 u30 30) u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3778,(R Z7810 u44 44),(R u1 Z186 1)⟩,⟨Z1076,(R Z4962 u15 15),Z1076,Z1076⟩,⟨Z1961,(R Z5721 u107 107),Z1961,Z1961⟩,⟨(R u53 Z2818 53),(R Z7021 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4083 u15 15) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5097,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2081 u112 112),Z5859,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u121 Z2945 121),(R Z7284 u44 44),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z639,(R Z4388 u107 107),Z639,Z639⟩,⟨Z1484,Z5446,Z1484,Z1484⟩,⟨Z2418,(R Z6454 u30 30),Z2418,Z2418⟩,⟨Z3247,(R Z7552 u44 44),Z3247,Z3247⟩⟩,⟨⟨(R u65 Z843 65),(R Z4592 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1762 u106 106),(R Z5551 u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2698,Z6716,Z2698,Z2698⟩,⟨Z3536,(R Z7677 u64 64),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3616,(R Z7704 u64 64),(R u65 Z30 65)⟩,⟨(R u23 Z935 23),Z4680,(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R u4 Z1834 4),Z5586,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2735 53),(R Z6825 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z268 78),Z3829,(R Z7837 u46 46),(R u78 Z268 78)⟩,⟨Z1126,(R Z5000 u15 15),Z1126,Z1126⟩,⟨Z1992,(R (R Z5760 u106 106) u107 107),Z1992,Z1992⟩,⟨Z2892,Z7079,Z2892,Z2892⟩⟩,⟨⟨(R Z515 u15 15),(R Z4120 u15 15),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u90 Z1332 90),Z5137,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R Z2212 u44 44),(R Z6086 u46 46),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u57 Z3014 57),Z7416,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z693 78),Z4484,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u32 (R u23 Z1555 23) 32),(R Z5473 u107 107),(R u32 (R u23 Z1555 23) 32),(R u32 (R u23 Z1555 23) 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6542 u30 30),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3335,(R (R Z7593 u30 30) u46 46),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3690,(R (R Z7740 u30 30) u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z984 4),Z4707,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1881 53),(R Z5675 u107 107),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2752 117),Z6886,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z334,Z3868,Z334,Z334⟩,⟨(R u23 Z1153 23),(R (R Z5020 u15 15) u106 106),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2022,(R Z5790 u107 107),Z2022,Z2022⟩,⟨Z2909,Z7173,Z2909,Z2909⟩⟩,⟨⟨(R u4 Z563 4),Z4316,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1368,(R Z5161 u107 107),Z1368,Z1368⟩,⟨(R Z2320 u46 46),Z6262,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7447 u30 30),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z737,Z4532,Z737,Z737⟩,⟨(R u32 Z1611 32),Z5501,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2613,(R Z6614 u46 46),Z2613,Z2613⟩,⟨Z3382,(R Z7632 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3737,(R Z7783 u46 46),(R u68 Z166 68)⟩,⟨(R u53 (R u23 Z1027 23) 53),(R Z4916 u15 15),(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨Z1924,Z5703,Z1924,Z1924⟩,⟨(R u117 Z2784 117),(R Z6978 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4049 u15 15),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z5047 u15 15),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R u48 Z2047 48),Z5826,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u121 Z2931 121),Z7245,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4361,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u60 (R u32 Z1412 32) 60),Z5420,(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨(R u78 Z2394 78),Z6370,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3209,(R (R Z7479 u44 44) u46 46),Z3209,Z3209⟩⟩,⟨⟨Z754,(R Z4568 u106 106),Z754,Z754⟩,⟨Z1706,Z5534,Z1706,Z1706⟩,⟨(R u60 Z2671 60),(R Z6672 u64 64),(R u60 Z2671 60),(R u60 Z2671 60)⟩,⟨Z3445,(R Z7659 u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3784,(R Z7819 u46 46),(R u65 Z208 65)⟩,⟨(R Z1101 u30 30),(R Z4968 u15 15),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1965,Z5728,Z1965,Z1965⟩,⟨(R u53 (R u23 Z2822 23) 53),Z7025,(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4088 u15 15) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1274 121),Z5103,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2089 57),Z5868,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u60 (R u57 Z2949 57) 60),(R Z7292 u64 64),(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨Z645,Z4406,Z645,Z645⟩,⟨Z1496,Z5452,Z1496,Z1496⟩,⟨Z2447,(R Z6474 u44 44),Z2447,Z2447⟩,⟨Z3260,(R (R Z7560 u44 44) u64 64),Z3260,Z3260⟩⟩,⟨⟨Z859,(R Z4608 u107 107),Z859,Z859⟩,⟨Z1770,(R Z5557 u107 107),Z1770,Z1770⟩,⟨(R Z2713 u124 124),(R Z6730 u64 64),(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3543,(R (R Z7681 u44 44) u64 64),Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3578,(R Z7687 u64 64),(R u1 Z18 1)⟩,⟨Z887,Z4628,Z887,Z887⟩,⟨Z1803,Z5564,Z1803,Z1803⟩,⟨(R Z2718 u124 124),Z6758,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u65 Z219 65),Z3797,(R Z7824 u44 44),(R u65 Z219 65)⟩,⟨Z1110,(R Z4974 u15 15),Z1110,Z1110⟩,⟨Z1972,Z5742,Z1972,Z1972⟩,⟨(R u117 Z2844 117),(R Z7031 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z436,(R Z4100 u15 15),Z436,Z436⟩,⟨(R u90 Z1315 90),Z5110,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u121 Z2126 121),Z5974,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u90 Z2979 90) 121),(R (R Z7357 u30 30) u44 44),(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩⟩,⟨⟨(R u78 Z682 78),Z4418,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u90 (R u78 Z1532 78) 90),Z5458,(R u90 (R u78 Z1532 78) 90),(R u90 (R u78 Z1532 78) 90)⟩,⟨(R (R Z2452 u107 107) u112 112),(R Z6489 u64 64),(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨(R (R Z3312 u96 96) u124 124),Z7575,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3651,(R Z7722 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z964 u87 87),Z4689,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u68 Z1854 68),Z5659,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2740 117),(R (R Z6843 u30 30) u44 44),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u23 Z291 23),Z3837,(R (R Z7843 u44 44) u46 46),(R u23 Z291 23)⟩,⟨(R u23 Z1135 23),(R Z5006 u15 15),(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨Z2004,(R Z5767 u106 106),Z2004,Z2004⟩,⟨Z2897,Z7125,Z2897,Z2897⟩⟩,⟨⟨Z540,(R Z4152 u106 106),Z540,Z540⟩,⟨(R u90 Z1338 90),Z5146,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R (R (R Z2290 u106 106) u107 107) u112 112),(R Z6150 u44 44),(R (R (R Z2290 u106 106) u107 107) u112 112),(R (R (R Z2290 u106 106) u107 107) u112 112)⟩,⟨(R (R Z3050 u107 107) u124 124),Z7428,(R (R Z3050 u107 107) u124 124),(R (R Z3050 u107 107) u124 124)⟩⟩,⟨⟨(R u78 Z698 78),Z4506,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u23 Z1564 23),(R Z5480 u107 107),(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨Z2572,(R Z6558 u30 30),Z2572,Z2572⟩,⟨Z3352,(R Z7617 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3708,(R Z7757 u30 30),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z999 68),Z4720,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1891 53),Z5682,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2757 53),(R Z6941 u44 44),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3877,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u23 Z1186 23),(R (R Z5027 u15 15) u107 107),(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨Z2028,(R Z5803 u107 107),Z2028,Z2028⟩,⟨(R u57 Z2917 57),Z7220,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4329 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1375,Z5171,Z1375,Z1375⟩,⟨Z2330,(R Z6310 u30 30),Z2330,Z2330⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7460 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z743,Z4546,Z743,Z743⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5521,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2645,(R Z6634 u44 44),Z2645,Z2645⟩,⟨Z3413,(R Z7642 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3758,(R (R Z7790 u44 44) u64 64),(R u68 Z171 68)⟩,⟨(R u53 Z1043 53),(R Z4954 u15 15),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1948 u46 46),(R Z5711 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2789 117),(R (R Z6996 u30 30) u44 44),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z384,(R Z4068 u15 15),Z384,Z384⟩,⟨(R Z1234 u96 96),Z5088,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2062,Z5833,Z2062,Z2062⟩,⟨(R u121 Z2937 121),(R Z7261 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4368,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1447,Z5426,Z1447,Z1447⟩,⟨(R u48 Z2404 48),Z6414,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R Z3235 u64 64),Z7506,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u48 (R u32 Z777 32) 48),(R Z4584 u106 106),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨Z1729,(R (R Z5542 u106 106) u107 107),Z1729,Z1729⟩,⟨(R u60 Z2680 60),(R (R Z6686 u44 44) u64 64),(R u60 Z2680 60),(R u60 Z2680 60)⟩,⟨Z3500,Z7670,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3593,(R Z7694 u30 30),(R u65 Z23 65)⟩,⟨(R u90 Z899 90),Z4642,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1816 u107 107),Z5575,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u53 Z2725 53),(R Z6783 u30 30),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3806,(R (R Z7829 u46 46) u64 64),(R Z250 u14 14)⟩,⟨Z1116,(R Z4991 u15 15),Z1116,Z1116⟩,⟨Z1976,Z5748,Z1976,Z1976⟩,⟨(R Z2880 u64 64),(R Z7036 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R Z466 u14 14) u26 26),(R Z4107 u15 15),(R (R Z466 u14 14) u26 26),(R (R Z466 u14 14) u26 26)⟩,⟨(R u90 Z1322 90),(R Z5128 u106 106),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R (R Z2158 u44 44) u46 46),Z5998,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R u60 (R u57 Z3001 57) 60),(R Z7389 u44 44),(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨(R u78 Z686 78),Z4472,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u78 Z1536 78),(R (R Z5464 u106 106) u107 107),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),Z6502,(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z7583 u44 44),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3675,(R (R Z7726 u44 44) u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z969 u87 87),Z4696,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u68 Z1862 68),(R Z5666 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2744 117),(R Z6868 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z316,Z3859,(R (R Z7848 u44 44) u64 64),Z316⟩,⟨(R u23 Z1143 23),(R Z5011 u15 15),(R u23 Z1143 23),(R u23 Z1143 23)⟩,⟨Z2010,(R Z5778 u106 106),Z2010,Z2010⟩,⟨Z2902,(R Z7141 u46 46),Z2902,Z2902⟩⟩,⟨⟨(R Z545 u107 107),Z4172,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1344,(R Z5152 u106 106),Z1344,Z1344⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z6206,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7433 u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u78 Z702 78),Z4511,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1592,Z5486,Z1592,Z1592⟩,⟨Z2585,Z6577,Z2585,Z2585⟩,⟨Z3359,(R (R Z7623 u44 44) u46 46),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3716,(R (R Z7763 u30 30) u46 46),(R u68 Z159 68)⟩,⟨(R u68 Z1008 68),(R Z4907 u15 15),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1907 117),Z5693,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2761 53),Z6964,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3881,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u32 (R u23 Z1191 23) 32),(R Z5032 u15 15),(R u32 (R u23 Z1191 23) 32),(R u32 (R u23 Z1191 23) 32)⟩,⟨Z2033,(R Z5809 u107 107),Z2033,Z2033⟩,⟨(R u57 Z2922 57),(R Z7228 u30 30),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4345,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1389,Z5182,Z1389,Z1389⟩,⟨Z2344,(R Z6330 u44 44),Z2344,Z2344⟩,⟨Z3196,Z7468,Z3196,Z3196⟩⟩,⟨⟨Z747,(R (R Z4554 u106 106) u107 107),Z747,Z747⟩,⟨(R u1 Z1666 1),Z5526,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2661,(R Z6653 u44 44),Z2661,Z2661⟩,⟨Z3422,(R (R Z7648 u30 30) u46 46),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z175,Z3762,(R Z7803 u44 44),Z175⟩,⟨(R u117 Z1067 117),(R Z4958 u15 15),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1954,(R Z5716 u106 106),Z1954,Z1954⟩,⟨(R u53 Z2809 53),(R Z7005 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4079 u15 15),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u57 Z1251 57),(R Z5093 u107 107),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2077 u112 112),Z5855,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u121 Z2942 121),(R Z7278 u44 44),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4380,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1473,Z5443,Z1473,Z1473⟩,⟨Z2412,Z6442,Z2412,Z2412⟩,⟨Z3244,(R Z7528 u30 30),Z3244,Z3244⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z4588 u106 106),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1750,(R Z5547 u106 106),Z1750,Z1750⟩,⟨Z2693,(R Z6706 u64 64),Z2693,Z2693⟩,⟨Z3530,(R Z7674 u46 46),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R Z7700 u44 44),(R u65 Z27 65)⟩,⟨Z913,Z4676,Z913,Z913⟩,⟨(R u4 Z1825 4),Z5580,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2729 53),(R Z6819 u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z262 78),Z3826,(R Z7834 u44 44),(R u78 Z262 78)⟩,⟨Z1123,(R Z4996 u15 15),Z1123,Z1123⟩,⟨Z1984,(R (R Z5755 u106 106) u107 107),Z1984,Z1984⟩,⟨(R Z2885 u64 64),Z7070,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z493,(R Z4115 u15 15),Z493,Z493⟩,⟨(R u90 Z1328 90),Z5133,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6050,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u57 Z3011 57),Z7405,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4478 u107 107),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u78 Z1546 78),(R Z5469 u106 106),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6530 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3323,(R Z7587 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z88,Z3683,(R Z7735 u30 30),Z88⟩,⟨(R u4 Z978 4),Z4704,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1874 53),(R Z5671 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2749 117),(R (R Z6877 u44 44) u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z330 u87 87),Z3863,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R u23 Z1150 23),(R (R Z5016 u15 15) u106 106),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2014,(R Z5784 u106 106),Z2014,Z2014⟩,⟨Z2906,(R Z7164 u44 44),Z2906,Z2906⟩⟩,⟨⟨(R u4 Z554 4),Z4186,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1358,(R Z5157 u107 107),Z1358,Z1358⟩,⟨(R Z2316 u46 46),Z6246,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7442,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z734,(R Z4516 u106 106),Z734,Z734⟩,⟨(R (R Z1601 u87 87) u96 96),Z5497,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2609,Z6602,Z2609,Z2609⟩,⟨Z3376,(R Z7627 u46 46),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3722,(R Z7778 u46 46),(R u68 Z163 68)⟩,⟨(R u68 Z1015 68),(R (R Z4912 u15 15) u107 107),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1914 117),Z5698,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2781 117),Z6973,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3885,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1202 32),(R Z5043 u15 15),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u48 Z2041 48),(R Z5816 u107 107),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u57 Z2928 57),Z7242,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z618,Z4352,Z618,Z618⟩,⟨Z1393,Z5189,Z1393,Z1393⟩,⟨Z2382,(R Z6348 u64 64),Z2382,Z2382⟩,⟨Z3206,(R Z7474 u44 44),Z3206,Z3206⟩⟩,⟨⟨Z751,(R Z4560 u106 106),Z751,Z751⟩,⟨(R u65 Z1698 65),Z5531,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2666,Z6666,Z2666,Z2666⟩,⟨Z3430,Z7654,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z193 1),Z3780,(R (R Z7811 u44 44) u64 64),(R u1 Z193 1)⟩,⟨Z1088,(R Z4964 u15 15),Z1088,Z1088⟩,⟨Z1962,(R Z5723 u107 107),Z1962,Z1962⟩,⟨(R u53 (R u23 Z2819 23) 53),(R Z7022 u44 44),(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4084 u15 15) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5098,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2082 u112 112),Z5862,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z2946,(R Z7285 u44 44),Z2946,Z2946⟩⟩,⟨⟨Z640,Z4390,Z640,Z640⟩,⟨Z1485,Z5448,Z1485,Z1485⟩,⟨Z2441,(R Z6456 u30 30),Z2441,Z2441⟩,⟨Z3256,(R Z7556 u64 64),Z3256,Z3256⟩⟩,⟨⟨(R u65 Z849 65),(R Z4600 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1763 u106 106),(R Z5553 u107 107),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2699,Z6719,Z2699,Z2699⟩,⟨Z3538,(R (R Z7678 u44 44) u46 46),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3619,(R Z7713 u44 44),(R u65 Z31 65)⟩,⟨Z941,Z4685,Z941,Z941⟩,⟨(R u4 Z1837 4),(R Z5653 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2736 53),Z6826,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3830,(R (R Z7839 u46 46) u64 64),(R u78 Z269 78)⟩,⟨Z1127,(R Z5001 u15 15),Z1127,Z1127⟩,⟨Z1995,(R Z5762 u106 106),Z1995,Z1995⟩,⟨Z2893,(R Z7081 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R Z518 u15 15),Z4130,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u90 Z1334 90),(R Z5139 u107 107),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R Z2213 u44 44),(R Z6098 u64 64),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u57 Z3015 57),(R Z7419 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z694 78),Z4489,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u32 Z1557 32),(R Z5475 u107 107),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6546 u30 30),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3337,(R Z7594 u30 30),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3691,(R Z7742 u30 30),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z986 4),Z4708,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1883 53),(R Z5676 u107 107),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2753,(R Z6916 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z335 4),Z3873,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u23 Z1154 23),(R (R Z5021 u15 15) u107 107),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2024,(R Z5791 u107 107),Z2024,Z2024⟩,⟨Z2910,Z7182,Z2910,Z2910⟩⟩,⟨⟨(R u68 Z574 68),Z4321,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1370,(R Z5163 u107 107),Z1370,Z1370⟩,⟨Z2321,(R Z6274 u44 44),Z2321,Z2321⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7448 u30 30) u44 44),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z738,Z4536,Z738,Z738⟩,⟨(R u32 Z1612 32),Z5502,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2623,Z6618,Z2623,Z2623⟩,⟨Z3384,(R Z7633 u30 30),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3738,(R Z7786 u64 64),(R u68 Z167 68)⟩,⟨(R u53 Z1032 53),(R Z4917 u15 15),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1928,Z5704,Z1928,Z1928⟩,⟨(R u117 Z2785 117),Z6979,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4051 u15 15),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z5049 u15 15),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨(R u48 Z2050 48),Z5827,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u121 Z2932 121),(R Z7247 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z626 78),Z4362,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u60 (R u32 Z1413 32) 60),(R Z5421 u106 106),(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6386 u46 46),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3211,(R (R Z7482 u44 44) u64 64),Z3211,Z3211⟩⟩,⟨⟨Z755,(R Z4572 u106 106),Z755,Z755⟩,⟨Z1712,Z5536,Z1712,Z1712⟩,⟨(R u60 Z2674 60),(R (R Z6674 u44 44) u46 46),(R u60 Z2674 60),(R u60 Z2674 60)⟩,⟨Z3446,Z7660,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3786,Z7820,(R u65 Z212 65)⟩,⟨Z1103,(R (R Z4969 u15 15) u106 106),Z1103,Z1103⟩,⟨Z1966,Z5730,Z1966,Z1966⟩,⟨(R u117 Z2833 117),(R Z7026 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4089 u15 15),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1276 121),Z5104,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2093 57),Z5871,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2951 57),(R Z7302 u44 44),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z651,Z4408,Z651,Z651⟩,⟨Z1497,Z5453,Z1497,Z1497⟩,⟨(R (R Z2448 u107 107) u112 112),(R Z6477 u46 46),(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,⟨Z3261,(R Z7566 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z864,(R Z4615 u107 107),Z864,Z864⟩,⟨Z1771,(R Z5558 u107 107),Z1771,Z1771⟩,⟨(R Z2714 u124 124),Z6733,(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3572,(R Z7682 u46 46),Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38398 ok38398)
